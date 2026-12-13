mod schd;

use crate::{
    Engine, EngineBase, McBlCertificate, McCertificate, McResult, McState, MpMcResult,
    config::{EngineConfigBase, PreprocConfig, WorkerConfigs},
    ic3::{IC3, IC3Config},
    polynexus::schd::Scheduler,
    tracer::witness_channel_tracer,
    transys::{Transys, TransysIf, certify::Restore},
    utils::{StateIpcRx, StateIpcTx},
};
use clap::Args;
use derive_more::{Deref, DerefMut};
use giputils::hash::GHashMap;
use ipc_channel::{
    TrySelectError,
    ipc::{self, IpcOneShotServer, IpcReceiver, IpcReceiverSet, IpcSelectionResult, IpcSender},
};
use log::{LevelFilter, info, set_max_level};
use logicrs::VarSymbols;
use nix::{
    errno::Errno,
    sys::{
        signal::{Signal, kill},
        wait::{WaitPidFlag, WaitStatus, waitpid},
    },
    unistd::Pid,
};
use serde::{Deserialize, Serialize};
use std::{
    process::exit,
    thread,
    time::{Duration, Instant},
};

#[derive(Args, Clone, Debug, Serialize, Deserialize, Default, Deref, DerefMut)]
pub struct PolyNexusConfig {
    #[deref]
    #[deref_mut]
    #[command(flatten)]
    pub base: EngineConfigBase,

    #[command(flatten)]
    pub preproc: PreprocConfig,

    /// Number of worker processes (None = auto-detect)
    #[arg(long = "workers")]
    pub workers: Option<usize>,
}

impl PolyNexusConfig {
    pub fn validate(&self, num_prop: usize) {
        self.base.validate::<PolyNexus>(num_prop);
    }
}

type WorkerDoneTx = IpcSender<WorkerDone>;
type WorkerReceivers = (StateIpcRx, IpcReceiver<WorkerDone>);

#[derive(Clone, Debug, Serialize, Deserialize)]
struct WorkerDone {
    prop: usize,
    result: McResult,
    cert: Option<McBlCertificate>,
}

struct RunningWorker {
    prop: usize,
}

#[derive(Deref, DerefMut)]
pub struct PolyNexus {
    #[deref]
    #[deref_mut]
    pub base: EngineBase,
    #[allow(unused)]
    cfg: PolyNexusConfig,
    ots: Transys,
    ts: Transys,
    rst: Restore,
}

impl PolyNexus {
    pub fn new(cfg: PolyNexusConfig, ts: Transys, results: MpMcResult) -> Self {
        cfg.validate(ts.num_prop());
        let ots = ts.clone();
        let rst = Restore::new(&ts);
        let (ts, mut rst) = ts.preproc(&cfg.preproc, rst);
        let mut ts = ts;
        ts.remove_gate_init(&mut rst);
        let mut base = EngineBase::new(0, cfg.base.clone());
        base.result = results;
        Self {
            base,
            cfg,
            ots,
            ts,
            rst,
        }
    }

    fn num_workers(&self) -> usize {
        self.cfg.workers.unwrap_or_else(|| {
            thread::available_parallelism()
                .map(|n| n.get())
                .unwrap_or(8)
        })
    }

    #[allow(clippy::too_many_arguments)]
    fn spawn_worker(
        prop: usize,
        cfg: IC3Config,
        ts: &Transys,
        need_cert: bool,
        state_recv: &mut IpcReceiverSet,
        done_recv: &mut IpcReceiverSet,
        running: &mut GHashMap<Pid, RunningWorker>,
        state_ids: &mut GHashMap<u64, usize>,
        done_ids: &mut GHashMap<u64, Pid>,
    ) {
        // Mach port rights are not inherited across fork on macOS. Create
        // the channels in the child and transfer their receivers explicitly.
        let (server, name) = IpcOneShotServer::<WorkerReceivers>::new().unwrap();
        match fork::fork().unwrap() {
            fork::Fork::Parent(child) => {
                let pid = Pid::from_raw(child);
                let (_, (state_rx, done_rx)) = server.accept().unwrap();
                let state_id = state_recv.add(state_rx).unwrap();
                let done_id = done_recv.add(done_rx).unwrap();
                running.insert(pid, RunningWorker { prop });
                state_ids.insert(state_id, prop);
                done_ids.insert(done_id, pid);
                info!("start polynexus worker p{prop}");
            }
            fork::Fork::Child => {
                let bootstrap = IpcSender::connect(name).unwrap();
                let (state_tx, state_rx) = ipc::channel().unwrap();
                let (done_tx, done_rx) = ipc::channel().unwrap();
                bootstrap.send((state_rx, done_rx)).unwrap();
                Self::run_worker(prop, cfg, ts, need_cert, state_tx, done_tx)
            }
        }
    }

    fn run_worker(
        prop: usize,
        cfg: IC3Config,
        ts: &Transys,
        need_cert: bool,
        state_tx: StateIpcTx,
        done_tx: WorkerDoneTx,
    ) -> ! {
        set_max_level(LevelFilter::Warn);
        // We are in the forked child. Take ownership of the inherited model
        // directly, matching the portfolio worker isolation strategy.
        let ts = unsafe { std::ptr::read(ts) };
        let mut ic3 = IC3::new(cfg, ts, VarSymbols::default());
        ic3.add_tracer(Box::new(state_tx));
        let cert_rx = need_cert.then(|| {
            let (cert_tx, cert_rx) = witness_channel_tracer();
            ic3.add_tracer(Box::new(cert_tx));
            cert_rx
        });
        let result = ic3.check()[prop];
        let cert = cert_rx.and_then(|rx| rx.try_recv().ok().and_then(|c| c.into_bl().ok()));
        let _ = done_tx.send(WorkerDone { prop, result, cert });
        exit(0);
    }

    fn terminate_running(running: &mut GHashMap<Pid, RunningWorker>) {
        let pids: Vec<_> = running.keys().copied().collect();
        for pid in &pids {
            let _ = kill(*pid, Signal::SIGTERM);
        }
        for pid in pids {
            loop {
                match waitpid(pid, None) {
                    Ok(WaitStatus::Exited(_, _)) | Ok(WaitStatus::Signaled(_, _, _)) => {
                        running.remove(&pid);
                        break;
                    }
                    Err(Errno::EINTR) => continue,
                    Err(Errno::ECHILD) => {
                        running.remove(&pid);
                        break;
                    }
                    Err(err) => panic!("polynexus waitpid failed: {err}"),
                    _ => panic!(),
                }
            }
        }
    }

    fn reap_finished(running: &mut GHashMap<Pid, RunningWorker>) {
        let pids: Vec<_> = running.keys().copied().collect();
        for pid in pids {
            loop {
                match waitpid(pid, Some(WaitPidFlag::WNOHANG)) {
                    Ok(WaitStatus::StillAlive) => break,
                    Ok(WaitStatus::Exited(_, code)) => {
                        if code != 0 {
                            info!(
                                "polynexus worker p{} exited with code {code}",
                                running[&pid].prop
                            );
                        }
                        running.remove(&pid);
                        break;
                    }
                    Ok(WaitStatus::Signaled(_, sig, _)) => {
                        info!(
                            "polynexus worker p{} terminated by {sig}",
                            running[&pid].prop
                        );
                        running.remove(&pid);
                        break;
                    }
                    Err(Errno::EINTR) => continue,
                    Err(Errno::ECHILD) => {
                        running.remove(&pid);
                        break;
                    }
                    Err(err) => panic!("polynexus waitpid failed: {err}"),
                    _ => panic!(),
                }
            }
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn fill_workers(
        &mut self,
        num_workers: usize,
        need_cert: bool,
        sched: &mut Scheduler,
        state_recv: &mut IpcReceiverSet,
        done_recv: &mut IpcReceiverSet,
        running: &mut GHashMap<Pid, RunningWorker>,
        state_ids: &mut GHashMap<u64, usize>,
        done_ids: &mut GHashMap<u64, Pid>,
    ) {
        while running.len() < num_workers && !sched.all_resolved() {
            let Some((prop, cfg)) = sched.pick() else {
                break;
            };
            Self::spawn_worker(
                prop, cfg, &self.ts, need_cert, state_recv, done_recv, running, state_ids, done_ids,
            );
        }
    }

    fn poll_state_traces(
        &mut self,
        sched: &Scheduler,
        unknown_bound: &mut Vec<Option<usize>>,
        state_recv: &mut IpcReceiverSet,
        state_ids: &mut GHashMap<u64, usize>,
    ) {
        let events = match state_recv.try_select() {
            Ok(events) => events,
            Err(TrySelectError::Empty) => return,
            Err(err) => panic!("polynexus trace select failed: {err}"),
        };
        for event in events {
            match event {
                IpcSelectionResult::MessageReceived(id, message) => {
                    let Some(&prop) = state_ids.get(&id) else {
                        continue;
                    };
                    let (_worker_prop, state): (usize, McState) = message.to().unwrap();
                    let result = match state {
                        McState::Waiting => continue,
                        McState::Running(d) => McResult::Unknown(d),
                        McState::Finished(res) => res,
                    };
                    if prop < sched.num_props && !sched.resolved[prop] {
                        self.merge_and_trace(prop, result, unknown_bound);
                    }
                }
                IpcSelectionResult::ChannelClosed(id) => {
                    state_ids.remove(&id);
                }
            }
        }
    }

    fn poll_done(
        &mut self,
        sched: &mut Scheduler,
        unknown_bound: &mut Vec<Option<usize>>,
        done_recv: &mut IpcReceiverSet,
        done_ids: &mut GHashMap<u64, Pid>,
    ) {
        let events = match done_recv.try_select_timeout(Duration::from_millis(10)) {
            Ok(events) => events,
            Err(TrySelectError::Empty) => return,
            Err(err) => panic!("polynexus done select failed: {err}"),
        };
        for event in events {
            match event {
                IpcSelectionResult::MessageReceived(id, message) => {
                    if done_ids.remove(&id).is_none() {
                        continue;
                    }
                    let done: WorkerDone = message.to().unwrap();
                    self.on_worker_done(done, sched, unknown_bound);
                }
                IpcSelectionResult::ChannelClosed(id) => {
                    done_ids.remove(&id);
                }
            }
        }
    }

    fn on_worker_done(
        &mut self,
        done: WorkerDone,
        sched: &mut Scheduler,
        unknown_bound: &mut Vec<Option<usize>>,
    ) {
        let WorkerDone { prop, result, cert } = done;
        if sched.resolved[prop] {
            return;
        }
        if !result.is_unknown() {
            sched.resolve(prop);
            self.set_result(prop, result);
            if self.tracer.need_cert() {
                let cert =
                    cert.expect("polynexus worker returned a final result without certificate");
                let cert = match cert {
                    McBlCertificate::UNSAT(proof) => {
                        McBlCertificate::UNSAT(self.rst.restore_proof(proof, &self.ots))
                    }
                    McBlCertificate::SAT(cex) => McBlCertificate::SAT(self.rst.restore_cex(&cex)),
                };
                self.tracer.trace_cert(&McCertificate::Bl(cert));
            }
        } else {
            self.merge_and_trace(prop, result, unknown_bound);
        }
    }

    fn run(&mut self) -> MpMcResult {
        let num_workers = self.num_workers();
        let presets = WorkerConfigs::from_toml(include_str!("config.toml"), "bl_default");
        let num_props = self.ts.num_prop();
        let mut sched = Scheduler::new(num_props, presets);
        if !self.cfg.prop.is_empty() {
            for p in 0..num_props {
                if !self.cfg.prop.contains(&p) {
                    sched.resolve(p);
                }
            }
        }
        let mut state_recv = IpcReceiverSet::new().unwrap();
        let mut done_recv = IpcReceiverSet::new().unwrap();
        let mut running = GHashMap::new();
        let mut state_ids = GHashMap::new();
        let mut done_ids = GHashMap::new();
        // Track per-prop unknown bound seen so far — only emit increasing values.
        let mut unknown_bound: Vec<Option<usize>> = vec![None; num_props];
        let start = Instant::now();
        let need_cert = self.tracer.need_cert();
        self.fill_workers(
            num_workers,
            need_cert,
            &mut sched,
            &mut state_recv,
            &mut done_recv,
            &mut running,
            &mut state_ids,
            &mut done_ids,
        );

        loop {
            if self.ctrl.is_terminated() || self.cfg.time_limit_hit(start) {
                Self::terminate_running(&mut running);
                break;
            }

            self.poll_state_traces(&sched, &mut unknown_bound, &mut state_recv, &mut state_ids);
            self.poll_done(
                &mut sched,
                &mut unknown_bound,
                &mut done_recv,
                &mut done_ids,
            );
            Self::reap_finished(&mut running);
            self.poll_done(
                &mut sched,
                &mut unknown_bound,
                &mut done_recv,
                &mut done_ids,
            );
            if sched.all_resolved() {
                break;
            }
            self.fill_workers(
                num_workers,
                need_cert,
                &mut sched,
                &mut state_recv,
                &mut done_recv,
                &mut running,
                &mut state_ids,
                &mut done_ids,
            );
        }

        if !running.is_empty() {
            Self::terminate_running(&mut running);
        }
        self.finish_checking()
    }

    /// Merge `result` into `self.result[prop]`; only call tracer when the
    /// Unknown bound strictly increases (or transitions to Safe/Unsafe).
    fn merge_and_trace(
        &mut self,
        prop: usize,
        result: McResult,
        unknown_bound: &mut Vec<Option<usize>>,
    ) {
        let merged = self.result[prop] | result;
        if merged == self.result[prop] {
            return;
        }
        // For Unknown results, only emit when the depth bound increases.
        if let McResult::Unknown(Some(d)) = merged {
            match unknown_bound[prop] {
                Some(prev) if d <= prev => return,
                _ => unknown_bound[prop] = Some(d),
            }
            self.set_result(prop, merged);
            self.tracer.trace_state(prop, McState::Running(Some(d)));
        } else if !merged.is_unknown() {
            self.set_result(prop, merged);
        }
    }
}

impl Engine for PolyNexus {
    fn check(&mut self) -> MpMcResult {
        self.run()
    }

    fn support_multi_prop() -> bool {
        true
    }
}
