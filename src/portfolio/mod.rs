mod lemma_mgr;
mod ui;

use self::lemma_mgr::LemmaMgr;
use self::ui::PortfolioUi;
use crate::config::{EngineConfig, EngineConfigBase, PreprocConfig, WorkerConfigs};
use crate::transys::Transys;
use crate::transys::certify::{BlCex, BlProof, Restore};
use crate::ui::UiRenderer;
use crate::utils::{
    CertIpcRx, CertIpcTx, LemmaIpcRx, LemmaIpcTx, StateIpcRx, StateIpcTx, install_interrupt_handler,
};
use crate::{
    BlEngine, Engine, EngineBase, McBlCertificate, McResult, McState, MpMcResult, create_bl_engine,
};
use anyhow::Context;
use clap::{Args, Parser};
use derive_more::{Deref, DerefMut};
use giputils::hash::GHashMap;
use giputils::logger::with_log_level;
use ipc_channel::TrySelectError;
use ipc_channel::ipc::{self, IpcOneShotServer, IpcReceiverSet, IpcSelectionResult, IpcSender};
use log::{LevelFilter, info, set_max_level};
use logicrs::VarSymbols;
use nix::errno::Errno;
#[cfg(not(target_os = "macos"))]
use nix::sys::resource::{Resource, getrlimit, setrlimit};
use nix::sys::wait::{WaitPidFlag, WaitStatus, waitpid};
use nix::unistd::Pid;
use rayon::iter::{IntoParallelIterator, ParallelIterator};
use serde::{Deserialize, Serialize};
use std::iter;
use std::time::{Duration, Instant};
use std::{process::exit, sync::mpsc, thread::spawn};

#[derive(Args, Clone, Debug, Serialize, Deserialize, Deref, DerefMut)]
pub struct PortfolioConfig {
    #[deref]
    #[deref_mut]
    #[command(flatten)]
    pub base: EngineConfigBase,

    #[command(flatten)]
    pub preproc: PreprocConfig,

    /// worker configuration
    #[arg(long = "config")]
    pub config: Option<String>,

    /// Address space limit per worker in GiB
    #[arg(long, default_value_t = 16, value_parser = clap::value_parser!(u64).range(1..=u64::MAX / (1 << 30)))]
    pub worker_mem_limit: u64,

    /// share lemma
    #[arg(long = "share-lemma")]
    pub share_lemma: bool,
}

impl Default for PortfolioConfig {
    fn default() -> Self {
        let cfg = EngineConfig::parse_from(["", "portfolio"]);
        cfg.into_portfolio().unwrap()
    }
}

#[derive(Deref, DerefMut)]
pub struct Portfolio {
    #[deref]
    #[deref_mut]
    pub base: EngineBase,
    ots: Transys,
    ts: Transys,
    sym: VarSymbols,
    rst: Restore,
    cert: Option<McBlCertificate>,
    need_cert: bool,
    cfg: PortfolioConfig,
    engines: Vec<Worker>,
    running: GHashMap<Pid, usize>,
    winner_idx: Option<usize>,
    ui: Option<PortfolioUi>,
    st_recv: IpcReceiverSet,
    // state tracer id to worker id
    stid_to_wid: GHashMap<u64, usize>,
}

type WorkerHandshake = (
    StateIpcRx,
    Option<CertIpcRx>,
    Option<(LemmaIpcRx, LemmaIpcTx)>,
);

struct WorkerChannels {
    state_tx: StateIpcTx,
    cert_tx: Option<CertIpcTx>,
    lemma_io: Option<(LemmaIpcTx, LemmaIpcRx)>,
}

struct Worker {
    name: String,
    cfg: EngineConfig,
    args: String,
    cert_rx: Option<CertIpcRx>,
    state: McResult,
}

impl Worker {
    fn run(
        &self,
        ts: &Transys,
        ots: &Transys,
        rst: &Restore,
        sym: &VarSymbols,
        channels: WorkerChannels,
    ) -> ! {
        set_max_level(LevelFilter::Warn);
        // We are already in the forked child, so take ownership of the inherited
        // in-memory model directly instead of reparsing or serializing it.
        let ts = unsafe { std::ptr::read(ts) };
        let sym = unsafe { std::ptr::read(sym) };
        let mut engine = create_bl_engine(self.cfg.clone(), ts, sym);
        engine.add_tracer(Box::new(channels.state_tx));
        if let Some((lemma_tx, lemma_rx)) = channels.lemma_io {
            engine.add_tracer(Box::new(lemma_tx));
            engine.set_extractor(Box::new(lemma_rx));
        }
        let res = engine.check()[0];
        if let Some(cert_tx) = channels.cert_tx.as_ref() {
            let certificate = match res {
                McResult::UNSAT => {
                    let cert = rst.restore_proof(engine.proof(), ots);
                    McBlCertificate::UNSAT(cert)
                }
                McResult::SAT(_) => {
                    let cert = rst.restore_cex(&engine.cex());
                    McBlCertificate::SAT(cert)
                }
                McResult::Unknown(_) => exit(0),
            };
            let _ = cert_tx.send(certificate);
        };
        exit(0);
    }
}

impl Portfolio {
    pub fn new(
        ts: Transys,
        sym: VarSymbols,
        need_cert: bool,
        cfg: PortfolioConfig,
    ) -> anyhow::Result<Self> {
        let rst = Restore::new(&ts);
        let ots = ts.clone();
        let (ts, rst) = ts.preproc(&cfg.preproc, rst);
        let mut engines = Vec::new();
        let mut new_engine = |name, args: &str| {
            let argv: Vec<_> = iter::once("").chain(args.split_whitespace()).collect();
            let mut cfg = EngineConfig::try_parse_from(argv)?;
            assert!(!cfg.is_wl());
            if need_cert && let EngineConfig::Kind(kind_cfg) = &mut cfg {
                kind_cfg.simple_path = false;
            }
            engines.push(Worker {
                name,
                cfg,
                args: args.to_string(),
                cert_rx: None,
                state: McResult::default(),
            });
            anyhow::Ok(())
        };
        let config = cfg.config.as_deref().unwrap_or("bl_default");
        let worker_cfgs = WorkerConfigs::from_toml(include_str!("portfolio.toml"), config);
        for (name, args) in worker_cfgs.iter_args(true) {
            new_engine(name.clone(), &args)
                .with_context(|| format!("invalid portfolio worker `{name}`"))?;
        }
        Ok(Self {
            base: EngineBase::new(1),
            ts,
            ots,
            sym,
            rst,
            cert: None,
            need_cert,
            cfg,
            engines,
            running: GHashMap::new(),
            winner_idx: None,
            ui: None,
            st_recv: IpcReceiverSet::new().unwrap(),
            stid_to_wid: GHashMap::new(),
        })
    }

    fn terminate_running(&mut self) {
        for &pid in self.running.keys() {
            let _ = nix::sys::signal::kill(pid, nix::sys::signal::Signal::SIGTERM);
        }
        loop {
            match waitpid(None, None) {
                Ok(WaitStatus::Exited(pid, code)) => {
                    let worker_idx = self.running.remove(&pid).unwrap();
                    if code != 0 {
                        info!("{} exited with code {code}", self.engines[worker_idx].name);
                    }
                }
                Ok(WaitStatus::Signaled(pid, _, _)) => {
                    self.running.remove(&pid);
                }
                Err(Errno::EINTR) => continue,
                Err(Errno::ECHILD) => {
                    assert!(self.running.is_empty());
                    return;
                }
                Err(err) => panic!("portfolio waitpid failed: {err}"),
                _ => panic!(),
            }
        }
    }

    fn on_state_trace(&mut self, worker_idx: usize, prop: usize, state: McState) {
        let res = match state {
            McState::Waiting => return,
            McState::Running(d) => McResult::Unknown(d),
            McState::Finished(res) => res,
        };
        self.engines[worker_idx].state = res;
        if let Some(ui) = self.ui.as_mut() {
            ui.update(worker_idx, res);
        }
        let worker_name = self.engines[worker_idx].name.clone();
        match res {
            McResult::UNSAT => {
                info!("{worker_name} proved the property");
                self.accept_winner(worker_idx);
                self.set_result(prop, res);
            }
            McResult::SAT(d) => {
                info!("{worker_name} found a counterexample at depth {d}");
                self.accept_winner(worker_idx);
                self.set_result(prop, res);
            }
            McResult::Unknown(Some(d)) => {
                if let McState::Running(_) = state
                    && McResult::Unknown(Some(d)) > self.result[prop]
                {
                    self.set_result(prop, McResult::Unknown(Some(d)));
                    self.tracer.trace_state(prop, McState::Running(Some(d)));
                }
                info!("{worker_name} checking depth {d}");
            }
            McResult::Unknown(None) => {}
        }
    }

    fn accept_winner(&mut self, worker_idx: usize) {
        if self.winner_idx.is_some() {
            return;
        }
        if self.need_cert {
            let Some(cert_rx) = self.engines[worker_idx].cert_rx.as_mut() else {
                return;
            };
            let cert = match cert_rx.recv() {
                Ok(cert) => cert,
                Err(err) => {
                    info!(
                        "worker {} failed to send certificate ({err}); waiting for another worker",
                        self.engines[worker_idx].name
                    );
                    return;
                }
            };
            self.tracer.trace_cert(&cert);
            self.cert = Some(cert);
        }
        let worker = &self.engines[worker_idx];
        info!(
            "best worker: {}, configuration: {}",
            worker.name, worker.args
        );
        self.winner_idx = Some(worker_idx);
    }

    fn reap_child(&mut self) -> Option<McResult> {
        loop {
            match waitpid(None, Some(WaitPidFlag::WNOHANG)) {
                Ok(WaitStatus::StillAlive) => break,
                Ok(WaitStatus::Exited(pid, code)) => {
                    let worker_idx = self.running.remove(&pid).unwrap();
                    if code == 0 {
                        // Drain remaining trace messages from this worker until its channel closes
                        // or a winner is accepted; never spin forever if a worker exits unknown.
                        while self.winner_idx.is_none()
                            && self.stid_to_wid.values().any(|&wid| wid == worker_idx)
                        {
                            self.poll_state_traces();
                        }
                        if self.winner_idx == Some(worker_idx) {
                            let res = self.engines[worker_idx].state;
                            assert!(!res.is_unknown());
                            return Some(res);
                        }
                    } else {
                        info!("{} exited with code {code}", self.engines[worker_idx].name);
                    }
                }
                Ok(WaitStatus::Signaled(pid, _, _)) => {
                    self.running.remove(&pid);
                }
                Err(Errno::EINTR) => continue,
                Err(Errno::ECHILD) => break,
                Err(err) => panic!("portfolio waitpid failed: {err}"),
                _ => panic!(),
            }
        }
        None
    }

    fn poll_state_traces(&mut self) {
        let events = match self.st_recv.try_select_timeout(Duration::from_millis(100)) {
            Ok(events) => events,
            Err(TrySelectError::Empty) => return,
            Err(err) => panic!("portfolio trace select failed: {err}"),
        };
        for event in events {
            match event {
                IpcSelectionResult::MessageReceived(id, message) => {
                    let Some(&worker_idx) = self.stid_to_wid.get(&id) else {
                        continue;
                    };
                    let (prop, state): (usize, McState) = message.to().unwrap();
                    self.on_state_trace(worker_idx, prop, state);
                }
                IpcSelectionResult::ChannelClosed(id) => {
                    self.stid_to_wid.remove(&id);
                }
            }
        }
    }
}

impl Engine for Portfolio {
    fn check(&mut self) -> MpMcResult {
        let mut lemma_mgr = self.cfg.share_lemma.then(LemmaMgr::new);
        let need_cert = self.need_cert;
        let share_lemma = self.cfg.share_lemma;
        for (worker_idx, worker) in self.engines.iter_mut().enumerate() {
            // Mach port rights are not inherited across fork on macOS. Create
            // worker IPC channels in the child and transfer endpoints via a
            // one-shot bootstrap server (matching PolyNexus::spawn_worker).
            let (server, server_name) = IpcOneShotServer::<WorkerHandshake>::new().unwrap();
            match fork::fork().unwrap() {
                fork::Fork::Parent(child) => {
                    let (_, (state_rx, cert_rx, lemma_parent)) = server.accept().unwrap();
                    worker.cert_rx = cert_rx;
                    let state_trace_id = self.st_recv.add(state_rx).unwrap();
                    if let (Some(lemma_mgr), Some((to_mgr_rx, from_mgr_tx))) =
                        (lemma_mgr.as_mut(), lemma_parent)
                    {
                        lemma_mgr
                            .add_worker(worker.name.clone(), to_mgr_rx, from_mgr_tx)
                            .unwrap();
                    }
                    let pid = Pid::from_raw(child);
                    info!("start engine {}", worker.name);
                    self.running.insert(pid, worker_idx);
                    self.stid_to_wid.insert(state_trace_id, worker_idx);
                }
                fork::Fork::Child => {
                    #[cfg(not(target_os = "macos"))]
                    {
                        let (_, hard_limit) = getrlimit(Resource::RLIMIT_AS)
                            .expect("failed to get portfolio worker memory limit");
                        let limit = (self.cfg.worker_mem_limit * (1 << 30)).min(hard_limit);
                        setrlimit(Resource::RLIMIT_AS, limit, limit)
                            .expect("failed to set portfolio worker memory limit");
                    }
                    let bootstrap = IpcSender::connect(server_name).unwrap();
                    let (state_tx, state_rx) = ipc::channel().unwrap();
                    let (cert_tx, cert_rx) = if need_cert {
                        let (tx, rx) = ipc::channel().unwrap();
                        (Some(tx), Some(rx))
                    } else {
                        (None, None)
                    };
                    let (lemma_child, lemma_parent) = if share_lemma {
                        let (to_mgr_tx, to_mgr_rx) = ipc::channel().unwrap();
                        let (from_mgr_tx, from_mgr_rx) = ipc::channel().unwrap();
                        (
                            Some((to_mgr_tx, from_mgr_rx)),
                            Some((to_mgr_rx, from_mgr_tx)),
                        )
                    } else {
                        (None, None)
                    };
                    bootstrap.send((state_rx, cert_rx, lemma_parent)).unwrap();
                    worker.run(
                        &self.ts,
                        &self.ots,
                        &self.rst,
                        &self.sym,
                        WorkerChannels {
                            state_tx,
                            cert_tx,
                            lemma_io: lemma_child,
                        },
                    );
                }
            }
        }
        let lemma_mgr_join = lemma_mgr.map(|lemma_mgr| spawn(move || lemma_mgr.run()));
        let interrupt = install_interrupt_handler(self.ctrl.clone());

        let start = Instant::now();
        self.tracer.trace_state(0, McState::Running(None));
        loop {
            if self.ctrl.is_terminated() || self.cfg.time_limit_hit(start) {
                self.terminate_running();
                let _ = lemma_mgr_join.map(|j| j.join());
                if let Some(ui) = self.ui.as_ref() {
                    ui.finish(McResult::Unknown(None));
                }
                if interrupt.is_interrupted() {
                    exit(130);
                }
                return self.finish_checking();
            }

            if self.running.is_empty() {
                let res = self.result[0];
                let _ = lemma_mgr_join.map(|j| j.join());
                if let Some(ui) = self.ui.as_ref() {
                    ui.finish(res);
                }
                return self.finish_checking();
            }

            self.poll_state_traces();

            if let Some(res) = self.reap_child() {
                self.terminate_running();
                let _ = lemma_mgr_join.map(|j| j.join());
                if let Some(ui) = self.ui.as_ref() {
                    ui.finish(res);
                }
                return self.finish_checking();
            }
        }
    }

    fn set_ui(&mut self, renderer: UiRenderer) {
        self.ui = Some(PortfolioUi::new(
            renderer,
            self.engines.iter().map(|worker| worker.name.clone()),
        ));
    }
}

impl BlEngine for Portfolio {
    fn proof(&mut self) -> BlProof {
        let Some(McBlCertificate::UNSAT(proof)) = self.cert.as_ref() else {
            panic!("no proof available");
        };
        proof.clone()
    }

    fn cex(&mut self) -> BlCex {
        let Some(McBlCertificate::SAT(cex)) = self.cert.as_ref() else {
            panic!("no counterexample available");
        };
        cex.clone()
    }
}

#[derive(Default, Clone)]
pub struct LightPortfolioConfig {
    pub time_limit: Option<usize>,
}

#[derive(Deref, DerefMut)]
pub struct LightPortfolio {
    #[deref]
    #[deref_mut]
    pub base: EngineBase,
    ts: Transys,
    sym: VarSymbols,
    cfg: LightPortfolioConfig,
    ecfgs: Vec<EngineConfig>,
    engines: Vec<Box<dyn BlEngine>>,
}

impl LightPortfolio {
    pub fn new(
        cfg: LightPortfolioConfig,
        ts: Transys,
        sym: VarSymbols,
        ecfgs: Vec<EngineConfig>,
    ) -> Self {
        Self {
            base: EngineBase::new(1),
            cfg,
            ecfgs,
            ts,
            sym,
            engines: Vec::new(),
        }
    }
}

impl Engine for LightPortfolio {
    fn check(&mut self) -> MpMcResult {
        self.tracer.trace_state(0, McState::Running(None));
        let engines: Vec<_> = self
            .ecfgs
            .clone()
            .into_par_iter()
            .map(|ecfg| create_bl_engine(ecfg, self.ts.clone(), self.sym.clone()))
            .collect();
        let ctrls: Vec<_> = engines.iter().map(|e| e.get_ctrl()).collect();
        let (tx, rx) = mpsc::channel();
        let mut joins = Vec::new();
        with_log_level(log::LevelFilter::Warn, || {
            let start = Instant::now();
            let num_engines = engines.len();
            for mut e in engines {
                let tx = tx.clone();
                let join = spawn(move || {
                    let res = e.check()[0];
                    let _ = tx.send(res);
                    (e, res)
                });
                joins.push(join);
            }
            let mut finished = 0;
            while finished < num_engines {
                if self.ctrl.is_terminated() {
                    info!("LightPortfolio interrupted by external signal.");
                    break;
                }
                if let Some(t) = self.cfg.time_limit
                    && start.elapsed().as_secs() >= t as u64
                {
                    info!("LightPortfolio terminated by timeout.");
                    break;
                }
                match rx.recv_timeout(std::time::Duration::from_millis(100)) {
                    Ok(r) => {
                        finished += 1;
                        if !r.is_unknown() {
                            self.set_result(0, r);
                            break;
                        }
                    }
                    Err(mpsc::RecvTimeoutError::Timeout) => continue,
                    Err(mpsc::RecvTimeoutError::Disconnected) => {
                        break;
                    }
                }
            }
            for c in ctrls {
                c.terminate();
            }
            for j in joins {
                let (e, _) = j.join().unwrap();
                self.engines.push(e);
            }
        });
        self.finish_checking()
    }
}
