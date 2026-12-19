use crate::{
    BlCex, Engine, EngineBase, McBlCertificate, McCertificate, McResult, McState, MpMcResult,
    config::{EngineConfig, EngineConfigBase, PreprocConfig},
    tracer::ExtractorIf,
    transys::{Transys, TransysIf, certify::Restore, nodep::NoDepTransys, unroll::TransysUnroll},
    utils::EngineCtrl,
};
use clap::{Args, Parser};
use derive_more::{Deref, DerefMut};
use giputils::TerminateCtrl;
use log::info;
use logicrs::{LitVec, satif::Satif};
use rand::{RngExt, SeedableRng, rngs::StdRng};
use serde::{Deserialize, Serialize};
use std::{
    ops::Deref,
    sync::{Arc, Mutex},
    time::{Duration, Instant},
};

#[derive(Args, Clone, Debug, Serialize, Deserialize, Deref, DerefMut)]
pub struct BMCConfig {
    #[deref]
    #[deref_mut]
    #[command(flatten)]
    pub base: EngineConfigBase,

    #[command(flatten)]
    pub preproc: PreprocConfig,

    /// per-step time limit (applies to each BMC step, not the overall solver run).
    /// The overall `time_limit` option sets the total time limit for the entire solver run.
    #[arg(long = "step-time-limit")]
    pub step_time_limit: Option<u64>,

    /// use kissat solver in bmc, otherwise cadical
    #[arg(long = "kissat", default_value_t = false)]
    pub kissat: bool,

    /// dynamic step
    #[arg(long = "dyn-step", default_value_t = false)]
    pub dyn_step: bool,
}

impl Default for BMCConfig {
    fn default() -> Self {
        let cfg = EngineConfig::parse_from(["", "bmc"]);
        cfg.into_bmc().unwrap()
    }
}

impl BMCConfig {
    pub fn validate(&self, num_prop: usize) {
        self.base.validate::<BMC>(num_prop);
    }
}

#[derive(Deref, DerefMut)]
pub struct BMC {
    #[deref]
    #[deref_mut]
    pub base: EngineBase,
    _ts: Box<NoDepTransys>,
    uts: TransysUnroll<NoDepTransys>,
    cfg: BMCConfig,
    solver: Box<dyn Satif>,
    solver_k: usize,
    rst: Restore,
    step: usize,
    rng: StdRng,
    extractor: Option<Box<dyn ExtractorIf>>,
    invariant: Vec<LitVec>,
    solver_ctrl: Arc<Mutex<Box<dyn TerminateCtrl>>>,
}

struct BmcCtrl {
    base: EngineCtrl,
    solver: Arc<Mutex<Box<dyn TerminateCtrl>>>,
}

impl TerminateCtrl for BmcCtrl {
    fn terminate(&self) {
        self.base.terminate();
        self.solver.lock().unwrap().terminate();
    }

    fn is_terminated(&self) -> bool {
        self.base.is_terminated()
    }
}

impl BMC {
    pub fn new(cfg: BMCConfig, mut ts: Transys) -> Self {
        cfg.validate(ts.num_prop());
        let num_prop = ts.num_prop();
        let mut rng = StdRng::seed_from_u64(cfg.rseed);
        let mut rst = Restore::new(&ts);
        ts.filter_props(&cfg.prop, false, &mut rst);
        let (ts, rst) = ts.preproc(&cfg.preproc, rst);
        let mut ts = ts.remove_dep();
        ts.assert_constraint();
        // if cfg.preproc.preproc {
        //     ts.simplify(&mut rst);
        // }
        let ts = Box::new(ts);
        let uts = TransysUnroll::new(ts.deref());
        let mut solver: Box<dyn Satif> = if cfg.kissat {
            Box::new(kissat::Kissat::new())
        } else {
            Box::new(cadical::CaDiCaL::new())
        };
        solver.set_seed(rng.random());
        let solver_ctrl = Arc::new(Mutex::new(solver.get_terminate_ctrl()));
        let ctrl = Arc::new(BmcCtrl {
            base: EngineCtrl::new(),
            solver: solver_ctrl.clone(),
        });
        ts.load_init(solver.as_mut());
        let step = if cfg.dyn_step {
            (10_000_000 / (*ts.max_var() as usize + ts.rel.clauses().len())).max(1)
        } else {
            cfg.step as usize
        };
        let mut base = EngineBase::new(num_prop, cfg.base.clone());
        base.ctrl = ctrl;
        Self {
            base,
            _ts: ts,
            uts,
            step,
            cfg,
            solver,
            solver_k: 0,
            rst,
            rng,
            extractor: None,
            invariant: Vec::new(),
            solver_ctrl,
        }
    }

    fn extract_invariant(&mut self) {
        let Some(extractor) = self.extractor.as_mut() else {
            return;
        };
        while let Some((k, lemma)) = extractor.extract_lemma() {
            if k.is_none() {
                for k in 0..=self.uts.num_unroll {
                    let inv: LitVec = self.uts.lits_next(&lemma, k).collect();
                    self.solver.add_clause(&inv);
                }
                self.invariant.push(lemma);
            }
        }
    }

    fn extend_slv_to(&mut self, k: usize) {
        while self.solver_k < k + 1 {
            self.uts
                .load_trans(self.solver.as_mut(), self.solver_k, true);
            for inv in self.invariant.iter() {
                let inv: LitVec = self.uts.lits_next(inv, self.solver_k).collect();
                self.solver.add_clause(&inv);
            }
            self.solver_k += 1;
        }
    }

    fn reset_solver(&mut self) {
        let mut solver_ctrl = self.solver_ctrl.lock().unwrap();
        self.solver = if self.cfg.kissat {
            Box::new(kissat::Kissat::new())
        } else {
            Box::new(cadical::CaDiCaL::new())
        };
        self.solver.set_seed(self.rng.random());
        *solver_ctrl = self.solver.get_terminate_ctrl();
        self.uts.ts.load_init(self.solver.as_mut());
        for i in 0..self.solver_k {
            self.uts.load_trans(self.solver.as_mut(), i, true);
        }
    }
}

impl Engine for BMC {
    fn check(&mut self) -> MpMcResult {
        let prop = self.rst.bwd_prop(0);
        let start = Instant::now();
        for k in (self.cfg.start..=self.cfg.end).step_by(self.step) {
            if self.ctrl.is_terminated() {
                return self.finish_checking();
            }
            let mut time_limit = self.cfg.step_time_limit;
            if let Some(limit) = self.cfg.time_limit {
                let time = start.elapsed().as_secs();
                if start.elapsed().as_secs() >= limit {
                    return self.finish_checking();
                }
                let remain = limit - time;
                time_limit = Some(time_limit.map_or(remain, |tl| tl.min(remain)));
            }
            self.tracer.trace_state(prop, McState::Running(Some(k)));
            self.extract_invariant();
            self.uts.unroll_to(k);
            self.extend_slv_to(k);
            let mut assump: LitVec = self.uts.lits_next(&self.uts.ts.bad, k).collect();
            if self.cfg.kissat {
                for b in assump.iter() {
                    self.solver.add_clause(&[*b]);
                }
                assump.clear();
            }
            let r = if let Some(limit) = time_limit {
                self.solver
                    .solve_with_limit(&assump, vec![], Duration::from_secs(limit))
            } else {
                self.solver.try_solve(&assump, vec![])
            };
            let Some(r) = r else {
                if self.ctrl.is_terminated() {
                    return self.finish_checking();
                }
                continue;
            };
            if r {
                self.set_result(prop, McResult::SAT(k));
                if self.tracer.need_cert() {
                    let cex = self.cex();
                    self.tracer
                        .trace_cert(&McCertificate::Bl(McBlCertificate::SAT(cex)));
                }
                return self.finish_checking();
            }
            self.set_result(prop, McResult::Unknown(Some(k)));
            if self.cfg.kissat {
                self.reset_solver();
            }
        }
        info!("bmc reached bound {}, stopping search", self.cfg.end);
        self.finish_checking()
    }

    fn set_extractor(&mut self, extractor: Box<dyn ExtractorIf>) {
        self.extractor = Some(extractor);
    }
}

impl BMC {
    fn cex(&mut self) -> BlCex {
        let cex = self.uts.cex(self.solver.as_ref());
        self.rst.restore_cex(&cex)
    }
}
