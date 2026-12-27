use crate::{
    Engine, EngineBase, McBlCertificate, McCertificate, McResult, McState, MpMcResult,
    config::{EngineConfigBase, PreprocConfig},
    ic3::{IC3, IC3Config},
    transys::{TranSys, TranSysIf, certify::Restore},
};
use clap::{ArgAction, Args};
use derive_more::{Deref, DerefMut};
use giputils::logger::with_log_level;
use log::LevelFilter;
use logicrs::VarSymbols;
use rayon::prelude::*;
use serde::{Deserialize, Serialize};

#[derive(Args, Clone, Debug, Serialize, Deserialize, Deref, DerefMut)]
pub struct MultiPropConfig {
    #[deref]
    #[deref_mut]
    #[command(flatten)]
    pub base: EngineConfigBase,

    #[command(flatten)]
    pub preproc: PreprocConfig,

    /// Disable parallel checking
    #[arg(long = "no-parallel", action = ArgAction::SetFalse, default_value_t = true)]
    pub parallel: bool,
}

impl MultiPropConfig {
    pub fn validate(&self, num_prop: usize) {
        self.base.validate::<MultiProp>(num_prop);
    }
}

#[derive(Deref, DerefMut)]
pub struct MultiProp {
    #[deref]
    #[deref_mut]
    pub base: EngineBase,
    cfg: MultiPropConfig,
    ots: TranSys,
    ts: TranSys,
    rst: Restore,
    ic3_cfg: IC3Config,
}

impl MultiProp {
    pub fn new(cfg: MultiPropConfig, mut ts: TranSys) -> Self {
        cfg.validate(ts.num_prop());
        let num_prop = ts.num_prop();
        let ots = ts.clone();
        let mut rst = Restore::new(&ts);
        ts.filter_props(&cfg.prop, false, &mut rst);
        let (mut ts, mut rst) = ts.preproc(&cfg.preproc, rst);
        ts.remove_gate_init(&mut rst);
        let mut ic3_cfg = IC3Config::default();
        ic3_cfg.pred_prop = true;
        ic3_cfg.inn = false;
        ic3_cfg.preproc.frts = false;
        ic3_cfg.preproc.scorr = false;
        let base = EngineBase::new(num_prop, cfg.base.clone());
        Self {
            base,
            cfg,
            ots,
            ts,
            rst,
            ic3_cfg,
        }
    }

    fn finish_prop(&mut self, i: usize, mut ic3: IC3, result: McResult) {
        let prop = self.rst.bwd_prop(i);
        self.set_result(prop, result);
        if self.tracer.need_cert() {
            let cert = match result {
                McResult::UNSAT => {
                    McBlCertificate::UNSAT(self.rst.restore_proof(ic3.proof(), &self.ots))
                }
                McResult::SAT(_) => McBlCertificate::SAT(self.rst.restore_cex(&ic3.cex())),
                McResult::Unknown(_) => return,
            };
            self.tracer.trace_cert(&McCertificate::Bl(cert));
        }
    }
}

impl Engine for MultiProp {
    fn check(&mut self) -> MpMcResult {
        self.start_check();
        // A standalone certificate cannot assume the other properties hold.
        self.ic3_cfg.local_proof = !self.tracer.need_cert();
        for i in 0..self.ts.num_prop() {
            let prop = self.rst.bwd_prop(i);
            self.tracer.trace_state(prop, McState::Running(None));
        }
        if self.cfg.parallel {
            let results: Vec<_> = with_log_level(LevelFilter::Warn, || {
                (0..self.ts.num_prop())
                    .into_par_iter()
                    .map(|i| {
                        let mut cfg = self.ic3_cfg.clone();
                        cfg.prop = vec![i];
                        let mut ic3 = IC3::new(cfg, self.ts.clone(), VarSymbols::default());
                        let result = ic3.check()[i];
                        (i, ic3, result)
                    })
                    .collect()
            });
            for (bad, ic3, result) in results {
                self.finish_prop(bad, ic3, result);
            }
        } else {
            for i in 0..self.ts.num_prop() {
                let mut cfg = self.ic3_cfg.clone();
                cfg.prop = vec![i];
                let mut ic3 = IC3::new(cfg, self.ts.clone(), VarSymbols::default());
                let result = ic3.check()[i];
                self.finish_prop(i, ic3, result);
            }
        }
        self.finish_check()
    }

    fn support_multi_prop() -> bool {
        true
    }
}
