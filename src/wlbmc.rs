use crate::{
    Engine, EngineBase, McCertificate, McResult, McState, McWlCertificate, MpMcResult, WlCex,
    config::EngineConfigBase,
    wltransys::{WlTranSys, unroll::WlTranSysUnroll},
};
use clap::Args;
use derive_more::{Deref, DerefMut};
use log::info;
use serde::{Deserialize, Serialize};

#[derive(Args, Clone, Debug, Serialize, Deserialize, Deref, DerefMut)]
pub struct WlBMCConfig {
    #[command(flatten)]
    pub base: EngineConfigBase,
}

impl WlBMCConfig {
    pub fn validate(&self, num_prop: usize) {
        self.base.validate::<WlBMC>(num_prop);
    }
}

#[derive(Deref, DerefMut)]
pub struct WlBMC {
    #[deref]
    #[deref_mut]
    pub base: EngineBase,
    cfg: WlBMCConfig,
    uts: WlTranSysUnroll,
    solver: bitwuzla::Bitwuzla,
    solver_k: usize,
}

impl WlBMC {
    pub fn new(cfg: WlBMCConfig, mut wts: WlTranSys) -> Self {
        cfg.validate(wts.bad.len());
        let num_prop = wts.bad.len();
        if let Some(&prop) = cfg.prop.first() {
            wts.bad = vec![wts.bad[prop].clone()];
        }
        let uts = WlTranSysUnroll::new(wts);
        let mut solver = bitwuzla::Bitwuzla::new();
        for (l, i) in uts.ts.init.iter() {
            solver.assert(&l.teq(i));
        }
        let base = EngineBase::new(num_prop, cfg.base.clone());
        Self {
            base,
            cfg,
            uts,
            solver,
            solver_k: 0,
        }
    }

    pub fn load_trans_to(&mut self, k: usize) {
        while self.solver_k < k + 1 {
            for c in self.uts.ts.constraint.iter() {
                self.solver.assert(&self.uts.next(c, self.solver_k));
            }
            self.solver_k += 1;
        }
    }
}

impl Engine for WlBMC {
    fn check(&mut self) -> MpMcResult {
        self.start_check();
        let prop = self.cfg.prop.first().copied().unwrap_or(0);
        for k in (self.cfg.start..=self.cfg.end).step_by(self.cfg.step as usize) {
            if self.should_stop() {
                return self.finish_check();
            }
            self.tracer.trace_state(prop, McState::Running(Some(k)));
            self.uts.unroll_to(k);
            self.load_trans_to(k);
            let assump = self.uts.next(&self.uts.ts.bad[0], k);
            if self.solver.solve(&[assump]) {
                self.set_result(prop, McResult::SAT(k));
                if self.tracer.need_cert() {
                    let cex = self.cex();
                    self.tracer
                        .trace_cert(&McCertificate::Wl(McWlCertificate::SAT(cex)));
                }
                return self.finish_check();
            }
            self.set_result(prop, McResult::Unknown(Some(k)));
        }
        info!("bmc reached bound {}, stopping search", self.cfg.end);
        self.finish_check()
    }
}

impl WlBMC {
    fn cex(&mut self) -> WlCex {
        let mut cex = self.uts.cex(&mut self.solver);
        cex.prop = self.cfg.prop.first().copied().unwrap_or(0);
        cex
    }
}
