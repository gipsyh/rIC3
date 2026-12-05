use crate::{
    Engine, EngineBase, McCertificate, McResult, McState, McWlCertificate, MpMcResult, WlCex,
    config::EngineConfigBase,
    wltransys::{WlTransys, unroll::WlTransysUnroll},
};
use clap::Args;
use derive_more::{Deref, DerefMut};
use giputils::hash::GHashMap;
use log::info;
use serde::{Deserialize, Serialize};

#[derive(Args, Clone, Debug, Serialize, Deserialize, Deref, DerefMut)]
pub struct WlBMCConfig {
    #[command(flatten)]
    pub base: EngineConfigBase,
}

#[derive(Deref, DerefMut)]
pub struct WlBMC {
    #[deref]
    #[deref_mut]
    pub base: EngineBase,
    cfg: WlBMCConfig,
    #[allow(unused)]
    owts: WlTransys,
    uts: WlTransysUnroll,
    solver: bitwuzla::Bitwuzla,
    solver_k: usize,
}

impl WlBMC {
    pub fn new(cfg: WlBMCConfig, mut wts: WlTransys) -> Self {
        let owts = wts.clone();
        wts.compress_bads();
        let uts = WlTransysUnroll::new(wts);
        let mut solver = bitwuzla::Bitwuzla::new();
        for (l, i) in uts.ts.init.iter() {
            solver.assert(&l.teq(i));
        }
        Self {
            base: EngineBase::new(1),
            cfg,
            owts,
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
        for k in (self.cfg.start..=self.cfg.end).step_by(self.cfg.step as usize) {
            if self.ctrl.is_terminated() {
                return self.finish_checking();
            }
            self.tracer.trace_state(0, McState::Running(Some(k)));
            self.uts.unroll_to(k);
            self.load_trans_to(k);
            let assump = self.uts.next(&self.uts.ts.bad[0], k);
            if self.solver.solve(&[assump]) {
                if self.tracer.need_cert() {
                    let cex = self.cex();
                    self.tracer
                        .trace_cert(&McCertificate::Wl(McWlCertificate::SAT(cex)));
                }
                self.set_result(0, McResult::SAT(k));
                return self.finish_checking();
            }
            self.set_result(0, McResult::Unknown(Some(k)));
        }
        info!("bmc reached bound {}, stopping search", self.cfg.end);
        self.finish_checking()
    }
}

impl WlBMC {
    fn cex(&mut self) -> WlCex {
        let mut cex = self.uts.cex(&mut self.solver);
        let mut cache = GHashMap::new();
        let mut ilmap = GHashMap::new();
        for i in self.owts.input.iter().chain(self.owts.latch.iter()) {
            ilmap.insert(i, self.uts.next(i, self.uts.num_unroll));
        }
        let bads: Vec<_> = self
            .owts
            .bad
            .iter()
            .map(|b| b.cached_apply(&|t| ilmap.get(t).cloned(), &mut cache))
            .collect();
        cex.prop = bads
            .into_iter()
            .position(|b| self.solver.sat_value(&b).is_some_and(|v| v.bool()))
            .unwrap();
        cex
    }
}
