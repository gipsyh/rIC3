mod uf;

use self::uf::Uf;
use crate::{
    Engine, EngineBase, McCertificate, McResult, McState, McWlCertificate, MpMcResult, WlCex,
    WlProof,
    config::EngineConfigBase,
    ic3::{IC3, IC3Config},
    wltransys::{WlTransys, bitblast::BitblastMap},
};
use clap::Args;
use derive_more::{Deref, DerefMut};
use giputils::TerminateCtrl;
use log::info;
use logicrs::VarSymbols;
use serde::{Deserialize, Serialize};
use std::{sync::Arc, time::Instant};

#[derive(Args, Clone, Debug, Serialize, Deserialize, Deref, DerefMut)]
pub struct CegarConfig {
    #[command(flatten)]
    pub base: EngineConfigBase,
}

impl CegarConfig {
    pub fn validate(&self, num_prop: usize) {
        self.base.validate::<Cegar>(num_prop);
    }
}

#[derive(Deref, DerefMut)]
pub struct Cegar {
    #[deref]
    #[deref_mut]
    pub base: EngineBase,
    cfg: CegarConfig,
    abstractor: Option<Box<dyn CegarAbstractor>>,
    model: ActiveModel,
    start: Instant,
}

struct ActiveModel {
    ic3: IC3,
    wts: WlTransys,
    bb_map: BitblastMap,
}

impl Cegar {
    pub fn new(cfg: CegarConfig, mut wts: WlTransys) -> Self {
        cfg.validate(wts.bad.len());
        let num_prop = wts.bad.len();
        if let Some(&prop) = cfg.prop.first() {
            wts.bad = vec![wts.bad[prop].clone()];
        }
        let mut abstractor: Box<dyn CegarAbstractor> = Box::new(Uf::new(wts));
        let abstract_wts = abstractor.abstract_wts();
        let base = EngineBase::new(num_prop, cfg.base.clone());
        let start = Instant::now();
        let model = Self::build_model(&cfg, abstract_wts, &base.ctrl, start);
        Self {
            base,
            cfg,
            abstractor: Some(abstractor),
            model,
            start,
        }
    }

    /// Builds the IC3 instance for `wts`. Every instance shares the engine's termination
    /// control and gets the time budget that is left since the engine was created.
    fn build_model(
        cfg: &CegarConfig,
        wts: WlTransys,
        ctrl: &Arc<dyn TerminateCtrl>,
        start: Instant,
    ) -> ActiveModel {
        let (ts, bb_map) = wts.bitblast_to_ts();
        let mut ic3_cfg = IC3Config::default();
        ic3_cfg.base = cfg.base.clone();
        ic3_cfg.base.prop.clear();
        ic3_cfg.base.time_limit = cfg
            .base
            .time_limit
            .map(|limit| limit.saturating_sub(start.elapsed().as_secs()));
        let mut ic3 = IC3::new(ic3_cfg, ts, VarSymbols::new());
        ic3.set_ctrl(ctrl.clone());
        ActiveModel { ic3, wts, bb_map }
    }
}

impl Engine for Cegar {
    fn check(&mut self) -> MpMcResult {
        let prop = self.cfg.prop.first().copied().unwrap_or(0);
        self.tracer.trace_state(prop, McState::Running(None));
        loop {
            let res = self.model.ic3.check()[0];
            if !res.is_sat() || self.abstractor.is_none() {
                self.set_result(prop, res);
                if self.tracer.need_cert() && !res.is_unknown() {
                    let cert = match res {
                        McResult::UNSAT => McWlCertificate::UNSAT(self.proof()),
                        McResult::SAT(_) => McWlCertificate::SAT(self.cex()),
                        McResult::Unknown(_) => unreachable!(),
                    };
                    self.tracer.trace_cert(&McCertificate::Wl(cert));
                }
                return self.finish_checking();
            }
            let bl_cex = self.model.ic3.cex();
            let cex = self.model.bb_map.restore_cex(&bl_cex);
            let mut abstractor = self.abstractor.take().unwrap();
            let wts = match abstractor.refine(&cex) {
                Some(refined_wts) => {
                    self.abstractor = Some(abstractor);
                    refined_wts
                }
                None => {
                    info!(
                        "cegar {} abstraction cannot be refined, checking the concrete model",
                        abstractor.name()
                    );
                    abstractor.concrete_wts()
                }
            };
            self.model = Self::build_model(&self.cfg, wts, &self.ctrl, self.start);
        }
    }

    fn statistic(&mut self) {
        self.model.ic3.statistic();
    }
}

impl Cegar {
    fn proof(&mut self) -> WlProof {
        let mut proof = self.model.ic3.proof();
        proof.prop = self.cfg.prop.first().copied().unwrap_or(0);
        let proof = self.model.bb_map.restore_proof(&self.model.wts, &proof);
        match self.abstractor.as_ref() {
            Some(abstractor) => abstractor.proof(proof),
            None => proof,
        }
    }

    fn cex(&mut self) -> WlCex {
        debug_assert!(self.abstractor.is_none());
        let bl_cex = self.model.ic3.cex();
        let mut cex = self.model.bb_map.restore_cex(&bl_cex);
        cex.prop = self.cfg.prop.first().copied().unwrap_or(0);
        cex
    }
}

pub trait CegarAbstractor: Send {
    fn name(&self) -> &'static str;

    fn abstract_wts(&mut self) -> WlTransys;

    /// Refines the abstraction to exclude `cex`; `None` when the abstraction has no
    /// refinement for it, in which case the engine continues on the concrete model.
    fn refine(&mut self, cex: &WlCex) -> Option<WlTransys>;

    /// The transition system the abstraction was built from.
    fn concrete_wts(self: Box<Self>) -> WlTransys;

    fn proof(&self, proof: WlProof) -> WlProof;
}
