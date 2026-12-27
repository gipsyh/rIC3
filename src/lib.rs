#![allow(non_snake_case)]

pub mod bmc;
pub mod cegar;
pub mod config;
pub mod frontend;
pub mod gipsat;
pub mod ic3;
pub mod kind;
pub mod mp;
pub mod polynexus;
pub mod portfolio;
pub mod rlive;
pub mod tracer;
pub mod transys;
pub mod ui;
pub mod utils;
pub mod wlbmc;
pub mod wlkind;
pub mod wltransys;

use crate::{
    config::{EngineConfig, EngineConfigBase},
    tracer::{ExtractorIf, Tracer, TracerIf},
    transys::{
        Transys,
        certify::{BlCex, BlProof},
    },
    utils::EngineCtrl,
    wltransys::{
        WlTransys,
        cert::{WlCex, WlProof},
    },
};
use derive_more::{Deref, DerefMut};
use enum_as_inner::EnumAsInner;
use giputils::TerminateCtrl;
use serde::{Deserialize, Serialize};
use std::{
    cmp::Ordering,
    fmt,
    ops::{BitOr, Deref, DerefMut},
    sync::Arc,
    time::Instant,
};

#[derive(Serialize, Deserialize, Clone, Copy, Debug, PartialEq, EnumAsInner)]
pub enum McResult {
    /// Property is Proved
    UNSAT,
    /// Property is Violated with Cex Depth
    SAT(usize),
    /// Proved in Some(exact depth)
    Unknown(Option<usize>),
}

impl fmt::Display for McResult {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::UNSAT => f.write_str("UNSAT"),
            Self::SAT(depth) => write!(f, "SAT({depth})"),
            Self::Unknown(None) => f.write_str("UNKNOWN"),
            Self::Unknown(Some(depth)) => write!(f, "UNKNOWN({depth})"),
        }
    }
}

impl Default for McResult {
    fn default() -> Self {
        McResult::Unknown(None)
    }
}

impl PartialOrd for McResult {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        use McResult::*;
        match (self, other) {
            (UNSAT, UNSAT) => Some(Ordering::Equal),
            (UNSAT, SAT(_)) | (SAT(_), UNSAT) => None,
            (UNSAT, Unknown(_)) | (SAT(_), Unknown(_)) => Some(Ordering::Greater),
            (Unknown(_), UNSAT) | (Unknown(_), SAT(_)) => Some(Ordering::Less),
            (SAT(a), SAT(b)) => (a == b).then_some(Ordering::Equal),
            (Unknown(a), Unknown(b)) => Some(a.cmp(b)),
        }
    }
}

impl BitOr for McResult {
    type Output = Self;

    fn bitor(self, rhs: Self) -> Self::Output {
        use McResult::*;
        match (self, rhs) {
            (UNSAT, SAT(_)) | (SAT(_), UNSAT) => {
                panic!("conflicting results: satisfied and violated")
            }
            (UNSAT, _) | (_, UNSAT) => UNSAT,
            (SAT(a), SAT(b)) => SAT(a.max(b)),
            (SAT(a), Unknown(_)) | (Unknown(_), SAT(a)) => SAT(a),
            (Unknown(a), Unknown(b)) => Unknown(a.max(b)),
        }
    }
}

#[derive(Clone, Debug, PartialEq, Deref, DerefMut)]
pub struct MpMcResult(Vec<McResult>);

impl MpMcResult {
    pub fn new(size: usize) -> Self {
        Self(vec![McResult::default(); size])
    }
}

impl From<McResult> for MpMcResult {
    fn from(result: McResult) -> Self {
        Self(vec![result])
    }
}

impl FromIterator<McResult> for MpMcResult {
    fn from_iter<I: IntoIterator<Item = McResult>>(iter: I) -> Self {
        Self(iter.into_iter().collect())
    }
}

#[derive(Serialize, Deserialize, Clone, Copy, Debug, Default, PartialEq, EnumAsInner)]
pub enum McState {
    #[default]
    Waiting,
    /// Verifying at optional depth
    Running(Option<usize>),
    Finished(McResult),
}

#[derive(Clone, Debug, EnumAsInner, Serialize, Deserialize)]
pub enum McBlCertificate {
    UNSAT(BlProof),
    SAT(BlCex),
}

#[derive(Clone, Debug, EnumAsInner)]
pub enum McWlCertificate {
    UNSAT(WlProof),
    SAT(WlCex),
}

#[derive(Clone, Debug, EnumAsInner)]
pub enum McCertificate {
    Bl(McBlCertificate),
    Wl(McWlCertificate),
}

pub struct EngineBase {
    pub result: MpMcResult,
    pub tracer: Tracer,
    pub ctrl: Arc<dyn TerminateCtrl>,
    cfg: EngineConfigBase,
    start_time: Instant,
}

impl EngineBase {
    pub fn new(num_prop: usize, cfg: EngineConfigBase) -> Self {
        Self {
            tracer: Tracer::new(),
            ctrl: Arc::new(EngineCtrl::new()),
            result: MpMcResult::new(num_prop),
            cfg,
            start_time: Instant::now(),
        }
    }

    pub fn start_check(&mut self) {
        self.start_time = Instant::now();
    }

    pub fn should_stop(&self) -> bool {
        self.ctrl.is_terminated() || self.cfg.time_limit_hit(self.start_time)
    }

    pub fn set_result(&mut self, prop: usize, res: McResult) {
        if res > self.result[prop] {
            self.result[prop] = res;
            if !res.is_unknown() {
                self.tracer.trace_state(prop, McState::Finished(res));
            }
        }
    }

    pub fn finish_check(&mut self) -> MpMcResult {
        if self.cfg.prop.is_empty() {
            for (prop, &res) in self.result.iter().enumerate() {
                if res.is_unknown() {
                    self.tracer.trace_state(prop, McState::Finished(res));
                }
            }
        } else {
            for &prop in &self.cfg.prop {
                let res = self.result[prop];
                if res.is_unknown() {
                    self.tracer.trace_state(prop, McState::Finished(res));
                }
            }
        }
        self.result.clone()
    }
}

pub trait Engine: Send + Deref<Target = EngineBase> + DerefMut {
    fn check(&mut self) -> MpMcResult;

    fn support_multi_prop() -> bool
    where
        Self: Sized,
    {
        false
    }

    fn add_tracer(&mut self, tracer: Box<dyn TracerIf>) {
        self.tracer.add_tracer(tracer);
    }

    fn set_extractor(&mut self, _extractor: Box<dyn ExtractorIf>) {}

    fn set_ui(&mut self, _renderer: crate::ui::UiRenderer) {}

    fn statistic(&mut self) {}

    fn get_ctrl(&self) -> Arc<dyn TerminateCtrl> {
        self.ctrl.clone()
    }
}

pub fn create_bl_engine(
    cfg: EngineConfig,
    ts: Transys,
    sym: logicrs::VarSymbols,
) -> Box<dyn Engine> {
    match cfg {
        EngineConfig::IC3(cfg) => Box::new(ic3::IC3::new(cfg, ts, sym)),
        EngineConfig::Kind(cfg) => Box::new(kind::Kind::new(cfg, ts)),
        EngineConfig::BMC(cfg) => Box::new(bmc::BMC::new(cfg, ts)),
        EngineConfig::MultiProp(cfg) => Box::new(mp::MultiProp::new(cfg, ts)),
        EngineConfig::Rlive(cfg) => Box::new(rlive::Rlive::new(cfg, ts)),
        _ => unreachable!(),
    }
}

pub fn create_wl_engine(cfg: EngineConfig, ts: WlTransys) -> Box<dyn Engine> {
    match cfg {
        EngineConfig::WlBMC(cfg) => Box::new(wlbmc::WlBMC::new(cfg, ts)),
        EngineConfig::WlKind(cfg) => Box::new(wlkind::WlKind::new(cfg, ts)),
        EngineConfig::Cegar(cfg) => Box::new(cegar::Cegar::new(cfg, ts)),
        _ => unreachable!(),
    }
}
