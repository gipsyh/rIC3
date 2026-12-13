use crate::{
    BlCex, BlProof, Engine, EngineBase, McBlCertificate, McCertificate, McResult, McState,
    MpMcResult,
    config::{EngineConfig, EngineConfigBase, PreprocConfig},
    gipsat::{SolverStatistic, TransysSolver},
    ic3::{block::BlockResult, localabs::LocalAbs, predprop::PredProp},
    transys::{
        Transys, TransysCtx, TransysIf, certify::Restore, lift::TsLift, unroll::TransysUnroll,
    },
    ui::UiRenderer,
};
use activity::Activity;
use clap::{ArgAction, Args, Parser};
use derive_more::{Deref, DerefMut};
use frame::Frames;
use giputils::{TerminateCtrl, logger::IntervalLogger, ptr::Grc};
use log::{Level, debug, info, trace};
use logicrs::{Lit, LitOrdVec, LitVec, LitVvec, Var, VarMap, VarSymbols, satif::Satif};
use proofoblig::{ProofObligation, ProofObligationQueue};
use rand::{SeedableRng, rngs::StdRng};
use serde::{Deserialize, Serialize};
use std::{ops::Deref, sync::Arc, time::Instant};
use utils::Statistic;

mod activity;
mod auxv;
mod block;
mod frame;
mod localabs;
mod mab;
mod mic;
mod predprop;
mod proofoblig;
mod propagate;
mod solver;
mod ui;
mod utils;

#[cfg(test)]
mod tests;

#[derive(Args, Clone, Debug, Serialize, Deserialize, Deref, DerefMut)]
pub struct IC3Config {
    #[deref]
    #[deref_mut]
    #[command(flatten)]
    pub base: EngineConfigBase,

    #[command(flatten)]
    pub preproc: PreprocConfig,

    /// dynamic generalization
    #[arg(long = "dynamic", default_value_t = false)]
    pub dynamic: bool,

    /// contextual-MAB (LinUCB) adaptive generalization (A-IC3)
    #[arg(long = "mab", default_value_t = false)]
    pub mab: bool,

    /// LinUCB exploration parameter alpha
    #[arg(long = "mab-alpha", default_value_t = 1.0)]
    pub mab_alpha: f64,

    /// LinUCB regularization parameter lambda
    #[arg(long = "mab-lambda", default_value_t = 0.1)]
    pub mab_lambda: f64,

    /// counterexample to generalization
    #[arg(long = "ctg", action = ArgAction::Set, default_value_t = true)]
    pub ctg: bool,

    /// max number of ctg
    #[arg(long = "ctg-max", default_value_t = 3)]
    pub ctg_max: usize,

    /// ctg limit
    #[arg(long = "ctg-limit", default_value_t = 1)]
    pub ctg_limit: usize,

    /// counterexample to propagation
    #[arg(long = "ctp", default_value_t = false)]
    pub ctp: bool,

    /// internal signals (FMCAD'21 https://doi.org/10.34727/2021/isbn.978-3-85448-046-4_14)
    #[arg(long = "inn", default_value_t = false)]
    pub inn: bool,

    /// abstract constrains
    #[arg(long = "abs-cst", default_value_t = false)]
    pub abs_cst: bool,

    /// abstract trans
    #[arg(long = "abs-trans", default_value_t = false)]
    pub abs_trans: bool,

    /// dropping proof-obligation (off by default with dynamic or mab)
    #[arg(
        long = "drop-po", action = ArgAction::Set, default_value_t = true,
        default_value_ifs([("dynamic", "true", "false"), ("mab", "true", "false")]),
    )]
    pub drop_po: bool,

    /// full assignment of last bad (internal parameter)
    #[arg(skip)]
    pub full_bad: bool,

    /// abstract array
    #[arg(long = "abs-array", default_value_t = false)]
    pub abs_array: bool,

    /// finding parent lemma in mic (CAV'23 https://doi.org/10.1007/978-3-031-37703-7_14)
    #[arg(long = "parent-lemma", action = ArgAction::Set, default_value_t = true)]
    pub parent_lemma: bool,

    /// predicate property
    #[arg(long = "pred-prop", default_value_t = false)]
    pub pred_prop: bool,

    /// Local proof (internal parameter)
    #[arg(skip)]
    pub local_proof: bool,
}

impl Default for IC3Config {
    fn default() -> Self {
        let cfg = EngineConfig::parse_from(["", "ic3"]);
        cfg.into_ic3().unwrap()
    }
}

impl IC3Config {
    pub fn validate(&self, num_prop: usize) {
        self.base.validate::<IC3>(num_prop);
        assert!(
            !(self.dynamic && self.drop_po),
            "cannot enable both dynamic and drop-po"
        );
        assert!(
            !(self.mab && self.drop_po),
            "cannot enable both mab and drop-po"
        );
        if self.inn {
            let pre = "cannot enable both inn and";
            assert!(
                !(self.abs_cst || self.abs_trans),
                "{pre} (abs_cst or abs_trans)"
            );
            assert!(!self.pred_prop, "{pre} pred-prop");
        }
        assert!(!self.full_bad, "full-bad can't be used now");
        if self.local_proof {
            assert!(self.pred_prop, "local-proof should used with pred-prop");
            assert!(
                self.prop.len() == 1,
                "A property ID must be specified for local proof."
            );
        }
    }
}

#[derive(Deref, DerefMut)]
pub struct IC3 {
    #[deref]
    #[deref_mut]
    pub base: EngineBase,
    cfg: IC3Config,
    ts: Grc<Transys>,
    #[allow(unused)]
    symbols: VarSymbols,
    tsctx: Grc<TransysCtx>,
    solvers: Vec<TransysSolver>,
    inf_solver: TransysSolver,
    ts_top_lv: VarMap<usize>,
    lift: TsLift,
    frame: Frames,
    obligations: ProofObligationQueue,
    activity: Activity,
    statistic: Statistic,
    localabs: LocalAbs,
    ots: Transys,
    rst: Restore,
    auxiliary_var: Vec<Var>,
    predprop: Option<PredProp>,
    mab: mab::CtxMab,

    rng: StdRng,
    filog: IntervalLogger,
    /// Largest depth shown to have no counterexample.
    completed_depth: Option<usize>,
    renderer: Option<UiRenderer>,
}

impl IC3 {
    fn prop(&self) -> usize {
        self.rst.bwd_prop(if self.cfg.local_proof {
            self.cfg.prop[0]
        } else {
            0
        })
    }

    /// Terminated via `ctrl` or past `cfg.time_limit`.
    fn is_interrupted(&self) -> bool {
        self.ctrl.is_terminated()
            || self
                .cfg
                .time_limit
                .is_some_and(|limit| self.statistic.time.time().as_secs() >= limit)
    }

    /// Records that no counterexample exists up to `depth`. Returns the final
    /// result if `depth` is the bound.
    fn complete_depth(&mut self, depth: usize) -> Option<McResult> {
        self.completed_depth = Some(depth);
        let result = McResult::Unknown(Some(depth));
        let prop = self.prop();
        self.set_result(prop, result);
        if depth < self.cfg.end {
            return None;
        }
        info!("IC3 reached bound {depth}, stopping search");
        self.finish_progress(result);
        Some(result)
    }

    fn finish_with_result(&mut self, result: McResult) -> MpMcResult {
        let prop = self.prop();
        self.set_result(prop, result);
        if self.tracer.need_cert() && !result.is_unknown() {
            let cert = match result {
                McResult::UNSAT => McBlCertificate::UNSAT(self.proof()),
                McResult::SAT(_) => McBlCertificate::SAT(self.cex()),
                McResult::Unknown(_) => unreachable!(),
            };
            self.tracer.trace_cert(&McCertificate::Bl(cert));
        }
        self.finish_progress(result);
        self.finish_checking()
    }

    #[inline]
    pub fn level(&self) -> usize {
        self.solvers.len() - 1
    }

    fn extend(&mut self) {
        let nl = self.solvers.len();
        debug!("extending IC3 to level {nl}");
        if let Some(predprop) = self.predprop.as_mut() {
            predprop.extend(self.frame.inf.iter().map(|l| l.as_litvec()));
        }
        let solver = self.inf_solver.clone();
        self.solvers.push(solver);
        self.frame.extend();
        if self.level() == 0 {
            for init in self.tsctx.init.clone() {
                self.add_lemma(0, !init, true, None);
            }
            let init: LitVec = self
                .tsctx
                .latch
                .iter()
                .filter(|l| self.tsctx.init_map[**l].is_none())
                .filter_map(|l| {
                    self.solvers[0]
                        .sat_value(l.lit())
                        .map(|v| l.lit().not_if(!v))
                })
                .collect();
            for i in init {
                self.ts.add_init(i.var(), Lit::constant(i.polarity()));
                self.tsctx.add_init(i.var(), Lit::constant(i.polarity()));
            }
        }
    }
}

impl IC3 {
    pub fn new(cfg: IC3Config, mut ts: Transys, symbols: VarSymbols) -> Self {
        cfg.validate(ts.num_prop());
        let ots = ts.clone();
        let mut rst = Restore::new(&ts);
        if !cfg.local_proof {
            ts.filter_props(&cfg.prop, &mut rst);
        }
        let rng = StdRng::seed_from_u64(cfg.rseed);
        let statistic = Statistic::default();
        let (mut ts, mut rst) = ts.preproc(&cfg.preproc, rst);
        ts.remove_gate_init(&mut rst);
        let ts_top_lv = ts.rel.level();
        if cfg.inn {
            let mut u = TransysUnroll::new(&ts);
            u.unroll();
            ts = u.internal_signals();
        }
        let ts = Grc::new(ts);
        let predprop = if cfg.pred_prop {
            let mut uts = TransysUnroll::new(ts.deref());
            uts.unroll();
            Some(PredProp::new(uts, cfg.local_proof.then(|| cfg.prop[0])))
        } else {
            None
        };
        let tsctx = Grc::new(ts.ctx());
        let activity = Activity::new(&tsctx);
        let frame = Frames::new(&tsctx);
        let inf_solver = TransysSolver::new(&tsctx);
        let lift = TsLift::new(TransysUnroll::new(&ts));
        let localabs = LocalAbs::new(&ts, &cfg);
        let mab = mab::CtxMab::new(cfg.mab_alpha, cfg.mab_lambda);
        let base = EngineBase::new(ots.num_prop(), cfg.base.clone());
        Self {
            base,
            cfg,
            ts,
            symbols,
            tsctx,
            activity,
            solvers: Vec::new(),
            inf_solver,
            lift,
            ts_top_lv,
            statistic,
            obligations: ProofObligationQueue::new(),
            frame,
            localabs,
            auxiliary_var: Vec::new(),
            ots,
            rst,
            predprop,
            mab,
            rng,
            filog: Default::default(),
            completed_depth: None,
            renderer: None,
        }
    }

    pub fn invariant(&mut self) -> Vec<LitVec> {
        self.inner_invariant()
            .iter()
            .map(|l| l.filter_map(|l| self.rst.try_restore(l)))
            .collect()
    }

    /// Replaces the termination control, so that an engine wrapping several IC3
    /// instances can stop any of them through one handle.
    pub fn set_ctrl(&mut self, ctrl: Arc<dyn TerminateCtrl>) {
        self.ctrl = ctrl;
    }
}

impl Engine for IC3 {
    fn check(&mut self) -> MpMcResult {
        let prop = self.prop();
        if self.predprop.is_some() {
            self.tracer.trace_state(prop, McState::Running(Some(0)));
            if !self.prep_prop_base() {
                return self.finish_with_result(McResult::SAT(0));
            }
            if self.complete_depth(0).is_some() {
                return self.finish_checking();
            }
        }
        self.extend();
        self.render_progress();
        loop {
            let depth = self.level() + usize::from(self.predprop.is_some());
            self.tracer.trace_state(prop, McState::Running(Some(depth)));
            let start = Instant::now();
            debug!("blocking phase begin");
            loop {
                let terminal = match self.block(None) {
                    BlockResult::Failure(depth) => Some(McResult::SAT(depth)),
                    BlockResult::Proved => Some(McResult::UNSAT),
                    BlockResult::OverallTimeLimitExceeded => {
                        Some(McResult::Unknown(self.completed_depth))
                    }
                    _ => None,
                };
                if let Some(result) = terminal {
                    self.statistic.block.overall_time += start.elapsed();
                    return self.finish_with_result(result);
                }
                if let Some((bad, inputs)) = self.get_bad() {
                    debug!("bad state found in frame {}", self.level());
                    trace!("bad = {bad}");
                    let bad = LitOrdVec::new(bad);
                    let depth = inputs.len() - 1;
                    self.add_obligation(ProofObligation::new(
                        self.level(),
                        bad,
                        inputs,
                        depth,
                        None,
                    ))
                } else {
                    break;
                }
            }
            debug!("blocking phase end");
            self.statistic.block.overall_time += start.elapsed();
            self.filog.log(Level::Info, self.frame.statistic(true));
            let depth = self.level() + usize::from(self.predprop.is_some());
            if self.complete_depth(depth).is_some() {
                return self.finish_checking();
            }
            self.extend();
            self.render_progress();
            let start = Instant::now();
            let propagate = self.propagate(None);
            self.statistic.propagate.overall_time += start.elapsed();
            if propagate {
                return self.finish_with_result(McResult::UNSAT);
            }
            self.propagate_to_inf();
            self.render_progress();
        }
    }

    fn set_ui(&mut self, renderer: UiRenderer) {
        self.renderer = Some(renderer);
    }

    fn statistic(&mut self) {
        self.statistic.num_auxiliary_var = self.auxiliary_var.len();
        if self.cfg.mab {
            info!("{}", self.mab.statistic());
        }
        info!("obligations: {}", self.obligations.statistic());
        info!("{}", self.frame.statistic(false));
        let statistic = self
            .solvers
            .iter()
            .fold(SolverStatistic::default(), |mut acc, s| {
                acc += *s.statistic();
                acc
            });
        info!("{statistic:#?}");
        info!("{:#?}", self.statistic);
    }
}

impl IC3 {
    pub fn proof(&mut self) -> BlProof {
        let mut proof = self.ots.clone();
        if let Some(iv) = self.rst.init_var() {
            let piv = proof.add_init_var();
            self.rst.add_restore(iv, piv);
        }
        let mut invariants = self.inner_invariant();
        for c in self.ts.constraint.clone() {
            proof
                .rel
                .migrate(&self.ts.rel, c.var(), &mut self.rst.bvmap);
            invariants.push(LitVec::from(!c));
        }
        let mut invariants: LitVvec = invariants
            .iter()
            .map(|l| LitVec::from_iter(l.iter().map(|l| self.rst.restore(*l))))
            .collect();
        invariants.extend(self.rst.eq_invariant());
        let certifaiger_dnf: Vec<_> = invariants
            .into_iter()
            .map(|c| proof.rel.new_and(c))
            .collect();
        let invariants = proof.rel.new_or(certifaiger_dnf);
        let bad = proof.rel.new_or(proof.bad);
        proof.bad = LitVec::from(proof.rel.new_or([invariants, bad]));
        BlProof {
            proof,
            prop: self.prop(),
        }
    }

    pub fn cex(&mut self) -> BlCex {
        let mut res = if let Some(res) = self.localabs.cex() {
            res
        } else {
            let mut res = BlCex::default();
            let b = self.obligations.peak().unwrap();
            assert!(b.frame == 0);
            let mut b = Some(b);
            while let Some(bad) = b {
                res.state.push(bad.state.as_litvec().clone());
                res.input.push(bad.input[0].clone());
                for i in &bad.input[1..] {
                    res.input.push(i.clone());
                    res.state.push(LitVec::new());
                }
                b = bad.next.clone();
            }
            res
        };
        let iv = self.rst.init_var();
        res = res.filter_map(|l| {
            (iv != Some(l.var()))
                .then(|| self.rst.try_restore(l))
                .flatten()
        });
        for s in res.state.iter_mut() {
            *s = self.rst.restore_eq_state(s);
        }
        res.exact_state(&self.ots, true);
        res
    }
}
