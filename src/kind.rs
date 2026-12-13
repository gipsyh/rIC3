use crate::{
    BlCex, BlProof, Engine, EngineBase, McBlCertificate, McCertificate, McResult, McState,
    MpMcResult,
    config::{EngineConfig, EngineConfigBase, PreprocConfig},
    transys::{Transys, TransysIf, certify::Restore, nodep::NoDepTransys, unroll::TransysUnroll},
    utils::EngineCtrl,
};
use clap::{Args, Parser};
use derive_more::{Deref, DerefMut};
use giputils::TerminateCtrl;
use log::info;
use logicrs::{Lit, LitVec, Var, VarRange, satif::Satif};
use serde::{Deserialize, Serialize};
use std::{
    ops::Deref,
    sync::{Arc, Mutex},
};

#[derive(Args, Clone, Debug, Serialize, Deserialize, Deref, DerefMut)]
pub struct KindConfig {
    #[deref]
    #[deref_mut]
    #[command(flatten)]
    pub base: EngineConfigBase,

    #[command(flatten)]
    pub preproc: PreprocConfig,

    /// Simple path constraint
    #[arg(long = "simple-path", default_value_t = false)]
    pub simple_path: bool,

    /// Skip BMC
    #[arg(long = "skip-bmc", default_value_t = false)]
    pub skip_bmc: bool,

    /// Local proof (internal parameter)
    #[arg(skip)]
    pub local_proof: bool,
}

impl Default for KindConfig {
    fn default() -> Self {
        let cfg = EngineConfig::parse_from(["", "kind"]);
        cfg.into_kind().unwrap()
    }
}

impl KindConfig {
    pub fn validate(&self, num_prop: usize) {
        self.base.validate::<Kind>(num_prop);
        assert!(
            self.step == 1,
            "k-induction step should be 1, got {}",
            self.step
        );
        assert!(
            self.start == 0,
            "k-induction start should be 0, got {}",
            self.start
        );
        assert!(
            !self.local_proof || self.prop.len() == 1,
            "A property ID must be specified for local proof."
        );
    }
}

#[derive(Deref, DerefMut)]
pub struct Kind {
    #[deref]
    #[deref_mut]
    pub base: EngineBase,
    uts: TransysUnroll<NoDepTransys>,
    cfg: KindConfig,
    solver: Box<dyn Satif>,
    slv_trans_k: usize,
    slv_bad_k: usize,
    ots: Transys,
    _ts: Box<NoDepTransys>,
    rst: Restore,
}

struct KindCtrl {
    base: EngineCtrl,
    solver: Mutex<Box<dyn TerminateCtrl>>,
}

impl TerminateCtrl for KindCtrl {
    fn terminate(&self) {
        self.base.terminate();
        self.solver.lock().unwrap().terminate();
    }

    fn is_terminated(&self) -> bool {
        self.base.is_terminated()
    }
}

impl Kind {
    pub fn new(cfg: KindConfig, mut ts: Transys) -> Self {
        cfg.validate(ts.num_prop());
        let ots = ts.clone();
        let mut rst = Restore::new(&ts);
        if !cfg.local_proof {
            ts.filter_props(&cfg.prop, &mut rst);
        }
        (ts, rst) = ts.preproc(&cfg.preproc, rst);
        ts.remove_gate_init(&mut rst);
        let mut ts = ts.remove_dep();
        ts.assert_constraint();
        if cfg.preproc.preproc {
            ts.simplify(&mut rst);
        }
        let ts = Box::new(ts);
        let mut uts = TransysUnroll::new(ts.deref());
        if cfg.simple_path {
            uts.enable_simple_path();
        }
        let mut solver: Box<dyn Satif> = Box::new(cadical::CaDiCaL::new());
        let solver_ctrl = solver.get_terminate_ctrl();
        let ctrl = Arc::new(KindCtrl {
            base: EngineCtrl::new(),
            solver: Mutex::new(solver_ctrl),
        });
        let mut base = EngineBase::new(ots.num_prop(), cfg.base.clone());
        base.ctrl = ctrl;
        Self {
            base,
            uts,
            cfg,
            solver,
            slv_trans_k: 0,
            slv_bad_k: 0,
            ots,
            _ts: ts,
            rst,
        }
    }

    fn load_trans_to(&mut self, k: usize) {
        while self.slv_trans_k < k + 1 {
            self.uts
                .load_trans(self.solver.as_mut(), self.slv_trans_k, true);
            self.slv_trans_k += 1;
        }
    }

    fn load_bad_to(&mut self, k: usize) {
        while self.slv_bad_k < k + 1 {
            for b in self.uts.lits_next(&self.uts.ts.bad, self.slv_bad_k) {
                self.solver.add_clause(&[!b]);
            }
            self.slv_bad_k += 1;
        }
    }

    pub fn prop(&self) -> usize {
        self.rst.bwd_prop(if self.cfg.local_proof {
            self.cfg.prop[0]
        } else {
            0
        })
    }

    pub fn get_bad(&self, k: usize) -> Lit {
        let bad = if self.cfg.local_proof {
            self.uts.ts.bad[self.cfg.prop[0]]
        } else {
            self.uts.ts.bad[0]
        };
        self.uts.lit_next(bad, k)
    }
}

impl Engine for Kind {
    fn check(&mut self) -> MpMcResult {
        let prop = self.prop();
        for k in self.cfg.start..=self.cfg.end {
            if self.ctrl.is_terminated() {
                return self.finish_checking();
            }
            self.tracer.trace_state(prop, McState::Running(Some(k)));
            self.uts.unroll_to(k);
            self.load_trans_to(k);
            if k > 0 {
                self.load_bad_to(k - 1);
                let bad = self.get_bad(k);
                let Some(res) = self.solver.try_solve(&[bad], vec![]) else {
                    if self.ctrl.is_terminated() {
                        return self.finish_checking();
                    }
                    continue;
                };
                if !res {
                    self.set_result(prop, McResult::UNSAT);
                    if self.tracer.need_cert() {
                        let proof = self.proof();
                        self.tracer
                            .trace_cert(&McCertificate::Bl(McBlCertificate::UNSAT(proof)));
                    }
                    return self.finish_checking();
                }
            }
            if !self.cfg.skip_bmc {
                let mut assump: LitVec = self.uts.ts.inits().iter().flatten().copied().collect();
                assump.push(self.get_bad(k));
                let Some(res) = self.solver.try_solve(&assump, vec![]) else {
                    if self.ctrl.is_terminated() {
                        return self.finish_checking();
                    }
                    continue;
                };
                if res {
                    self.set_result(prop, McResult::SAT(k));
                    if self.tracer.need_cert() {
                        let cex = self.cex();
                        self.tracer
                            .trace_cert(&McCertificate::Bl(McBlCertificate::SAT(cex)));
                    }
                    return self.finish_checking();
                }
            }
            self.set_result(prop, McResult::Unknown(Some(k)));
        }
        info!("kind reached bound {}, stopping search", self.cfg.end);
        self.finish_checking()
    }
}

impl Kind {
    fn proof(&mut self) -> BlProof {
        //TODO: support certifaiger with simple path constraint
        assert!(
            !self.cfg.simple_path,
            "k-induction with simple path constraint not support certifaiger"
        );
        let mut ts = self.ots.clone();
        let eqi = self.rst.eq_invariant();
        let mut certifaiger_dnf = vec![];
        for cube in eqi {
            certifaiger_dnf.push(ts.rel.new_and(cube));
        }
        certifaiger_dnf.extend(ts.bad);
        let invariants = ts.rel.new_or(certifaiger_dnf);
        ts.bad = LitVec::from(invariants);
        if !ts.constraint.is_empty() {
            ts.constraint = LitVec::from([ts.rel.new_and(ts.constraint)]);
        }
        let mut proof = ts.clone();
        let ni = proof.input.len();
        let nl = proof.latch.len();
        let k = self.uts.num_unroll;
        let mut inputs = proof.input.clone();
        let mut latchs = proof.latch.clone();
        let mut next = proof.next.clone();
        let mut inits = proof.init.clone();
        let mut bads = proof.bad.clone();
        let mut constrains = proof.constraint.clone();
        for _ in 1..k {
            let offset = proof.max_var();
            let map = |x: Var| {
                if x == Var::CONST { x } else { x + offset }
            };
            proof.new_var_to(map(ts.max_var()));
            let lmap = |x: Lit| Lit::new(map(x.var()), x.polarity());
            for v in VarRange::new_inclusive(Var(1), ts.max_var()) {
                let rel: Vec<LitVec> = ts.rel[v].iter().map(|cls| cls.map(lmap)).collect();
                let mv = map(v);
                proof.rel.add_rel(mv, &rel);
            }
            for &i in ts.input.iter() {
                inputs.push(map(i));
            }
            for &l in ts.latch.iter() {
                let ml = map(l);
                latchs.push(ml);
                next.insert(ml, lmap(ts.next[&l]));
                if let Some(i) = ts.init.get(&l) {
                    inits.insert(ml, lmap(*i));
                }
            }
            bads.extend(ts.bad.map(lmap));
            for &l in ts.constraint.iter() {
                constrains.push(lmap(l));
            }
        }
        if !constrains.is_empty() {
            for i in 0..k {
                bads[i] = proof.rel.new_or([bads[i], !constrains[i]]);
            }
        }
        let sum = inputs.len() + latchs.len();
        let mut aux_latchs: Vec<Lit> = Vec::new();
        for i in 0..k {
            let aux = proof.new_var().lit();
            aux_latchs.push(aux);
            let (next, init) = if i == 0 {
                (aux, Some(Lit::TRUE))
            } else {
                (aux_latchs[i - 1], Some(Lit::FALSE))
            };
            proof.add_latch(aux.var(), init, next);
        }
        for i in 1..k {
            for j in 0..ni {
                proof.add_latch(inputs[j + i * ni], None, inputs[j + (i - 1) * ni].lit());
            }
            for j in 0..nl {
                proof.add_latch(latchs[j + i * nl], None, latchs[j + (i - 1) * nl].lit());
            }
        }
        for i in 0..k {
            let al = aux_latchs[i];
            let p = proof.rel.new_imply(al, !bads[i]);
            bads[i] = !p;
        }

        for i in 1..k {
            let al = aux_latchs[i];
            let al_next = aux_latchs[i - 1];
            let p = proof.rel.new_imply(al, al_next);
            bads.push(!p);
            let mut eqs = Vec::new();
            let mut init = Vec::new();
            for j in 0..nl {
                let lis1j = latchs[(i - 1) * nl + j];
                if let Some(&linit) = inits.get(&lis1j) {
                    init.push(LitVec::from([lis1j.lit(), !linit]));
                    init.push(LitVec::from([!lis1j.lit(), linit]));
                }
                eqs.push(
                    proof
                        .rel
                        .new_xnor(next[&latchs[j + i * nl]], latchs[j + (i - 1) * nl].lit()),
                );
            }
            let p = proof.rel.new_and(eqs);
            let p = proof.rel.new_imply(al, p);
            bads.push(!p);
            let init: Vec<_> = init.into_iter().map(|cls| proof.rel.new_or(cls)).collect();
            let init = proof.rel.new_and(init);
            let p = proof.rel.new_and([!al, al_next]);
            let p = proof.rel.new_imply(p, init);
            bads.push(!p);
        }
        bads.push(!aux_latchs[0]);
        proof.bad = LitVec::from(proof.rel.new_or(bads));
        assert_eq!(proof.input.len() + proof.latch.len(), sum + k);
        BlProof {
            proof,
            prop: self.prop(),
        }
    }

    fn cex(&mut self) -> BlCex {
        let cex = self.uts.cex(self.solver.as_ref());
        self.rst.restore_cex(&cex)
    }
}
