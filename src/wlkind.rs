use crate::{
    Engine, EngineBase, McCertificate, McResult, McState, McWlCertificate, MpMcResult, WlCex,
    WlProof,
    config::EngineConfigBase,
    wltransys::{WlTranSys, unroll::WlTranSysUnroll},
};
use clap::Args;
use derive_more::{Deref, DerefMut};
use log::info;
use logicrs::fol::{FolOp, Sort, Term};
use serde::{Deserialize, Serialize};

#[derive(Args, Clone, Debug, Serialize, Deserialize, Deref, DerefMut)]
pub struct WlKindConfig {
    #[command(flatten)]
    pub base: EngineConfigBase,
}

impl WlKindConfig {
    pub fn validate(&self, num_prop: usize) {
        self.base.validate::<WlKind>(num_prop);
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
    }
}

#[derive(Deref, DerefMut)]
pub struct WlKind {
    #[deref]
    #[deref_mut]
    pub base: EngineBase,
    uts: WlTranSysUnroll,
    cfg: WlKindConfig,
    solver: bitwuzla::Bitwuzla,
    solver_trans_k: usize,
    solver_bad_k: usize,
}

impl WlKind {
    pub fn new(cfg: WlKindConfig, mut wts: WlTranSys) -> Self {
        cfg.validate(wts.bad.len());
        let num_prop = wts.bad.len();
        if let Some(&prop) = cfg.prop.first() {
            wts.bad = vec![wts.bad[prop].clone()];
        }
        let uts = WlTranSysUnroll::new(wts);
        let solver = bitwuzla::Bitwuzla::new();
        let base = EngineBase::new(num_prop, cfg.base.clone());
        Self {
            base,
            uts,
            cfg,
            solver,
            solver_trans_k: 0,
            solver_bad_k: 0,
        }
    }

    pub fn load_trans_to(&mut self, k: usize) {
        while self.solver_trans_k < k + 1 {
            for c in self.uts.ts.constraint.iter() {
                self.solver.assert(&self.uts.next(c, self.solver_trans_k));
            }
            self.solver_trans_k += 1;
        }
    }

    pub fn load_bad_to(&mut self, k: usize) {
        while self.solver_bad_k < k + 1 {
            if !self.uts.ts.bad.is_empty() {
                let bad_at_k = self.uts.next(&self.uts.ts.bad[0], self.solver_bad_k);
                self.solver.assert(&!bad_at_k);
            }
            self.solver_bad_k += 1;
        }
    }
}

impl Engine for WlKind {
    fn check(&mut self) -> MpMcResult {
        self.start_check();
        let prop = self.cfg.prop.first().copied().unwrap_or(0);
        let step = self.cfg.step as usize;
        assert!(step == 1, "k-induction step should be 1, got {step}");
        assert!(
            self.cfg.start == 0,
            "k-induction start should be 0, got {}",
            self.cfg.start
        );
        for k in 0..=self.cfg.end {
            if self.should_stop() {
                return self.finish_check();
            }
            self.tracer.trace_state(prop, McState::Running(Some(k)));
            self.uts.unroll_to(k);
            self.load_trans_to(k);
            if k > 0 {
                self.load_bad_to(k - 1);
                let bad_at_k = self.uts.next(&self.uts.ts.bad[0], k);
                if !self.solver.solve(&[bad_at_k]) {
                    self.set_result(prop, McResult::UNSAT);
                    if self.tracer.need_cert() {
                        let proof = self.proof();
                        self.tracer
                            .trace_cert(&McCertificate::Wl(McWlCertificate::UNSAT(proof)));
                    }
                    return self.finish_check();
                }
            }

            let mut assump = Vec::new();
            for (l, i) in self.uts.ts.init.iter() {
                assump.push(self.uts.next(l, 0).teq(i));
            }
            let bad_at_k = self.uts.next(&self.uts.ts.bad[0], k);
            assump.push(bad_at_k);

            if self.solver.solve(&assump) {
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
        info!("kind reached bound {}, stopping search", self.cfg.end);
        self.finish_check()
    }
}

impl WlKind {
    fn cex(&mut self) -> WlCex {
        let mut cex = self.uts.cex(&mut self.solver);
        cex.prop = self.cfg.prop.first().copied().unwrap_or(0);
        cex
    }

    fn proof(&mut self) -> WlProof {
        let mut proof = self.uts.ts.clone();
        let mut up = WlTranSysUnroll::new(proof.clone());
        up.enable_new_next_latch();
        up.unroll_to(self.uts.num_unroll);
        let bad = proof.bad[0].clone();
        let mut bads = Vec::new();
        for k in 0..up.num_unroll {
            let mut ors = vec![up.next(&bad, k)];
            for c in proof.constraint.iter() {
                ors.push(!up.next(c, k));
            }
            bads.push(Term::new_op_fold(FolOp::Or, ors));
        }
        let mut aux_vars = Vec::new();
        for k in 0..up.num_unroll {
            let aux = Term::new_var(Sort::bool());
            aux_vars.push(aux.clone());
            let (init, next) = if k == 0 {
                (Some(Term::bool_const(true)), aux.clone())
            } else {
                (Some(Term::bool_const(false)), aux_vars[k - 1].clone())
            };
            proof.add_latch(aux, init, next);
        }

        for k in 1..up.num_unroll {
            for v in up.ts.input.iter().chain(up.ts.latch.iter()) {
                let current = up.next(v, k);
                let prev = up.next(v, k - 1);
                proof.add_latch(current.clone(), None, prev.clone());
            }
        }
        for i in 0..bads.len() {
            bads[i] = !(aux_vars[i].imply(!&bads[i]));
        }
        for k in 1..up.num_unroll {
            let al = aux_vars[k].clone();
            let al_next = aux_vars[k - 1].clone();
            let p = al.imply(&al_next);
            bads.push(!p);
            let mut eqs = Vec::new();
            for l in up.ts.latch.iter() {
                let l_next = up.ts.next(l);
                let l_next_k = up.next(&l_next, k);
                let l_ks1 = up.next(l, k - 1);
                eqs.push(l_next_k.teq(&l_ks1));
            }
            let p = al.imply(Term::new_op_fold(FolOp::And, eqs));
            bads.push(!p);
            let mut init = Vec::new();
            for (l, init_val) in up.ts.init.iter() {
                let l_ks1 = up.next(l, k - 1);
                let init_val = up.apply_next(init_val, k - 1);
                init.push(l_ks1.teq(init_val));
            }
            let init = Term::new_op_fold(FolOp::And, init);
            bads.push(!((!al & al_next).imply(&init)))
        }
        bads.push(!&aux_vars[0]);
        proof.bad = vec![Term::new_op_fold(FolOp::Or, bads)];
        WlProof {
            proof,
            prop: self.cfg.prop.first().copied().unwrap_or(0),
        }
    }
}
