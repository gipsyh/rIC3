use super::{DagCnfSolver, VAR_STATE_OUT_OF_DOMAIN};
use derive_more::{Deref, DerefMut};
use giputils::gvec::Gvec;
use logicrs::{DagCnf, Lit, Var, VarAssign, VarSet};

#[derive(Clone, Deref, DerefMut)]
pub struct Domain {
    #[deref]
    #[deref_mut]
    domain: VarSet,
    pub fixed: u32,
}

impl Domain {
    pub fn new() -> Self {
        let mut domain = VarSet::new_with(Var::CONST);
        domain.insert(Var::CONST);
        Self { domain, fixed: 1 }
    }

    pub fn extend_to(&mut self, var: Var) {
        self.domain.extend_to(var);
    }

    #[inline]
    pub fn insert_with_state(&mut self, var: Var, var_state: &mut Gvec<u8>) {
        if !self.domain.has(var) {
            self.domain.insert(var);
            var_state[usize::from(var)] &= !VAR_STATE_OUT_OF_DOMAIN;
        }
    }

    #[inline]
    pub fn reset(&mut self, var_state: &mut Gvec<u8>) {
        while self.domain.len() > self.fixed {
            let v = self.domain.set.pop().unwrap();
            self.domain.has[v] = false;
            var_state[usize::from(v)] |= VAR_STATE_OUT_OF_DOMAIN;
        }
    }

    pub fn enable_local(
        &mut self,
        domain: impl Iterator<Item = Var>,
        dc: &DagCnf,
        _value: &VarAssign,
        var_state: &mut Gvec<u8>,
    ) {
        self.reset(var_state);
        for r in domain {
            // if value.v(r.lit()).is_none() {
            self.insert_with_state(r, var_state);
            // }
        }
        let mut now = self.fixed;
        while now < self.domain.len() {
            let v = self.domain[now];
            now += 1;
            for d in dc.dep(v).iter() {
                // if value.v(d.lit()).is_none() {
                self.insert_with_state(*d, var_state);
                // }
            }
        }
    }

    #[inline]
    pub fn has(&self, var: Var) -> bool {
        self.domain.has(var)
    }

    #[inline]
    pub fn len(&self) -> u32 {
        self.domain.len()
    }
}

impl DagCnfSolver {
    #[inline]
    pub fn add_domain(&mut self, var: Var, deps: bool) {
        assert_eq!(self.highest_level(), 0);
        if !self.value.v(var.lit()).is_none() {
            return;
        }
        self.domain.reset(&mut self.var_state);
        self.domain.insert_with_state(var, &mut self.var_state);
        if deps {
            let mut queue = self.dc.dep(var).to_vec();
            while let Some(d) = queue.pop() {
                if self.domain.has(d) {
                    continue;
                }
                self.domain.insert_with_state(d, &mut self.var_state);
                for dd in self.dc.dep(d).iter() {
                    queue.push(*dd);
                }
            }
        }
        self.domain.fixed = self.domain.len();
    }

    #[inline]
    pub fn domain_has(&self, var: Var) -> bool {
        self.domain.has(var)
    }

    pub fn set_domain(&mut self, domain: impl IntoIterator<Item = Lit>) {
        self.reset();
        self.temporary_domain = true;
        self.domain.enable_local(
            domain.into_iter().map(|l| l.var()),
            &self.dc,
            &self.value,
            &mut self.var_state,
        );
        assert!(!self.domain.has(self.constrain_act));
        self.domain
            .insert_with_state(self.constrain_act, &mut self.var_state);
        self.vsids.enable_bucket = true;
        self.vsids.bucket.clear();
        self.push_to_vsids();
    }

    pub fn unset_domain(&mut self) {
        self.temporary_domain = false;
    }

    #[inline]
    pub fn push_to_vsids(&mut self) {
        assert_eq!(self.highest_level(), 0);
        let mut now = 0;
        while now < self.domain.fixed {
            let d = self.domain.domain[now];
            if self.value.v(d.lit()).is_none() {
                self.vsids.push(d);
                now += 1;
            } else {
                self.domain.domain.swap(now, self.domain.fixed - 1);
                self.domain.domain.remove(self.domain.fixed - 1);
                self.var_state[usize::from(d)] |= VAR_STATE_OUT_OF_DOMAIN;
                self.domain.fixed -= 1;
            }
        }
        while now < self.domain.domain.len() {
            self.vsids.push(self.domain.domain[now]);
            now += 1;
        }
    }

    #[inline]
    pub fn prepare_vsids(&mut self) {
        if !self.prepared_vsids && !self.temporary_domain {
            self.prepared_vsids = true;
            for d in self.domain.domain.iter() {
                if self.value.v(d.lit()).is_none() {
                    self.vsids.push(*d);
                }
            }
        }
    }
}
