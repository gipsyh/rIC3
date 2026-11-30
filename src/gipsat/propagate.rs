use super::{
    DagCnfSolver,
    cdb::{CREF_NONE, CRef, Clause},
};
use giputils::gvec::Gvec;
use logicrs::{Lbool, Lit, LitMap, Var};

#[derive(Clone, Copy, Debug, Default)]
pub struct Watcher {
    pub clause: CRef,
    pub blocker: Lit,
}

impl Watcher {
    #[inline]
    pub fn new(clause: CRef, blocker: Lit) -> Self {
        Self { clause, blocker }
    }
}

#[derive(Default, Clone)]
pub struct Watchers {
    pub wtrs: LitMap<Gvec<Watcher>>,
}

impl Watchers {
    #[inline]
    pub fn extend_to(&mut self, var: Var) {
        self.wtrs.extend_to(var)
    }

    #[inline]
    pub fn attach(&mut self, cref: CRef, cls: Clause) {
        self.wtrs[!cls[0]].push(Watcher::new(cref, cls[1]));
        self.wtrs[!cls[1]].push(Watcher::new(cref, cls[0]));
    }

    #[inline]
    pub fn detach(&mut self, cref: CRef, cls: Clause) {
        for l in 0..2 {
            let l = cls[l];
            for i in (0..self.wtrs[!l].len()).rev() {
                if self.wtrs[!l][i].clause == cref {
                    self.wtrs[!l].swap_remove(i);
                    break;
                }
            }
        }
    }
}

/// Returns `true` iff `lit` is TRUE or its variable is outside the current domain.
///
/// Encoding in `var_state[var]` (after XORing with `u32::from(lit) & 1`):
/// - `0`: TRUE and in domain (`0u8.wrapping_sub(1) == 255 > 2` -> skip)
/// - `1`: FALSE and in domain (`0 <= 2` -> keep)
/// - `2` or `3`: NONE and in domain (`1..=2 <= 2` -> keep)
/// - `4..=7`: out of domain (`3..=6 > 2` -> skip)
#[inline(always)]
unsafe fn state_skip_blocker(state_ptr: *const u8, lit: Lit) -> bool {
    let raw = u32::from(lit);
    let s = unsafe { *state_ptr.add((raw >> 1) as usize) } ^ ((raw & 1) as u8);
    s.wrapping_sub(1) > 2
}

/// Returns `true` iff `lit` is assigned FALSE (regardless of domain membership).
#[inline(always)]
unsafe fn state_is_false(state_ptr: *const u8, lit: Lit) -> bool {
    let raw = u32::from(lit);
    let s = unsafe { *state_ptr.add((raw >> 1) as usize) } ^ ((raw & 1) as u8);
    (s & 3) == 1
}

impl DagCnfSolver {
    #[inline]
    fn propagate_full(&mut self) -> CRef {
        while self.propagated < self.trail.len() as u32 {
            let p = self.trail[self.propagated];
            self.propagated += 1;
            let mut w = 0;
            let wtrs_p_vec = &mut self.watchers.wtrs[p] as *mut Gvec<Watcher>;
            let wtrs_p_dat = unsafe { (*wtrs_p_vec).as_mut_ptr() };
            let mut wtrs_p_len = unsafe { (*wtrs_p_vec).len() };
            'next_cls: while w < wtrs_p_len {
                let blocker = unsafe { (*wtrs_p_dat.add(w)).blocker };
                if self.value.v(blocker) == Lbool::TRUE {
                    w += 1;
                    continue;
                }
                let cid = unsafe { (*wtrs_p_dat.add(w)).clause };
                let mut cref = self.cdb.get(cid);
                if cref[0] == !p {
                    cref.swap(0, 1);
                }
                let cref0 = cref[0];
                if cref0 != blocker && self.value.v(cref[0]) == Lbool::TRUE {
                    unsafe {
                        (*wtrs_p_dat.add(w)).blocker = cref0;
                    }
                    w += 1;
                    continue;
                }
                let cref_len = cref.len();
                for i in 2..cref_len {
                    let lit = cref[i];
                    if !self.value.v(lit).is_false() {
                        cref.swap(1, i);
                        wtrs_p_len -= 1;
                        unsafe {
                            *wtrs_p_dat.add(w) = *wtrs_p_dat.add(wtrs_p_len);
                        }
                        self.watchers.wtrs[!cref[1]].push(Watcher::new(cid, cref0));
                        continue 'next_cls;
                    }
                }
                unsafe {
                    (*wtrs_p_dat.add(w)).blocker = cref0;
                }
                if self.value.v(cref0).is_false() {
                    unsafe {
                        (*wtrs_p_vec).set_len(wtrs_p_len);
                    }
                    return cid;
                }
                self.assign(cref0, cid);
                w += 1;
            }
            unsafe {
                (*wtrs_p_vec).set_len(wtrs_p_len);
            }
        }
        CREF_NONE
    }

    #[inline]
    fn propagate_domain(&mut self) -> CRef {
        let state_ptr = self.var_state.as_ptr();
        while self.propagated < self.trail.len() as u32 {
            let p = self.trail[self.propagated];
            self.propagated += 1;
            let not_p = !p;
            let mut w = 0;
            let wtrs_p_vec = &mut self.watchers.wtrs[p] as *mut Gvec<Watcher>;
            let wtrs_p_dat = unsafe { (*wtrs_p_vec).as_mut_ptr() };
            let mut wtrs_p_len = unsafe { (*wtrs_p_vec).len() };
            'next_cls: while w < wtrs_p_len {
                let watcher = unsafe { *wtrs_p_dat.add(w) };
                if unsafe { state_skip_blocker(state_ptr, watcher.blocker) } {
                    w += 1;
                    continue;
                }
                let cid = watcher.clause;
                let mut cref = self.cdb.get(cid);
                let c0 = cref[0];
                let c1 = cref[1];
                let (cref0, swapped) = if c0 == not_p { (c1, true) } else { (c0, false) };
                if cref0 != watcher.blocker && unsafe { state_skip_blocker(state_ptr, cref0) } {
                    if swapped {
                        cref.set_lit(0, cref0);
                        cref.set_lit(1, not_p);
                    }
                    unsafe {
                        (*wtrs_p_dat.add(w)).blocker = cref0;
                    }
                    w += 1;
                    continue;
                }
                let cref_len = cref.len();
                for i in 2..cref_len {
                    let lit = cref[i];
                    if !unsafe { state_is_false(state_ptr, lit) } {
                        if swapped {
                            cref.set_lit(0, cref0);
                        }
                        cref.set_lit(1, lit);
                        cref.set_lit(i, not_p);
                        wtrs_p_len -= 1;
                        unsafe {
                            *wtrs_p_dat.add(w) = *wtrs_p_dat.add(wtrs_p_len);
                        }
                        self.watchers.wtrs[!lit].push(Watcher::new(cid, cref0));
                        continue 'next_cls;
                    }
                }
                if swapped {
                    cref.set_lit(0, cref0);
                    cref.set_lit(1, not_p);
                }
                unsafe {
                    (*wtrs_p_dat.add(w)).blocker = cref0;
                }
                if unsafe { state_is_false(state_ptr, cref0) } {
                    unsafe {
                        (*wtrs_p_vec).set_len(wtrs_p_len);
                    }
                    return cid;
                }
                self.assign(cref0, cid);
                w += 1;
            }
            unsafe {
                (*wtrs_p_vec).set_len(wtrs_p_len);
            }
        }
        CREF_NONE
    }

    #[inline]
    pub(super) fn propagate(&mut self) -> CRef {
        if self.highest_level() == 0 {
            self.propagate_full()
        } else {
            self.propagate_domain()
        }
    }

    pub(super) fn flip_to_none_inner(&mut self, var: Var) -> bool {
        if self.level[var] == 0 {
            return false;
        }
        let l = var.lit();
        let l = match self.value.v(l) {
            Lbool::TRUE => l,
            Lbool::FALSE => !l,
            _ => return true,
        };
        self.clear_var_value(var);
        let mut w = 0;
        'next_cls: while w < self.watchers.wtrs[!l].len() {
            let watchers = &mut self.watchers.wtrs[!l];
            let cid = watchers[w].clause;
            let mut cref = self.cdb.get(cid);
            if cref[0] == l {
                cref.swap(0, 1);
            }
            debug_assert!(cref[1] == l);
            let new_watcher = Watcher::new(cid, cref[0]);
            let v = self.value.v(cref[0]);
            if v == Lbool::TRUE || (v != Lbool::FALSE && !self.domain.has(cref[0].var())) {
                watchers[w].blocker = cref[0];
                w += 1;
                continue;
            }
            for i in 2..cref.len() {
                let lit = cref[i];
                let v = self.value.v(lit);
                if v.is_true() || (v.is_none() && !self.domain.has(lit.var())) {
                    cref.swap(1, i);
                    watchers.swap_remove(w);
                    self.watchers.wtrs[!cref[1]].push(new_watcher);
                    continue 'next_cls;
                }
            }
            self.set_var_value(l);
            return false;
        }
        true
    }
}
