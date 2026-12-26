/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PriorityOrdersThatForceStableMatching.Cyc

/-!
# One side with at most two agents, and women with a common ranking

`Cyc.false_of_two_women` and `Cyc.false_of_two_men`: there is no periodic run in which one side has at most
two agents. This is Proposition 3 of the written proof. `Cyc.false_of_common_ranking`: there is none if all
women rank the men in the same way.
-/

@[expose] public section

namespace PriorityOrdersThatForceStableMatching

namespace Cyc

variable {A B : Type} {C : Cyc A B}

/-- One half of the chain of inequalities in the proof of Proposition 3. -/
theorem two_women_aux {x y : B} (hB : ∀ v, v = x ∨ v = y) {a b : A} {ta tb : ℕ}
    (ha : C.a ta = a) (hax : C.mt ta a x) (hay : C.b ta = y) (hta : C.T ≤ ta)
    (ha' : ∀ i g, C.mt i g x → C.pw x a ≤ C.pw x g)
    (hb : C.a tb = b) (hby : C.mt tb b y) (hbx : C.b tb = x)
    (hb' : ∀ i g, C.mt i g y → C.pw y b ≤ C.pw y g) : C.pr a x < C.pr b y := by
  have hpa : C.pm a y < C.pm a x := by
    have := C.blk_m ta x (ha ▸ hax)
    rwa [ha, hay] at this
  have hpb : C.pm b x < C.pm b y := by
    have := C.blk_m tb y (hb ▸ hby)
    rwa [hb, hbx] at this
  have hab : a ≠ b := by rintro rfl; omega
  have hxy : x ≠ y := by rintro rfl; omega
  have hacc : C.Acc ta a y := ha ▸ hay ▸ C.acc_formed ta
  -- an earlier time at which `a` is not at `x`
  have hprev : ∃ e, e ≤ ta ∧ ¬ C.mt e a x := by
    refine ⟨ta - C.T + 1, by have := C.T_pos; omega, fun h => hxy ?_⟩
    have h1 : C.a (ta - C.T) = a := by
      rw [← C.per_a, Nat.sub_add_cancel hta, ha]
    have h2 : C.b (ta - C.T) = y := by
      rw [← C.per_b, Nat.sub_add_cancel hta, hay]
    have h3 := C.mt_formed (ta - C.T)
    rw [h1, h2] at h3
    exact C.uniq_w _ _ _ _ h h3
  obtain ⟨e, he, hex⟩ := hprev
  obtain ⟨s, -, hst, hsa, hsx, hs⟩ := formed hex he hax
  have hsingle : ∀ v, ¬ C.mt s a v := by
    intro v hv
    have h1 := C.blk_m s v (hsa ▸ hv)
    rw [hsa, hsx] at h1
    rcases hB v with rfl | rfl <;> omega
  have hacc' : C.Acc s a y := by
    refine hacc.mono hst.le fun u hu hu' huy => ?_
    have hub : C.b u = x := by
      rcases hB (C.b u) with h | h
      · exact h
      · have := C.blk_m u y huy
        rw [h] at this
        exact absurd this (lt_irrefl _)
    rcases Nat.eq_or_lt_of_le hu with rfl | hu
    · exact hsingle y (hsa ▸ huy)
    · have h1 := C.blk_w u a (hub ▸ hs u hu hu'.le)
      have h2 := ha' (u + 1) _ (hub ▸ C.mt_formed u)
      rw [hub] at h1
      omega
  have h1 : C.pr a x ≤ C.pr a y := by
    have := hacc'.first fun w hw => absurd hw (hsingle w)
    rwa [hsa, hsx] at this
  have hbs : ∀ v, ¬ C.mt ta b v := by
    intro v hv
    rcases hB v with rfl | rfl
    · exact hab (C.uniq_m _ _ _ _ hax hv)
    · have h2 := hacc.2 b hv
      have h3 := hb' (ta + 1) a (by have := C.mt_formed ta; rwa [ha, hay] at this)
      omega
  have h2 : C.pr a y ≤ C.pr b y := by
    have : C.Acc ta b y := ⟨C.mt_ok _ _ _ hby, fun h hh => lt_of_le_of_ne (hb' ta h hh) fun e =>
      hbs y (C.pw_inj _ _ _ e ▸ hh)⟩
    have := this.first fun w hw => absurd hw (hbs w)
    rwa [ha, hay] at this
  refine lt_of_le_of_ne (h1.trans h2) fun e => hab (C.pr_inj _ _ _ _ e).1

/-- Proposition 3 of the written proof. -/
theorem false_of_two_women (C : Cyc A B) {x y : B} (hB : ∀ v, v = x ∨ v = y) : False := by
  -- some woman is taken; name her `v` and the other one `v'`
  obtain ⟨a, ta, hta, ha, hax, hlt, ha'⟩ := C.exists_best 0 C.T
  obtain ⟨b, tb, htb, hb, hby, hlt', hb'⟩ := C.exists_best ta C.T
  generalize hx : C.b 0 = v at *
  generalize hy : C.b ta = v' at *
  have hvv : v ≠ v' := by rintro rfl; omega
  have hB' : ∀ u, u = v ∨ u = v' := by
    intro u
    rcases hB u with rfl | rfl <;> rcases hB v with rfl | rfl <;> rcases hB v' with rfl | rfl <;>
      simp_all
  have hbx : C.b tb = v := by
    rcases hB' (C.b tb) with h | h
    · exact h
    · rw [h] at hlt'; omega
  have h1 := two_women_aux hB' ha hax hy hta ha' hb hby hbx hb'
  have h2 := two_women_aux (fun u => (hB' u).symm) hb hby hbx htb hb' ha hax hy ha'
  omega

theorem false_of_two_men (C : Cyc A B) {x y : A} (hA : ∀ v, v = x ∨ v = y) : False :=
  C.dual.false_of_two_women hA

/-- Section 12 of the written proof: if all women rank the men in the same way, no man who moves can be
the best one among those who move. -/
theorem false_of_common_ranking (C : Cyc A B) (h : ∀ v w g, C.pw v g = C.pw w g) : False := by
  classical
  have hex : ∃ r n, C.pw (C.b 0) (C.a n) = r := ⟨_, 0, rfl⟩
  obtain ⟨n, hn⟩ := Nat.find_spec hex
  have hbest : ∀ i, C.pw (C.b 0) (C.a n) ≤ C.pw (C.b 0) (C.a i) := fun i => by
    rw [hn]; exact Nat.find_min' hex ⟨i, rfl⟩
  -- the best man is dumped at some time
  obtain ⟨u, -, hu⟩ := C.dual.exists_left n 0
  have h1 := C.blk_w u _ hu
  have h2 := hbest u
  have h3 : C.pw (C.b u) (C.a u) < C.pw (C.b u) (C.a n) := h1
  rw [h (C.b u) (C.b 0), h (C.b u) (C.b 0)] at h3
  omega

end Cyc

end PriorityOrdersThatForceStableMatching
