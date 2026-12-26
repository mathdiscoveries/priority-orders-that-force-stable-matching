/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PriorityOrdersThatForceStableMatching.Cyc

/-!
# The last pair of a cycle

Three conditions on the way in which the priority list has the acceptable women of a man, each stated for his
acceptable women only: `Cyc.Id`, his own preference order; `Cyc.Good`, of any three women the worst comes
last; `Cyc.AI`, all women except his best one in preference order.

`Cyc.last_pair` is Lemma 4 of the written proof: in a cycle in normal form in which all men satisfy `AI`, the
pair of lowest priority is formed by a man who leaves a worse woman with a pair of higher priority for his
favourite. `Cyc.false_of_id` is Corollary 5.
-/

@[expose] public section

namespace PriorityOrdersThatForceStableMatching

namespace Cyc

variable {A B : Type} (C : Cyc A B)

/-- The acceptable women of `g` are listed in his preference order. -/
def Id (g : A) : Prop := ∀ v w, C.ok g v → C.ok g w → C.pm g v < C.pm g w → C.pr g v < C.pr g w

/-- The acceptable women of `g` are listed in an almost increasing order: the best one may come late, the
others are in his preference order. -/
def AI (g : A) : Prop := ∀ u v w, C.ok g u → C.ok g v → C.ok g w → C.pm g u < C.pm g v →
  C.pm g v < C.pm g w → C.pr g v < C.pr g w

/-- Almost increasing with delay at most `1`: of any three acceptable women of `g` the worst is listed
last. -/
def Good (g : A) : Prop := ∀ u v w, C.ok g u → C.ok g v → C.ok g w → C.pm g u < C.pm g v →
  C.pm g v < C.pm g w → C.pr g v < C.pr g w ∧ C.pr g u < C.pr g w

variable {C}

theorem Id.good {g : A} (h : C.Id g) : C.Good g := fun u v w hu hv hw h1 h2 =>
  ⟨h v w hv hw h2, h u w hu hw (h1.trans h2)⟩

theorem Good.ai {g : A} (h : C.Good g) : C.AI g := fun u v w hu hv hw h1 h2 => (h u v w hu hv hw h1 h2).1

theorem Id.normal {g : A} (h : C.Id g) : C.normal.Id g := fun v w hv hw =>
  h v w (C.ok_of_normal hv) (C.ok_of_normal hw)

theorem AI.normal {g : A} (h : C.AI g) : C.normal.AI g := fun u v w hu hv hw =>
  h u v w (C.ok_of_normal hu) (C.ok_of_normal hv) (C.ok_of_normal hw)

theorem Good.normal {g : A} (h : C.Good g) : C.normal.Good g := fun u v w hu hv hw =>
  h u v w (C.ok_of_normal hu) (C.ok_of_normal hv) (C.ok_of_normal hw)

theorem last_pair {k : ℕ} (hk : C.IsLast k) (hAI : ∀ g, C.AI g) :
    ∃ z, C.mt k (C.a k) z ∧ C.pr (C.a k) z < C.pr (C.a k) (C.b k) ∧ C.Fav (C.a k) (C.b k) := by
  by_cases hm : ∃ z, C.mt k (C.a k) z
  · obtain ⟨z, hz⟩ := hm
    have h1 := C.blk_m k z hz
    have h2 : C.pr (C.a k) z < C.pr (C.a k) (C.b k) :=
      lt_of_le_of_ne (hk _ _ (C.mt_ok _ _ _ hz)) fun e => by
        rw [(C.pr_inj _ _ _ _ e).2] at h1
        exact lt_irrefl _ h1
    refine ⟨z, hz, h2, fun w hw => ?_⟩
    by_contra hc
    push Not at hc
    have := hAI _ w _ _ hw (C.blk_ok k) (C.mt_ok _ _ _ hz) hc h1
    omega
  · exfalso
    push Not at hm
    obtain ⟨s, hs, ⟨y, hy⟩, hfirst⟩ := exists_first (C.exists_switch k)
    have hks : k < s := lt_of_le_of_ne hs (by rintro rfl; exact hm y hy)
    have hlt := C.blk_m s y hy
    have hacc : ∀ u, k ≤ u → u ≤ s → C.Acc u (C.a s) (C.b s) := fun u h1 h2 =>
      (C.acc_formed s).mono_of_no_switch h2 fun i h3 h4 => hfirst i (by omega) h4
    have hne : ¬ (C.a s = C.a k ∧ C.b s = C.b k) := by
      rintro ⟨h1, h2⟩
      have := hacc (k + 1) (by omega) hks
      rw [h1, h2] at this
      exact this.not_mt (C.mt_formed k)
    obtain ⟨v, hv, hvx⟩ := hk.star (hacc k le_rfl hs) hne
    have hky : ¬ C.mt k (C.a s) y := fun h => by
      rw [C.uniq_w _ _ _ _ hv h] at hvx
      omega
    obtain ⟨u, hu1, hu2, hua, hub, -⟩ := formed hky hs hy
    have h3 := (hacc u hu1 hu2.le).first fun w hw => absurd ⟨w, hua ▸ hw⟩ (hfirst u hu1 hu2)
    rw [hua, hub] at h3
    have h4 := hAI _ v _ _ (C.mt_ok _ _ _ hv) (C.blk_ok s) (C.mt_ok _ _ _ hy) hvx hlt
    omega

/-- Corollary 5 of the written proof (Abeledo and Rothblum). -/
theorem false_of_id (C : Cyc A B) (h : ∀ g, C.Id g) : False := by
  obtain ⟨k, hk⟩ := C.normal_normal.exists_isLast
  have h' : ∀ g, C.normal.Id g := fun g => (h g).normal
  obtain ⟨z, hz, h1, -⟩ := last_pair hk fun g => (h' g).good.ai
  have := h' _ _ _ (C.normal.blk_ok k) (C.normal.mt_ok _ _ _ hz) (C.normal.blk_m k z hz)
  omega

end Cyc

end PriorityOrdersThatForceStableMatching
