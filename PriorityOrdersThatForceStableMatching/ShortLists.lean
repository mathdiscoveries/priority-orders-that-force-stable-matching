/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PriorityOrdersThatForceStableMatching.LastPair

/-!
# Lists of length at most two

`Cyc.false_of_short`: there is no periodic run in which every man has at most two acceptable women. This is
Theorem 9 of the written proof. The proof here looks at all men who are at their favourite at the time of the
last pair and lose her later, instead of following chains of such men.
-/

@[expose] public section

namespace PriorityOrdersThatForceStableMatching

namespace Cyc

variable {A B : Type} {C : Cyc A B}

theorem Normal.false_of_short (hN : C.Normal)
    (h2 : ∀ g u v w, C.ok g u → C.ok g v → C.ok g w → u = v ∨ u = w ∨ v = w) : False := by
  obtain ⟨k, hk⟩ := hN.exists_isLast
  have hAI : ∀ g, C.AI g := by
    intro g u v w hu hv hw h3 h4
    rcases h2 g u v w hu hv hw with rfl | rfl | rfl <;> omega
  obtain ⟨z, hz, -, hfx⟩ := last_pair hk hAI
  have hxz := C.blk_m k z hz
  -- the better one of two acceptable women is the favourite
  have hfav : ∀ g v w, C.ok g v → C.ok g w → C.pm g v < C.pm g w → C.Fav g v := by
    intro g v w hv hw h3 u hu
    by_contra hc
    push Not at hc
    rcases h2 g u v w hu hv hw with rfl | rfl | rfl <;> omega
  -- `D h g`: `h` is at his favourite `g` at time `k` and loses her at time `t`
  let D : A → B → ℕ → Prop := fun h g t => C.mt k h g ∧ C.Fav h g ∧ k ≤ t ∧ ¬ C.mt t h g
  have hstar : ∀ g v, C.Acc k g v → ¬ (g = C.a k ∧ v = C.b k) →
      ∃ w, C.mt k g w ∧ C.pm g w < C.pm g v ∧ C.Fav g w := by
    intro g v hacc hne
    obtain ⟨w, hw, hlt⟩ := hk.star hacc hne
    exact ⟨w, hw, hlt, hfav g w v (C.mt_ok _ _ _ hw) hacc.1 hlt⟩
  -- a man `n` who leaves `x`
  obtain ⟨r, hr, hrx, hrfirst⟩ := exists_first (C.exists_left k (k + 1))
  have hxw : C.pm (C.a r) (C.b r) < C.pm (C.a r) (C.b k) := C.blk_m r _ hrx
  have hnm : C.a r ≠ C.a k := fun e => by
    have := hfx (C.b r) (e ▸ C.blk_ok r)
    rw [e] at hxw
    omega
  have hD : ∃ t h g, D h g t := by
    have h3 : ¬ C.mt (k + 1) (C.a r) (C.b k) := fun h =>
      hnm (C.uniq_m _ _ _ _ h (C.mt_formed k))
    obtain ⟨u, hu1, hu2, hua, hub, -⟩ := formed h3 hr hrx
    have h4 : C.Acc u (C.a r) (C.b k) := hua ▸ hub ▸ C.acc_formed u
    have h5 := h4.mono hu1 fun i h6 h7 => hrfirst i h6 (by omega)
    have h6 : C.Acc k (C.a r) (C.b k) :=
      (C.acc_formed k).of_lt h4.1 (h5.2 _ (C.mt_formed k))
    obtain ⟨w, hw, hlt, hf⟩ := hstar _ _ h6 fun h => hnm h.1
    refine ⟨u, _, w, hw, hf, by omega, fun h => ?_⟩
    have := C.blk_m u w (hua.symm ▸ h)
    rw [hua, hub] at this
    omega
  -- the first such loss is at the time `k`, and the woman is `x`
  have hxG : ∃ t h, D h (C.b k) t := by
    classical
    obtain ⟨h, g, hg, hf, ht, htg⟩ := Nat.find_spec hD
    have hmin : ∀ t h g, D h g t → Nat.find hD ≤ t := fun t h g h3 => Nat.find_min' hD ⟨h, g, h3⟩
    generalize Nat.find hD = t at *
    obtain ⟨u, hu1, hu2, hu3, hu4, hu5, hu6⟩ := hf.leave hg ht htg
    by_cases hgx : g = C.b k
    · subst hgx
      exact ⟨t, h, hg, hf, ht, htg⟩
    · exfalso
      have h3 : C.pw g (C.a u) < C.pw g h := by
        have := C.blk_w u h (hu5 ▸ hu3 u hu1 le_rfl)
        rwa [hu5] at this
      have h4 : C.Acc k (C.a u) g := ⟨hu5 ▸ C.blk_ok u, fun i hi => by
        rwa [C.uniq_m _ _ _ _ hi hg]⟩
      obtain ⟨w, hw, hlt, hf'⟩ := hstar _ _ h4 fun h5 => hgx h5.2
      have := hmin u (C.a u) w ⟨hw, hf', hu1, fun h5 => by
        have := C.blk_m u w h5
        rw [hu5] at this
        omega⟩
      omega
  -- the first time at which a woman held by such a man at time `k` is left by a partner
  have hex : ∃ s, k ≤ s ∧ ∃ t h g, D h g t ∧ C.mt s (C.a s) g := by
    obtain ⟨t, h, h3⟩ := hxG
    exact ⟨r, by omega, t, h, _, h3, hrx⟩
  obtain ⟨s, hks, ⟨t, f, g, hDf, hsg⟩, hsfirst⟩ := exists_first hex
  have hlt := C.blk_m s g hsg
  have hgok := C.mt_ok _ _ _ hsg
  have hmono : ∀ t' f' g', D f' g' t' → ∀ u, k ≤ u → u ≤ s → ∀ h, C.Acc u h g' → C.Acc k h g' :=
    fun t' f' g' hD' u h3 h4 h hacc => hacc.mono h3 fun i h5 h6 h7 =>
      hsfirst i h5 (by omega) ⟨t', f', g', hD', h7⟩
  have hsf := hfav _ _ _ (C.blk_ok s) hgok hlt
  by_cases hm : C.a s = C.a k
  · -- the man `m` leaves only `z`
    have hgz : g = z := by
      rcases h2 (C.a k) (C.b k) z g (C.blk_ok k) (C.mt_ok _ _ _ hz) (hm ▸ hgok) with h | h | h
      · rw [h] at hxz; omega
      · have := hfx (C.b s) (hm ▸ C.blk_ok s)
        rw [hm, ← h] at hlt
        omega
      · exact h.symm
    subst hgz
    have := C.uniq_m _ _ _ _ hDf.1 hz
    subst this
    have := hDf.2.1 _ (C.blk_ok k)
    omega
  · by_cases hkg : C.mt k (C.a s) g
    · have := C.uniq_m _ _ _ _ hDf.1 hkg
      subst this
      have := hDf.2.1 _ (C.blk_ok s)
      omega
    · obtain ⟨u, hu1, hu2, hua, hub, -⟩ := formed hkg hks hsg
      have h4 : C.Acc u (C.a s) g := hua ▸ hub ▸ C.acc_formed u
      obtain ⟨w, hw, hlt', hf'⟩ := hstar _ _ (hmono _ _ _ hDf u hu1 hu2.le _ h4) fun h => hm h.1
      -- `w` is the woman whom he takes at time `s`
      have hws : w = C.b s := C.pm_inj _ _ _
        (le_antisymm (hf' _ (C.blk_ok s)) (hsf _ (C.mt_ok _ _ _ hw)))
      have hsw : ¬ C.mt s (C.a s) w := fun h => by
        rw [C.uniq_w _ _ _ _ h hsg] at hlt'
        omega
      have h5 := hmono s _ _ ⟨hw, hf', hks, hsw⟩ s hks le_rfl _ (hws ▸ C.acc_formed s)
      exact h5.not_mt hw

theorem false_of_short (C : Cyc A B)
    (h2 : ∀ g u v w, C.ok g u → C.ok g v → C.ok g w → u = v ∨ u = w ∨ v = w) : False :=
  C.normal_normal.false_of_short fun g u v w hu hv hw =>
    h2 g u v w (C.ok_of_normal hu) (C.ok_of_normal hv) (C.ok_of_normal hw)

end Cyc

end PriorityOrdersThatForceStableMatching
