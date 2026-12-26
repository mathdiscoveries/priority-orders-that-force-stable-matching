/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PriorityOrdersThatForceStableMatching.LastPair

/-!
# Three men

`Cyc.Mild` is the condition on the order types when one side has three agents: every man satisfies `Good`,
or one man satisfies `AI` and all others satisfy `Id`. `Cyc.false_of_three_men` is Theorem 6 of the written
proof: under this condition there is no periodic run with three men. Men who do not move in the cycle are
allowed, so Proposition 3 is not needed here.
-/

@[expose] public section

namespace PriorityOrdersThatForceStableMatching

namespace Cyc

variable {A B : Type} (C : Cyc A B)

/-- Every man satisfies `Good`, or one man satisfies `AI` and all others satisfy `Id`. -/
def Mild : Prop := (∀ g, C.Good g) ∨ ∃ m, C.AI m ∧ ∀ g, g ≠ m → C.Id g

variable {C}

theorem Mild.normal (h : C.Mild) : C.normal.Mild := by
  rcases h with h | ⟨m, h1, h2⟩
  · exact .inl fun g => (h g).normal
  · exact .inr ⟨m, h1.normal, fun g hg => (h2 g hg).normal⟩

theorem Mild.ai (h : C.Mild) (g : A) : C.AI g := by
  rcases h with h | ⟨m, h1, h2⟩
  · exact (h g).ai
  · by_cases hg : g = m
    · exact hg ▸ h1
    · exact (h2 g hg).good.ai

/-- Lemma 4 for the condition `Mild`: all men other than the man of the last pair satisfy `Good`. -/
theorem Mild.last_pair (h : C.Mild) {k : ℕ} (hk : C.IsLast k) :
    ∃ z, C.mt k (C.a k) z ∧ C.pr (C.a k) z < C.pr (C.a k) (C.b k) ∧ C.Fav (C.a k) (C.b k) ∧
      ∀ g, g ≠ C.a k → C.Good g := by
  obtain ⟨z, h1, h2, h3⟩ := Cyc.last_pair hk h.ai
  refine ⟨z, h1, h2, h3, fun g hg => ?_⟩
  rcases h with h | ⟨m, -, h5⟩
  · exact h g
  · refine (h5 g fun hgm => ?_).good
    have := h5 _ (fun e => hg (hgm.trans e.symm)) _ _ (C.blk_ok k) (C.mt_ok _ _ _ h1) (C.blk_m k z h1)
    omega

theorem Normal.false_of_three_men (hN : C.Normal)
    (hA : ∀ m a : A, a ≠ m → ∃ b, b ≠ m ∧ b ≠ a ∧ ∀ c, c = m ∨ c = a ∨ c = b) (h : C.Mild) : False := by
  obtain ⟨k, hk⟩ := hN.exists_isLast
  obtain ⟨z, hz, hzx, hfx, hgood⟩ := h.last_pair hk
  have hrec : ∀ N, ∃ n, N ≤ n ∧ C.a n = C.a k ∧ C.b n = C.b k := fun N => by
    obtain ⟨n, h1, h2, h3, -⟩ := C.recur k N
    exact ⟨n, h1, h2, h3⟩
  have hpz := C.blk_m k z hz
  have hstar : ∀ g v, C.Acc k g v → g ≠ C.a k ∨ v ≠ C.b k → ∃ w, C.mt k g w ∧ C.pm g w < C.pm g v :=
    fun g v h1 h2 => hk.star h1 fun h3 => h2.elim (fun h => h h3.1) fun h => h h3.2
  have hmx := C.mt_formed k
  have haccmx := C.acc_formed k
  have hokmx := C.blk_ok k
  generalize hm : C.a k = m at *
  generalize hx : C.b k = x at *
  have hxz : x ≠ z := by rintro rfl; omega
  -- the time `t` at which `m` is dumped from `x`, by `a`
  obtain ⟨n₁, hn₁, hn₁a, hn₁b⟩ := hrec (k + 1)
  have hn₁x : ¬ C.mt n₁ m x := fun h1 => (hn₁a ▸ hn₁b ▸ C.acc_formed n₁).not_mt h1
  obtain ⟨t, hkt, -, hmt, htm, htx, -⟩ := hfx.leave hmx hn₁ hn₁x
  have hta := C.acc_formed t
  have htw := fun w => C.blk_m t w
  have htf := fun g v => C.first t g v
  rw [htx] at hta htw htf
  generalize ha : C.a t = a at *
  obtain ⟨b, hbm, hba, hall⟩ := hA m a htm
  have hoka := hta.1
  have haxm : C.pw x a < C.pw x m := hta.2 m (hmt t hkt le_rfl)
  -- Step 1
  obtain ⟨y, hay, hyx⟩ := hstar a x (haccmx.of_lt hoka haxm) (.inl htm)
  have hokay := C.mt_ok _ _ _ hay
  have hyx' : y ≠ x := by rintro rfl; omega
  have hyz : y ≠ z := by rintro rfl; exact htm (C.uniq_m _ _ _ _ hay hz)
  -- Step 2
  have hheld : ∀ c, C.ok a c → C.pm a c < C.pm a x → C.pr a c < C.pr a x → C.mt t b c := by
    intro c hc h1 h2
    have h3 : ¬ C.Acc t a c := fun h3 => by
      have := h3.first fun w hw => h1.trans (htw w hw)
      rw [ha, htx] at this
      omega
    have h4 : ¬ C.mt t a c := fun h4 => by have := htw c h4; omega
    obtain ⟨g, hg, -⟩ := exists_better_of_not_acc hc h3 h4
    rcases hall g with rfl | rfl | rfl
    · have := C.uniq_w _ _ _ _ hg (hmt t hkt le_rfl)
      subst this
      omega
    · exact absurd hg h4
    · exact hg
  have hbest : ∀ c, C.ok a c → C.pm a c < C.pm a x → c = y := by
    intro c hc h1
    by_contra hcy
    have h2 : C.pr a c < C.pr a x ∧ C.pr a y < C.pr a x := by
      rcases Nat.lt_or_ge (C.pm a c) (C.pm a y) with h3 | h3
      · exact (hgood a htm c y x hc hokay hoka h3 hyx).symm
      · have h4 : C.pm a y < C.pm a c := lt_of_le_of_ne h3 fun e => hcy (C.pm_inj _ _ _ e).symm
        exact hgood a htm y c x hokay hc hoka h4 h1
    exact hcy (C.uniq_w _ _ _ _ (hheld c hc h1 h2.1) (hheld y hokay hyx h2.2))
  have hfay : C.Fav a y := fun w hw => by
    by_contra hc
    push Not at hc
    have := hbest w hw (hc.trans hyx)
    subst this
    omega
  -- Step 3
  have hty : ¬ C.mt t a y := fun h1 => by have := htw y h1; omega
  obtain ⟨r, hkr, hrt, har, hra, hry, hra'⟩ := hfay.leave hay (by omega) hty
  have hkr' : k < r := lt_of_le_of_ne hkr (by rintro rfl; exact hyx' (hry.symm.trans hx))
  have hrm : C.a r ≠ m := fun h1 => (hfx.not_move (hmt r hkr' (by omega))) h1
  have hrb : C.a r = b := ((hall _).resolve_left hrm).resolve_left hra
  have hrb' := C.acc_formed r
  have hrw := fun w => C.blk_m r w
  have hrf := fun g v => C.first r g v
  rw [hrb, hry] at hrb'
  rw [hrb, hry] at hrw
  have hokby := hrb'.1
  have hbya : C.pw y b < C.pw y a := hrb'.2 a (har r hkr le_rfl)
  obtain ⟨u, hbu, huy⟩ := hstar b y ⟨hokby, fun g hg => C.uniq_m _ _ _ _ hay hg ▸ hbya⟩ (.inl hbm)
  -- while `m` is at `x` and `a` at `y`, only the last pair itself can dump `b`
  have hux : u = x := by
    by_contra hux
    have h1 : C.dual.Acc r y b := ⟨hokby, hrw⟩
    have h2 := h1.mono (s := k) hkr fun i h3 h4 h5 => by
      have h5 : C.mt i b (C.b i) := h5
      have h6 := C.blk_w i b h5
      rcases hall (C.a i) with h7 | h7 | h7
      · rcases Nat.eq_or_lt_of_le h3 with rfl | h3
        · rw [hx] at h5
          exact hux (C.uniq_w _ _ _ _ hbu h5)
        · exact hfx.not_move (hmt i h3 (by omega)) h7
      · exact hfay.not_move (har i h3 h4.le) h7
      · rw [h7] at h6
        exact lt_irrefl _ h6
    have := h2.2 u hbu
    have huy' : C.pm b u < C.pm b y := huy
    have : C.pm b y < C.pm b u := this
    omega
  subst hux
  have hmb : C.pw u m < C.pw u b := haccmx.2 b hbu
  have hokbu := C.mt_ok _ _ _ hbu
  have hmr := hmt r hkr' hrt.le
  -- Step 4
  have hbest' : ∀ c, C.ok b c → C.pm b c < C.pm b y → c = u := by
    intro c hc h1
    by_contra hcu
    have h2 : C.pr b c < C.pr b y := by
      rcases Nat.lt_or_ge (C.pm b c) (C.pm b u) with h3 | h3
      · exact (hgood b hbm c u y hc hokbu hokby h3 huy).2
      · have h4 : C.pm b u < C.pm b c := lt_of_le_of_ne h3 fun e => hcu (C.pm_inj _ _ _ e).symm
        exact (hgood b hbm u c y hokbu hc hokby h4 h1).1
    have h3 : C.Acc r b c := ⟨hc, fun g hg => by
      exfalso
      rcases hall g with rfl | rfl | rfl
      · exact hcu (C.uniq_w _ _ _ _ hg hmr)
      · have := C.uniq_w _ _ _ _ hg (har r hkr le_rfl)
        subst this
        omega
      · have := hrw c hg
        omega⟩
    have := h3.first fun w hw => h1.trans (hrw w hw)
    rw [hrb, hry] at this
    omega
  -- Step 5: the matching after `r`
  have hb1 : C.mt (r + 1) b y := hrb ▸ hry ▸ C.mt_formed r
  have hm1 : C.mt (r + 1) m u := hmt (r + 1) (by omega) (by omega)
  have ha1 : ∀ v, ¬ C.mt (r + 1) a v := by
    intro v hv
    rcases (C.step r a v).1 hv with h1 | h1
    · exact hra h1.1.symm
    · have := C.uniq_w _ _ _ _ h1.1 (har r hkr le_rfl)
      exact h1.2.2 (this.trans hry.symm)
  -- the next step forms `(a, x)`
  have hnext : C.a (r + 1) = a ∧ C.b (r + 1) = u := by
    have h1 := C.acc_formed (r + 1)
    have h2 := fun w => C.blk_m (r + 1) w
    have h3 := fun g v => C.first (r + 1) g v
    have h4 : C.a (r + 1) = a := by
      rcases hall (C.a (r + 1)) with h5 | h5 | h5
      · exact absurd h5 (hfx.not_move hm1)
      · exact h5
      · exfalso
        rw [h5] at h1 h2
        have h6 := hbest' _ h1.1 (h2 y hb1)
        rw [h6] at h1
        have := h1.2 m hm1
        omega
    refine ⟨h4, ?_⟩
    rw [h4] at h1 h2
    by_contra h5
    have h6 : C.Acc (r + 1) a u := ⟨hoka, fun g hg => C.uniq_m _ _ _ _ hm1 hg ▸ haxm⟩
    have h7 := h6.first fun w hw => absurd hw (ha1 w)
    rw [h4] at h7
    have h8 : C.b (r + 1) ≠ y := fun h8 => by
      rw [h8] at h1
      have := h1.2 b hb1
      omega
    have h9 : C.pm a u < C.pm a (C.b (r + 1)) := by
      refine lt_of_le_of_ne ?_ fun e => h5 (C.pm_inj _ _ _ e).symm
      by_contra h9
      push Not at h9
      exact h8 (hbest _ h1.1 h9)
    have := (hgood a htm y u _ hokay hoka h1.1 hyx h9).1
    omega
  -- from now on only `m` moves
  have hinv : ∀ n, r + 2 ≤ n → C.mt n a u ∧ C.mt n b y := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base =>
      refine ⟨hnext.1 ▸ hnext.2 ▸ C.mt_formed (r + 1), (C.step (r + 1) _ _).2 (.inr ⟨hb1, ?_, ?_⟩)⟩
      · rw [hnext.1]; exact hba
      · rw [hnext.2]; exact hyx'
    | succ n hn ih =>
      obtain ⟨h1, h2⟩ := ih
      have h3 := C.acc_formed n
      have h4 := fun w => C.blk_m n w
      have hnm : C.a n = m := by
        rcases hall (C.a n) with h5 | h5 | h5
        · exact h5
        · exfalso
          rw [h5] at h3 h4
          have h6 := hbest _ h3.1 (h4 u h1)
          rw [h6] at h3
          have := h3.2 b h2
          omega
        · exfalso
          rw [h5] at h3 h4
          have h6 := hbest' _ h3.1 (h4 y h2)
          rw [h6] at h3
          have := h3.2 a h1
          omega
      rw [hnm] at h3 h4
      have hnu : C.b n ≠ u := fun h5 => by
        rw [h5] at h3
        have := h3.2 a h1
        omega
      have hny : C.b n ≠ y := fun h5 => by
        rw [h5] at h3 h4
        have h6 := h3.2 b h2
        obtain ⟨w, hw, hwy⟩ := hstar m y
          ⟨h3.1, fun g hg => C.uniq_m _ _ _ _ hay hg ▸ h6.trans hbya⟩ (.inr hyx')
        have := C.uniq_w _ _ _ _ hw hz
        subst this
        have h7 := h.ai m u w y hokmx (C.mt_ok _ _ _ hz) h3.1 hpz hwy
        have h8 : C.Acc n m w := ⟨C.mt_ok _ _ _ hz, fun g hg => by
          exfalso
          rcases hall g with rfl | rfl | rfl
          · have := h4 w hg
            omega
          · exact hxz (C.uniq_w _ _ _ _ h1 hg)
          · exact hyz (C.uniq_w _ _ _ _ h2 hg)⟩
        have h9 := h8.first fun v hv => hwy.trans (h4 v hv)
        rw [hnm, h5] at h9
        omega
      refine ⟨(C.step n _ _).2 (.inr ⟨h1, ?_, hnu.symm⟩), (C.step n _ _).2 (.inr ⟨h2, ?_, hny.symm⟩)⟩
      · rw [hnm]; exact htm
      · rw [hnm]; exact hbm
  obtain ⟨n, hn, h1, h2⟩ := hrec (r + 2)
  have h3 := C.blk_w n a (h2.symm ▸ (hinv n hn).1)
  rw [h1, h2] at h3
  omega

/-- Theorem 6 of the written proof. -/
theorem false_of_three_men (C : Cyc A B)
    (hA : ∀ m a : A, a ≠ m → ∃ b, b ≠ m ∧ b ≠ a ∧ ∀ c, c = m ∨ c = a ∨ c = b) (h : C.Mild) : False :=
  C.normal_normal.false_of_three_men hA h.normal

end Cyc

end PriorityOrdersThatForceStableMatching
