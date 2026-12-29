/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module


public import PriorityOrdersThatForceStableMatching.Dynamics
public import PriorityOrdersThatForceStableMatching.MoreWomen
public import PriorityOrdersThatForceStableMatching.ThreeWomen
public import PriorityOrdersThatForceStableMatching.ShortLists
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Tactic.IntervalCases

/-!
# Sufficiency

The conditions of Theorems I, II and III on words are translated into the conditions `Cyc.Id`, `Cyc.AI`,
`Cyc.Good`, `Cyc.Mild` and `Cyc.Core` on periodic runs, and the results on periodic runs give that every run
settles from every matching. The file also has two sufficient conditions for a single market,
`preference_order_settles` and `common_ranking_settles`.
-/

@[expose] public section

namespace PriorityOrdersThatForceStableMatching

variable {p q : ℕ} {M : Market p q} {P : Priority p q}

/-- The order of the pairs of one man on the list is the order of the letters in his word. -/
theorem HasType.lt_iff {σ : Fin p → Equiv.Perm (Fin q)} (h : HasType M P σ) (m : Fin p) (v w : Fin q) :
    P (m, v) < P (m, w) ↔ (σ m).symm (M.mrank m v) < (σ m).symm (M.mrank m w) := by
  have := (h m).lt_iff_lt (a := (σ m).symm (M.mrank m v)) (b := (σ m).symm (M.mrank m w))
  simpa using this

theorem AlmostIncreasing.symm_lt {s : Equiv.Perm (Fin q)} (h : AlmostIncreasing s) {x y : Fin q}
    (hx : x.val ≠ 0) (hxy : x < y) : s.symm x < s.symm y := by
  by_contra hc
  rcases lt_or_eq_of_le (not_lt.1 hc) with h1 | h1
  · have := h _ _ h1 (by simp; omega) (by simpa using hx)
    simp only [Equiv.apply_symm_apply] at this
    exact absurd hxy (not_lt.2 this.le)
  · exact absurd (s.symm.injective h1) hxy.ne'

/-- If the priority list has the acceptable pairs of each man in his own preference order, every run from
every matching settles, with or without refusals. -/
theorem acceptable_order_settles (p q : ℕ) (M : Market p q) (P : Priority p q)
    (h : ∀ m w w', M.ok m w → M.ok m w' → M.mrank m w < M.mrank m w' → P (m, w) < P (m, w'))
    (μ₀ : Fin p → Option (Fin q)) (hμ₀ : IsMatching M μ₀) : Settles M P μ₀ := by
  refine settles_of_no_cyc hμ₀ fun C h1 _ h3 h4 => C.false_of_id fun g v w hv hw hlt => ?_
  rw [h1, h1] at hlt
  rw [h3, h3]
  exact h g v w ((h4 _ _).1 hv) ((h4 _ _).1 hw) hlt

/-- If all women rank the men in the same way, every run from every matching settles, whatever the priority
list is, with or without refusals. So a profile outside the classification does not make every market
cycle. -/
theorem common_ranking_settles (p q : ℕ) (M : Market p q) (P : Priority p q)
    (h : ∀ w w', M.wrank w = M.wrank w') (μ₀ : Fin p → Option (Fin q)) (hμ₀ : IsMatching M μ₀) :
    Settles M P μ₀ :=
  settles_of_no_cyc hμ₀ fun C _ h2 _ _ => C.false_of_common_ranking fun v w g => by
    rw [h2, h2, h v w]

theorem settles_of_min_le_two (hpq : min p q ≤ 2) {μ₀ : Fin p → Option (Fin q)}
    (hμ₀ : IsMatching M μ₀) : Settles M P μ₀ := by
  have key : ∀ n, n ≤ 2 → ∀ x : Fin n, ∃ x y : Fin n, ∀ v, v = x ∨ v = y := by
    intro n hn x
    interval_cases n
    · exact x.elim0
    · exact ⟨0, 0, by decide⟩
    · exact ⟨0, 1, by decide⟩
  refine settles_of_no_cyc hμ₀ fun C _ _ _ _ => ?_
  rcases min_le_iff.1 hpq with h | h
  · obtain ⟨x, y, hxy⟩ := key p h (C.a 0)
    exact C.false_of_two_men hxy
  · obtain ⟨x, y, hxy⟩ := key q h (C.b 0)
    exact C.false_of_two_women hxy

/-- Theorem 9 of the written proof, for markets. -/
theorem settles_of_short
    (h : ∀ m u v w, M.ok m u → M.ok m v → M.ok m w → u = v ∨ u = w ∨ v = w)
    {μ₀ : Fin p → Option (Fin q)} (hμ₀ : IsMatching M μ₀) : Settles M P μ₀ :=
  settles_of_no_cyc hμ₀ fun C _ _ _ h4 => C.false_of_short fun g u v w hu hv hw =>
    h g u v w ((h4 _ _).1 hu) ((h4 _ _).1 hv) ((h4 _ _).1 hw)

/-- Theorems 6 and 8 together, for the acceptable pairs of a market. -/
theorem settles_of_mild (hpq : min p q = 3) {μ₀ : Fin p → Option (Fin q)} (hμ₀ : IsMatching M μ₀)
    (h : ∀ C : Cyc (Fin p) (Fin q), (∀ m w, C.pm m w = (M.mrank m w).val) →
      (∀ m w, C.pr m w = (P (m, w)).val) → (∀ m w, C.ok m w ↔ M.ok m w) → C.Mild) :
    Settles M P μ₀ := by
  refine settles_of_no_cyc hμ₀ fun C h1 _ h3 h4 => ?_
  have hmild := h C h1 h3 h4
  rcases min_choice p q with h5 | h5
  · obtain rfl : p = 3 := by omega
    exact C.false_of_three_men (by decide) hmild
  · obtain rfl : q = 3 := by omega
    exact C.false_of_three_women (by decide) hmild

/-- Condition 3 of Theorem II for three agents on the short side, as a condition on periodic runs. -/
theorem mild_of_words {σ : Fin p → Equiv.Perm (Fin q)} (hσ : HasType M P σ)
    (hAI : ∀ m, AlmostIncreasing (σ m)) (hd : (∀ m, DelayLeOne (σ m)) ∨ ∃! m, DelayPos (σ m))
    (C : Cyc (Fin p) (Fin q)) (h1 : ∀ m w, C.pm m w = (M.mrank m w).val)
    (h3 : ∀ m w, C.pr m w = (P (m, w)).val) : C.Mild := by
  have hai : ∀ g u v w, C.pm g u < C.pm g v → C.pm g v < C.pm g w → C.pr g v < C.pr g w := by
    intro g u v w huv hvw
    rw [h1, h1] at huv hvw
    rw [h3, h3]
    exact (hσ.lt_iff g v w).2 ((hAI g).symm_lt (by omega) hvw)
  rcases hd with hd | ⟨m, -, hm⟩
  · refine .inl fun g u v w _ _ _ huv hvw => ⟨hai g u v w huv hvw, ?_⟩
    rw [h1, h1] at huv hvw
    rw [h3, h3]
    refine (hσ.lt_iff g u w).2 ?_
    by_cases hu : (M.mrank g u).val = 0
    · by_contra hc
      have h4 := hd g ((σ g).symm (M.mrank g u)) (by simpa using hu)
      have h5 := (hAI g).symm_lt (x := M.mrank g v) (y := M.mrank g w) (by omega) hvw
      have h6 : (σ g).symm (M.mrank g w) ≠ (σ g).symm (M.mrank g u) := fun e => by
        have := (σ g).symm.injective e
        rw [this] at hvw
        omega
      have h7 := lt_of_le_of_ne (not_lt.1 hc) h6
      omega
    · exact (hAI g).symm_lt hu (by omega)
  · refine .inr ⟨m, fun u v w _ _ _ huv hvw => hai m u v w huv hvw, fun g hg v w _ _ hvw => ?_⟩
    rw [h1, h1] at hvw
    rw [h3, h3]
    refine (hσ.lt_iff g v w).2 ?_
    by_cases hv : (M.mrank g v).val = 0
    · by_contra hc
      have h6 : (σ g).symm (M.mrank g w) ≠ (σ g).symm (M.mrank g v) := fun e => by
        have := (σ g).symm.injective e
        rw [this] at hvw
        omega
      have h7 := lt_of_le_of_ne (not_lt.1 hc) h6
      exact hg (hm g ⟨(σ g).symm (M.mrank g v), by simpa using hv, by omega⟩)
    · exact (hAI g).symm_lt hv hvw

/-- Sufficiency in Theorem II, (B'). -/
theorem settlesFromEvery_of_words (hpq : min p q = 3) {σ : Fin p → Equiv.Perm (Fin q)}
    (hAI : ∀ m, AlmostIncreasing (σ m)) (hd : (∀ m, DelayLeOne (σ m)) ∨ ∃! m, DelayPos (σ m)) :
    SettlesFromEvery (fun _ => True) σ := fun _ _ _ hσ _ hμ₀ =>
  settles_of_mild hpq hμ₀ fun C h1 h3 _ => mild_of_words hσ hAI hd C h1 h3

/-- Sufficiency in Theorem II, (A'). -/
theorem settlesFromEvery_one {σ : Fin p → Equiv.Perm (Fin q)} (h : ∀ m, σ m = 1) :
    SettlesFromEvery (fun _ => True) σ := fun M P _ hσ μ₀ hμ₀ =>
  acceptable_order_settles p q M P (fun m w w' _ _ hlt => (hσ.lt_iff m w w').2 (by
    rw [h m]
    exact hlt)) μ₀ hμ₀

theorem card_filter_rank_lt (s : Equiv.Perm (Fin q)) (v : Fin q) :
    (Finset.univ.filter fun u => (s u).val < (s v).val).card = (s v).val := by
  classical
  rw [← Finset.card_image_of_injective _ s.injective]
  have : (Finset.univ.filter fun u => (s u).val < (s v).val).image s = Finset.Iio (s v) := by
    ext i
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio]
    refine ⟨?_, fun h => ⟨s.symm i, by simpa using h, by simp⟩⟩
    rintro ⟨u, hu, rfl⟩
    exact hu
  rw [this, Fin.card_Iio]

/-- A word that begins with `0, …, h - 1` lists each of these letters before every larger letter. -/
theorem symm_lt_of_prefix {s : Equiv.Perm (Fin q)} {h : ℕ} (hs : ∀ i, i.val < h → (s i).val = i.val)
    {x y : Fin q} (hx : x.val < h) (hxy : x < y) : s.symm x < s.symm y := by
  have h1 : s x = x := Fin.ext (hs x hx)
  have h2 : s.symm x = x := by rw [Equiv.symm_apply_eq, h1]
  rw [h2]
  by_contra hc
  have h3 := hs (s.symm y) (lt_of_le_of_lt (not_lt.1 hc) hx)
  rw [Equiv.apply_symm_apply] at h3
  have h4 : y = s.symm y := Fin.ext h3
  rw [← h4] at hc
  exact hc hxy

/-- Sufficiency in Theorem I, (A), for `p ≤ q`; the bound `4` is not needed. -/
theorem settlesFromEvery_of_prefix (hpq : p ≤ q) {σ : Fin p → Equiv.Perm (Fin q)}
    (h : ∀ m i, i.val < min (p - 1) q → (σ m i).val = i.val) : SettlesFromEvery Complete σ := by
  intro M P hM hσ μ₀ hμ₀
  refine settles_of_no_cyc hμ₀ fun C h1 _ h3 h4 => ?_
  refine C.false_of_top (fun g v => (h4 g v).2 (hM g v)) (by simpa using hpq) fun g v w hvw hcard => ?_
  rw [h1, h1] at hvw
  rw [h3, h3]
  simp only [h1, card_filter_rank_lt, Fintype.card_fin] at hcard
  exact (hσ.lt_iff g v w).2 (symm_lt_of_prefix (h g) (by omega) hvw)

/-- Sufficiency in Theorem I, (B), for three men. -/
theorem settlesFromEvery_of_heads (hq : 3 ≤ q) {σ : Fin 3 → Equiv.Perm (Fin q)}
    (h : (∀ m, Head (σ m) 0 1 ∨ Head (σ m) 1 0) ∨
      ∃ m, Head (σ m) 1 2 ∧ ∀ m', m' ≠ m → Head (σ m') 0 1) : SettlesFromEvery Complete σ := by
  classical
  intro M P hM hσ μ₀ hμ₀
  refine settles_of_no_cyc hμ₀ fun C h1 _ h3 h4 => ?_
  let i0 : Fin q := ⟨0, by omega⟩
  let i1 : Fin q := ⟨1, by omega⟩
  have hi : i0 ≠ i1 := by simp [i0, i1]
  -- the core women are the first two on the list
  let core : Fin 3 → Finset (Fin q) := fun g =>
    {(M.mrank g).symm (σ g i0), (M.mrank g).symm (σ g i1)}
  have hhead : ∀ g a b, Head (σ g) a b → (σ g i0).val = a ∧ (σ g i1).val = b := fun g a b hg =>
    ⟨(hg i0).1 rfl, (hg i1).2 rfl⟩
  have hmem : ∀ g v, v ∈ core g ↔ M.mrank g v = σ g i0 ∨ M.mrank g v = σ g i1 := by
    intro g v
    simp only [core, Finset.mem_insert, Finset.mem_singleton, Equiv.eq_symm_apply]
  have hgood : ∀ g, ∃ a b, (σ g i0).val = a ∧ (σ g i1).val = b ∧
      (a = 0 ∧ b = 1 ∨ a = 1 ∧ b = 0 ∨ a = 1 ∧ b = 2) := by
    intro g
    refine ⟨_, _, rfl, rfl, ?_⟩
    rcases h with h | ⟨m, hm, h⟩
    · rcases h g with h | h
      · exact .inl (hhead g _ _ h)
      · exact .inr (.inl (hhead g _ _ h))
    · by_cases hg : g = m
      · subst hg
        exact .inr (.inr (hhead g _ _ hm))
      · exact .inl (hhead g _ _ (h g hg))
  have hpos : ∀ g v, ((σ g).symm (M.mrank g v) = i0 ↔ M.mrank g v = σ g i0) ∧
      ((σ g).symm (M.mrank g v) = i1 ↔ M.mrank g v = σ g i1) := fun g v =>
    ⟨Equiv.symm_apply_eq _, Equiv.symm_apply_eq _⟩
  have hval : ∀ i : Fin q, i ≠ i0 → i ≠ i1 → 2 ≤ i.val := by
    intro i hi0 hi1
    have h5 : i.val ≠ 0 := fun h => hi0 (Fin.ext h)
    have h6 : i.val ≠ 1 := fun h => hi1 (Fin.ext h)
    omega
  have hcore : C.Core core := by
    refine ⟨fun g v => (h4 g v).2 (hM g v), fun g => ?_, fun g v c hv hc => ?_, fun g v hv => ?_,
      fun g u v w hw huv hvw => ?_⟩
    · rw [Finset.card_pair fun e => hi ((σ g).injective ((M.mrank g).symm.injective e)), Fintype.card_fin]
    · rw [h3, h3]
      refine (hσ.lt_iff g c v).2 ?_
      rw [hmem] at hv hc
      push Not at hv
      have h5 := hval ((σ g).symm (M.mrank g v)) (fun e => hv.1 ((hpos g v).1.1 e))
        fun e => hv.2 ((hpos g v).2.1 e)
      rcases hc with hc | hc
      · rw [(hpos g c).1.2 hc]
        exact Fin.lt_def.2 (by change 0 < _; omega)
      · rw [(hpos g c).2.2 hc]
        exact Fin.lt_def.2 (by change 1 < _; omega)
    · rw [hmem] at hv
      push Not at hv
      obtain ⟨a, b, ha, hb, hab⟩ := hgood g
      have h5 : (M.mrank g v).val ≠ a := fun e => hv.1 (Fin.ext (e.trans ha.symm))
      have h6 : (M.mrank g v).val ≠ b := fun e => hv.2 (Fin.ext (e.trans hb.symm))
      by_cases h7 : (M.mrank g v).val = 0
      · exact .inl fun w => by rw [h1, h1, h7]; exact Nat.zero_le _
      · refine .inr fun c hc => ?_
        rw [hmem] at hc
        rw [h1, h1]
        rcases hc with hc | hc <;> rw [hc] <;> omega
    · rw [h1, h1] at huv hvw
      rw [h3, h3]
      refine (hσ.lt_iff g v w).2 ?_
      rw [hmem] at hw
      obtain ⟨a, b, ha, hb, hab⟩ := hgood g
      have h5 : M.mrank g w = σ g i1 ∧ M.mrank g v = σ g i0 := by
        rcases hw with hw | hw
        · rw [hw] at hvw; omega
        · refine ⟨hw, Fin.ext ?_⟩
          rw [hw] at hvw
          omega
      rw [(hpos g w).2.2 h5.1, (hpos g v).1.2 h5.2]
      exact Fin.lt_def.2 (by change 0 < 1; omega)
  refine C.false_of_three_core hcore (Fintype.card_fin 3) fun m x z hx hz hzx g hg c hc v hv => ?_
  -- the man `m` has a head other than `01`
  have hm01 : ¬ Head (σ m) 0 1 := by
    intro hm
    obtain ⟨ha, hb⟩ := hhead m _ _ hm
    have h5 : (M.mrank m x).val = 0 := by
      have := hx ((M.mrank m).symm i0) ((h4 _ _).2 (hM _ _))
      rw [h1, h1, Equiv.apply_symm_apply] at this
      exact Nat.le_zero.1 this
    have h6 : M.mrank m x = σ m i0 := Fin.ext (h5.trans ha.symm)
    rw [h3, h3] at hzx
    have h7 := (hσ.lt_iff m z x).1 hzx
    rw [(hpos m x).1.2 h6] at h7
    exact absurd h7 (by simp [i0, Fin.lt_def])
  have hg2 : Head (σ g) 0 1 ∨ Head (σ g) 1 0 := by
    rcases h with h | ⟨m', hm', h⟩
    · exact h g
    · have : m = m' := by
        by_contra hne
        exact hm01 (h m hne)
      exact .inl (h g (this ▸ hg))
  rw [hmem] at hc hv
  push Not at hv
  have h5 : (M.mrank g v).val ≠ (σ g i0).val := fun e => hv.1 (Fin.ext e)
  have h6 : (M.mrank g v).val ≠ (σ g i1).val := fun e => hv.2 (Fin.ext e)
  rw [h1, h1]
  rcases hg2 with hg2 | hg2 <;> obtain ⟨ha, hb⟩ := hhead g _ _ hg2 <;>
    rcases hc with hc | hc <;> rw [hc] <;> omega

/-! ### Short types -/

/-- In a man's short type, an identity means that his acceptable women are listed in preference order. -/
theorem HasWord.lt_of_one {m : Fin p} {s : Σ L : ℕ, Equiv.Perm (Fin L)} (h : HasWord M P m s)
    (hs : s.2 = 1) {v w : Fin q} (hv : M.ok m v) (hw : M.ok m w) (hvw : M.mrank m v < M.mrank m w) :
    P (m, v) < P (m, w) := by
  obtain ⟨f, hf, hP, hr⟩ := h
  obtain ⟨i, rfl⟩ := (hf v).1 hv
  obtain ⟨j, rfl⟩ := (hf w).1 hw
  have := (hr i j).2 hvw
  rw [hs] at this
  exact hP this

theorem HasWord.short {m : Fin p} {s : Σ L : ℕ, Equiv.Perm (Fin L)} (h : HasWord M P m s)
    (hs : s.1 ≤ 2) {u v w : Fin q} (hu : M.ok m u) (hv : M.ok m v) (hw : M.ok m w) :
    u = v ∨ u = w ∨ v = w := by
  obtain ⟨f, hf, -, -⟩ := h
  obtain ⟨i, rfl⟩ := (hf u).1 hu
  obtain ⟨j, rfl⟩ := (hf v).1 hv
  obtain ⟨k, rfl⟩ := (hf w).1 hw
  have h1 : i = j ∨ i = k ∨ j = k := by
    simp only [Fin.ext_iff]
    omega
  rcases h1 with rfl | rfl | rfl <;> simp

/-- Sufficiency in Theorem III. -/
theorem settles_of_isWordMarket {S : Set (Σ L : ℕ, Equiv.Perm (Fin L))}
    (hS : (∀ s ∈ S, s.2 = 1) ∨ ∀ s ∈ S, s.1 ≤ 2) (h : IsWordMarket S M P)
    {μ₀ : Fin p → Option (Fin q)} (hμ₀ : IsMatching M μ₀) : Settles M P μ₀ := by
  rcases hS with hS | hS
  · refine acceptable_order_settles p q M P (fun m w w' hw hw' hlt => ?_) μ₀ hμ₀
    obtain ⟨s, hs, hsw⟩ := h m ⟨w, hw⟩
    exact hsw.lt_of_one (hS s hs) hw hw' hlt
  · refine settles_of_short (fun m u v w hu hv hw => ?_) hμ₀
    obtain ⟨s, hs, hsw⟩ := h m ⟨u, hu⟩
    exact hsw.short (hS s hs) hu hv hw

/-- If the priority list has all pairs of each man in his own preference order, every run from
every matching settles, with or without refusals. -/
theorem preference_order_settles (p q : ℕ) (M : Market p q) (P : Priority p q)
    (h : HasType M P (fun _ => 1))
    (μ₀ : Fin p → Option (Fin q)) (hμ₀ : IsMatching M μ₀) : Settles M P μ₀ :=
  settlesFromEvery_one (σ := fun _ : Fin p => (1 : Equiv.Perm (Fin q))) (fun _ => rfl) M P trivial h μ₀ hμ₀

end PriorityOrdersThatForceStableMatching
