/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module


public import PriorityOrdersThatForceStableMatching.TwoAgents
public import PriorityOrdersThatForceStableMatching.LastPair
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Prod

/-!
# Markets without refusals: core women and the last pair

Every man `g` has a set `core g` of women, one fewer than there are men, whose pairs with him come first on
the priority list. The other women are outer for him. `Cyc.Core` collects what Section 7 of the written proof
uses about these sets, together with the assumption that all pairs are acceptable. `Cyc.Core.outer` is
statement (O) there: a man who is not with a core woman turns to an outer woman only when every other man
holds one of his core women. `Cyc.Core.high` is statement (H), for men who move in the cycle. `Cyc.Core.last_pair`
is Lemma 11: if every man moves in the cycle, then among the steps that are not slides from one outer woman to
another the pair of lowest priority is formed by a man who leaves a core woman for his favourite.
-/

@[expose] public section

namespace PriorityOrdersThatForceStableMatching

namespace Cyc

variable {A B : Type} [Fintype A] {C : Cyc A B}

/-- The core women of each man, for a run without refusals. -/
structure Core (C : Cyc A B) (core : A → Finset B) : Prop where
  free : ∀ g v, C.ok g v
  card : ∀ g, (core g).card + 1 = Fintype.card A
  early : ∀ g v c, v ∉ core g → c ∈ core g → C.pr g c < C.pr g v
  worse : ∀ g v, v ∉ core g → (∀ w, C.pm g v ≤ C.pm g w) ∨ ∀ c ∈ core g, C.pm g c < C.pm g v
  incr : ∀ g u v w, w ∈ core g → C.pm g u < C.pm g v → C.pm g v < C.pm g w → C.pr g v < C.pr g w

/-- The step at time `n` is a slide: a man moves from an outer woman to an outer woman. -/
def Slide (C : Cyc A B) (core : A → Finset B) (n : ℕ) : Prop :=
  (∃ y, C.mt n (C.a n) y ∧ y ∉ core (C.a n)) ∧ C.b n ∉ core (C.a n)

variable {core : A → Finset B}

/-- Counting the holders of the core women of one man. -/
theorem Core.card_le (hC : C.Core core) {n : ℕ} {d : A} {S : Finset A}
    (h : ∀ c ∈ core d, ∃ g ∈ S, C.mt n g c) : Fintype.card A ≤ S.card + 1 := by
  classical
  rw [← hC.card d]
  have : Nonempty A := ⟨d⟩
  choose! f hf hf' using h
  exact Nat.succ_le_succ (Finset.card_le_card_of_injOn f hf fun c hc c' hc' e =>
    C.uniq_w _ _ _ _ (hf' c hc) (e ▸ hf' c' hc'))

theorem Core.outer (hC : C.Core core) {n : ℕ} (hb : C.b n ∉ core (C.a n))
    (ha : ∀ y, C.mt n (C.a n) y → y ∉ core (C.a n)) :
    (∀ c ∈ core (C.a n), ¬ C.Acc n (C.a n) c) ∧
      ∀ g, g ≠ C.a n → ∃ c ∈ core (C.a n), C.mt n g c := by
  classical
  have h1 : ∀ c ∈ core (C.a n), ¬ C.Acc n (C.a n) c := by
    intro c hc h
    have h2 := h.first fun w hw => by
      rcases hC.worse _ _ (ha w hw) with h3 | h3
      · have := C.blk_m n w hw
        have := h3 (C.b n)
        omega
      · exact h3 c hc
    have := hC.early _ _ _ hb hc
    omega
  refine ⟨h1, fun g hg => ?_⟩
  by_contra hc
  push Not at hc
  have h2 := hC.card_le (n := n) (d := C.a n) (S := (Finset.univ.erase (C.a n)).erase g) fun c hc' => by
    obtain ⟨i, hi, -⟩ := exists_better_of_not_acc (hC.free _ _) (h1 c hc') fun h => ha c h hc'
    refine ⟨i, ?_, hi⟩
    simp only [Finset.mem_erase, Finset.mem_univ, and_true]
    exact ⟨fun e => hc c hc' (e ▸ hi), fun e => ha c (e ▸ hi) hc'⟩
  rw [Finset.card_erase_of_mem (by simp [hg]), Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ] at h2
  have h3 : 1 < Fintype.card A := Fintype.one_lt_card_iff.2 ⟨_, _, hg⟩
  omega

/-- In (O), an outer woman is not held by another man. -/
theorem Core.outer_free (hC : C.Core core) {n : ℕ} (hb : C.b n ∉ core (C.a n))
    (ha : ∀ y, C.mt n (C.a n) y → y ∉ core (C.a n)) {g : A} (hg : g ≠ C.a n) {v : B}
    (hv : v ∉ core (C.a n)) : ¬ C.mt n g v := fun h => by
  obtain ⟨c, hc, h'⟩ := (hC.outer hb ha).2 g hg
  exact hv (C.uniq_w _ _ _ _ h h' ▸ hc)

theorem Core.high (hC : C.Core core) {K : ℕ}
    (hK : ∀ n, ¬ C.Slide core n → C.pr (C.a n) (C.b n) ≤ K) {n : ℕ} {g : A} {v : B}
    (hg : ∃ i, C.a i = g) (hv : C.mt n g v) (hvo : v ∉ core g) {c : B} (hc : c ∈ core g) :
    C.pr g c < K := by
  obtain ⟨i, rfl⟩ := hg
  obtain ⟨e, -, he⟩ := C.dual.exists_left i 0
  have he : C.mt e (C.a i) (C.b e) := he
  have hae : C.a e ≠ C.a i := fun h => by
    have := C.blk_m e _ (h.symm ▸ he)
    omega
  have hsingle : ∀ w, ¬ C.mt (e + 1) (C.a i) w := by
    intro w hw
    rcases (C.step e _ _).1 hw with h | h
    · exact hae h.1.symm
    · exact h.2.2 (C.uniq_w _ _ _ _ h.1 he)
  obtain ⟨n', hn', -, -, hmt⟩ := C.recur n (e + 1)
  -- the last time before `n'` at which the man was not with an outer woman
  have hlast : ∀ t, e + 1 ≤ t → (∃ w, C.mt t (C.a i) w ∧ w ∉ core (C.a i)) →
      ∃ s w, C.mt (s + 1) (C.a i) w ∧ w ∉ core (C.a i) ∧
        ¬ ∃ w, C.mt s (C.a i) w ∧ w ∉ core (C.a i) := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => rintro ⟨w, hw, -⟩; exact absurd hw (hsingle w)
    | succ t ht ih =>
      rintro ⟨w, hw, hwo⟩
      by_cases h : ∃ w, C.mt t (C.a i) w ∧ w ∉ core (C.a i)
      · exact ih h
      · exact ⟨t, w, hw, hwo, h⟩
  obtain ⟨s, w, hw, hwo, hs⟩ := hlast n' hn' ⟨v, (hmt _ _).2 hv, hvo⟩
  rcases (C.step s _ _).1 hw with h | h
  · have h1 := hK s fun h2 => hs (h.1 ▸ h2.1)
    rw [← h.1, ← h.2] at h1
    exact lt_of_lt_of_le (hC.early _ _ _ hwo hc) h1
  · exact absurd ⟨w, h.1, hwo⟩ hs

theorem Core.last_pair (hC : C.Core core) (hact : ∀ g, ∃ i, C.a i = g) :
    ∃ k z, ¬ C.Slide core k ∧
      (∀ n, ¬ C.Slide core n → C.pr (C.a n) (C.b n) ≤ C.pr (C.a k) (C.b k)) ∧
      C.mt k (C.a k) z ∧ z ∈ core (C.a k) ∧ C.Fav (C.a k) (C.b k) ∧
      C.pr (C.a k) z < C.pr (C.a k) (C.b k) := by
  classical
  -- there are steps that are not slides
  have hns : ∃ n, ¬ C.Slide core n := by
    obtain ⟨n, -, h, hh⟩ := C.dual.exists_switch 0
    have hh : C.mt n h (C.b n) := hh
    refine ⟨n, fun hs => ?_⟩
    obtain ⟨⟨y, hy, hyo⟩, hb⟩ := hs
    refine hC.outer_free hb (fun w hw => C.uniq_w _ _ _ _ hy hw ▸ hyo) (fun e => ?_) hb hh
    have := C.blk_w n h hh
    rw [e] at this
    exact lt_irrefl _ this
  obtain ⟨k, hk, hmax⟩ := C.exists_last (S := fun n => ¬ C.Slide core n)
    (fun n => by simp only [Slide, C.per_mt, C.per_a, C.per_b]) hns
  have hstar : ∀ g v, C.Acc k g v → C.pr g v < C.pr (C.a k) (C.b k) →
      ∃ w, C.mt k g w ∧ C.pm g w < C.pm g v := by
    intro g v h1 h2
    by_contra hc
    push Not at hc
    have := h1.first fun w hw => lt_of_le_of_ne (hc w hw) fun e =>
      h1.not_mt (C.pm_inj _ _ _ e ▸ hw)
    omega
  by_cases hm : ∃ z, C.mt k (C.a k) z
  · -- Part 2
    obtain ⟨z, hz⟩ := hm
    have hwz := C.blk_m k z hz
    have hzc : z ∈ core (C.a k) := by
      by_contra hzo
      have hbc : C.b k ∈ core (C.a k) := by
        by_contra hbo
        exact hk ⟨⟨z, hz, hzo⟩, hbo⟩
      have := hC.high hmax (hact _) hz hzo hbc
      omega
    have hzk : C.pr (C.a k) z < C.pr (C.a k) (C.b k) := by
      have h1 : ¬ C.mt (k + 1) (C.a k) z := fun h => by
        rw [C.uniq_w _ _ _ _ h (C.mt_formed k)] at hwz
        exact lt_irrefl _ hwz
      obtain ⟨n, hn, -, -, hmt⟩ := C.recur k (k + 1)
      obtain ⟨u, -, -, hua, hub, -⟩ := formed h1 hn ((hmt _ _).2 hz)
      have h2 := hmax u fun h => h.2 (hua ▸ hub ▸ hzc)
      rw [hua, hub] at h2
      refine lt_of_le_of_ne h2 fun e => ?_
      rw [(C.pr_inj _ _ _ _ e).2] at hwz
      exact lt_irrefl _ hwz
    refine ⟨k, z, hk, hmax, hz, hzc, fun w _ => ?_, hzk⟩
    by_contra hc
    push Not at hc
    have := hC.incr _ _ _ _ hzc hc hwz
    omega
  · -- Part 1
    exfalso
    push Not at hm
    have hi : ∀ d y, C.mt k d y → y ∈ core d ∨ ∀ w, C.pm d y ≤ C.pm d w := by
      intro d y hy
      by_contra hc
      push Not at hc
      obtain ⟨hyo, w₀, hw₀⟩ := hc
      have hdm : d ≠ C.a k := by rintro rfl; exact hm y hy
      have hw := (hC.worse d y hyo).resolve_left fun h => absurd (h w₀) (not_le.2 hw₀)
      have := hC.card_le (n := k) (d := d) (S := (Finset.univ.erase (C.a k)).erase d) fun c hc => by
        have h1 : ¬ C.Acc k d c := fun h1 => by
          obtain ⟨w, h2, h3⟩ := hstar d c h1 (hC.high hmax (hact d) hy hyo hc)
          rw [C.uniq_w _ _ _ _ h2 hy] at h3
          have := hw c hc
          omega
        have h2 : ¬ C.mt k d c := fun h => hyo (C.uniq_w _ _ _ _ hy h ▸ hc)
        obtain ⟨g, hg, -⟩ := exists_better_of_not_acc (hC.free _ _) h1 h2
        refine ⟨g, ?_, hg⟩
        simp only [Finset.mem_erase, Finset.mem_univ, and_true]
        exact ⟨fun e => h2 (e ▸ hg), fun e => hm c (e ▸ hg)⟩
      rw [Finset.card_erase_of_mem (by simp [hdm]), Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ] at this
      have h3 : 1 < Fintype.card A := Fintype.one_lt_card_iff.2 ⟨_, _, hdm⟩
      omega
    obtain ⟨s, hks, hs, hfirst⟩ := exists_first (N := k)
      (Q := fun n => C.Sw n ∨ C.b n ∉ core (C.a n))
      (by obtain ⟨n, h1, h2⟩ := C.exists_switch k; exact ⟨n, h1, .inl h2⟩)
    -- a matched man who is not at his favourite just before `s` is with a core woman
    have hcore : ∀ g y, C.mt s g y → (∃ w, C.pm g w < C.pm g y) → y ∈ core g := by
      rintro g y hy ⟨w, hw⟩
      by_cases h1 : C.mt k g y
      · exact (hi g y h1).resolve_right fun h => absurd (h w) (not_le.2 hw)
      · obtain ⟨u, h2, h3, h4, h5, -⟩ := formed h1 hks hy
        by_contra h6
        exact hfirst u h2 h3 (.inr (h4.symm ▸ h5.symm ▸ h6))
    -- claim (iii)
    have hiii : ∀ g y x, C.mt s g y → y ∈ core g → C.pm g x < C.pm g y →
        C.pr g x ≤ C.pr (C.a k) (C.b k) → ¬ C.Acc s g x := by
      intro g y x hy hyc hxy hle hacc
      have hmono : ∀ u, k ≤ u → u ≤ s → C.Acc u g x := fun u h1 h2 =>
        hacc.mono_of_no_switch h2 fun i h3 h4 h5 => hfirst i (by omega) h4 (.inl h5)
      have hlt : C.pr g x < C.pr (C.a k) (C.b k) := lt_of_le_of_ne hle fun e => by
        obtain ⟨h1, h2⟩ := C.pr_inj _ _ _ _ e
        subst h1 h2
        have h3 : k ≠ s := by rintro rfl; exact hm y hy
        exact (hmono (k + 1) (by omega) (by omega)).not_mt (C.mt_formed k)
      obtain ⟨v, hv, hvx⟩ := hstar g x (hmono k le_rfl hks) hlt
      have h1 : ¬ C.mt k g y := fun h => by
        rw [C.uniq_w _ _ _ _ hv h] at hvx
        omega
      obtain ⟨u, h2, h3, h4, h5, -⟩ := formed h1 hks hy
      have h6 := (hmono u h2 h3.le).first fun w hw =>
        absurd (.inl ⟨w, h4.symm ▸ hw⟩) (hfirst u h2 h3)
      rw [h4, h5] at h6
      have := hC.incr _ _ _ _ hyc hvx hxy
      omega
    -- (iv)
    have hnsw : ¬ C.Sw s := by
      rintro ⟨y, hy⟩
      have h1 := C.blk_m s y hy
      have h2 := hcore _ _ hy ⟨_, h1⟩
      exact hiii _ _ _ hy h2 h1 (hmax s fun ⟨⟨w, hw, hwo⟩, _⟩ => hwo (C.uniq_w _ _ _ _ hy hw ▸ h2))
        (C.acc_formed s)
    -- (v)
    have hbo := hs.resolve_left hnsw
    have hds : ∀ y, ¬ C.mt s (C.a s) y := fun y hy => hnsw ⟨y, hy⟩
    obtain ⟨hrefuse, hothers⟩ := hC.outer hbo fun y hy => absurd hy (hds y)
    have hstep : ∀ n, (∀ g, g ≠ C.a s → ∀ w, C.mt n g w ↔ C.mt s g w) →
        C.a n = C.a s ∧ ∀ h, ¬ C.mt n h (C.b n) := by
      intro n hn
      have han : C.a n = C.a s := by
        by_contra hg
        obtain ⟨y, -, hy⟩ := hothers _ hg
        have hy' := (hn _ hg _).2 hy
        have h1 := C.blk_m n y hy'
        have h2 := hcore _ _ hy ⟨_, h1⟩
        refine hiii _ _ _ hy h2 h1
          (hmax n fun ⟨⟨w, hw, hwo⟩, _⟩ => hwo (C.uniq_w _ _ _ _ hy' hw ▸ h2)) ⟨C.blk_ok n, ?_⟩
        intro h hh
        have h3 : h ≠ C.a s := fun e => hds _ (e ▸ hh)
        exact C.blk_w n h ((hn _ h3 _).2 hh)
      refine ⟨han, fun h hh => ?_⟩
      have h1 := C.blk_w n h hh
      have h2 : h ≠ C.a s := fun e => by rw [han, e] at h1; exact lt_irrefl _ h1
      have h3 := (hn _ h2 _).1 hh
      obtain ⟨c, hc, h4⟩ := hothers h h2
      rw [← C.uniq_w _ _ _ _ h3 h4] at hc
      exact hrefuse _ hc ⟨hC.free _ _, fun i hi => by
        rw [C.uniq_m _ _ _ _ hi h3, ← han]
        exact h1⟩
    have hall : ∀ n, s ≤ n → ∀ g, g ≠ C.a s → ∀ w, C.mt n g w ↔ C.mt s g w := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => exact fun _ _ _ => Iff.rfl
      | succ n _ ih =>
        obtain ⟨h1, h2⟩ := hstep n ih
        intro g hg w
        rw [← ih g hg w, C.step]
        constructor
        · rintro (h | h)
          · exact absurd (h.1.trans h1) hg
          · exact h.1
        · exact fun h => .inr ⟨h, h1.symm ▸ hg, fun e => h2 g (e ▸ h)⟩
    obtain ⟨n, hn, h, hh⟩ := C.dual.exists_switch s
    exact (hstep n (hall n hn)).2 h hh

/-- Theorem 13 of the written proof for a run in which every man moves, in terms of core women. -/
theorem Core.false_of_incr (hC : C.Core core) (hact : ∀ g, ∃ i, C.a i = g)
    (h : ∀ g v w, w ∈ core g → C.pm g v < C.pm g w → C.pr g v < C.pr g w) : False := by
  obtain ⟨k, z, -, -, hz, hzc, -, hlt⟩ := hC.last_pair hact
  have := h _ _ _ hzc (C.blk_m k z hz)
  omega

end Cyc

end PriorityOrdersThatForceStableMatching
