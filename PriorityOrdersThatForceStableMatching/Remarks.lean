/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module


public import PriorityOrdersThatForceStableMatching.Classification

/-!
# Remarks of the written proof

Facts that explain the classification and that the theorems do not depend on.

* `tail_step`: Observation 24. Without refusals, if the list has the pairs of a man with his `p - 1` best women
  before his other pairs and he turns to a woman outside these `p - 1`, then she was single, nobody else
  moves, and afterwards every man is matched.
* `short_market_size`: the remark after Lemma 23. A market in which every man has the short type `012`, `102` or
  `10` needs at least four men and at least four women for a cycle.
* `valid_sets_1302`: part of the remark after Lemma 21. On a valid set of three letters the word `1302` has the
  pattern `102` or `120`, and the words `0123` and `0132` have the pattern `012`. Which sets are valid for `1302`
  is not stated.
-/

@[expose] public section

namespace PriorityOrdersThatForceStableMatching

variable {p q : ℕ} {M : Market p q} {P : Priority p q}

/-- Observation 24. There are no refusals, and the list `P` has the pairs of the man `m` with his `p - 1` best
women before his other pairs. If a step from `μ` forms the pair `(m, w)`, which is not matched in `μ`, and `w` is not one of these `p - 1` women, then `w` was single, every other man keeps his situation,
and after the step every man is matched. -/
theorem tail_step (hM : Complete M) {m : Fin p}
    (hP : ∀ v w, (M.mrank m v).val < p - 1 → p - 1 ≤ (M.mrank m w).val → P (m, v) < P (m, w))
    {μ ν : Fin p → Option (Fin q)} (hs : Step M P μ ν) {w : Fin q}
    (hν : ν m = some w) (hne : μ m ≠ some w) (hw : p - 1 ≤ (M.mrank m w).val) :
    (∀ k, μ k ≠ some w) ∧ (∀ k, k ≠ m → ν k = μ k) ∧ ∀ k, ∃ v, ν k = some v := by
  classical
  obtain ⟨m', w', hb, hf, rfl⟩ := hs
  dsimp only at hν
  split_ifs at hν with h1 h2
  · subst h1
    obtain rfl := Option.some.inj hν
    -- the holder of each of the best women
    have h3 : ∀ v, (M.mrank m v).val < p - 1 → ∃ k, k ≠ m ∧ μ k = some v := by
      intro v hv
      have h4 : ∀ u, μ m = some u → M.mrank m v < M.mrank m u := fun u hu =>
        lt_trans (Fin.lt_def.2 (by omega)) (hb.2.1 u hu)
      by_contra hc
      push Not at hc
      refine absurd (hf m v ⟨hM m v, h4, fun k hk => ?_⟩) (not_le.2 (hP v w' hv hw))
      by_cases hkm : k = m
      · subst hkm
        exact absurd (h4 v hk) (lt_irrefl _)
      · exact absurd hk (hc k hkm)
    have : Nonempty (Fin p) := ⟨m⟩
    choose! k hk using h3
    let g : Fin (p - 1) → Fin p := fun r => k ((M.mrank m).symm ⟨r.val, by omega⟩)
    have hg : ∀ r, g r ≠ m ∧ μ (g r) = some ((M.mrank m).symm ⟨r.val, by omega⟩) := fun r =>
      hk _ (by simp)
    have hginj : Function.Injective g := by
      intro r r' h
      have h4 := (hg r).2
      rw [h, (hg r').2] at h4
      have h5 := (M.mrank m).symm.injective (Option.some.inj h4)
      exact Fin.ext (Fin.mk.inj_iff.1 h5).symm
    have himg : Finset.univ.image g = Finset.univ.erase m := by
      refine Finset.eq_of_subset_of_card_le (fun x hx => ?_) ?_
      · obtain ⟨r, -, rfl⟩ := Finset.mem_image.1 hx
        exact Finset.mem_erase.2 ⟨(hg r).1, Finset.mem_univ _⟩
      · rw [Finset.card_image_of_injective _ hginj]
        simp
    have hall : ∀ x, x ≠ m → ∃ v, μ x = some v ∧ v ≠ w' := by
      intro x hx
      have h4 : x ∈ Finset.univ.image g := by
        rw [himg]
        exact Finset.mem_erase.2 ⟨hx, Finset.mem_univ _⟩
      obtain ⟨r, -, rfl⟩ := Finset.mem_image.1 h4
      refine ⟨_, (hg r).2, fun h5 => ?_⟩
      rw [← h5] at hw
      simp only [Equiv.apply_symm_apply] at hw
      omega
    have hsingle : ∀ x, μ x ≠ some w' := by
      intro x hx
      by_cases hxm : x = m
      · exact hne (hxm ▸ hx)
      · obtain ⟨v, hv, hvw⟩ := hall x hxm
        rw [hv] at hx
        exact hvw (Option.some.inj hx)
    refine ⟨hsingle, fun x hx => ?_, fun x => ?_⟩
    · dsimp only
      rw [ite_eq_right hx, ite_eq_right (hsingle x)]
    · by_cases hxm : x = m
      · exact ⟨w', by simp [hxm]⟩
      · obtain ⟨v, hv, -⟩ := hall x hxm
        exact ⟨v, by dsimp only; rw [ite_eq_right hxm, ite_eq_right (hsingle x), hv]⟩
  · exact absurd hν hne

/-- The remark after Lemma 23. If every man has the short type `012`, `102` or `10` and there are at most three
men or at most three women, every run from every matching settles. -/
theorem short_market_size (h : p ≤ 3 ∨ q ≤ 3)
    (hw : ∀ m, HasWord M P m ⟨3, word3 0⟩ ∨ HasWord M P m ⟨3, word3 2⟩ ∨ HasWord M P m ⟨2, word10⟩)
    {μ₀ : Fin p → Option (Fin q)} (hμ₀ : IsMatching M μ₀) : Settles M P μ₀ := by
  rcases Nat.lt_or_ge (min p q) 3 with h1 | h1
  · exact settles_of_min_le_two (by omega) hμ₀
  refine settles_of_mild (by omega) hμ₀ fun C hpm hpr hok => .inl fun g u v w hu hv hw' huv hvw => ?_
  rw [hpm, hpm] at huv hvw
  rw [hpr, hpr, hpr]
  have key : ∀ s : Equiv.Perm (Fin 3), (∀ i j k, s i < s j → s j < s k → j < k ∧ i < k) →
      HasWord M P g ⟨3, s⟩ → P (g, v) < P (g, w) ∧ P (g, u) < P (g, w) := by
    rintro s hs ⟨f, hf, hfP, hfr⟩
    obtain ⟨i, rfl⟩ := (hf u).1 ((hok _ _).1 hu)
    obtain ⟨j, rfl⟩ := (hf v).1 ((hok _ _).1 hv)
    obtain ⟨k, rfl⟩ := (hf w).1 ((hok _ _).1 hw')
    obtain ⟨h2, h3⟩ := hs i j k ((hfr i j).2 huv) ((hfr j k).2 hvw)
    exact ⟨hfP h2, hfP h3⟩
  rcases hw g with h2 | h2 | h2
  · exact key _ (by decide +kernel) h2
  · exact key _ (by decide +kernel) h2
  · rcases h2.short le_rfl ((hok _ _).1 hu) ((hok _ _).1 hv) ((hok _ _).1 hw') with rfl | rfl | rfl
    · exact absurd huv (lt_irrefl _)
    · exact absurd (lt_trans huv hvw) (lt_irrefl _)
    · exact absurd hvw (lt_irrefl _)

instance {k q : ℕ} (s : Equiv.Perm (Fin q)) (e : Fin k ↪o Fin q) : Decidable (IsValid s e) :=
  inferInstanceAs (Decidable (∀ _ : Fin q, _))

instance {k q : ℕ} (s : Equiv.Perm (Fin q)) (t : Equiv.Perm (Fin k)) (e : Fin k ↪o Fin q) :
    Decidable (IsPattern s t e) :=
  inferInstanceAs (Decidable (∀ _ _ : Fin k, _))

/-- Part of the remark after Lemma 21. The sets of three letters of a word of length `4` are given by the missing
letter `r`. For the word `1302` the pattern on a valid set is `102` or `120`, and for the words `0123` and
`0132` it is `012`. The theorem does not say which sets are valid for `1302`, or which of the two patterns
belongs to which set. -/
theorem valid_sets_1302 (r : Fin 4) (t : Equiv.Perm (Fin 3)) :
    (IsValid (⟨![1, 3, 0, 2], ![2, 0, 3, 1], by decide, by decide⟩ : Equiv.Perm (Fin 4)) r.succAboveOrderEmb →
      IsPattern ⟨![1, 3, 0, 2], ![2, 0, 3, 1], by decide, by decide⟩ t r.succAboveOrderEmb →
        t = word3 2 ∨ t = word3 3) ∧
    (IsValid (⟨![0, 1, 2, 3], ![0, 1, 2, 3], by decide, by decide⟩ : Equiv.Perm (Fin 4)) r.succAboveOrderEmb →
      IsPattern ⟨![0, 1, 2, 3], ![0, 1, 2, 3], by decide, by decide⟩ t r.succAboveOrderEmb → t = word3 0) ∧
    (IsValid (⟨![0, 1, 3, 2], ![0, 1, 3, 2], by decide, by decide⟩ : Equiv.Perm (Fin 4)) r.succAboveOrderEmb →
      IsPattern ⟨![0, 1, 3, 2], ![0, 1, 3, 2], by decide, by decide⟩ t r.succAboveOrderEmb → t = word3 0) := by
  revert r t
  decide +kernel

end PriorityOrdersThatForceStableMatching
