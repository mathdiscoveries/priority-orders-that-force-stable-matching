/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module


public import PriorityOrdersThatForceStableMatching.Reductions
public import Mathlib.Tactic.FinCases
public import PriorityOrdersThatForceStableMatching.Cert33A
public import PriorityOrdersThatForceStableMatching.Cert33B
public import PriorityOrdersThatForceStableMatching.Cert33C

/-!
# Patterns, and all profiles for three men and three women

Every set of letters has a pattern (`exists_pattern`). `not_settles_33` is Lemma 19 of the written proof for
all unlisted profiles, not only up to a permutation of the men. A profile for `(3, 3)` is unlisted exactly
when some word lists `2` before `1`, or one word lists `2` before `0` and another one lists `1` before `0`.
`not_settles_of_three` and `not_settles_of_three_refusals` pass this on to any numbers `p, q ≥ 3`.
-/

@[expose] public section

namespace PriorityOrdersThatForceStableMatching

theorem exists_pattern {k q : ℕ} (s : Equiv.Perm (Fin q)) (e : Fin k ↪o Fin q) :
    ∃ t : Equiv.Perm (Fin k), IsPattern s t e := by
  classical
  have hk : Function.Injective fun a => s.symm (e a) := s.symm.injective.comp e.injective
  let f := Equiv.ofInjective _ hk
  let _ : Fintype (Set.range fun a => s.symm (e a)) := Fintype.ofEquiv _ f
  let o := Fintype.orderIsoFinOfCardEq (Set.range fun a => s.symm (e a)) (k := k) (by
    rw [← Fintype.card_congr f]
    simp)
  refine ⟨(f.trans o.symm.toEquiv).symm, fun a b => ?_⟩
  exact o.symm.lt_iff_lt (x := f a) (y := f b)

/-- Two prescribed men are the first two of three. -/
theorem exists_three {p : ℕ} (hp : 3 ≤ p) {m m' : Fin p} (h : m ≠ m') :
    ∃ i : Fin 3 → Fin p, Function.Injective i ∧ i 0 = m ∧ i 1 = m' := by
  have h1 : Function.Injective ![Fin.castLE hp 0, Fin.castLE hp 1] := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [Fin.ext_iff]
  have h2 : Function.Injective ![m, m'] := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all
  obtain ⟨π, hπ⟩ := exists_perm_extend h1 h2
  exact ⟨fun g => π (Fin.castLE hp g), π.injective.comp (Fin.castLE_injective hp), hπ 0, hπ 1⟩

/-- Permuting the men does not matter. -/
theorem not_settles_perm {p q : ℕ} {σ τ : Fin p → Equiv.Perm (Fin q)} {i : Fin p → Fin p}
    (hi : Function.Injective i) (h : ∀ g, σ (i g) = τ g) (hτ : ¬ SettlesFromEmpty Complete τ) :
    ¬ SettlesFromEmpty Complete σ :=
  restrict_complete le_rfl hi (fun _ => (OrderIso.refl _).toOrderEmbedding)
    (fun g a b => by simp [h g]) (fun _ c hc => absurd rfl (hc c)) hτ

/-- The rows of the table of Lemma 19, by the numbers of the words. -/
def rows33 : List (Fin 6 × Fin 6 × Fin 6) :=
  [(0, 0, 1), (0, 0, 4), (0, 0, 5), (0, 1, 1), (0, 1, 2), (0, 1, 3), (0, 1, 4), (0, 1, 5), (0, 2, 3),
   (0, 2, 4), (0, 2, 5), (0, 3, 3), (0, 3, 4), (0, 3, 5), (0, 4, 4), (0, 4, 5), (0, 5, 5), (1, 1, 1),
   (1, 1, 2), (1, 1, 3), (1, 1, 4), (1, 1, 5), (1, 2, 2), (1, 2, 3), (1, 2, 4), (1, 2, 5), (1, 3, 3),
   (1, 3, 4), (1, 3, 5), (1, 4, 4), (1, 4, 5), (1, 5, 5), (2, 2, 3), (2, 2, 4), (2, 2, 5), (2, 3, 3),
   (2, 3, 4), (2, 3, 5), (2, 4, 4), (2, 4, 5), (2, 5, 5), (3, 3, 3), (3, 3, 4), (3, 3, 5), (3, 4, 4),
   (3, 4, 5), (3, 5, 5), (4, 4, 4), (4, 4, 5), (4, 5, 5), (5, 5, 5)]

theorem not_settles_rows33 : ∀ x ∈ rows33,
    ¬ SettlesFromEmpty Complete ![word3 x.1, word3 x.2.1, word3 x.2.2] := by
  simp only [rows33, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨cert_001, cert_004, cert_005, cert_011, cert_012, cert_013, cert_014, cert_015, cert_023, cert_024,
    cert_025, cert_033, cert_034, cert_035, cert_044, cert_045, cert_055, cert_111, cert_112, cert_113,
    cert_114, cert_115, cert_122, cert_123, cert_124, cert_125, cert_133, cert_134, cert_135, cert_144,
    cert_145, cert_155, cert_223, cert_224, cert_225, cert_233, cert_234, cert_235, cert_244, cert_245,
    cert_255, cert_333, cert_334, cert_335, cert_344, cert_345, cert_355, cert_444, cert_445, cert_455,
    cert_555⟩

/-- A profile for three men and three women is unlisted: some word lists `2` before `1`, or one word lists `2`
before `0` and the word of another man lists `1` before `0`. -/
def Unlisted33 (τ : Fin 3 → Equiv.Perm (Fin 3)) : Prop :=
  (∃ g, (τ g).symm 2 < (τ g).symm 1) ∨
    ∃ g g', g ≠ g' ∧ (τ g).symm 2 < (τ g).symm 0 ∧ (τ g').symm 1 < (τ g').symm 0

instance (τ : Fin 3 → Equiv.Perm (Fin 3)) : Decidable (Unlisted33 τ) :=
  inferInstanceAs (Decidable (_ ∨ _))

theorem unlisted33_rows : ∀ a b c : Fin 6, Unlisted33 ![word3 a, word3 b, word3 c] →
    ∃ x ∈ rows33, ∃ π : Equiv.Perm (Fin 3), ∀ g, ![a, b, c] (π g) = ![x.1, x.2.1, x.2.2] g := by
  decide +kernel

theorem not_settles_33 {τ : Fin 3 → Equiv.Perm (Fin 3)} (h : Unlisted33 τ) :
    ¬ SettlesFromEmpty Complete τ := by
  obtain ⟨a, ha⟩ := word3_surjective (τ 0)
  obtain ⟨b, hb⟩ := word3_surjective (τ 1)
  obtain ⟨c, hc⟩ := word3_surjective (τ 2)
  have hτ : τ = fun g => word3 (![a, b, c] g) := by
    funext g
    fin_cases g
    exacts [ha.symm, hb.symm, hc.symm]
  have hτ' : τ = ![word3 a, word3 b, word3 c] := by
    funext g
    fin_cases g
    exacts [ha.symm, hb.symm, hc.symm]
  obtain ⟨x, hx, π, hπ⟩ := unlisted33_rows a b c (hτ' ▸ h)
  refine not_settles_perm π.injective (fun g => ?_) (not_settles_rows33 x hx)
  rw [hτ]
  dsimp only
  rw [hπ g]
  fin_cases g <;> rfl

section

variable {p q : ℕ} {σ : Fin p → Equiv.Perm (Fin q)}

/-- Three men and three letters for each of them whose patterns form an unlisted profile. -/
theorem three_aux (hp : 3 ≤ p) (A : Fin p → Fin 3 ↪o Fin q)
    (h : (∃ m, (σ m).symm (A m 2) < (σ m).symm (A m 1)) ∨
      ∃ m m', m ≠ m' ∧ (σ m).symm (A m 2) < (σ m).symm (A m 0) ∧
        (σ m').symm (A m' 1) < (σ m').symm (A m' 0)) :
    ∃ (i : Fin 3 → Fin p) (τ : Fin 3 → Equiv.Perm (Fin 3)), Function.Injective i ∧
      (∀ g, IsPattern (σ (i g)) (τ g) (A (i g))) ∧ ¬ SettlesFromEmpty Complete τ := by
  choose t ht using fun m => exists_pattern (σ m) (A m)
  rcases h with ⟨m, h⟩ | ⟨m, m', hne, h, h'⟩
  · obtain ⟨m', hm'⟩ : ∃ m', m ≠ m' := by
      by_contra hc
      push Not at hc
      have h1 := hc ⟨0, by omega⟩
      have h2 := hc ⟨1, by omega⟩
      rw [h1] at h2
      simp at h2
    obtain ⟨i, hi, h0, -⟩ := exists_three hp hm'
    exact ⟨i, fun g => t (i g), hi, fun g => ht _,
      not_settles_33 (.inl ⟨0, (ht _ _ _).2 (by rw [h0]; exact h)⟩)⟩
  · obtain ⟨i, hi, h0, h1⟩ := exists_three hp hne
    exact ⟨i, fun g => t (i g), hi, fun g => ht _,
      not_settles_33 (.inr ⟨0, 1, by decide, (ht _ _ _).2 (by rw [h0]; exact h),
        (ht _ _ _).2 (by rw [h1]; exact h')⟩)⟩

theorem not_settles_of_three (hp : 3 ≤ p) (hq : 3 ≤ q) (A : Fin p → Fin 3 ↪o Fin q)
    (val : ∀ m, IsValid (σ m) (A m))
    (h : (∃ m, (σ m).symm (A m 2) < (σ m).symm (A m 1)) ∨
      ∃ m m', m ≠ m' ∧ (σ m).symm (A m 2) < (σ m).symm (A m 0) ∧
        (σ m').symm (A m' 1) < (σ m').symm (A m' 0)) :
    ¬ SettlesFromEmpty Complete σ := by
  obtain ⟨i, τ, hi, hpat, hτ⟩ := three_aux hp A h
  exact restrict_complete hq hi _ hpat (fun _ => val _) hτ

theorem not_settles_of_three_refusals (hp : 3 ≤ p) (hq : 3 ≤ q) (A : Fin p → Fin 3 ↪o Fin q)
    (h : (∃ m, (σ m).symm (A m 2) < (σ m).symm (A m 1)) ∨
      ∃ m m', m ≠ m' ∧ (σ m).symm (A m 2) < (σ m).symm (A m 0) ∧
        (σ m').symm (A m' 1) < (σ m').symm (A m' 0)) :
    ¬ SettlesFromEmpty (fun _ => True) σ := by
  obtain ⟨i, τ, hi, hpat, hτ⟩ := three_aux hp A h
  exact restrict_refusals hq hi _ hpat hτ

end

end PriorityOrdersThatForceStableMatching
