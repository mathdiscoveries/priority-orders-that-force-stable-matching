/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PriorityOrdersThatForceStableMatching.Defs
public import Mathlib.Data.Fintype.Pi

/-!
# Runs of the dynamics

The dynamics is deterministic, so a run that enters a cycle does not settle. A finite table of matchings
that follow each other in the run, and whose last entry repeats an earlier one, gives such a cycle. The steps
of the dynamics are decidable, so the kernel can check such a table.
-/

@[expose] public section

namespace PriorityOrdersThatForceStableMatching

variable {p q : ℕ} {M : Market p q} {P : Priority p q}

instance [∀ m w, Decidable (M.ok m w)] (μ : Fin p → Option (Fin q)) (m : Fin p) (w : Fin q) :
    Decidable (Blocks M μ m w) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

instance [∀ m w, Decidable (M.ok m w)] (μ ν : Fin p → Option (Fin q)) : Decidable (Step M P μ ν) :=
  inferInstanceAs (Decidable (∃ _ _, _ ∧ _ ∧ _))

/-- The dynamics is deterministic. -/
theorem Step.unique {μ ν ν' : Fin p → Option (Fin q)} (h : Step M P μ ν) (h' : Step M P μ ν') :
    ν = ν' := by
  obtain ⟨m, w, hb, hf, rfl⟩ := h
  obtain ⟨m', w', hb', hf', rfl⟩ := h'
  have : (m, w) = (m', w') := P.injective (le_antisymm (hf _ _ hb') (hf' _ _ hb))
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj this
  rfl

theorem not_isStable_of_step {μ ν : Fin p → Option (Fin q)} (h : Step M P μ ν) : ¬ IsStable M μ := by
  obtain ⟨m, w, hb, -⟩ := h
  exact fun hs => hs.2 m w hb

/-- Every matching reached from the start of an infinite run lies on that run. -/
theorem exists_eq_run {run : ℕ → Fin p → Option (Fin q)} (hr : ∀ n, Step M P (run n) (run (n + 1)))
    {ν : Fin p → Option (Fin q)} (h : Relation.ReflTransGen (Step M P) (run 0) ν) :
    ∃ n, ν = run n := by
  induction h with
  | refl => exact ⟨0, rfl⟩
  | tail _ hs ih =>
    obtain ⟨n, rfl⟩ := ih
    exact ⟨n + 1, hs.unique (hr n)⟩

theorem CyclesForever.not_settles {μ₀ : Fin p → Option (Fin q)} (h : CyclesForever M P μ₀) :
    ¬ Settles M P μ₀ := by
  obtain ⟨T, run, N, rfl, hr, -⟩ := h
  rintro ⟨ν, hν, hs⟩
  obtain ⟨n, rfl⟩ := exists_eq_run hr hν
  exact not_isStable_of_step (hr n) hs

/-- Turns a finite table of a run into a cycle; the concrete markets use it. -/
theorem entersCycle_of_table {μ₀ : Fin p → Option (Fin q)} (r : ℕ → Fin p → Option (Fin q)) (N T : ℕ)
    (h0 : r 0 = μ₀) (hT : 0 < T) (hs : ∀ n, n < N + T → Step M P (r n) (r (n + 1)))
    (hc : r (N + T) = r N) (hd : ∀ j, j < T → ∀ i, i < j → r (N + i) ≠ r (N + j)) :
    EntersCycle M P μ₀ T := by
  refine ⟨fun n => if n < N then r n else r (N + (n - N) % T), N, ?_, ?_, hT, ?_, ?_⟩
  · by_cases h : 0 < N
    · simpa [h] using h0
    · obtain rfl : N = 0 := by omega
      simpa using h0
  · intro n
    rcases lt_trichotomy (n + 1) N with h | h | h
    · have h1 : n < N := by omega
      simpa [h, h1] using hs n (by omega)
    · have h1 : n < N := by omega
      have := hs n (by omega)
      simpa [h1, h] using this
    · have h1 : ¬ n < N := by omega
      have h2 : ¬ n + 1 < N := by omega
      simp only [h1, h2, ite_false]
      have hk : (n - N) % T < T := Nat.mod_lt _ hT
      have hn : n + 1 - N = n - N + 1 := by omega
      have := hs (N + (n - N) % T) (by omega)
      by_cases hl : (n - N) % T + 1 < T
      · rwa [hn, Nat.add_mod, Nat.mod_eq_of_lt (show 1 < T by omega), Nat.mod_eq_of_lt hl]
      · have he : (n - N) % T + 1 = T := by omega
        have h3 : (n - N + 1) % T = 0 := by
          rw [← Nat.mod_add_mod, he, Nat.mod_self]
        rw [hn, h3, add_zero, ← hc]
        rwa [add_assoc, he] at this
  · intro n hn
    have h1 : ¬ n < N := by omega
    have h2 : ¬ n + T < N := by omega
    have h3 : n + T - N = n - N + T := by omega
    simp only [h1, h2, ite_false, h3, Nat.add_mod_right]
  · intro i j hij hj
    have hi : i < T := hij.trans hj
    simpa [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] using hd j hj i hij

end PriorityOrdersThatForceStableMatching
