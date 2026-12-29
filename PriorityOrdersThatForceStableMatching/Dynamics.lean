/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module


public import PriorityOrdersThatForceStableMatching.Runs
public import PriorityOrdersThatForceStableMatching.Cyc
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Option

/-!
# A run settles or cycles

A step leads from a matching to a matching, and a matching that is not stable has exactly one next matching.
As there are finitely many matchings, a run from a matching either settles or enters a cycle
(`run_settles_or_cycles`). So, for every kind `R` of markets, a profile fails to settle from the empty matching
exactly when one of its runs from the empty matching in a market of this kind cycles
(`unsettled_profile_cycles`). A run that cycles gives a periodic run in the sense of `Cyc`
(`CyclesForever.exists_cyc`).
-/

@[expose] public section

namespace PriorityOrdersThatForceStableMatching

variable {p q : ℕ} {M : Market p q} {P : Priority p q}

theorem isMatching_none (M : Market p q) : IsMatching M fun _ => none :=
  ⟨fun _ _ h => by simp at h, fun _ _ _ h => by simp at h⟩

theorem Step.isMatching {μ ν : Fin p → Option (Fin q)} (hμ : IsMatching M μ) (h : Step M P μ ν) :
    IsMatching M ν := by
  obtain ⟨m, w, hb, -, rfl⟩ := h
  constructor
  · intro k v hk
    dsimp only at hk
    split_ifs at hk with h1 h2
    · obtain rfl := Option.some.inj hk
      exact h1 ▸ hb.1
    · exact hμ.1 _ _ hk
  · intro k k' v hk hk'
    dsimp only at hk hk'
    split_ifs at hk hk' with h1 h2 h3 h4 h5 h6
    · exact h1.trans h2.symm
    · exact absurd (hk'.trans hk.symm) h3
    · exact absurd (hk.trans hk'.symm) h4
    · exact hμ.2 _ _ _ hk hk'

theorem exists_step {μ : Fin p → Option (Fin q)} (hμ : IsMatching M μ) (hs : ¬ IsStable M μ) :
    ∃ ν, Step M P μ ν := by
  classical
  have h1 : ∃ x : Fin p × Fin q, Blocks M μ x.1 x.2 := by
    by_contra hc
    push Not at hc
    exact hs ⟨hμ, fun m w => hc (m, w)⟩
  have h2 : (Finset.univ.filter fun x : Fin p × Fin q => Blocks M μ x.1 x.2).Nonempty := by
    obtain ⟨x, hx⟩ := h1
    exact ⟨x, by simpa using hx⟩
  obtain ⟨⟨m, w⟩, hx, hmin⟩ := Finset.exists_min_image _ P h2
  refine ⟨_, m, w, by simpa using hx, fun m' w' h => ?_, rfl⟩
  exact hmin (m', w') (by simpa using h)

/-- From a matching from which the dynamics does not settle there is an infinite run. -/
theorem exists_run {μ₀ : Fin p → Option (Fin q)} (hμ₀ : IsMatching M μ₀) (h : ¬ Settles M P μ₀) :
    ∃ run : ℕ → Fin p → Option (Fin q), run 0 = μ₀ ∧ ∀ n, Step M P (run n) (run (n + 1)) := by
  let S := {μ : Fin p → Option (Fin q) // IsMatching M μ ∧ Relation.ReflTransGen (Step M P) μ₀ μ}
  have hnext : ∀ μ : S, ∃ ν : S, Step M P μ ν := by
    rintro ⟨μ, hμ, hr⟩
    obtain ⟨ν, hν⟩ := exists_step (P := P) hμ fun hs => h ⟨μ, hr, hs⟩
    exact ⟨⟨ν, hν.isMatching hμ, hr.tail hν⟩, hν⟩
  choose next hnext using hnext
  refine ⟨fun n => (next^[n] ⟨μ₀, hμ₀, .refl⟩).1, rfl, fun n => ?_⟩
  dsimp only
  rw [Function.iterate_succ_apply']
  exact hnext _

theorem run_isMatching {run : ℕ → Fin p → Option (Fin q)} (h0 : IsMatching M (run 0))
    (hr : ∀ n, Step M P (run n) (run (n + 1))) (n : ℕ) : IsMatching M (run n) := by
  induction n with
  | zero => exact h0
  | succ n ih => exact (hr n).isMatching ih

theorem run_shift {run : ℕ → Fin p → Option (Fin q)} (hr : ∀ n, Step M P (run n) (run (n + 1)))
    {i j : ℕ} (h : run i = run j) (n : ℕ) : run (i + n) = run (j + n) := by
  induction n with
  | zero => exact h
  | succ n ih => exact (hr (i + n)).unique (ih ▸ hr (j + n))

theorem run_entersCycle {run : ℕ → Fin p → Option (Fin q)}
    (hr : ∀ n, Step M P (run n) (run (n + 1))) : ∃ T, EntersCycle M P (run 0) T := by
  classical
  have h1 : ∃ T, 0 < T ∧ ∃ N, run (N + T) = run N := by
    obtain ⟨i, j, he, hne⟩ := Function.not_injective_iff.1 (not_injective_infinite_finite run)
    rcases Nat.lt_or_ge i j with h | h
    · exact ⟨j - i, by omega, i, by rw [Nat.add_sub_cancel' h.le, he]⟩
    · exact ⟨i - j, by omega, j, by rw [Nat.add_sub_cancel' h, he]⟩
  obtain ⟨hT, N, hN⟩ := Nat.find_spec h1
  refine ⟨Nat.find h1, run, N, rfl, hr, hT, fun n hn => ?_, fun i j hij hj he => ?_⟩
  · have := run_shift hr hN (n - N)
    rwa [show N + Nat.find h1 + (n - N) = n + Nat.find h1 by omega,
      show N + (n - N) = n by omega] at this
  · exact Nat.find_min h1 (m := j - i) (by omega) ⟨by omega, N + i, by
      rw [show N + i + (j - i) = N + j by omega, he]⟩

theorem not_settles_iff {μ₀ : Fin p → Option (Fin q)} (hμ₀ : IsMatching M μ₀) :
    ¬ Settles M P μ₀ ↔ CyclesForever M P μ₀ := by
  refine ⟨fun h => ?_, CyclesForever.not_settles⟩
  obtain ⟨run, rfl, hr⟩ := exists_run hμ₀ h
  exact run_entersCycle hr

/-- The dynamics is well defined. A matching that is not stable has exactly one next matching, a step leads
from a matching to a matching, and a run from a matching either settles or repeats a matching and cycles
forever, never both. -/
theorem run_settles_or_cycles (p q : ℕ) (M : Market p q) (P : Priority p q) :
    (∀ μ, IsMatching M μ → ¬ IsStable M μ → ∃! ν, Step M P μ ν) ∧
    (∀ μ ν, IsMatching M μ → Step M P μ ν → IsMatching M ν) ∧
    ∀ μ₀, IsMatching M μ₀ → (Settles M P μ₀ ↔ ¬ CyclesForever M P μ₀) := by
  refine ⟨fun μ hμ hs => ?_, fun μ ν hμ h => h.isMatching hμ, fun μ₀ hμ₀ => ?_⟩
  · obtain ⟨ν, hν⟩ := exists_step (P := P) hμ hs
    exact ⟨ν, hν, fun ν' hν' => hν'.unique hν⟩
  · rw [← not_settles_iff hμ₀, not_not]

/-- A profile fails to settle from the empty matching, for the kind of markets given by `R`, exactly when
some market of this kind and some priority list with these order types have a run from the empty matching
that cycles forever. It is not claimed that all such markets cycle. -/
theorem General.unsettled_profile_cycles (p q : ℕ) (R : Market p q → Prop) (σ : Fin p → Equiv.Perm (Fin q)) :
    ¬ SettlesFromEmpty R σ ↔
      ∃ (M : Market p q) (P : Priority p q),
        R M ∧ HasType M P σ ∧ CyclesForever M P fun _ => none := by
  constructor
  · intro h
    simp only [SettlesFromEmpty, not_forall] at h
    obtain ⟨M, P, hR, hσ, h⟩ := h
    exact ⟨M, P, hR, hσ, (not_settles_iff (isMatching_none M)).1 h⟩
  · rintro ⟨M, P, hR, hσ, h⟩ hs
    exact h.not_settles (hs M P hR hσ)

/-- A run that cycles gives a periodic run with the same rankings, priorities and acceptable pairs. -/
theorem CyclesForever.exists_cyc {μ₀ : Fin p → Option (Fin q)} (hμ₀ : IsMatching M μ₀)
    (h : CyclesForever M P μ₀) :
    ∃ C : Cyc (Fin p) (Fin q), C.pm = (fun m w => (M.mrank m w).val) ∧
      C.pw = (fun w m => (M.wrank w m).val) ∧ C.pr = (fun m w => (P (m, w)).val) ∧ C.ok = M.ok := by
  obtain ⟨T, run, N, rfl, hr, hT, hper, -⟩ := h
  have hmat := run_isMatching hμ₀ hr
  choose a b hb hf hν using hr
  have hper' : ∀ n, run (N + (n + T)) = run (N + n) := fun n => by
    rw [← Nat.add_assoc]; exact hper _ (Nat.le_add_right _ _)
  have hab : ∀ n, a (N + (n + T)) = a (N + n) ∧ b (N + (n + T)) = b (N + n) := by
    intro n
    have h1 := hf (N + (n + T)) (a (N + n)) (b (N + n)) (by rw [hper']; exact hb _)
    have h2 := hf (N + n) (a (N + (n + T))) (b (N + (n + T))) (by rw [← hper']; exact hb _)
    exact Prod.mk.inj (P.injective (le_antisymm h1 h2))
  refine ⟨
    { mt := fun n m w => run (N + n) m = some w
      pm := fun m w => (M.mrank m w).val
      pw := fun w m => (M.wrank w m).val
      pr := fun m w => (P (m, w)).val
      ok := M.ok
      a := fun n => a (N + n)
      b := fun n => b (N + n)
      T := T
      T_pos := hT
      pm_inj := fun g v w h => (M.mrank g).injective (Fin.ext h)
      pw_inj := fun v g h e => (M.wrank v).injective (Fin.ext e)
      pr_inj := fun g v h w e => Prod.mk.inj (P.injective (Fin.ext e))
      uniq_w := fun n g v w h1 h2 => Option.some.inj (h1.symm.trans h2)
      uniq_m := fun n g h v h1 h2 => (hmat _).2 _ _ _ h1 h2
      mt_ok := fun n g v h => (hmat _).1 _ _ h
      per_mt := fun n g v => by rw [hper']
      per_a := fun n => (hab n).1
      per_b := fun n => (hab n).2
      step := fun n g v => ?_
      blk_ok := fun n => (hb _).1
      blk_m := fun n w h => (hb _).2.1 w h
      blk_w := fun n g h => (hb _).2.2 g h
      first := fun n g v h1 h2 h3 => hf _ g v ⟨h1, h2, h3⟩ }, rfl, rfl, rfl, rfl⟩
  rw [← Nat.add_assoc, hν (N + n)]
  dsimp only
  split_ifs with h1 h2
  · subst h1
    simp [eq_comm]
  · simp only [h1, false_and, false_or, false_iff, not_and, not_not]
    intro h3 _
    exact Option.some.inj (h3.symm.trans h2)
  · simp only [h1, false_and, false_or]
    refine ⟨fun h3 => ⟨h3, h1, fun h4 => h2 (h4 ▸ h3)⟩, fun h3 => h3.1⟩

/-- A market settles from a matching if there is no periodic run with its rankings, priorities and
acceptable pairs. -/
theorem settles_of_no_cyc {μ₀ : Fin p → Option (Fin q)} (hμ₀ : IsMatching M μ₀)
    (h : ∀ C : Cyc (Fin p) (Fin q), (∀ m w, C.pm m w = (M.mrank m w).val) →
      (∀ w m, C.pw w m = (M.wrank w m).val) → (∀ m w, C.pr m w = (P (m, w)).val) →
      (∀ m w, C.ok m w ↔ M.ok m w) → False) : Settles M P μ₀ := by
  by_contra hc
  obtain ⟨C, h1, h2, h3, h4⟩ := ((not_settles_iff hμ₀).1 hc).exists_cyc hμ₀
  exact h C (fun m w => by rw [h1]) (fun w m => by rw [h2]) (fun m w => by rw [h3])
    fun m w => by rw [h4]

/-- For `p, q ≥ 1`, a profile fails to settle from the empty matching, for the kind of markets given by `R`, exactly when
some market of this kind and some priority list with these order types have a run from the empty matching
that cycles forever. It is not claimed that all such markets cycle. -/
theorem unsettled_profile_cycles (p q : ℕ) (_hp : 1 ≤ p) (_hq : 1 ≤ q)
    (R : Market p q → Prop) (σ : Fin p → Equiv.Perm (Fin q)) :
    ¬ SettlesFromEmpty R σ ↔
      ∃ (M : Market p q) (P : Priority p q),
        R M ∧ HasType M P σ ∧ CyclesForever M P fun _ => none :=
  General.unsettled_profile_cycles p q R σ

end PriorityOrdersThatForceStableMatching
