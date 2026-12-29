/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module


public import PriorityOrdersThatForceStableMatching.Dynamics
public import Mathlib.Data.Fintype.Perm

/-!
# Certificates

`not_settlesFromEmpty_of_table` turns a finite table of a run into the statement that a profile does not
settle from the empty matching, without refusals. `not_settles_of_table` does the same for one market. All
conditions on the tables are decidable, and the kernel evaluates them. The six words of length `3` are
numbered by `word3` in alphabetical order.
-/

@[expose] public section

namespace PriorityOrdersThatForceStableMatching

variable {p q : ℕ}

theorem not_settles_of_table {M : Market p q} {P : Priority p q} (r : ℕ → Fin p → Option (Fin q))
    (N T : ℕ) (h0 : r 0 = fun _ => none) (hT : 0 < T)
    (hs : ∀ n, n < N + T → Step M P (r n) (r (n + 1))) (hc : r (N + T) = r N) :
    ¬ Settles M P fun _ => none := by
  have hr : ∀ n, n ≤ N + T → ∀ ν, Relation.ReflTransGen (Step M P) (r n) ν → ∃ k < N + T, ν = r k := by
    intro n hn ν hν
    have key : ∀ n ≤ N + T, ∃ k < N + T, r n = r k := fun n hn => by
      rcases hn.lt_or_eq with h | rfl
      · exact ⟨n, h, rfl⟩
      · exact ⟨N, by omega, hc⟩
    induction hν with
    | refl => exact key n hn
    | tail _ h ih =>
      obtain ⟨k, hk, rfl⟩ := ih
      obtain ⟨k', hk', h'⟩ := key (k + 1) hk
      exact ⟨k', hk', (h.unique (hs k hk)).trans h'⟩
  rintro ⟨ν, hν, hst⟩
  rw [← h0] at hν
  obtain ⟨k, hk, rfl⟩ := hr 0 (Nat.zero_le _) ν hν
  exact not_isStable_of_step (hs k hk) hst

/-- The market without refusals with the given rankings. -/
def fullMarket [NeZero p] [NeZero q] (mr : Fin p → Equiv.Perm (Fin q)) (wr : Fin q → Equiv.Perm (Fin p)) : Market p q :=
  ⟨mr, wr, fun _ _ => True, Nat.pos_of_ne_zero (NeZero.ne p), Nat.pos_of_ne_zero (NeZero.ne q)⟩

instance [NeZero p] [NeZero q] (mr : Fin p → Equiv.Perm (Fin q)) (wr : Fin q → Equiv.Perm (Fin p)) (m : Fin p) (w : Fin q) :
    Decidable ((fullMarket mr wr).ok m w) := inferInstanceAs (Decidable True)

theorem not_settlesFromEmpty_of_table [NeZero p] [NeZero q] {σ : Fin p → Equiv.Perm (Fin q)} (mr : Fin p → Equiv.Perm (Fin q))
    (wr : Fin q → Equiv.Perm (Fin p)) (P : Priority p q) (r : ℕ → Fin p → Option (Fin q)) (N T : ℕ)
    (ht : ∀ m i j, i < j → P (m, (mr m).symm (σ m i)) < P (m, (mr m).symm (σ m j)))
    (h0 : r 0 = fun _ => none) (hT : 0 < T)
    (hs : ∀ n, n < N + T → Step (fullMarket mr wr) P (r n) (r (n + 1))) (hc : r (N + T) = r N) :
    ¬ SettlesFromEmpty Complete σ := fun h =>
  not_settles_of_table r N T h0 hT hs hc
    (h (fullMarket mr wr) P (fun _ _ => trivial) fun m i j hij => ht m i j hij)

/-- The six words of length `3`, in alphabetical order: `012`, `021`, `102`, `120`, `201`, `210`. -/
def word3 : Fin 6 → Equiv.Perm (Fin 3) :=
  ![⟨![0, 1, 2], ![0, 1, 2], by decide, by decide⟩, ⟨![0, 2, 1], ![0, 2, 1], by decide, by decide⟩,
    ⟨![1, 0, 2], ![1, 0, 2], by decide, by decide⟩, ⟨![1, 2, 0], ![2, 0, 1], by decide, by decide⟩,
    ⟨![2, 0, 1], ![1, 2, 0], by decide, by decide⟩, ⟨![2, 1, 0], ![2, 1, 0], by decide, by decide⟩]

theorem word3_surjective : Function.Surjective word3 := by
  have h : ∀ s, ∃ k, word3 k = s := by decide +kernel
  exact h

end PriorityOrdersThatForceStableMatching
