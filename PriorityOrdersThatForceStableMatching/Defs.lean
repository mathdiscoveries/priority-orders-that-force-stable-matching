/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Algebra.Group.End
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.List.OfFn
public import Mathlib.Data.List.TFAE
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Logic.Relation
public import Mathlib.Order.Fin.Basic

/-!
# Definitions

Markets, matchings, the priority dynamics, order types, short types and settling profiles. These are the
definitions of `Challenge.lean`, word for word.
-/

@[expose] public section

namespace PriorityOrdersThatForceStableMatching

/-! ## 1. Markets, matchings and the dynamics -/

/-- A market with `p ≥ 1` men and `q ≥ 1` women. `mrank m w` is the rank that man `m` gives to woman `w`, and
`wrank w m` is the rank that woman `w` gives to man `m`; rank `0` is the best. Rankings are strict and
cover the whole opposite side. `ok m w` says that the pair `(m, w)` is acceptable: neither of the two
refuses the other. -/
structure Market (p q : ℕ) where
  mrank : Fin p → Equiv.Perm (Fin q)
  wrank : Fin q → Equiv.Perm (Fin p)
  ok : Fin p → Fin q → Prop
  men_pos : 1 ≤ p
  women_pos : 1 ≤ q

/-- A strict total order on all pairs of a man and a woman, the priority list. `P (m, w)` is the position
of the pair `(m, w)` in the list, and a smaller position comes first. -/
abbrev Priority (p q : ℕ) : Type := Fin p × Fin q ≃ Fin (p * q)

/-- A market without refusals: every pair is acceptable. -/
def Complete {p q : ℕ} (M : Market p q) : Prop := ∀ m w, M.ok m w

/-- `μ m` is the partner of man `m`, or `none` if he is single. This is a matching if all pairs are
acceptable and no woman has two partners. It may leave agents single. -/
def IsMatching {p q : ℕ} (M : Market p q) (μ : Fin p → Option (Fin q)) : Prop :=
  (∀ m w, μ m = some w → M.ok m w) ∧ ∀ m m' w, μ m = some w → μ m' = some w → m = m'

/-- The pair `(m, w)` blocks `μ`: it is acceptable, `m` is single or prefers `w` to his partner, and `w`
is single or prefers `m` to her partner. A pair that is matched in `μ` does not block, because the
preferences are strict. Being single is worse than any acceptable partner. -/
def Blocks {p q : ℕ} (M : Market p q) (μ : Fin p → Option (Fin q)) (m : Fin p) (w : Fin q) : Prop :=
  M.ok m w ∧ (∀ w', μ m = some w' → M.mrank m w < M.mrank m w') ∧
    ∀ m', μ m' = some w → M.wrank w m < M.wrank w m'

/-- A stable matching: a matching without a blocking pair. -/
def IsStable {p q : ℕ} (M : Market p q) (μ : Fin p → Option (Fin q)) : Prop :=
  IsMatching M μ ∧ ∀ m w, ¬ Blocks M μ m w

/-- One step of the dynamics: the first blocking pair `(m, w)` on the priority list is matched. The
former partners of `m` and of `w`, if any, become single, and nobody else is affected. -/
def Step {p q : ℕ} (M : Market p q) (P : Priority p q) (μ ν : Fin p → Option (Fin q)) : Prop :=
  ∃ m w, Blocks M μ m w ∧ (∀ m' w', Blocks M μ m' w' → P (m, w) ≤ P (m', w')) ∧
    ν = fun k => if k = m then some w else if μ k = some w then none else μ k

/-- The run from `μ₀` settles: after finitely many steps, possibly none, it reaches a stable matching. -/
def Settles {p q : ℕ} (M : Market p q) (P : Priority p q) (μ₀ : Fin p → Option (Fin q)) : Prop :=
  ∃ ν, Relation.ReflTransGen (Step M P) μ₀ ν ∧ IsStable M ν

/-- The run from `μ₀` enters a cycle of length `T ≥ 1`: it never stops, from some time `N` on it repeats
itself after every `T` steps, and the `T` matchings of one round are different from each other. -/
def EntersCycle {p q : ℕ} (M : Market p q) (P : Priority p q) (μ₀ : Fin p → Option (Fin q))
    (T : ℕ) : Prop :=
  ∃ (run : ℕ → Fin p → Option (Fin q)) (N : ℕ), run 0 = μ₀ ∧ (∀ n, Step M P (run n) (run (n + 1))) ∧
    0 < T ∧ (∀ n, N ≤ n → run (n + T) = run n) ∧ ∀ i j, i < j → j < T → run (N + i) ≠ run (N + j)

/-- The run from `μ₀` repeats a matching and cycles forever. -/
def CyclesForever {p q : ℕ} (M : Market p q) (P : Priority p q) (μ₀ : Fin p → Option (Fin q)) : Prop :=
  ∃ T, EntersCycle M P μ₀ T

/-! ## 2. Order types and settling profiles -/

/-- A word of length `q` is a permutation `s` of `0, 1, …, q - 1`, with letters `s 0, s 1, …`. This is the
word written as a list. The identity word `0 1 … (q - 1)` is `s = 1`. -/
def letters {q : ℕ} (s : Equiv.Perm (Fin q)) : List ℕ := List.ofFn fun i => (s i).val

/-- The priority list `P` has the within-man order types `σ` in the market `M`. The letter `σ m i` is the
rank that man `m` gives to the woman in his `i`-th pair on the list, so the condition says that the pairs
of `m` with the women of ranks `σ m 0, σ m 1, …` come in this order on the list. All women are counted,
the unacceptable ones too. The interleaving of the pairs of different men is not restricted. -/
def HasType {p q : ℕ} (M : Market p q) (P : Priority p q) (σ : Fin p → Equiv.Perm (Fin q)) : Prop :=
  ∀ m, StrictMono fun i => P (m, (M.mrank m).symm (σ m i))

/-- The profile `σ` settles from the empty matching, for the kind of markets given by `R`: in every such
market and for every priority list with order types `σ`, the run from the empty matching settles. Without
refusals `R` is `Complete`; with refusals allowed `R` is `fun _ => True`. -/
def SettlesFromEmpty {p q : ℕ} (R : Market p q → Prop) (σ : Fin p → Equiv.Perm (Fin q)) : Prop :=
  ∀ M P, R M → HasType M P σ → Settles M P fun _ => none

/-- The profile `σ` settles from every start, for the kind of markets given by `R`: in every such market
and for every priority list with order types `σ`, the run from every matching settles. -/
def SettlesFromEvery {p q : ℕ} (R : Market p q → Prop) (σ : Fin p → Equiv.Perm (Fin q)) : Prop :=
  ∀ M P, R M → HasType M P σ → ∀ μ₀, IsMatching M μ₀ → Settles M P μ₀

/-- The head of the word `s`, its first two letters, is `a b`. It is used for words of length at
least `3`. -/
def Head {q : ℕ} (s : Equiv.Perm (Fin q)) (a b : ℕ) : Prop :=
  ∀ i : Fin q, (i.val = 0 → (s i).val = a) ∧ (i.val = 1 → (s i).val = b)

/-- The word `s` is almost increasing: its nonzero letters appear in increasing order. -/
def AlmostIncreasing {q : ℕ} (s : Equiv.Perm (Fin q)) : Prop :=
  ∀ i j : Fin q, i < j → (s i).val ≠ 0 → (s j).val ≠ 0 → s i < s j

/-- The delay of the word `s`, the number of letters before the letter `0`, is at most `1`. -/
def DelayLeOne {q : ℕ} (s : Equiv.Perm (Fin q)) : Prop := ∀ i : Fin q, (s i).val = 0 → i.val ≤ 1

/-- The delay of the word `s`, the number of letters before the letter `0`, is positive. -/
def DelayPos {q : ℕ} (s : Equiv.Perm (Fin q)) : Prop := ∃ i : Fin q, (s i).val = 0 ∧ 0 < i.val

/-! ## 3. Short types -/

/-- Man `m` has the short type `s`, a word of length `s.1`. Here `f` lists the acceptable women of `m`,
each once, in the order of their pairs with `m` on the priority list, and the letters of `s` are the
ranks `0, 1, 2, …` of these women among the acceptable women of `m`. -/
def HasWord {p q : ℕ} (M : Market p q) (P : Priority p q) (m : Fin p)
    (s : Σ L : ℕ, Equiv.Perm (Fin L)) : Prop :=
  ∃ f : Fin s.1 ↪ Fin q, (∀ w, M.ok m w ↔ w ∈ Set.range f) ∧ (StrictMono fun i => P (m, f i)) ∧
    ∀ i j, s.2 i < s.2 j ↔ M.mrank m (f i) < M.mrank m (f j)

/-- The market `M` with the priority list `P` is an `S`-market: the short type of every man who has an
acceptable woman belongs to the set `S` of words. -/
def IsWordMarket {p q : ℕ} (S : Set (Σ L : ℕ, Equiv.Perm (Fin L))) (M : Market p q)
    (P : Priority p q) : Prop :=
  ∀ m, (∃ w, M.ok m w) → ∃ s ∈ S, HasWord M P m s

/-! ## 4. Counting profiles and writing down markets -/

/-- The number of profiles in the set `A`, up to permuting the men. Two profiles differ by a permutation
of the men exactly when they give the same multiset of words. -/
noncomputable def countUpToMen {p q : ℕ} (A : Set (Fin p → Equiv.Perm (Fin q))) : ℕ :=
  ((fun σ : Fin p → Equiv.Perm (Fin q) => (Finset.univ : Finset (Fin p)).val.map σ) '' A).ncard

/-- The words of a profile, man by man. -/
def profileWords {p q : ℕ} (σ : Fin p → Equiv.Perm (Fin q)) : List (List ℕ) :=
  List.ofFn fun m => letters (σ m)

/-- The men's lists, man by man: all women, best first. -/
def menLists {p q : ℕ} (M : Market p q) : List (List ℕ) :=
  List.ofFn fun m => List.ofFn fun i => ((M.mrank m).symm i).val

/-- The women's rank vectors, woman by woman: entry `m` is her rank of man `m`. -/
def womenVectors {p q : ℕ} (M : Market p q) : List (List ℕ) :=
  List.ofFn fun w => List.ofFn fun m => (M.wrank w m).val

/-- The priority list written as a sequence of men: entry `n` is the man of the `n`-th pair. Together with
the men's rankings and the order types it determines the list. -/
def menSequence {p q : ℕ} (P : Priority p q) : List ℕ := List.ofFn fun n => (P.symm n).1.val

end PriorityOrdersThatForceStableMatching
