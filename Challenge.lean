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
# Which priority orders force stable matching: the statements

Men and women re-match step by step. A fixed priority list orders all pairs of a man and a woman. At each
step the first pair on the list that blocks the current matching is formed, and abandoned partners become
single. The run settles if it reaches a stable matching; otherwise it cycles forever.

A profile records, for each man, the order in which the list has his own pairs, written as a word in his
own ranks of the women. The main theorem, `settlement_classification`, determines which profiles force
every run to settle, for all rankings and all ways of interleaving the pairs of different men. It has three
parts: no refusals, arbitrary refusals, and sets of allowed words for men with short lists. Sections 1 to 4
are the definitions, Section 5 has the three parts and the main theorem, and Sections 6 to 9 have the
meaning of failure, the consequences, two sufficient conditions for a single market and five concrete
cycles. The proofs are left open in this file.

That every run settles when the list follows the men's preferences is due to Abeledo and Rothblum, Paths to
marriage stability, Discrete Applied Mathematics 63 (1995), 1-12.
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

/-! ## 5. The classification -/

/-- **Theorem I, no refusals.** Let `σ` be a profile for `p ≥ 1` men and `q ≥ 1` women. In the first two cases,
settling from the empty matching, settling from every start and the displayed condition are equivalent.
* `min p q ≥ 4`: every word begins with `0, 1, …, h - 1` in this order, where `h = min (p - 1) q`.
* `min p q = 3`: every head is `01` or `10`, or exactly one head is `12` and all other heads are `01`.
* `min p q ≤ 2`: every profile settles from every start. -/
theorem settlement_without_refusals (p q : ℕ) (_hp : 1 ≤ p) (_hq : 1 ≤ q)
    (σ : Fin p → Equiv.Perm (Fin q)) :
    (4 ≤ min p q →
      List.TFAE [SettlesFromEmpty Complete σ, SettlesFromEvery Complete σ,
        ∀ m i, i.val < min (p - 1) q → (σ m i).val = i.val]) ∧
    (min p q = 3 →
      List.TFAE [SettlesFromEmpty Complete σ, SettlesFromEvery Complete σ,
        (∀ m, Head (σ m) 0 1 ∨ Head (σ m) 1 0) ∨
          ∃ m, Head (σ m) 1 2 ∧ ∀ m', m' ≠ m → Head (σ m') 0 1]) ∧
    (min p q ≤ 2 → SettlesFromEvery Complete σ) := by
  sorry

/-- **Theorem II, refusals allowed.** Let `σ` be a profile for `p ≥ 1` men and `q ≥ 1` women. In the first two
cases, settling from the empty matching, settling from every start and the displayed condition are
equivalent.
* `min p q ≥ 4`: every word is the identity.
* `min p q = 3`: every word is almost increasing, and either all delays are at most `1` or exactly one man
  has a positive delay.
* `min p q ≤ 2`: every profile settles from every start. -/
theorem settlement_with_refusals (p q : ℕ) (_hp : 1 ≤ p) (_hq : 1 ≤ q)
    (σ : Fin p → Equiv.Perm (Fin q)) :
    (4 ≤ min p q →
      List.TFAE [SettlesFromEmpty (fun _ => True) σ, SettlesFromEvery (fun _ => True) σ,
        ∀ m, σ m = 1]) ∧
    (min p q = 3 →
      List.TFAE [SettlesFromEmpty (fun _ => True) σ, SettlesFromEvery (fun _ => True) σ,
        (∀ m, AlmostIncreasing (σ m)) ∧
          ((∀ m, DelayLeOne (σ m)) ∨ ∃! m, DelayPos (σ m))]) ∧
    (min p q ≤ 2 → SettlesFromEvery (fun _ => True) σ) := by
  sorry

/-- **Theorem III, short lists.** Let `S` be a nonempty set of words of length at least `1`. For markets of
any size in which the short type of every man with a nonempty list belongs to `S`, these are equivalent:
the run from the empty matching always settles; the run from every matching always settles; every word in
`S` is an identity, or every word in `S` has length at most `2`. -/
theorem settlement_short_lists (S : Set (Σ L : ℕ, Equiv.Perm (Fin L))) (hS : S.Nonempty)
    (hpos : ∀ s ∈ S, 1 ≤ s.1) :
    List.TFAE
      [∀ (p q : ℕ) (M : Market p q) (P : Priority p q), IsWordMarket S M P →
          Settles M P fun _ => none,
        ∀ (p q : ℕ) (M : Market p q) (P : Priority p q), IsWordMarket S M P →
          ∀ μ₀, IsMatching M μ₀ → Settles M P μ₀,
        (∀ s ∈ S, s.2 = 1) ∨ ∀ s ∈ S, s.1 ≤ 2] := by
  sorry

/-- **The classification.** Which within-man orders of a priority list force the blocking-pair dynamics to
settle, for all positive numbers of men and women: Theorem I without refusals, Theorem II with refusals allowed, and
Theorem III for sets of short types. All rankings, all interleavings of different men's pairs and, in the
last two parts, all sets of acceptable pairs of the kind described are quantified over. With refusals and
at least four agents on each side, only the men's own preference orders force settling. -/
theorem settlement_classification :
    (∀ (p q : ℕ), 1 ≤ p → 1 ≤ q → ∀ (σ : Fin p → Equiv.Perm (Fin q)),
      (4 ≤ min p q →
        List.TFAE [SettlesFromEmpty Complete σ, SettlesFromEvery Complete σ,
          ∀ m i, i.val < min (p - 1) q → (σ m i).val = i.val]) ∧
      (min p q = 3 →
        List.TFAE [SettlesFromEmpty Complete σ, SettlesFromEvery Complete σ,
          (∀ m, Head (σ m) 0 1 ∨ Head (σ m) 1 0) ∨
            ∃ m, Head (σ m) 1 2 ∧ ∀ m', m' ≠ m → Head (σ m') 0 1]) ∧
      (min p q ≤ 2 → SettlesFromEvery Complete σ)) ∧
    (∀ (p q : ℕ), 1 ≤ p → 1 ≤ q → ∀ (σ : Fin p → Equiv.Perm (Fin q)),
      (4 ≤ min p q →
        List.TFAE [SettlesFromEmpty (fun _ => True) σ, SettlesFromEvery (fun _ => True) σ,
          ∀ m, σ m = 1]) ∧
      (min p q = 3 →
        List.TFAE [SettlesFromEmpty (fun _ => True) σ, SettlesFromEvery (fun _ => True) σ,
          (∀ m, AlmostIncreasing (σ m)) ∧
            ((∀ m, DelayLeOne (σ m)) ∨ ∃! m, DelayPos (σ m))]) ∧
      (min p q ≤ 2 → SettlesFromEvery (fun _ => True) σ)) ∧
    (∀ S : Set (Σ L : ℕ, Equiv.Perm (Fin L)), S.Nonempty → (∀ s ∈ S, 1 ≤ s.1) →
      List.TFAE
        [∀ (p q : ℕ) (M : Market p q) (P : Priority p q), IsWordMarket S M P →
            Settles M P fun _ => none,
          ∀ (p q : ℕ) (M : Market p q) (P : Priority p q), IsWordMarket S M P →
            ∀ μ₀, IsMatching M μ₀ → Settles M P μ₀,
          (∀ s ∈ S, s.2 = 1) ∨ ∀ s ∈ S, s.1 ≤ 2]) := by
  sorry

/-! ## 6. What failure means -/

/-- For every word `s` of length at least `3` and every word `t` that is not an identity, `s = t` allowed,
there is a market in which every man's short type is `s` or `t` and whose run from the empty matching
cycles forever. -/
theorem short_lists_cycle (s t : Σ L : ℕ, Equiv.Perm (Fin L)) (hs : 3 ≤ s.1) (ht : t.2 ≠ 1) :
    ∃ (p q : ℕ) (M : Market p q) (P : Priority p q),
      (∀ m, HasWord M P m s ∨ HasWord M P m t) ∧ CyclesForever M P fun _ => none := by
  sorry

/-- The dynamics is well defined. A matching that is not stable has exactly one next matching, a step leads
from a matching to a matching, and a run from a matching either settles or repeats a matching and cycles
forever, never both. -/
theorem run_settles_or_cycles (p q : ℕ) (M : Market p q) (P : Priority p q) :
    (∀ μ, IsMatching M μ → ¬ IsStable M μ → ∃! ν, Step M P μ ν) ∧
    (∀ μ ν, IsMatching M μ → Step M P μ ν → IsMatching M ν) ∧
    ∀ μ₀, IsMatching M μ₀ → (Settles M P μ₀ ↔ ¬ CyclesForever M P μ₀) := by
  sorry

/-- For `p, q ≥ 1`, a profile fails to settle from the empty matching, for the kind of markets given by `R`, exactly when
some market of this kind and some priority list with these order types have a run from the empty matching
that cycles forever. It is not claimed that all such markets cycle. -/
theorem unsettled_profile_cycles (p q : ℕ) (_hp : 1 ≤ p) (_hq : 1 ≤ q)
    (R : Market p q → Prop) (σ : Fin p → Equiv.Perm (Fin q)) :
    ¬ SettlesFromEmpty R σ ↔
      ∃ (M : Market p q) (P : Priority p q),
        R M ∧ HasType M P σ ∧ CyclesForever M P fun _ => none := by
  sorry

/-! ## 7. Consequences -/

/-- **When refusals matter.** For positive `p` and `q`, if `p ≥ q` or `min p q ≤ 2`, the same profiles settle with and without
refusals. If `3 ≤ p < q`, every profile that settles with refusals settles without them, but not
conversely. For four men and five women, profiles made of the words `01234` and `01243` settle from every
start without refusals, but with refusals allowed no profile in which some man has the word `01243` settles
from the empty matching. For three men and four women there are, up to permuting the men, `26` settling
profiles without refusals and `6` with refusals. -/
theorem refusals_matter :
    (∀ p q : ℕ, 1 ≤ p → 1 ≤ q → q ≤ p ∨ min p q ≤ 2 → ∀ σ : Fin p → Equiv.Perm (Fin q),
      (SettlesFromEmpty (fun _ => True) σ ↔ SettlesFromEmpty Complete σ) ∧
      (SettlesFromEvery (fun _ => True) σ ↔ SettlesFromEvery Complete σ)) ∧
    (∀ p q : ℕ, 3 ≤ p → p < q →
      (∀ σ : Fin p → Equiv.Perm (Fin q),
        SettlesFromEmpty (fun _ => True) σ → SettlesFromEmpty Complete σ) ∧
      ∃ σ : Fin p → Equiv.Perm (Fin q),
        SettlesFromEmpty Complete σ ∧ ¬ SettlesFromEmpty (fun _ => True) σ) ∧
    (∀ σ : Fin 4 → Equiv.Perm (Fin 5),
      (∀ m, letters (σ m) = [0, 1, 2, 3, 4] ∨ letters (σ m) = [0, 1, 2, 4, 3]) →
        SettlesFromEvery Complete σ) ∧
    (∀ σ : Fin 4 → Equiv.Perm (Fin 5),
      (∃ m, letters (σ m) = [0, 1, 2, 4, 3]) → ¬ SettlesFromEmpty (fun _ => True) σ) ∧
    countUpToMen {σ : Fin 3 → Equiv.Perm (Fin 4) | SettlesFromEmpty Complete σ} = 26 ∧
    countUpToMen {σ : Fin 3 → Equiv.Perm (Fin 4) | SettlesFromEmpty (fun _ => True) σ} = 6 := by
  sorry

/-- **Square markets without refusals**, with `n` men and `n` women. For `n ≥ 4` a profile settles, from the
empty matching or equivalently from every start, exactly when every word is the identity. For `n = 3` the
settling profiles are, up to permuting the men, the five listed ones. For `1 ≤ n ≤ 2` every profile settles
from every start. -/
theorem square_markets :
    (∀ n : ℕ, 4 ≤ n → ∀ σ : Fin n → Equiv.Perm (Fin n),
      List.TFAE [SettlesFromEmpty Complete σ, SettlesFromEvery Complete σ, ∀ m, σ m = 1]) ∧
    (∀ σ : Fin 3 → Equiv.Perm (Fin 3),
      List.TFAE [SettlesFromEmpty Complete σ, SettlesFromEvery Complete σ,
        ∃ π : Equiv.Perm (Fin 3), profileWords (fun m => σ (π m)) ∈
          [[[0, 1, 2], [0, 1, 2], [0, 1, 2]], [[0, 1, 2], [0, 1, 2], [1, 0, 2]],
            [[0, 1, 2], [1, 0, 2], [1, 0, 2]], [[1, 0, 2], [1, 0, 2], [1, 0, 2]],
            [[0, 1, 2], [0, 1, 2], [1, 2, 0]]]]) ∧
    ∀ n : ℕ, 1 ≤ n → n ≤ 2 → ∀ σ : Fin n → Equiv.Perm (Fin n), SettlesFromEvery Complete σ := by
  sorry

/-- **The number of settling profiles** for `p` men and `q` women. Without refusals it is
`((q - h)!) ^ p` with `h = min (p - 1) q` if `min p q ≥ 4`, it is `11 * ((q - 2)!) ^ 3` if `p = 3 ≤ q`, and
`2 ^ p + p` if `q = 3 ≤ p`. With refusals it is `1` if `min p q ≥ 4` and `2 ^ p + p * (q - 2)` if
`min p q = 3`; in the last case there are `p + q - 1` settling profiles up to permuting the men. -/
theorem settling_profile_counts :
    (∀ p q : ℕ, 4 ≤ min p q →
      {σ : Fin p → Equiv.Perm (Fin q) | SettlesFromEmpty Complete σ}.ncard =
        (Nat.factorial (q - min (p - 1) q)) ^ p) ∧
    (∀ q : ℕ, 3 ≤ q →
      {σ : Fin 3 → Equiv.Perm (Fin q) | SettlesFromEmpty Complete σ}.ncard =
        11 * (Nat.factorial (q - 2)) ^ 3) ∧
    (∀ p : ℕ, 3 ≤ p →
      {σ : Fin p → Equiv.Perm (Fin 3) | SettlesFromEmpty Complete σ}.ncard = 2 ^ p + p) ∧
    (∀ p q : ℕ, 4 ≤ min p q →
      {σ : Fin p → Equiv.Perm (Fin q) | SettlesFromEmpty (fun _ => True) σ}.ncard = 1) ∧
    ∀ p q : ℕ, min p q = 3 →
      {σ : Fin p → Equiv.Perm (Fin q) | SettlesFromEmpty (fun _ => True) σ}.ncard =
        2 ^ p + p * (q - 2) ∧
      countUpToMen {σ : Fin p → Equiv.Perm (Fin q) | SettlesFromEmpty (fun _ => True) σ} =
        p + q - 1 := by
  sorry

/-- **List length two is the exact limit.** If every man has at most two acceptable women, every run from
every matching settles, for every priority list. But there is a market in which one man has three acceptable
women, all other men have two, the priority list has the three pairs of that one man in his own preference
order, and the run from the empty matching cycles forever. -/
theorem list_length_two_limit :
    (∀ (p q : ℕ) (M : Market p q) (P : Priority p q), (∀ m, {w | M.ok m w}.ncard ≤ 2) →
      ∀ μ₀, IsMatching M μ₀ → Settles M P μ₀) ∧
    ∃ (p q : ℕ) (M : Market p q) (P : Priority p q) (a : Fin p),
      {w | M.ok a w}.ncard = 3 ∧ (∀ m, m ≠ a → {w | M.ok m w}.ncard = 2) ∧
      (∀ w w', M.ok a w → M.ok a w' → M.mrank a w < M.mrank a w' → P (a, w) < P (a, w')) ∧
      CyclesForever M P fun _ => none := by
  sorry

/-! ## 8. Two sufficient conditions for a single market -/

/-- If the priority list has all pairs of each man in his own preference order, every run from
every matching settles, with or without refusals. -/
theorem preference_order_settles (p q : ℕ) (M : Market p q) (P : Priority p q)
    (h : HasType M P (fun _ => 1))
    (μ₀ : Fin p → Option (Fin q)) (hμ₀ : IsMatching M μ₀) : Settles M P μ₀ := by
  sorry

/-- If all women rank the men in the same way, every run from every matching settles, whatever the priority
list is, with or without refusals. So a profile outside the classification does not make every market
cycle. -/
theorem common_ranking_settles (p q : ℕ) (M : Market p q) (P : Priority p q)
    (h : ∀ w w', M.wrank w = M.wrank w') (μ₀ : Fin p → Option (Fin q)) (hμ₀ : IsMatching M μ₀) :
    Settles M P μ₀ := by
  sorry

/-! ## 9. Concrete cycles -/

/-- **Five concrete cycles**, all from the empty matching.
* No refusals, `3 × 4`, words `0123, 0123, 1302`: a cycle of length `7`.
* No refusals, `4 × 4`, words `1023, 0123, 0123, 0123`: a cycle of length `12`.
* No refusals, `4 × 5`, words `01324, 01234, 01234, 01234`: a cycle of length `6`.
* With refusals, `3 × 4`, words `0123, 0123, 0132`, a profile that settles without refusals; woman `3`
  refuses all men and all other pairs are acceptable: a cycle of length `6`.
* Short lists, `4 × 4`, short types `012, 10, 10, 10`: a cycle of length `9`.

In the last two markets the acceptable pairs are given in the order of the priority list. -/
theorem concrete_cycles :
    (∃ (M : Market 3 4) (P : Priority 3 4) (σ : Fin 3 → Equiv.Perm (Fin 4)),
      Complete M ∧ HasType M P σ ∧
      profileWords σ = [[0, 1, 2, 3], [0, 1, 2, 3], [1, 3, 0, 2]] ∧
      menLists M = [[1, 0, 2, 3], [2, 1, 0, 3], [0, 1, 3, 2]] ∧
      womenVectors M = [[0, 1, 2], [1, 0, 2], [1, 2, 0], [2, 1, 0]] ∧
      menSequence P = [1, 1, 1, 1, 2, 0, 0, 0, 0, 2, 2, 2] ∧
      EntersCycle M P (fun _ => none) 7) ∧
    (∃ (M : Market 4 4) (P : Priority 4 4) (σ : Fin 4 → Equiv.Perm (Fin 4)),
      Complete M ∧ HasType M P σ ∧
      profileWords σ = [[1, 0, 2, 3], [0, 1, 2, 3], [0, 1, 2, 3], [0, 1, 2, 3]] ∧
      menLists M = [[3, 2, 1, 0], [0, 1, 3, 2], [1, 2, 0, 3], [0, 3, 1, 2]] ∧
      womenVectors M = [[0, 3, 1, 2], [1, 2, 3, 0], [2, 0, 3, 1], [2, 1, 0, 3]] ∧
      menSequence P = [2, 1, 3, 1, 1, 3, 3, 2, 3, 2, 0, 0, 0, 0, 1, 2] ∧
      EntersCycle M P (fun _ => none) 12) ∧
    (∃ (M : Market 4 5) (P : Priority 4 5) (σ : Fin 4 → Equiv.Perm (Fin 5)),
      Complete M ∧ HasType M P σ ∧
      profileWords σ = [[0, 1, 3, 2, 4], [0, 1, 2, 3, 4], [0, 1, 2, 3, 4], [0, 1, 2, 3, 4]] ∧
      menLists M = [[0, 3, 1, 2, 4], [3, 1, 2, 0, 4], [0, 2, 1, 3, 4], [2, 0, 1, 3, 4]] ∧
      womenVectors M =
        [[3, 2, 1, 0], [1, 3, 0, 2], [0, 3, 1, 2], [3, 0, 1, 2], [1, 3, 2, 0]] ∧
      menSequence P = [1, 1, 1, 1, 0, 3, 0, 0, 3, 2, 2, 0, 3, 2, 2, 3, 1, 3, 0, 2] ∧
      EntersCycle M P (fun _ => none) 6) ∧
    (∃ (M : Market 3 4) (P : Priority 3 4) (σ : Fin 3 → Equiv.Perm (Fin 4)),
      (∀ m w, M.ok m w ↔ w ≠ 3) ∧ HasType M P σ ∧ SettlesFromEmpty Complete σ ∧
      profileWords σ = [[0, 1, 2, 3], [0, 1, 2, 3], [0, 1, 3, 2]] ∧
      menLists M = [[0, 2, 1, 3], [2, 0, 1, 3], [0, 3, 1, 2]] ∧
      (womenVectors M).take 3 = [[1, 0, 2], [0, 2, 1], [1, 2, 0]] ∧
      List.Pairwise (fun a b => P a < P b)
        [(2, 0), (1, 2), (2, 2), (1, 0), (0, 0), (0, 2), (2, 1), (1, 1), (0, 1)] ∧
      EntersCycle M P (fun _ => none) 6) ∧
    ∃ (M : Market 4 4) (P : Priority 4 4) (lists : Fin 4 → List (Fin 4)),
      lists = ![[2, 1, 3], [3, 1], [0, 2], [1, 0]] ∧
      (∀ m w, M.ok m w ↔ w ∈ lists m) ∧
      (∀ m, List.Pairwise (fun w w' => M.mrank m w < M.mrank m w') (lists m)) ∧
      womenVectors M = [[1, 2, 3, 0], [3, 0, 1, 2], [1, 2, 0, 3], [0, 1, 2, 3]] ∧
      List.Pairwise (fun a b => P a < P b)
        [(1, 1), (0, 2), (0, 1), (0, 3), (2, 2), (2, 0), (1, 3), (3, 0), (3, 1)] ∧
      (∃ s, letters s = [0, 1, 2] ∧ HasWord M P 0 ⟨3, s⟩) ∧
      (∀ m, m ≠ 0 → ∃ s, letters s = [1, 0] ∧ HasWord M P m ⟨2, s⟩) ∧
      EntersCycle M P (fun _ => none) 9 := by
  sorry

end PriorityOrdersThatForceStableMatching
