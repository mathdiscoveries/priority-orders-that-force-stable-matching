/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module


public import PriorityOrdersThatForceStableMatching.NecessityShort
public import PriorityOrdersThatForceStableMatching.Cycles
public import PriorityOrdersThatForceStableMatching.Examples
public import Mathlib.Tactic.TFAE
public import Mathlib.Data.Set.Card

/-!
# The classification

Theorems I, II and III (`settlement_without_refusals`, `settlement_with_refusals`,
`settlement_short_lists`), all three together (`settlement_classification`), the sharper form of the last part
of Theorem III (`short_lists_cycle`), the exact limit for the length of lists (`list_length_two_limit`) and
the five concrete cycles (`concrete_cycles`).
-/

@[expose] public section

namespace PriorityOrdersThatForceStableMatching

variable {p q : ℕ}

theorem SettlesFromEvery.fromEmpty {R : Market p q → Prop} {σ : Fin p → Equiv.Perm (Fin q)}
    (h : SettlesFromEvery R σ) : SettlesFromEmpty R σ :=
  fun M P hR hσ => h M P hR hσ _ (isMatching_none M)

/-- Settling with refusals allowed includes the markets without refusals. -/
theorem SettlesFromEvery.of_refusals {R : Market p q → Prop} {σ : Fin p → Equiv.Perm (Fin q)}
    (h : SettlesFromEvery (fun _ => True) σ) : SettlesFromEvery R σ :=
  fun M P _ hσ => h M P trivial hσ

theorem tfae_of {a b c : Prop} (h1 : b → a) (h2 : a → c) (h3 : c → b) : List.TFAE [a, b, c] := by
  tfae_have 2 → 1 := h1
  tfae_have 1 → 3 := h2
  tfae_have 3 → 2 := h3
  tfae_finish

/-- A word that begins with `0, …, q - 2` is the identity. -/
theorem one_of_prefix {s : Equiv.Perm (Fin q)} (h : ∀ i, i.val < q - 1 → (s i).val = i.val) : s = 1 := by
  ext i
  rw [Equiv.Perm.one_apply]
  by_cases hi : i.val < q - 1
  · exact h i hi
  · by_contra hne
    have h1 := h (s i) (by omega)
    exact hne (congrArg Fin.val (s.injective (Fin.ext h1)))

instance {q : ℕ} (s : Equiv.Perm (Fin q)) (a b : ℕ) : Decidable (Head s a b) :=
  inferInstanceAs (Decidable (∀ _ : Fin q, _ ∧ _))

instance {q : ℕ} (s : Equiv.Perm (Fin q)) : Decidable (AlmostIncreasing s) :=
  inferInstanceAs (Decidable (∀ _ _ : Fin q, _))

instance {q : ℕ} (s : Equiv.Perm (Fin q)) : Decidable (DelayLeOne s) :=
  inferInstanceAs (Decidable (∀ _ : Fin q, _))

instance {q : ℕ} (s : Equiv.Perm (Fin q)) : Decidable (DelayPos s) :=
  inferInstanceAs (Decidable (∃ _ : Fin q, _))

theorem heads_word3 : ∀ s : Equiv.Perm (Fin 3), (Head s 0 1 ↔ AlmostIncreasing s ∧ ¬ DelayPos s) ∧
    (Head s 1 0 ↔ AlmostIncreasing s ∧ DelayPos s ∧ DelayLeOne s) ∧
    (Head s 1 2 ↔ AlmostIncreasing s ∧ DelayPos s ∧ ¬ DelayLeOne s) ∧
    (¬ DelayPos s → DelayLeOne s) := by decide +kernel

/-- For three women conditions (B) of Theorem I and (B') of Theorem II agree. -/
theorem heads_iff_words {σ : Fin p → Equiv.Perm (Fin 3)} :
    ((∀ m, Head (σ m) 0 1 ∨ Head (σ m) 1 0) ∨ ∃ m, Head (σ m) 1 2 ∧ ∀ m', m' ≠ m → Head (σ m') 0 1) ↔
      (∀ m, AlmostIncreasing (σ m)) ∧ ((∀ m, DelayLeOne (σ m)) ∨ ∃! m, DelayPos (σ m)) := by
  have h := fun m => heads_word3 (σ m)
  constructor
  · rintro (h1 | ⟨m, h1, h2⟩)
    · refine ⟨fun m => ?_, .inl fun m => ?_⟩ <;> have h3 := h m <;> have h4 := h1 m <;> tauto
    · refine ⟨fun k => ?_, .inr ⟨m, ?_, fun k hk => ?_⟩⟩
      · by_cases hk : k = m
        · subst hk
          have h3 := h k
          tauto
        · have h3 := h k
          have h4 := h2 k hk
          tauto
      · have h3 := h m
        tauto
      · by_contra hne
        have h3 := h k
        have h4 := h2 k hne
        tauto
  · rintro ⟨h1, h2 | ⟨m, h2, h3⟩⟩
    · left
      intro m
      by_cases h3 : DelayPos (σ m)
      · exact .inr ((h m).2.1.2 ⟨h1 m, h3, h2 m⟩)
      · exact .inl ((h m).1.2 ⟨h1 m, h3⟩)
    · have h4 : ∀ k, k ≠ m → Head (σ k) 0 1 := fun k hk =>
        (h k).1.2 ⟨h1 k, fun h7 => hk (h3 k h7)⟩
      by_cases h7 : DelayLeOne (σ m)
      · left
        intro k
        by_cases hk : k = m
        · subst hk
          exact .inr ((h k).2.1.2 ⟨h1 k, h2, h7⟩)
        · exact .inl (h4 k hk)
      · exact .inr ⟨m, (h m).2.2.1.2 ⟨h1 m, h2, h7⟩, h4⟩

theorem settlesFromEvery_of_condB (hpq : min p q = 3) {σ : Fin p → Equiv.Perm (Fin q)}
    (h : (∀ m, Head (σ m) 0 1 ∨ Head (σ m) 1 0) ∨
      ∃ m, Head (σ m) 1 2 ∧ ∀ m', m' ≠ m → Head (σ m') 0 1) : SettlesFromEvery Complete σ := by
  rcases min_choice p q with h5 | h5
  · obtain rfl : p = 3 := by omega
    exact settlesFromEvery_of_heads (by omega) h
  · obtain rfl : q = 3 := by omega
    obtain ⟨h1, h2⟩ := heads_iff_words.1 h
    exact (settlesFromEvery_of_words hpq h1 h2).of_refusals

theorem settlesFromEvery_of_condA {σ : Fin p → Equiv.Perm (Fin q)}
    (h : ∀ m i, i.val < min (p - 1) q → (σ m i).val = i.val) : SettlesFromEvery Complete σ := by
  rcases le_total p q with h1 | h1
  · exact settlesFromEvery_of_prefix h1 h
  · exact (settlesFromEvery_one fun m => one_of_prefix fun i hi => h m i (by omega)).of_refusals

/-- **Theorem I, no refusals.** Let `σ` be a profile for `p` men and `q` women. In the first two cases,
settling from the empty matching, settling from every start and the displayed condition are equivalent.
* `min p q ≥ 4`: every word begins with `0, 1, …, h - 1` in this order, where `h = min (p - 1) q`.
* `min p q = 3`: every head is `01` or `10`, or exactly one head is `12` and all other heads are `01`.
* `min p q ≤ 2`: every profile settles from every start. -/
theorem General.settlement_without_refusals (p q : ℕ) (σ : Fin p → Equiv.Perm (Fin q)) :
    (4 ≤ min p q →
      List.TFAE [SettlesFromEmpty Complete σ, SettlesFromEvery Complete σ,
        ∀ m i, i.val < min (p - 1) q → (σ m i).val = i.val]) ∧
    (min p q = 3 →
      List.TFAE [SettlesFromEmpty Complete σ, SettlesFromEvery Complete σ,
        (∀ m, Head (σ m) 0 1 ∨ Head (σ m) 1 0) ∨
          ∃ m, Head (σ m) 1 2 ∧ ∀ m', m' ≠ m → Head (σ m') 0 1]) ∧
    (min p q ≤ 2 → SettlesFromEvery Complete σ) :=
  ⟨fun _ => tfae_of (·.fromEmpty) (prefix_of_settles (by omega) (by omega)) settlesFromEvery_of_condA,
    fun h => tfae_of (·.fromEmpty) (heads_of_settles (by omega) (by omega)) (settlesFromEvery_of_condB h),
    fun h _ _ _ _ _ hμ₀ => settles_of_min_le_two h hμ₀⟩

/-- **Theorem II, refusals allowed.** Let `σ` be a profile for `p` men and `q` women. In the first two
cases, settling from the empty matching, settling from every start and the displayed condition are
equivalent.
* `min p q ≥ 4`: every word is the identity.
* `min p q = 3`: every word is almost increasing, and either all delays are at most `1` or exactly one man
  has a positive delay.
* `min p q ≤ 2`: every profile settles from every start. -/
theorem General.settlement_with_refusals (p q : ℕ) (σ : Fin p → Equiv.Perm (Fin q)) :
    (4 ≤ min p q →
      List.TFAE [SettlesFromEmpty (fun _ => True) σ, SettlesFromEvery (fun _ => True) σ,
        ∀ m, σ m = 1]) ∧
    (min p q = 3 →
      List.TFAE [SettlesFromEmpty (fun _ => True) σ, SettlesFromEvery (fun _ => True) σ,
        (∀ m, AlmostIncreasing (σ m)) ∧
          ((∀ m, DelayLeOne (σ m)) ∨ ∃! m, DelayPos (σ m))]) ∧
    (min p q ≤ 2 → SettlesFromEvery (fun _ => True) σ) :=
  ⟨fun _ => tfae_of (·.fromEmpty) (one_of_settles (by omega) (by omega)) settlesFromEvery_one,
    fun h => tfae_of (·.fromEmpty) (words_of_settles (by omega) (by omega)) fun h1 =>
      settlesFromEvery_of_words h h1.1 h1.2,
    fun h _ _ _ _ _ hμ₀ => settles_of_min_le_two h hμ₀⟩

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
  refine tfae_of (fun h p q M P hM => h p q M P hM _ (isMatching_none M)) (fun h => ?_)
    fun h p q M P hM μ₀ hμ₀ => settles_of_isWordMarket h hM hμ₀
  by_contra hc
  push Not at hc
  obtain ⟨⟨t, ht, ht1⟩, s, hs, hs2⟩ := hc
  obtain ⟨p, q, M, P, h1, h2⟩ := short_lists_not_settle s t hs2 ht1
  refine h2 (h p q M P fun m _ => ?_)
  rcases h1 m with h3 | h3
  · exact ⟨s, hs, h3⟩
  · exact ⟨t, ht, h3⟩

/-- **The classification.** Which within-man orders of a priority list force the blocking-pair dynamics to
settle, for all numbers of men and women: Theorem I without refusals, Theorem II with refusals allowed, and
Theorem III for sets of short types. All rankings, all interleavings of different men's pairs and, in the
last two parts, all sets of acceptable pairs of the kind described are quantified over. With refusals and
at least four agents on each side, only the men's own preference orders force settling. -/
theorem General.settlement_classification :
    (∀ (p q : ℕ) (σ : Fin p → Equiv.Perm (Fin q)),
      (4 ≤ min p q →
        List.TFAE [SettlesFromEmpty Complete σ, SettlesFromEvery Complete σ,
          ∀ m i, i.val < min (p - 1) q → (σ m i).val = i.val]) ∧
      (min p q = 3 →
        List.TFAE [SettlesFromEmpty Complete σ, SettlesFromEvery Complete σ,
          (∀ m, Head (σ m) 0 1 ∨ Head (σ m) 1 0) ∨
            ∃ m, Head (σ m) 1 2 ∧ ∀ m', m' ≠ m → Head (σ m') 0 1]) ∧
      (min p q ≤ 2 → SettlesFromEvery Complete σ)) ∧
    (∀ (p q : ℕ) (σ : Fin p → Equiv.Perm (Fin q)),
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
          (∀ s ∈ S, s.2 = 1) ∨ ∀ s ∈ S, s.1 ≤ 2]) :=
  ⟨General.settlement_without_refusals, General.settlement_with_refusals, settlement_short_lists⟩

/-- For every word `s` of length at least `3` and every word `t` that is not an identity, `s = t` allowed,
there is a market in which every man's short type is `s` or `t` and whose run from the empty matching
cycles forever. -/
theorem short_lists_cycle (s t : Σ L : ℕ, Equiv.Perm (Fin L)) (hs : 3 ≤ s.1) (ht : t.2 ≠ 1) :
    ∃ (p q : ℕ) (M : Market p q) (P : Priority p q),
      (∀ m, HasWord M P m s ∨ HasWord M P m t) ∧ CyclesForever M P fun _ => none := by
  obtain ⟨p, q, M, P, h1, h2⟩ := short_lists_not_settle s t hs ht
  exact ⟨p, q, M, P, h1, (not_settles_iff (isMatching_none M)).1 h2⟩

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
  classical
  refine ⟨fun p q M P h μ₀ hμ₀ => settles_of_short (fun m u v w hu hv hw => ?_) hμ₀, ?_⟩
  · by_contra hc
    push Not at hc
    have h1 : ({u, v, w} : Finset (Fin q)).card = 3 := Finset.card_eq_three.2 ⟨u, v, w, hc.1, hc.2.1, hc.2.2, rfl⟩
    have h2 : (({u, v, w} : Finset (Fin q)) : Set (Fin q)).ncard ≤ {w | M.ok m w}.ncard :=
      Set.ncard_le_ncard (by
        intro x hx
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
        rcases hx with rfl | rfl | rfl
        exacts [hu, hv, hw]) (Set.toFinite _)
    rw [Set.ncard_coe_finset, h1] at h2
    have := h m
    omega
  · have hcard : ∀ m, {w | exEMarket.ok m w}.ncard = (Finset.univ.filter fun w => exEMarket.ok m w).card := by
      intro m
      rw [← Set.ncard_coe_finset]
      simp
    refine ⟨4, 4, exEMarket, exEOrder, 0, ?_, fun m hm => ?_, by decide +kernel, _, exE_entersCycle⟩
    · rw [hcard]
      decide +kernel
    · rw [hcard]
      revert m
      decide +kernel

/-- The profile `0123, 0123, 0132` settles without refusals. -/
theorem exD_settles : SettlesFromEmpty Complete exDTypes :=
  (settlesFromEvery_of_condB rfl (.inl (by decide +kernel))).fromEmpty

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
  refine ⟨⟨exAMarket, exAOrder, exATypes, fun _ _ => trivial, exA_hasType, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, exA_entersCycle⟩,
    ⟨exBMarket, exBOrder, exBTypes, fun _ _ => trivial, exB_hasType, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, exB_entersCycle⟩,
    ⟨exCMarket, exCOrder, exCTypes, fun _ _ => trivial, exC_hasType, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, exC_entersCycle⟩,
    ⟨exDMarket, exDOrder, exDTypes, fun _ _ => Iff.rfl, exD_hasType, exD_settles, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, exD_entersCycle⟩,
    ⟨exEMarket, exEOrder, _, rfl, fun _ _ => Iff.rfl, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, exE_entersCycle⟩⟩
  · have h1 : ∀ w, exEMarket.ok 0 w ↔ ∃ i, (![2, 1, 3] : Fin 3 → Fin 4) i = w := by decide +kernel
    have h2 : ∀ i j, i < j → exEOrder (0, (![2, 1, 3] : Fin 3 → Fin 4) i) < exEOrder (0, (![2, 1, 3] : Fin 3 → Fin 4) j) := by decide +kernel
    exact ⟨1, by decide, ⟨![2, 1, 3], by decide⟩, h1, fun i j h => h2 i j h, by decide +kernel⟩
  · let f : Fin 4 → Fin 2 → Fin 4 := ![![0, 1], ![1, 3], ![2, 0], ![0, 1]]
    have h1 : ∀ m, m ≠ 0 → ∀ w, exEMarket.ok m w ↔ ∃ i, f m i = w := by decide +kernel
    have h2 : ∀ m, m ≠ 0 → ∀ i j, i < j → exEOrder (m, f m i) < exEOrder (m, f m j) := by decide +kernel
    have h3 : ∀ m, m ≠ 0 → Function.Injective (f m) := by decide +kernel
    have h4 : ∀ m, m ≠ 0 → ∀ i j, swapWord i < swapWord j ↔ exEMarket.mrank m (f m i) < exEMarket.mrank m (f m j) := by decide +kernel
    exact fun m hm => ⟨swapWord, by decide, ⟨f m, h3 m hm⟩, h1 m hm, fun i j h => h2 m hm i j h, h4 m hm⟩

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
    (min p q ≤ 2 → SettlesFromEvery Complete σ) :=
  General.settlement_without_refusals p q σ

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
    (min p q ≤ 2 → SettlesFromEvery (fun _ => True) σ) :=
  General.settlement_with_refusals p q σ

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
          (∀ s ∈ S, s.2 = 1) ∨ ∀ s ∈ S, s.1 ≤ 2]) :=
  ⟨settlement_without_refusals, settlement_with_refusals, settlement_short_lists⟩

end PriorityOrdersThatForceStableMatching
