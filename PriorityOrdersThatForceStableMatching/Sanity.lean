/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PriorityOrdersThatForceStableMatching.Main
public import Mathlib.Tactic.NormNum

/-!
# Sanity tests

1. For each compared theorem that has hypotheses, objects that satisfy them, and for `run_settles_or_cycles` and
   `unsettled_profile_cycles` objects to which they apply.
2. For each definition of `Challenge.lean`, a test that holds and a test that fails.

The concrete markets come from `Cycles.lean` and `Examples.lean`.
-/

@[expose] public section

namespace PriorityOrdersThatForceStableMatching

namespace Sanity

/-! ## Hypotheses of the compared theorems -/

theorem settlement_without_refusals_nonvacuous :
    ∃ (p q : ℕ) (_ : 1 ≤ p) (_ : 1 ≤ q) (_ : Fin p → Equiv.Perm (Fin q)), True :=
  ⟨3, 4, by decide, by decide, exATypes, trivial⟩

theorem settlement_with_refusals_nonvacuous :
    ∃ (p q : ℕ) (_ : 1 ≤ p) (_ : 1 ≤ q) (_ : Fin p → Equiv.Perm (Fin q)), True :=
  settlement_without_refusals_nonvacuous

theorem run_settles_or_cycles_nonvacuous : ∃ (p q : ℕ) (_ : Market p q) (_ : Priority p q), True :=
  ⟨2, 2, agreeMarket, agreeOrder, trivial⟩

theorem unsettled_profile_cycles_nonvacuous :
    ∃ (p q : ℕ) (_ : 1 ≤ p) (_ : 1 ≤ q) (_ : Market p q → Prop) (_ : Fin p → Equiv.Perm (Fin q)), True :=
  ⟨3, 4, by decide, by decide, Complete, exATypes, trivial⟩

/-- The set that contains only the word `0`. -/
theorem settlement_short_lists_nonvacuous :
    ∃ (S : Set (Σ L : ℕ, Equiv.Perm (Fin L))) (_ : S.Nonempty) (_ : ∀ s ∈ S, 1 ≤ s.1), True :=
  ⟨{⟨1, 1⟩}, Set.singleton_nonempty _, by rintro s rfl; exact le_rfl, trivial⟩

/-- `settlement_short_lists` applied to the set that contains only the word `0`, for the first and the
third statement of its list. -/
theorem settlement_short_lists_application :
    (∀ (p q : ℕ) (M : Market p q) (P : Priority p q),
      IsWordMarket ({⟨1, 1⟩} : Set (Σ L : ℕ, Equiv.Perm (Fin L))) M P → Settles M P fun _ => none) ↔
      ((∀ s ∈ ({⟨1, 1⟩} : Set (Σ L : ℕ, Equiv.Perm (Fin L))), s.2 = 1) ∨
        ∀ s ∈ ({⟨1, 1⟩} : Set (Σ L : ℕ, Equiv.Perm (Fin L))), s.1 ≤ 2) :=
  settlement_short_lists {⟨1, 1⟩} (Set.singleton_nonempty _) (by rintro s rfl; exact le_rfl)
    _ (.head _) _ (.tail _ (.tail _ (.head _)))

/-- The words `012` and `10`. -/
theorem short_lists_cycle_nonvacuous :
    ∃ (s t : Σ L : ℕ, Equiv.Perm (Fin L)) (_ : 3 ≤ s.1) (_ : t.2 ≠ 1), True :=
  ⟨⟨3, 1⟩, ⟨2, swapWord⟩, le_rfl, by decide, trivial⟩

theorem preference_order_settles_nonvacuous :
    ∃ (p q : ℕ) (M : Market p q) (P : Priority p q)
      (_ : HasType M P (fun _ => 1))
      (μ₀ : Fin p → Option (Fin q)) (_ : IsMatching M μ₀), True :=
  ⟨2, 2, agreeMarket, agreeOrder, fun m _ _ hij => agree_follows_preferences m _ _ hij, _,
    isMatching_empty _, trivial⟩

theorem common_ranking_settles_nonvacuous :
    ∃ (p q : ℕ) (M : Market p q) (_ : Priority p q) (_ : ∀ w w', M.wrank w = M.wrank w')
      (μ₀ : Fin p → Option (Fin q)) (_ : IsMatching M μ₀), True :=
  ⟨2, 2, agreeMarket, agreeOrder, fun _ _ => rfl, _, isMatching_empty _, trivial⟩

/-! ## Markets, matchings and the dynamics -/

theorem exists_market : ∃ M : Market 3 3, Complete M := ⟨threeMarket, fun _ _ => trivial⟩

/-- A market records more than the rankings: with one man and one woman the pair can be acceptable or
not. -/
theorem market_not_unique : ¬ Subsingleton (Market 1 1) := fun h => by
  have : (⟨fun _ => 1, fun _ => 1, fun _ _ => True, le_rfl, le_rfl⟩ : Market 1 1) =
      ⟨fun _ => 1, fun _ => 1, fun _ _ => False, le_rfl, le_rfl⟩ := h.elim _ _
  exact (congrArg (fun M : Market 1 1 => M.ok 0 0) this).mp trivial

theorem exists_priority : ∃ P : Priority 1 2, P (0, 1) < P (0, 0) := ⟨waitOrder, by decide⟩

theorem priority_no_ties : ¬ ∃ P : Priority 1 2, P (0, 0) = P (0, 1) :=
  fun ⟨P, h⟩ => absurd (P.injective h) (by decide)

theorem three_complete : Complete threeMarket := fun _ _ => trivial

/-- Woman `3` refuses all men. -/
theorem exD_not_complete : ¬ Complete exDMarket := fun h => h 0 3 rfl

theorem partial_isMatching : IsMatching threeMarket ![some 1, none, some 2] := by
  constructor
  · exact fun _ _ _ => trivial
  · decide

/-- Two men with the same woman. -/
theorem shared_not_isMatching : ¬ IsMatching threeMarket ![some 1, none, some 1] :=
  fun h => absurd (h.2 0 2 1 rfl rfl) (by decide)

/-- An unacceptable pair. -/
theorem refused_not_isMatching : ¬ IsMatching exDMarket ![some 3, none, none] :=
  fun h => h.1 0 3 rfl rfl

theorem single_blocks : Blocks waitMarket (fun _ => none) 0 1 := by decide

theorem better_blocks : Blocks waitMarket (fun _ => some 1) 0 0 := by decide

/-- A man does not leave his partner for a worse woman. -/
theorem worse_not_blocks : ¬ Blocks waitMarket (fun _ => some 0) 0 1 := by decide

/-- A matched pair does not block. -/
theorem matched_not_blocks : ¬ Blocks waitMarket (fun _ => some 0) 0 0 := by decide

/-- An unacceptable pair does not block. -/
theorem refused_not_blocks : ¬ Blocks exDMarket (fun _ => none) 0 3 := by decide

/-- Woman `1` holds man `0` and does not leave him for man `1`. -/
theorem refusing_woman_not_blocks : ¬ Blocks agreeMarket ![some 1, none] 1 1 :=
  fun h => absurd (h.2.2 0 rfl) (by decide)

theorem favourite_isStable : IsStable waitMarket fun _ => some 0 := wait_isStable

theorem empty_not_isStable : ¬ IsStable waitMarket fun _ => none :=
  fun h => h.2 0 0 (by decide)

/-- The first step takes the first pair on the list, with the worse woman. -/
theorem wait_step : Step waitMarket waitOrder (fun _ => none) fun _ => some 1 := by decide

/-- The pair with the better woman blocks too, but it comes later on the list. -/
theorem wait_not_step : ¬ Step waitMarket waitOrder (fun _ => none) fun _ => some 0 := by decide

/-- Man `2` takes woman `2` from man `1`, who becomes single. -/
theorem abandoned_step :
    Step exDMarket exDOrder ![some 0, some 2, none] ![some 0, none, some 2] := by decide +kernel

theorem wait_run_settles : Settles waitMarket waitOrder fun _ => none := wait_settles

theorem three_not_settles : ¬ Settles threeMarket threeOrder fun _ => none :=
  CyclesForever.not_settles ⟨_, three_entersCycle⟩

theorem exA_cycle_seven : EntersCycle exAMarket exAOrder (fun _ => none) 7 := exA_entersCycle

theorem wait_not_entersCycle (T : ℕ) : ¬ EntersCycle waitMarket waitOrder (fun _ => none) T :=
  fun h => CyclesForever.not_settles ⟨T, h⟩ wait_settles

theorem three_cyclesForever : CyclesForever threeMarket threeOrder fun _ => none :=
  ⟨_, three_entersCycle⟩

theorem wait_not_cyclesForever : ¬ CyclesForever waitMarket waitOrder fun _ => none :=
  fun h => h.not_settles wait_settles

/-! ## Order types and settling profiles -/

theorem letters_swapWord : letters swapWord = [1, 0] := by decide

theorem letters_swapWord_ne : letters swapWord ≠ [0, 1] := by decide

theorem wait_type : HasType waitMarket waitOrder fun _ => swapWord := wait_hasType

/-- The list does not follow the man's preferences. -/
theorem wait_not_type_identity : ¬ HasType waitMarket waitOrder fun _ => 1 :=
  fun h => absurd (h 0 (by decide : (0 : Fin 2) < 1)) (by decide)

theorem one_one_settles_empty : SettlesFromEmpty (fun _ : Market 1 1 => True) fun _ => 1 :=
  fun M P hR hσ => one_one_settlesFromEvery (fun _ => True) (fun _ => 1) M P hR hσ _ (isMatching_empty M)

/-- The words `012, 012, 021`. -/
theorem three_not_settles_empty : ¬ SettlesFromEmpty Complete threeTypes :=
  fun h => three_not_settles (h _ _ three_complete three_hasType)

/-- The words `0123, 0123, 0132`, with refusals. -/
theorem exD_not_settles_empty : ¬ SettlesFromEmpty (fun _ => True) exDTypes :=
  fun h => CyclesForever.not_settles ⟨_, exD_entersCycle⟩ (h _ _ trivial exD_hasType)

theorem one_one_settles_every : SettlesFromEvery (fun _ : Market 1 1 => True) fun _ => 1 :=
  one_one_settlesFromEvery _ _

theorem three_not_settles_every : ¬ SettlesFromEvery Complete threeTypes :=
  fun h => three_not_settles (h _ _ three_complete three_hasType _ (isMatching_empty _))

/-! The words used below: `exATypes 2` is `1302` and `exBTypes 0` is `1023`. -/

theorem head_1302 : Head (exATypes 2) 1 3 := by unfold Head; decide

theorem not_head_1302 : ¬ Head (exATypes 2) 1 0 := by unfold Head; decide

theorem almostIncreasing_1023 : AlmostIncreasing (exBTypes 0) := by unfold AlmostIncreasing; decide

theorem not_almostIncreasing_1302 : ¬ AlmostIncreasing (exATypes 2) := by
  unfold AlmostIncreasing; decide

theorem delayLeOne_1023 : DelayLeOne (exBTypes 0) := by unfold DelayLeOne; decide

theorem not_delayLeOne_1302 : ¬ DelayLeOne (exATypes 2) := by unfold DelayLeOne; decide

theorem delayPos_1023 : DelayPos (exBTypes 0) := by unfold DelayPos; decide

theorem not_delayPos_identity : ¬ DelayPos (1 : Equiv.Perm (Fin 4)) := by unfold DelayPos; decide

/-! ## Short types -/

theorem wait_word : HasWord waitMarket waitOrder 0 ⟨2, swapWord⟩ := wait_hasWord

theorem wait_not_word_identity : ¬ HasWord waitMarket waitOrder 0 ⟨2, 1⟩ := wait_not_hasWord

theorem wait_isWordMarket : IsWordMarket {⟨2, swapWord⟩} waitMarket waitOrder := by
  intro m _
  obtain rfl : m = 0 := Subsingleton.elim _ _
  exact ⟨_, rfl, wait_hasWord⟩

theorem wait_not_isWordMarket : ¬ IsWordMarket {⟨2, 1⟩} waitMarket waitOrder := by
  intro h
  obtain ⟨s, rfl, hs⟩ := h 0 ⟨0, trivial⟩
  exact wait_not_hasWord hs

/-- A man without an acceptable woman does not matter. -/
theorem lonely_isWordMarket :
    IsWordMarket ∅ ⟨fun _ => 1, fun _ => 1, fun _ _ => False, le_rfl, by decide⟩ waitOrder :=
  fun _ ⟨_, h⟩ => h.elim

/-! ## Counting profiles and writing down markets -/

theorem countUpToMen_swapped :
    countUpToMen {![1, swapWord], ![swapWord, 1]} = 1 := by
  have h : (Finset.univ : Finset (Fin 2)).val.map ![1, swapWord] =
      (Finset.univ : Finset (Fin 2)).val.map ![swapWord, 1] := by decide
  rw [countUpToMen, Set.image_pair, h, Set.pair_eq_singleton, Set.ncard_singleton]

theorem countUpToMen_swapped_ne :
    countUpToMen {![1, swapWord], ![swapWord, 1]} ≠ 2 := by
  rw [countUpToMen_swapped]; decide

theorem exA_profileWords :
    profileWords exATypes = [[0, 1, 2, 3], [0, 1, 2, 3], [1, 3, 0, 2]] := by decide +kernel

theorem exA_profileWords_ne :
    profileWords exATypes ≠ [[0, 1, 2, 3], [0, 1, 2, 3], [0, 1, 2, 3]] := by decide +kernel

/-- Man `0` ranks woman `1` first, woman `0` second. -/
theorem exA_menLists : menLists exAMarket = [[1, 0, 2, 3], [2, 1, 0, 3], [0, 1, 3, 2]] := by
  decide +kernel

theorem exC_menLists_ne_ranks : menLists exCMarket ≠
    List.ofFn fun m => List.ofFn fun w => (exCMarket.mrank m w).val := by decide +kernel

theorem exA_womenVectors :
    womenVectors exAMarket = [[0, 1, 2], [1, 0, 2], [1, 2, 0], [2, 1, 0]] := by decide +kernel

theorem exA_womenVectors_ne :
    womenVectors exAMarket ≠ [[0, 1, 2], [0, 1, 2], [0, 1, 2], [0, 1, 2]] := by decide +kernel

theorem exA_menSequence : menSequence exAOrder = [1, 1, 1, 1, 2, 0, 0, 0, 0, 2, 2, 2] := by
  decide +kernel

theorem exA_menSequence_ne : menSequence exAOrder ≠ [0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2] := by
  decide +kernel

end Sanity

end PriorityOrdersThatForceStableMatching
