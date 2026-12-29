/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module


public import PriorityOrdersThatForceStableMatching.Classification
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi

/-!
# Words by their delay, and counting tools

An almost increasing word is determined by the place of the letter `0`: it is `Fin.cycleRange d` for the delay
`d` (`exists_cycleRange`). So the settling profiles with refusals, for `min p q = 3`, are given by the vectors
of delays that satisfy `DelayVector` (`settles_iff_delays`). The other lemmas count profiles whose words lie
in given classes.
-/

@[expose] public section

namespace PriorityOrdersThatForceStableMatching

theorem one_of_strictMono {q : ℕ} {s : Equiv.Perm (Fin q)} (h : StrictMono s) : s = 1 := by
  by_contra hc
  obtain ⟨a, b, hab, h1⟩ := exists_inversion hc
  have h2 := h h1
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h2
  exact lt_asymm hab h2

theorem cycleRange_val {n : ℕ} (d j : Fin (n + 1)) : (d.cycleRange j).val =
    if j < d then j.val + 1 else if j = d then 0 else j.val := by
  split_ifs with h1 h2
  · exact Fin.coe_cycleRange_of_lt h1
  · rw [h2, Fin.cycleRange_self]
    rfl
  · rw [Fin.cycleRange_of_gt (lt_of_le_of_ne (not_lt.1 h1) (Ne.symm h2))]

theorem cycleRange_almostIncreasing {n : ℕ} (d : Fin (n + 1)) : AlmostIncreasing d.cycleRange := by
  intro i j hij hi hj
  rw [cycleRange_val] at hi hj
  rw [Fin.lt_def, cycleRange_val, cycleRange_val]
  have h1 : i.val < j.val := hij
  simp only [Fin.lt_def, Fin.ext_iff] at hi hj ⊢
  split_ifs at hi hj ⊢ <;> omega

theorem cycleRange_delay {n : ℕ} (d : Fin (n + 1)) :
    (DelayLeOne d.cycleRange ↔ d.val ≤ 1) ∧ (DelayPos d.cycleRange ↔ 0 < d.val) := by
  have h : ∀ i : Fin (n + 1), (d.cycleRange i).val = 0 ↔ i = d := by
    intro i
    rw [cycleRange_val]
    split_ifs with h1 h2
    · exact ⟨fun h2 => (by simp at h2), fun h2 => absurd h2 h1.ne⟩
    · exact ⟨fun _ => h2, fun _ => rfl⟩
    · refine ⟨fun h3 => absurd ?_ h1, fun h3 => absurd h3 h2⟩
      have h4 : i.val ≠ d.val := fun h4 => h2 (Fin.ext h4)
      exact Fin.lt_def.2 (by omega)
  constructor
  · exact ⟨fun h1 => h1 d ((h d).2 rfl), fun h1 i hi => by rwa [(h i).1 hi]⟩
  · constructor
    · rintro ⟨i, hi, h1⟩
      rwa [(h i).1 hi] at h1
    · exact fun h1 => ⟨d, (h d).2 rfl, h1⟩

theorem cycleRange_inj {n : ℕ} {d d' : Fin (n + 1)} (h : d.cycleRange = d'.cycleRange) : d = d' := by
  have h1 : d'.cycleRange d = 0 := by rw [← h, Fin.cycleRange_self]
  rw [← Fin.cycleRange_self d'] at h1
  exact d'.cycleRange.injective h1

/-- An almost increasing word is given by its delay. -/
theorem exists_cycleRange {n : ℕ} {s : Equiv.Perm (Fin (n + 1))} (h : AlmostIncreasing s) :
    ∃ d : Fin (n + 1), s = d.cycleRange := by
  refine ⟨s.symm 0, ?_⟩
  set d := s.symm 0 with hd
  have hs : s d = 0 := by simp [hd]
  have ht : d.cycleRange.symm 0 = d := by rw [Equiv.symm_apply_eq, Fin.cycleRange_self]
  have h1 : StrictMono (d.cycleRange.symm.trans s) := by
    intro a b hab
    have hb : b ≠ 0 := fun hb => by rw [hb] at hab; exact absurd hab (Fin.not_lt_zero a)
    have hne : ∀ x : Fin (n + 1), x ≠ 0 → s (d.cycleRange.symm x) ≠ 0 := fun x hx h2 => by
      rw [← hs] at h2
      have h3 := s.injective h2
      rw [Equiv.symm_apply_eq, Fin.cycleRange_self] at h3
      exact hx h3
    simp only [Equiv.trans_apply]
    by_cases ha : a = 0
    · rw [ha, ht, hs]
      exact Fin.pos_of_ne_zero (hne b hb)
    · refine h _ _ ?_ (fun h2 => hne a ha (Fin.ext h2)) (fun h2 => hne b hb (Fin.ext h2))
      exact (cycleRange_almostIncreasing d).symm_lt (fun h2 => ha (Fin.ext h2)) hab
  have h2 := one_of_strictMono h1
  ext x
  have h3 := congrArg (fun π : Equiv.Perm (Fin (n + 1)) => π (d.cycleRange x)) h2
  simp only [Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.Perm.one_apply] at h3
  rw [h3]

/-- The vectors of delays that Theorem II, (B') allows. -/
def DelayVector {p n : ℕ} (d : Fin p → Fin (n + 1)) : Prop :=
  (∀ m, (d m).val ≤ 1) ∨ ∃! m, 0 < (d m).val

theorem settles_iff_delays {p n : ℕ} (h : min p (n + 1) = 3) (σ : Fin p → Equiv.Perm (Fin (n + 1))) :
    SettlesFromEmpty (fun _ => True) σ ↔ ∃ d, DelayVector d ∧ (fun m => (d m).cycleRange) = σ := by
  have h0 : SettlesFromEmpty (fun _ => True) σ ↔ (∀ m, AlmostIncreasing (σ m)) ∧
      ((∀ m, DelayLeOne (σ m)) ∨ ∃! m, DelayPos (σ m)) :=
    ((General.settlement_with_refusals p (n + 1) σ).2.1 h).out 1 3
  rw [h0]
  constructor
  · rintro ⟨h1, h2⟩
    choose d hd using fun m => exists_cycleRange (h1 m)
    obtain rfl : σ = fun m => (d m).cycleRange := funext hd
    refine ⟨d, ?_, rfl⟩
    simpa only [DelayVector, (cycleRange_delay _).1, (cycleRange_delay _).2] using h2
  · rintro ⟨d, h1, rfl⟩
    refine ⟨fun m => cycleRange_almostIncreasing _, ?_⟩
    simpa only [DelayVector, (cycleRange_delay _).1, (cycleRange_delay _).2] using h1

/-! ## Counting -/

theorem ncard_forall {α : Type} (p : ℕ) (Q : α → Prop) :
    {σ : Fin p → α | ∀ m, Q (σ m)}.ncard = {s | Q s}.ncard ^ p := by
  have h1 : Nat.card {σ : Fin p → α // ∀ m, Q (σ m)} = Nat.card (Fin p → {s // Q s}) :=
    Nat.card_congr (Equiv.subtypePiEquivPi (p := fun _ => Q))
  rw [Nat.card_fun, Nat.card_fin] at h1
  exact h1

/-- The words that begin with `0, …, h - 1`. -/
theorem ncard_prefix (q h : ℕ) :
    {s : Equiv.Perm (Fin q) | ∀ i, i.val < h → (s i).val = i.val}.ncard = Nat.factorial (q - h) := by
  classical
  have h1 := Fintype.card_congr (Equiv.Perm.subtypeEquivSubtypePerm fun i : Fin q => ¬ i.val < h)
  rw [Fintype.card_perm, Fintype.card_subtype_compl, Fintype.card_fin] at h1
  have h2 : Fintype.card {i : Fin q // i.val < h} = min h q := by
    rcases le_total h q with h3 | h3
    · rw [min_eq_left h3]
      refine Eq.trans ?_ (Fintype.card_fin h)
      exact Fintype.card_congr ⟨fun i => ⟨i.1.1, i.2⟩, fun i => ⟨⟨i.1, i.2.trans_le h3⟩, i.2⟩,
        fun _ => rfl, fun _ => rfl⟩
    · rw [min_eq_right h3, Fintype.card_subtype, Finset.filter_true_of_mem fun i _ => i.2.trans_le h3]
      simp
  rw [h2, show q - min h q = q - h by omega] at h1
  rw [h1, ← Nat.card_eq_fintype_card]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun s => ?_)
  simp only [not_not, Fin.ext_iff]
  rfl

theorem head_zero_one_iff {q : ℕ} (s : Equiv.Perm (Fin q)) :
    Head s 0 1 ↔ ∀ i, i.val < 2 → (s i).val = i.val := by
  constructor
  · intro h i hi
    rcases Nat.lt_or_ge i.val 1 with h1 | h1
    · rw [(h i).1 (by omega)]
      omega
    · rw [(h i).2 (by omega)]
      omega
  · exact fun h i => ⟨fun hi => by rw [h i (by omega), hi], fun hi => by rw [h i (by omega), hi]⟩

/-- Every possible head belongs to the same number of words. -/
theorem ncard_head {q : ℕ} {a b : ℕ} (ha : a < q) (hb : b < q) (hab : a ≠ b) (hq : 2 ≤ q) :
    {s : Equiv.Perm (Fin q) | Head s a b}.ncard = Nat.factorial (q - 2) := by
  rw [← ncard_prefix q 2]
  have h1 : Function.Injective ![(⟨a, ha⟩ : Fin q), ⟨b, hb⟩] := by
    intro x y h
    fin_cases x <;> fin_cases y <;> simp_all
  have h2 : Function.Injective ![(⟨0, by omega⟩ : Fin q), ⟨1, by omega⟩] := by
    intro x y h
    fin_cases x <;> fin_cases y <;> simp_all
  obtain ⟨π, hπ⟩ := exists_perm_extend h1 h2
  have hπ0 : π ⟨a, ha⟩ = ⟨0, by omega⟩ := hπ 0
  have hπ1 : π ⟨b, hb⟩ = ⟨1, by omega⟩ := hπ 1
  refine Set.ncard_congr (fun s _ => s.trans π) (fun s hs => ?_) (fun s s' _ _ h => ?_) fun s hs => ?_
  · change ∀ i, _
    rw [← head_zero_one_iff]
    intro i
    refine ⟨fun hi => ?_, fun hi => ?_⟩
    · rw [Equiv.trans_apply, show s i = ⟨a, ha⟩ from Fin.ext ((hs i).1 hi), hπ0]
    · rw [Equiv.trans_apply, show s i = ⟨b, hb⟩ from Fin.ext ((hs i).2 hi), hπ1]
  · ext x
    have := congrArg (fun t : Equiv.Perm (Fin q) => t x) h
    exact congrArg Fin.val (π.injective this)
  · have h3 := (head_zero_one_iff s).2 hs
    refine ⟨s.trans π.symm, fun i => ⟨fun hi => ?_, fun hi => ?_⟩, by ext; simp⟩
    · rw [Equiv.trans_apply, show s i = π ⟨a, ha⟩ from (Fin.ext ((h3 i).1 hi)).trans hπ0.symm]
      simp
    · rw [Equiv.trans_apply, show s i = π ⟨b, hb⟩ from (Fin.ext ((h3 i).2 hi)).trans hπ1.symm]
      simp

/-- Profiles are counted by the classes `cl s` of their words. -/
theorem ncard_classes {α κ : Type} [Finite α] [Fintype κ] [DecidableEq κ] (p : ℕ) (cl : α → κ) (F : ℕ)
    (L : Finset (Fin p → κ)) (hL : ∀ c ∈ L, ∀ m, {s | cl s = c m}.ncard = F) :
    {σ : Fin p → α | (fun m => cl (σ m)) ∈ L}.ncard = L.card * F ^ p := by
  classical
  let _ := Fintype.ofFinite α
  have h1 : {σ : Fin p → α | (fun m => cl (σ m)) ∈ L} =
      ((Finset.univ.filter fun σ : Fin p → α => (fun m => cl (σ m)) ∈ L : Finset _) : Set _) := by
    ext σ
    simp
  rw [h1, Set.ncard_coe_finset,
    Finset.card_eq_sum_card_fiberwise (f := fun σ : Fin p → α => fun m => cl (σ m)) (t := L)
      (fun σ hσ => by simpa using hσ),
    Finset.sum_const_nat (m := F ^ p)]
  intro c hc
  have h2 : (Finset.univ.filter fun σ : Fin p → α => (fun m => cl (σ m)) ∈ L).filter
      (fun σ => (fun m => cl (σ m)) = c) = Fintype.piFinset fun m => Finset.univ.filter fun s => cl s = c m := by
    ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
    exact ⟨fun h m => congrFun h.2 m, fun h => ⟨by rw [funext h]; exact hc, funext h⟩⟩
  rw [h2, Fintype.card_piFinset, Finset.prod_congr rfl (g := fun _ => F)]
  · simp
  · intro m _
    rw [← hL c hc m, ← Set.ncard_coe_finset]
    simp

/-- Profiles given by an injective list of words are counted by the indices, up to permuting the men too. -/
theorem count_comp {p q : ℕ} {ι : Type} {v : ι → Equiv.Perm (Fin q)} (hv : Function.Injective v)
    (C : Set (Fin p → ι)) (A : Set (Fin p → Equiv.Perm (Fin q)))
    (hA : ∀ σ, σ ∈ A ↔ ∃ c, c ∈ C ∧ (fun m => v (c m)) = σ) :
    A.ncard = C.ncard ∧
      countUpToMen A = ((fun c : Fin p → ι => (Finset.univ : Finset (Fin p)).val.map c) '' C).ncard := by
  have h1 : A = (fun c : Fin p → ι => fun m => v (c m)) '' C := by
    ext σ
    rw [hA]
    rfl
  constructor
  · rw [h1]
    exact Set.ncard_image_of_injective _ fun c c' h => funext fun m => hv (congrFun h m)
  · unfold countUpToMen
    rw [h1, ← Set.ncard_image_of_injective _ (Multiset.map_injective hv), Set.image_image, Set.image_image]
    congr 1
    refine Set.image_congr fun c _ => ?_
    simp [Function.comp_def]

end PriorityOrdersThatForceStableMatching
