/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module


public import PriorityOrdersThatForceStableMatching.Delays

/-!
# The number of settling profiles

`settling_profile_counts` gives the numbers without and with refusals, `square_markets` the case of equally
many men and women, and `refusals_matter` compares the two classifications.
-/

@[expose] public section

namespace PriorityOrdersThatForceStableMatching

/-! ## Vectors of delays -/

/-- The vector with the entry `x + 2` at `m` and `0` elsewhere. -/
def oneDelay {p n : ℕ} (m : Fin p) (x : Fin (n - 1)) : Fin p → Fin (n + 1) :=
  Function.update (fun _ => 0) m ⟨x.val + 2, by omega⟩

theorem delayVector_iff {p n : ℕ} (d : Fin p → Fin (n + 1)) :
    DelayVector d ↔ (∀ m, (d m).val ≤ 1) ∨ ∃ m x, oneDelay m x = d := by
  constructor
  · rintro (h | ⟨m, h1, h2⟩)
    · exact .inl h
    have h4 : ∀ k, k ≠ m → (d k).val = 0 := fun k hk => Nat.eq_zero_of_not_pos fun h4 => hk (h2 k h4)
    by_cases h3 : (d m).val ≤ 1
    · left
      intro k
      by_cases hk : k = m
      · rw [hk]
        exact h3
      · rw [h4 k hk]
        exact Nat.zero_le _
    · right
      refine ⟨m, ⟨(d m).val - 2, by omega⟩, funext fun k => ?_⟩
      by_cases hk : k = m
      · subst hk
        rw [oneDelay, Function.update_self]
        exact Fin.ext (by change (d k).val - 2 + 2 = _; omega)
      · rw [oneDelay, Function.update_of_ne hk]
        exact Fin.ext (h4 k hk).symm
  · rintro (h | ⟨m, x, rfl⟩)
    · exact .inl h
    · refine .inr ⟨m, by simp [oneDelay], fun k hk => ?_⟩
      by_contra hne
      simp [oneDelay, Function.update_of_ne hne] at hk

theorem ncard_delays {p n : ℕ} (hn : 1 ≤ n) :
    {d : Fin p → Fin (n + 1) | DelayVector d}.ncard = 2 ^ p + p * (n - 1) := by
  classical
  have h1 : {d : Fin p → Fin (n + 1) | DelayVector d} =
      {d | ∀ m, (d m).val ≤ 1} ∪ (fun x : Fin p × Fin (n - 1) => oneDelay x.1 x.2) '' Set.univ := by
    ext d
    simp [delayVector_iff]
  rw [h1, Set.ncard_union_eq, ncard_forall p (fun x : Fin (n + 1) => x.val ≤ 1), Set.ncard_image_of_injective,
    Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  · congr 2
    have h2 : {x : Fin (n + 1) | x.val ≤ 1} = {0, ⟨1, by omega⟩} := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Fin.ext_iff, Fin.val_zero]
      omega
    rw [h2, Set.ncard_pair (by simp [Fin.ext_iff])]
  · rintro ⟨m, x⟩ ⟨m', x'⟩ h
    simp only [oneDelay] at h
    have hm : m = m' := by
      by_contra hne
      have h2 := congrFun h m
      rw [Function.update_self, Function.update_of_ne hne] at h2
      simp [Fin.ext_iff] at h2
    subst hm
    have h2 := congrFun h m
    simp only [Function.update_self, Fin.ext_iff] at h2
    rw [Fin.ext (by omega : x.val = x'.val)]
  · rw [Set.disjoint_left]
    rintro _ h ⟨⟨m, x⟩, -, rfl⟩
    have h2 := h m
    simp only [oneDelay, Function.update_self] at h2
    omega

theorem map_oneDelay {p n : ℕ} (m : Fin p) (x : Fin (n - 1)) :
    (Finset.univ : Finset (Fin p)).val.map (oneDelay m x) =
      (⟨x.val + 2, by omega⟩ : Fin (n + 1)) ::ₘ Multiset.replicate (p - 1) 0 := by
  have h0 : m ::ₘ (Finset.univ : Finset (Fin p)).val.erase m = (Finset.univ : Finset (Fin p)).val :=
    Multiset.cons_erase (Finset.mem_univ m)
  rw [← h0, Multiset.map_cons]
  congr 1
  · simp [oneDelay]
  · rw [Multiset.eq_replicate]
    refine ⟨by simp [Multiset.card_erase_of_mem], fun y hy => ?_⟩
    obtain ⟨k, hk, rfl⟩ := Multiset.mem_map.1 hy
    have h1 : k ≠ m := (Finset.univ.nodup.mem_erase_iff.1 hk).1
    simp [oneDelay, Function.update_of_ne h1]

/-- Every multiset with `p` elements comes from a vector. -/
theorem exists_vector {p : ℕ} {α : Type} (s : Multiset α) (hs : s.card = p) :
    ∃ d : Fin p → α, (Finset.univ : Finset (Fin p)).val.map d = s := by
  induction s using Quotient.inductionOn with
  | h l =>
    have hs' : l.length = p := hs
    subst hs'
    exact ⟨l.get, by rw [Fin.univ_val_map, List.ofFn_get]; rfl⟩

/-- The multisets of the vectors of delays. -/
theorem ncard_delay_multisets {p n : ℕ} (hp : 1 ≤ p) (hn : 1 ≤ n) :
    ((fun d : Fin p → Fin (n + 1) => (Finset.univ : Finset (Fin p)).val.map d) ''
      {d | DelayVector d}).ncard = p + n := by
  classical
  let o : Fin (n + 1) := ⟨1, by omega⟩
  have ho : o ≠ 0 := by simp [o, Fin.ext_iff]
  -- representatives: `k` ones, or one entry `x ≥ 2`
  let r : Fin (p + 1) ⊕ Fin (n - 1) → Multiset (Fin (n + 1)) := Sum.elim
    (fun k => Multiset.replicate k.val o + Multiset.replicate (p - k.val) 0)
    (fun x => (⟨x.val + 2, by omega⟩ : Fin (n + 1)) ::ₘ Multiset.replicate (p - 1) 0)
  have hle : ∀ k : Fin (p + 1), ∀ x ∈ r (.inl k), x.val ≤ 1 := fun k x hx => by
    simp only [r, Sum.elim_inl, Multiset.mem_add, Multiset.mem_replicate] at hx
    rcases hx with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · exact le_rfl
    · exact Nat.zero_le _
  have hr : Function.Injective r := by
    have hcount : ∀ k : Fin (p + 1), (r (.inl k)).count o = k.val := fun k => by
      simp [r, Multiset.count_replicate, ho.symm]
    have hmem : ∀ x : Fin (n - 1), (⟨x.val + 2, by omega⟩ : Fin (n + 1)) ∈ r (.inr x) := fun x => by
      simp [r]
    rintro (k | x) (k' | x') h
    · have h1 := hcount k
      rw [h, hcount k'] at h1
      rw [Fin.ext h1]
    · have h1 := hle k _ (by rw [h]; exact hmem x')
      simp at h1
    · have h1 := hle k' _ (by rw [← h]; exact hmem x)
      simp at h1
    · have h1 := hmem x
      rw [h] at h1
      simp only [r, Sum.elim_inr, Multiset.mem_cons, Multiset.mem_replicate, Fin.ext_iff] at h1
      rcases h1 with h1 | ⟨-, h1⟩
      · rw [Fin.ext (by omega : x.val = x'.val)]
      · simp at h1
  have hrange : (fun d : Fin p → Fin (n + 1) => (Finset.univ : Finset (Fin p)).val.map d) ''
      {d | DelayVector d} = Set.range r := by
    ext s
    constructor
    · rintro ⟨d, hd, rfl⟩
      rcases (delayVector_iff d).1 hd with h | ⟨m, x, rfl⟩
      · have hcard : ((Finset.univ : Finset (Fin p)).val.map d).card = p := by simp
        have hle' : ((Finset.univ : Finset (Fin p)).val.map d).count o ≤ p := by
          conv_rhs => rw [← hcard]
          exact Multiset.count_le_card _ _
        refine ⟨.inl ⟨_, Nat.lt_succ_of_le hle'⟩, ?_⟩
        have h0 : ∀ x : Fin (n + 1), x.val ≤ 1 → x = o ∨ x = 0 := fun x hx => by
          simp only [Fin.ext_iff, o, Fin.val_zero]
          omega
        simp only [r, Sum.elim_inl]
        have h3 := Multiset.filter_add_not (fun x => x = o) ((Finset.univ : Finset (Fin p)).val.map d)
        have h4 := congrArg Multiset.card h3
        rw [Multiset.card_add, hcard, Multiset.filter_eq', Multiset.card_replicate] at h4
        conv_rhs => rw [← h3]
        rw [Multiset.filter_eq']
        congr 1
        symm
        rw [Multiset.eq_replicate]
        refine ⟨by omega, fun x hx => ?_⟩
        rw [Multiset.mem_filter] at hx
        obtain ⟨hx1, hx2⟩ := hx
        obtain ⟨m, -, rfl⟩ := Multiset.mem_map.1 hx1
        exact (h0 _ (h m)).resolve_left hx2
      · exact ⟨.inr x, (map_oneDelay m x).symm⟩
    · rintro ⟨k | x, rfl⟩
      · obtain ⟨d, hd⟩ := exists_vector (p := p) (r (.inl k)) (by simp [r]; omega)
        refine ⟨d, .inl fun m => ?_, hd⟩
        exact hle k _ (by rw [← hd]; exact Multiset.mem_map_of_mem _ (Finset.mem_univ m))
      · exact ⟨oneDelay ⟨0, hp⟩ x, (delayVector_iff _).2 (.inr ⟨_, _, rfl⟩), map_oneDelay _ x⟩
  rw [hrange, ← Set.image_univ, Set.ncard_image_of_injective _ hr, Set.ncard_univ, Nat.card_eq_fintype_card,
    Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
  omega

/-! ## The counts -/

theorem ncard_settles_refusals {p q : ℕ} (h : min p q = 3) :
    {σ : Fin p → Equiv.Perm (Fin q) | SettlesFromEmpty (fun _ => True) σ}.ncard = 2 ^ p + p * (q - 2) ∧
      countUpToMen {σ : Fin p → Equiv.Perm (Fin q) | SettlesFromEmpty (fun _ => True) σ} = p + q - 1 := by
  obtain ⟨n, rfl⟩ : ∃ n, q = n + 1 := ⟨q - 1, by omega⟩
  obtain ⟨h1, h2⟩ := count_comp (v := Fin.cycleRange) (fun _ _ => cycleRange_inj) {d | DelayVector d}
    {σ : Fin p → Equiv.Perm (Fin (n + 1)) | SettlesFromEmpty (fun _ => True) σ} (settles_iff_delays h)
  rw [h1, h2, ncard_delays (by omega), ncard_delay_multisets (by omega) (by omega)]
  exact ⟨by rw [show n + 1 - 2 = n - 1 by omega], by omega⟩

/-- For at least as many men as women, or fewer than three on one side, refusals make no difference. -/
theorem refusals_irrelevant {p q : ℕ} (h : q ≤ p ∨ min p q ≤ 2) (σ : Fin p → Equiv.Perm (Fin q)) :
    (SettlesFromEmpty (fun _ => True) σ ↔ SettlesFromEmpty Complete σ) ∧
      (SettlesFromEvery (fun _ => True) σ ↔ SettlesFromEvery Complete σ) := by
  obtain ⟨a1, b1, c1⟩ := General.settlement_without_refusals p q σ
  obtain ⟨a2, b2, c2⟩ := General.settlement_with_refusals p q σ
  rcases Nat.lt_or_ge (min p q) 3 with h2 | h2
  · have h3 := c1 (by omega)
    have h4 := c2 (by omega)
    exact ⟨⟨fun _ => h3.fromEmpty, fun _ => h4.fromEmpty⟩, ⟨fun _ => h3, fun _ => h4⟩⟩
  have hqp : q ≤ p := by omega
  suffices key : (SettlesFromEmpty Complete σ → SettlesFromEvery (fun _ => True) σ) from
    ⟨⟨fun h M P _ hσ => h M P trivial hσ, fun h => (key h).fromEmpty⟩,
      ⟨fun h => h.of_refusals, fun h => key h.fromEmpty⟩⟩
  intro hS
  rcases h2.eq_or_lt with h2 | h2
  · obtain rfl : q = 3 := by omega
    exact ((b2 h2.symm).out 2 3).2 (heads_iff_words.1 (((b1 h2.symm).out 1 3).1 hS))
  · have h3 : SettlesFromEmpty Complete σ ↔ ∀ m i, i.val < min (p - 1) q → (σ m i).val = i.val :=
      (a1 h2).out 1 3
    exact ((a2 h2).out 2 3).2 fun m => one_of_prefix fun i hi => h3.1 hS m i (by omega)

/-- The class of a word by its head, for the heads that occur in condition (B) of Theorem I. -/
noncomputable def headClass {q : ℕ} (s : Equiv.Perm (Fin q)) : Fin 4 :=
  if Head s 0 1 then 0 else if Head s 1 0 then 1 else if Head s 1 2 then 2 else 3

theorem headClass_eq {q : ℕ} (hq : 3 ≤ q) (s : Equiv.Perm (Fin q)) :
    (headClass s = 0 ↔ Head s 0 1) ∧ (headClass s = 1 ↔ Head s 1 0) ∧ (headClass s = 2 ↔ Head s 1 2) := by
  have key : ∀ {a b c d : ℕ}, Head s a b → Head s c d → a = c ∧ b = d := fun h h' =>
    ⟨((h ⟨0, by omega⟩).1 rfl).symm.trans ((h' ⟨0, by omega⟩).1 rfl),
      ((h ⟨1, by omega⟩).2 rfl).symm.trans ((h' ⟨1, by omega⟩).2 rfl)⟩
  have h1 : Head s 0 1 → ¬ Head s 1 0 := fun h h' => absurd (key h h').1 (by decide)
  have h2 : Head s 0 1 → ¬ Head s 1 2 := fun h h' => absurd (key h h').1 (by decide)
  have h3 : Head s 1 0 → ¬ Head s 1 2 := fun h h' => absurd (key h h').2 (by decide)
  unfold headClass
  by_cases a : Head s 0 1
  · simp [a, h1 a, h2 a]
  by_cases b : Head s 1 0
  · simp [a, b, h3 b]
  by_cases c : Head s 1 2 <;> simp [a, b, c]

theorem ncard_settles_three_men {q : ℕ} (hq : 3 ≤ q) :
    {σ : Fin 3 → Equiv.Perm (Fin q) | SettlesFromEmpty Complete σ}.ncard = 11 * (Nat.factorial (q - 2)) ^ 3 := by
  classical
  let L : Finset (Fin 3 → Fin 4) := Finset.univ.filter fun c =>
    (∀ m, c m = 0 ∨ c m = 1) ∨ ∃ m, c m = 2 ∧ ∀ m', m' ≠ m → c m' = 0
  have hL : L.card = 11 := by decide +kernel
  have h1 : {σ : Fin 3 → Equiv.Perm (Fin q) | SettlesFromEmpty Complete σ} =
      {σ | (fun m => headClass (σ m)) ∈ L} := by
    ext σ
    have h2 : SettlesFromEmpty Complete σ ↔ _ :=
      ((General.settlement_without_refusals 3 q σ).2.1 (min_eq_left hq)).out 1 3
    simp only [Set.mem_ofPred_eq, h2, L, Finset.mem_filter, Finset.mem_univ, true_and,
      (headClass_eq hq _).1, (headClass_eq hq _).2.1, (headClass_eq hq _).2.2]
  rw [h1, ncard_classes 3 headClass (Nat.factorial (q - 2)) L, hL]
  intro c hc m
  have h3 : ∀ c ∈ L, ∀ m, c m = 0 ∨ c m = 1 ∨ c m = 2 := by decide +kernel
  rcases h3 c hc m with h4 | h4 | h4 <;> rw [h4]
  · simp only [(headClass_eq hq _).1]
    exact ncard_head (by omega) (by omega) (by decide) (by omega)
  · simp only [(headClass_eq hq _).2.1]
    exact ncard_head (by omega) (by omega) (by decide) (by omega)
  · simp only [(headClass_eq hq _).2.2]
    exact ncard_head (by omega) (by omega) (by decide) (by omega)

/-- The five settling profiles for three men and three women. -/
theorem square_three (σ : Fin 3 → Equiv.Perm (Fin 3)) :
    ((∀ m, Head (σ m) 0 1 ∨ Head (σ m) 1 0) ∨
        ∃ m, Head (σ m) 1 2 ∧ ∀ m', m' ≠ m → Head (σ m') 0 1) ↔
      ∃ π : Equiv.Perm (Fin 3), profileWords (fun m => σ (π m)) ∈
          [[[0, 1, 2], [0, 1, 2], [0, 1, 2]], [[0, 1, 2], [0, 1, 2], [1, 0, 2]],
            [[0, 1, 2], [1, 0, 2], [1, 0, 2]], [[1, 0, 2], [1, 0, 2], [1, 0, 2]],
            [[0, 1, 2], [0, 1, 2], [1, 2, 0]]] := by
  have key : ∀ a b c : Fin 6, let σ : Fin 3 → Equiv.Perm (Fin 3) := ![word3 a, word3 b, word3 c]
      ((∀ m, Head (σ m) 0 1 ∨ Head (σ m) 1 0) ∨
        ∃ m, Head (σ m) 1 2 ∧ ∀ m', m' ≠ m → Head (σ m') 0 1) ↔
      ∃ π : Equiv.Perm (Fin 3), profileWords (fun m => σ (π m)) ∈
          [[[0, 1, 2], [0, 1, 2], [0, 1, 2]], [[0, 1, 2], [0, 1, 2], [1, 0, 2]],
            [[0, 1, 2], [1, 0, 2], [1, 0, 2]], [[1, 0, 2], [1, 0, 2], [1, 0, 2]],
            [[0, 1, 2], [0, 1, 2], [1, 2, 0]]] := by
    decide +kernel
  obtain ⟨a, ha⟩ := word3_surjective (σ 0)
  obtain ⟨b, hb⟩ := word3_surjective (σ 1)
  obtain ⟨c, hc⟩ := word3_surjective (σ 2)
  obtain rfl : σ = ![word3 a, word3 b, word3 c] := by
    funext g
    fin_cases g
    exacts [ha.symm, hb.symm, hc.symm]
  exact key a b c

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
  refine ⟨fun p q h => ?_, fun q hq => ncard_settles_three_men hq, fun p hp => ?_, fun p q h => ?_,
    fun p q h => ncard_settles_refusals h⟩
  · rw [← ncard_prefix, ← ncard_forall]
    congr 1
    ext σ
    exact ((General.settlement_without_refusals p q σ).1 h).out 1 3
  · have h1 : min p 3 = 3 := min_eq_right hp
    have h2 := (ncard_settles_refusals h1).1
    simp only [(refusals_irrelevant (.inl hp) _).1] at h2
    simpa using h2
  · have h1 : {σ : Fin p → Equiv.Perm (Fin q) | SettlesFromEmpty (fun _ => True) σ} = {1} := by
      ext σ
      have h2 : SettlesFromEmpty (fun _ => True) σ ↔ ∀ m, σ m = 1 :=
        ((General.settlement_with_refusals p q σ).1 h).out 1 3
      rw [Set.mem_ofPred_eq, h2, Set.mem_singleton_iff]
      exact ⟨fun h => funext h, fun h m => congrFun h m⟩
    rw [h1, Set.ncard_singleton]

/-- **Square markets without refusals**, with `n` men and `n` women. For `n ≥ 4` a profile settles, from the
empty matching or equivalently from every start, exactly when every word is the identity. For `n = 3` the
settling profiles are, up to permuting the men, the five listed ones. For `n ≤ 2` every profile settles
from every start. -/
theorem General.square_markets :
    (∀ n : ℕ, 4 ≤ n → ∀ σ : Fin n → Equiv.Perm (Fin n),
      List.TFAE [SettlesFromEmpty Complete σ, SettlesFromEvery Complete σ, ∀ m, σ m = 1]) ∧
    (∀ σ : Fin 3 → Equiv.Perm (Fin 3),
      List.TFAE [SettlesFromEmpty Complete σ, SettlesFromEvery Complete σ,
        ∃ π : Equiv.Perm (Fin 3), profileWords (fun m => σ (π m)) ∈
          [[[0, 1, 2], [0, 1, 2], [0, 1, 2]], [[0, 1, 2], [0, 1, 2], [1, 0, 2]],
            [[0, 1, 2], [1, 0, 2], [1, 0, 2]], [[1, 0, 2], [1, 0, 2], [1, 0, 2]],
            [[0, 1, 2], [0, 1, 2], [1, 2, 0]]]]) ∧
    ∀ n : ℕ, n ≤ 2 → ∀ σ : Fin n → Equiv.Perm (Fin n), SettlesFromEvery Complete σ := by
  refine ⟨fun n hn σ => ?_, fun σ => ?_, fun n hn σ => ?_⟩
  · have h1 := (General.settlement_without_refusals n n σ).1 (by omega)
    have h2 : (∀ m i, i.val < min (n - 1) n → (σ m i).val = i.val) ↔ ∀ m, σ m = 1 :=
      ⟨fun h m => one_of_prefix fun i hi => h m i (by omega), fun h m i _ => by rw [h m]; rfl⟩
    rwa [h2] at h1
  · have h1 := (General.settlement_without_refusals 3 3 σ).2.1 rfl
    have h2 : ((∀ m, Head (σ m) 0 1 ∨ Head (σ m) 1 0) ∨
        ∃ m, Head (σ m) 1 2 ∧ ∀ m', m' ≠ m → Head (σ m') 0 1) ↔ _ := square_three σ
    rwa [h2] at h1
  · exact (General.settlement_without_refusals n n σ).2.2 (by omega)

/-! ## When refusals matter -/

/-- The word `0 1 … (q - 3) (q - 1) (q - 2)`, in which the last two letters are exchanged. -/
def swapLast (q : ℕ) (h : 2 ≤ q) : Equiv.Perm (Fin q) := Equiv.swap ⟨q - 2, by omega⟩ ⟨q - 1, by omega⟩

/-- Consequence 1 of the written proof: for `3 ≤ p < q`, if every man has the identity word or `swapLast` and
some man has `swapLast`, the profile settles from every start without refusals and does not settle from the
empty matching with refusals allowed. -/
theorem swapLast_profile {p q : ℕ} (hp : 3 ≤ p) (hpq : p < q) {σ : Fin p → Equiv.Perm (Fin q)}
    (h : ∀ m, σ m = 1 ∨ σ m = swapLast q (by omega)) (h' : ∃ m, σ m = swapLast q (by omega)) :
    SettlesFromEvery Complete σ ∧ ¬ SettlesFromEmpty (fun _ => True) σ := by
  let a : Fin q := ⟨q - 2, by omega⟩
  let b : Fin q := ⟨q - 1, by omega⟩
  have hab : a < b := Fin.lt_def.2 (by change q - 2 < q - 1; omega)
  have ha : swapLast q (by omega) a = b := Equiv.swap_apply_left _ _
  have hb : swapLast q (by omega) b = a := Equiv.swap_apply_right _ _
  have h1 : ∀ m i, i.val < q - 2 → (σ m i).val = i.val := by
    intro m i hi
    rcases h m with h2 | h2 <;> rw [h2]
    · rfl
    · rw [swapLast, Equiv.swap_apply_of_ne_of_ne]
      · exact fun h => by rw [h] at hi; exact absurd hi (by simp)
      · exact fun h => by rw [h] at hi; exact absurd hi (by simp only; omega)
  constructor
  · rcases hp.eq_or_lt with h4 | h4
    · exact settlesFromEvery_of_condB (by omega) (.inl fun m => .inl ((head_zero_one_iff _).2 fun i hi =>
        h1 m i (by omega)))
    · exact settlesFromEvery_of_condA fun m i hi => h1 m i (by omega)
  · intro hS
    obtain ⟨m, hm⟩ := h'
    have h2 := (words_of_settles hp (by omega) hS).1 m a b hab
      (by rw [hm, ha]; change q - 1 ≠ 0; omega) (by rw [hm, hb]; change q - 2 ≠ 0; omega)
    rw [hm, ha, hb] at h2
    exact lt_asymm hab h2

/-- The six words of length `4` with a good head: `0123`, `0132`, `1023`, `1032`, `1203`, `1230`. -/
def goodWord : Fin 6 → Equiv.Perm (Fin 4) :=
  ![⟨![0, 1, 2, 3], ![0, 1, 2, 3], by decide, by decide⟩, ⟨![0, 1, 3, 2], ![0, 1, 3, 2], by decide, by decide⟩,
    ⟨![1, 0, 2, 3], ![1, 0, 2, 3], by decide, by decide⟩, ⟨![1, 0, 3, 2], ![1, 0, 3, 2], by decide, by decide⟩,
    ⟨![1, 2, 0, 3], ![2, 0, 1, 3], by decide, by decide⟩, ⟨![1, 2, 3, 0], ![3, 0, 1, 2], by decide, by decide⟩]

theorem goodWord_facts : (∀ i j, goodWord i = goodWord j → i = j) ∧
    (∀ s : Equiv.Perm (Fin 4), Head s 0 1 ∨ Head s 1 0 ∨ Head s 1 2 → ∃ i, goodWord i = s) ∧
    ∀ i, (Head (goodWord i) 0 1 ↔ i.val ≤ 1) ∧ (Head (goodWord i) 1 0 ↔ i.val = 2 ∨ i.val = 3) ∧
      (Head (goodWord i) 1 2 ↔ 4 ≤ i.val) := by
  decide +kernel

/-- The profiles for three men and four women that settle without refusals, by the numbers of their words. -/
def goodTriples : Finset (Fin 3 → Fin 6) := Finset.univ.filter fun c =>
  (∀ m, (c m).val ≤ 3) ∨ ∃ m, 4 ≤ (c m).val ∧ ∀ m', m' ≠ m → (c m').val ≤ 1

theorem count_three_four :
    countUpToMen {σ : Fin 3 → Equiv.Perm (Fin 4) | SettlesFromEmpty Complete σ} = 26 := by
  classical
  obtain ⟨hinj, hsurj, hhead⟩ := goodWord_facts
  have hmem : ∀ c : Fin 3 → Fin 6, c ∈ goodTriples ↔
      (∀ m, Head (goodWord (c m)) 0 1 ∨ Head (goodWord (c m)) 1 0) ∨
        ∃ m, Head (goodWord (c m)) 1 2 ∧ ∀ m', m' ≠ m → Head (goodWord (c m')) 0 1 := by
    intro c
    simp only [goodTriples, Finset.mem_filter, Finset.mem_univ, true_and, (hhead _).1, (hhead _).2.1,
      (hhead _).2.2]
    refine or_congr (forall_congr' fun m => ?_) Iff.rfl
    omega
  have h := (count_comp (v := goodWord) hinj (goodTriples : Set (Fin 3 → Fin 6))
    {σ : Fin 3 → Equiv.Perm (Fin 4) | SettlesFromEmpty Complete σ} fun σ => by
      have h1 : SettlesFromEmpty Complete σ ↔ _ :=
        ((General.settlement_without_refusals 3 4 σ).2.1 rfl).out 1 3
      rw [Set.mem_ofPred_eq, h1]
      constructor
      · intro h2
        have h3 : ∀ m, ∃ i, goodWord i = σ m := fun m => hsurj _ (by
          rcases h2 with h2 | ⟨k, h2, h3⟩
          · rcases h2 m with h4 | h4
            exacts [.inl h4, .inr (.inl h4)]
          · by_cases hk : m = k
            · exact .inr (.inr (hk ▸ h2))
            · exact .inl (h3 m hk))
        choose c hc using h3
        obtain rfl : (fun m => goodWord (c m)) = σ := funext hc
        exact ⟨c, Finset.mem_coe.2 ((hmem c).2 h2), rfl⟩
      · rintro ⟨c, hc, rfl⟩
        exact (hmem c).1 (Finset.mem_coe.1 hc)).2
  rw [h, ← Finset.coe_image, Set.ncard_coe_finset]
  decide +kernel

/-- **When refusals matter.** If `p ≥ q` or `min p q ≤ 2`, the same profiles settle with and without
refusals. If `3 ≤ p < q`, every profile that settles with refusals settles without them, but not
conversely. For four men and five women, profiles made of the words `01234` and `01243` settle from every
start without refusals, but with refusals allowed no profile in which some man has the word `01243` settles
from the empty matching. For three men and four women there are, up to permuting the men, `26` settling
profiles without refusals and `6` with refusals. -/
theorem General.refusals_matter :
    (∀ p q : ℕ, q ≤ p ∨ min p q ≤ 2 → ∀ σ : Fin p → Equiv.Perm (Fin q),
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
  refine ⟨fun p q h σ => refusals_irrelevant h σ, fun p q hp hpq => ⟨fun σ h M P _ hσ => h M P trivial hσ, ?_⟩,
    fun σ h => settlesFromEvery_of_condA fun m => ?_, fun σ h hS => ?_, count_three_four, ?_⟩
  · obtain ⟨h1, h2⟩ := swapLast_profile hp hpq (σ := fun _ => swapLast q (by omega)) (fun _ => .inr rfl)
      ⟨⟨0, by omega⟩, rfl⟩
    exact ⟨_, h1.fromEmpty, h2⟩
  · have key : ∀ s : Equiv.Perm (Fin 5), letters s = [0, 1, 2, 3, 4] ∨ letters s = [0, 1, 2, 4, 3] →
        ∀ i : Fin 5, i.val < min (4 - 1) 5 → (s i).val = i.val := by
      intro s hs i hi
      have h1 : (letters s)[i.val]? = some (s i).val := by
        rw [letters, List.getElem?_ofFn]
        simp only [i.2, dite_true]
      have hi' : i.val < 3 := hi
      obtain ⟨i, hi5⟩ := i
      have h2 : i = 0 ∨ i = 1 ∨ i = 2 := by simp only at hi'; omega
      rcases hs with hs | hs <;> rw [hs] at h1 <;> rcases h2 with rfl | rfl | rfl <;>
        exact (Option.some.inj h1).symm
    exact key (σ m) (h m)
  · obtain ⟨m, hm⟩ := h
    rw [one_of_settles le_rfl (by omega) hS m] at hm
    exact absurd hm (by decide)
  · exact (ncard_settles_refusals (p := 3) (q := 4) rfl).2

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
    countUpToMen {σ : Fin 3 → Equiv.Perm (Fin 4) | SettlesFromEmpty (fun _ => True) σ} = 6 :=
  ⟨fun p q _ _ => General.refusals_matter.1 p q, General.refusals_matter.2⟩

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
    ∀ n : ℕ, 1 ≤ n → n ≤ 2 → ∀ σ : Fin n → Equiv.Perm (Fin n), SettlesFromEvery Complete σ :=
  ⟨General.square_markets.1, General.square_markets.2.1, fun n _ => General.square_markets.2.2 n⟩

end PriorityOrdersThatForceStableMatching
