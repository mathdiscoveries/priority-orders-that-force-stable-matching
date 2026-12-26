/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module


public import PriorityOrdersThatForceStableMatching.NecessityThree
public import PriorityOrdersThatForceStableMatching.Sufficiency

/-!
# Necessity when both sides have at least four members

`not_settles_square`: for `n ≥ 4` men and `n` women a profile with a word other than the identity does not
settle from the empty matching without refusals (Section 9.4 of the written proof, by induction on `n`).
`prefix_of_settles` is necessity in Theorem I, (A) (Section 9.5), and `one_of_settles` is necessity in
Theorem II, (A') (Section 10).
-/

@[expose] public section

namespace PriorityOrdersThatForceStableMatching

/-- A word other than the identity lists some letter before a smaller one. -/
theorem exists_inversion {q : ℕ} {s : Equiv.Perm (Fin q)} (h : s ≠ 1) :
    ∃ a b, a < b ∧ s.symm b < s.symm a := by
  by_contra hc
  push Not at hc
  refine h ?_
  have h1 : StrictMono s.symm := fun a b hab =>
    lt_of_le_of_ne (hc a b hab) fun h2 => hab.ne (s.symm.injective h2)
  have h2 : ∀ a, s.symm a = a := fun a => by
    have h3 := card_filter_rank_lt s.symm a
    have h4 : (Finset.univ.filter fun u => (s.symm u).val < (s.symm a).val) = Finset.Iio a := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio]
      exact h1.lt_iff_lt
    rw [h4, Fin.card_Iio] at h3
    exact Fin.ext h3.symm
  ext a
  have h3 := h2 (s a)
  rw [Equiv.symm_apply_apply] at h3
  simp [← h3]

theorem ne_one_of_inversion {q : ℕ} {s : Equiv.Perm (Fin q)} {a b : Fin q} (hab : a < b)
    (h : s.symm b < s.symm a) : s ≠ 1 := by
  rintro rfl
  exact lt_asymm hab h

/-- The words of length `4` that list `1`, `2`, `3` in this order: `0123`, `1023`, `1203`, `1230`. -/
def word4 : Fin 4 → Equiv.Perm (Fin 4) :=
  ![⟨![0, 1, 2, 3], ![0, 1, 2, 3], by decide, by decide⟩,
    ⟨![1, 0, 2, 3], ![1, 0, 2, 3], by decide, by decide⟩,
    ⟨![1, 2, 0, 3], ![2, 0, 1, 3], by decide, by decide⟩,
    ⟨![1, 2, 3, 0], ![3, 0, 1, 2], by decide, by decide⟩]

theorem exists_word4 : ∀ s : Equiv.Perm (Fin 4),
    (∀ a b, 0 < a → a < b → s.symm a < s.symm b) → ∃ k, word4 k = s := by decide +kernel

/-- The rows of the table of Lemma 21, by the numbers of the words. -/
def rows44 : List (Fin 4 → Fin 4) :=
  [![0, 0, 0, 1], ![0, 0, 0, 2], ![0, 0, 0, 3], ![0, 0, 1, 1], ![0, 1, 1, 1], ![1, 1, 1, 1]]

theorem not_settles_rows44 : ∀ x ∈ rows44, ¬ SettlesFromEmpty Complete fun g => word4 (x g) := by
  have e : ∀ x : Fin 4 → Fin 4, (fun g => word4 (x g)) = ![word4 (x 0), word4 (x 1), word4 (x 2), word4 (x 3)] := by
    intro x
    funext g
    fin_cases g <;> rfl
  simp only [rows44, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true, e]
  exact ⟨cert44_0, cert44_1, cert44_2, cert44_3, cert44_4, cert44_5⟩

theorem rows44_cover : ∀ a b c d : Fin 4, ![a, b, c, d] ≠ ![0, 0, 0, 0] →
    (∀ g g', g ≠ g' → 2 ≤ ![a, b, c, d] g → ![a, b, c, d] g' = 0) →
    ∃ x ∈ rows44, ∃ π : Equiv.Perm (Fin 4), ∀ g, ![a, b, c, d] (π g) = x g := by
  decide +kernel

/-- Lemma 16 for four men and four women. -/
theorem extra_couple_44 {σ : Fin 4 → Equiv.Perm (Fin 4)} (m : Fin 4) (r : Fin 4 → Fin 4)
    (h : (∃ k, k ≠ m ∧ (σ k).symm ((r k).succAbove 2) < (σ k).symm ((r k).succAbove 1)) ∨
      ∃ k k', k ≠ k' ∧ k ≠ m ∧ k' ≠ m ∧ (σ k).symm ((r k).succAbove 2) < (σ k).symm ((r k).succAbove 0) ∧
        (σ k').symm ((r k').succAbove 1) < (σ k').symm ((r k').succAbove 0)) :
    ¬ SettlesFromEmpty Complete σ := by
  choose t ht using fun k => exists_pattern (σ k) (r k).succAboveOrderEmb
  refine extra_couple m (fun g => r (m.succAbove g)) (fun g => ht _) (not_settles_33 ?_)
  rcases h with ⟨k, hk, h⟩ | ⟨k, k', hne, hk, hk', h, h'⟩
  · obtain ⟨g, rfl⟩ := Fin.exists_succAbove_eq hk
    exact .inl ⟨g, (ht _ _ _).2 h⟩
  · obtain ⟨g, rfl⟩ := Fin.exists_succAbove_eq hk
    obtain ⟨g', rfl⟩ := Fin.exists_succAbove_eq hk'
    exact .inr ⟨g, g', fun e => hne (by rw [e]), (ht _ _ _).2 h, (ht _ _ _).2 h'⟩

theorem not_settles_44 {σ : Fin 4 → Equiv.Perm (Fin 4)} (h : ∃ m, σ m ≠ 1) :
    ¬ SettlesFromEmpty Complete σ := by
  classical
  by_cases h1 : ∃ m a b, 0 < a ∧ a < b ∧ (σ m).symm b < (σ m).symm a
  · -- some word lists a letter before a smaller nonzero letter
    obtain ⟨m, a, b, ha, hab, hinv⟩ := h1
    have h2 : ∀ a b : Fin 4, 0 < a → a < b → ∃ r : Fin 4, r.succAbove 1 = a ∧ r.succAbove 2 = b := by
      decide +kernel
    have h3 : ∀ m : Fin 4, ∃ m', m ≠ m' := by decide
    obtain ⟨r, hr1, hr2⟩ := h2 a b ha hab
    obtain ⟨m', hm'⟩ := h3 m
    exact extra_couple_44 m' (fun _ => r) (.inl ⟨m, hm', by rw [hr1, hr2]; exact hinv⟩)
  push Not at h1
  have h2 := fun m => exists_word4 (σ m) fun a b ha hab =>
    lt_of_le_of_ne (h1 m a b ha hab) fun h2 => hab.ne ((σ m).symm.injective h2)
  choose k hk using h2
  by_cases h3 : ∃ g g', g ≠ g' ∧ 2 ≤ k g ∧ k g' ≠ 0
  · obtain ⟨g, g', hne, hg, hg'⟩ := h3
    have h4 : ∀ g g' : Fin 4, ∃ m, g ≠ m ∧ g' ≠ m := by decide
    obtain ⟨m, hm, hm'⟩ := h4 g g'
    -- the letter `2` is deleted from `1230`, and the letter `3` from the other words
    have h5 : ∀ x : Fin 4, (2 ≤ x → (word4 x).symm ((if x = 3 then 2 else 3 : Fin 4).succAbove 2) <
        (word4 x).symm ((if x = 3 then 2 else 3 : Fin 4).succAbove 0)) ∧
        (x ≠ 0 → (word4 x).symm ((if x = 3 then 2 else 3 : Fin 4).succAbove 1) <
          (word4 x).symm ((if x = 3 then 2 else 3 : Fin 4).succAbove 0)) := by decide +kernel
    exact extra_couple_44 m (fun g => if k g = 3 then 2 else 3)
      (.inr ⟨g, g', hne, hm, hm', by rw [← hk]; exact (h5 _).1 hg, by rw [← hk]; exact (h5 _).2 hg'⟩)
  push Not at h3
  have e : k = ![k 0, k 1, k 2, k 3] := by
    funext g
    fin_cases g <;> rfl
  obtain ⟨x, hx, π, hπ⟩ := rows44_cover (k 0) (k 1) (k 2) (k 3) (fun h4 => by
    obtain ⟨m, hm⟩ := h
    refine hm ?_
    rw [← hk, e, h4]
    have h5 : ∀ m : Fin 4, word4 (![0, 0, 0, 0] m) = 1 := by decide +kernel
    exact h5 m) (by rw [← e]; exact h3)
  refine not_settles_perm π.injective (fun g => ?_) (not_settles_rows44 x hx)
  rw [← hk, ← hπ g, ← e]

/-- Section 9.4 of the written proof. -/
theorem not_settles_square {n : ℕ} (hn : 4 ≤ n) {σ : Fin n → Equiv.Perm (Fin n)} (h : ∃ m, σ m ≠ 1) :
    ¬ SettlesFromEmpty Complete σ := by
  induction n, hn using Nat.le_induction with
  | base => exact not_settles_44 h
  | succ n hn ih =>
    obtain ⟨m, hm⟩ := h
    obtain ⟨a, b, hab, hinv⟩ := exists_inversion hm
    obtain ⟨m', hm'⟩ : ∃ m', m ≠ m' := by
      by_contra hc
      push Not at hc
      have h1 := hc ⟨0, by omega⟩
      have h2 := hc ⟨1, by omega⟩
      rw [h1] at h2
      simp at h2
    obtain ⟨r, hr⟩ : ∃ r : Fin (n + 1), r ∉ ({a, b} : Finset (Fin (n + 1))) := by
      by_contra hc
      push Not at hc
      have h1 := Finset.card_le_card (fun x _ => hc x : Finset.univ ⊆ ({a, b} : Finset (Fin (n + 1))))
      have h2 := Finset.card_le_two (a := a) (b := b)
      simp at h1
      omega
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
    obtain ⟨a', rfl⟩ := Fin.exists_succAbove_eq (Ne.symm hr.1)
    obtain ⟨b', rfl⟩ := Fin.exists_succAbove_eq (Ne.symm hr.2)
    obtain ⟨g, rfl⟩ := Fin.exists_succAbove_eq hm'
    choose t ht using fun k => exists_pattern (σ k) r.succAboveOrderEmb
    refine extra_couple m' (fun _ => r) (fun g => ht _) (ih ⟨g, ?_⟩)
    exact ne_one_of_inversion (r.strictMono_succAbove.lt_iff_lt.1 hab) ((ht _ _ _).2 hinv)

variable {p q : ℕ} {σ : Fin p → Equiv.Perm (Fin q)}

/-- One prescribed man among the first `k`. -/
theorem exists_men {k : ℕ} (hk : 0 < k) (hkp : k ≤ p) (m : Fin p) :
    ∃ i : Fin k → Fin p, Function.Injective i ∧ ∃ g, i g = m :=
  ⟨fun g => Equiv.swap (Fin.castLE hkp ⟨0, hk⟩) m (Fin.castLE hkp g),
    (Equiv.injective _).comp (Fin.castLE_injective hkp), ⟨0, hk⟩, Equiv.swap_apply_left _ _⟩

/-- Necessity in Theorem I, (A). -/
theorem prefix_of_settles (hp : 4 ≤ p) (hq : 4 ≤ q) (h : SettlesFromEmpty Complete σ) :
    ∀ m i, i.val < min (p - 1) q → (σ m i).val = i.val := by
  classical
  rcases Nat.lt_or_ge p q with hpq | hpq
  swap
  · -- `q ≤ p`: restrict to `q` men
    intro m
    have h1 : σ m = 1 := by
      by_contra hm
      obtain ⟨i, hi, g, rfl⟩ := exists_men (by omega) hpq m
      exact restrict_complete (τ := fun g => σ (i g)) le_rfl hi
        (fun _ => (OrderIso.refl _).toOrderEmbedding) (fun g a b => by simp)
        (fun _ c hc => absurd rfl (hc c)) (not_settles_square hq ⟨g, hm⟩) h
    intro i _
    rw [h1]
    rfl
  intro m
  by_contra hc
  push Not at hc
  obtain ⟨i₀, hi₀, hne⟩ := hc
  -- a valid set of `p` letters on which the word of `m` lists a letter before a smaller one
  suffices hA : ∃ e : Fin p ↪o Fin q, IsValid (σ m) e ∧
      ∃ a b, a < b ∧ (σ m).symm (e b) < (σ m).symm (e a) by
    obtain ⟨e, he, a, b, hab, hinv⟩ := hA
    let A : Fin p → Fin p ↪o Fin q := fun k => if k = m then e else Fin.castLEOrderEmb hpq.le
    choose t ht using fun k => exists_pattern (σ k) (A k)
    have hAm : A m = e := ite_eq_left rfl
    refine restrict_complete hpq.le Function.injective_id A ht (fun k => ?_)
      (not_settles_square hp ⟨m, ne_one_of_inversion hab ((ht m b a).2 (by rw [hAm]; exact hinv))⟩) h
    dsimp only [A, id]
    split_ifs with h9
    · rw [h9]
      exact he
    · exact isValid_castLE hpq.le _
  by_cases h1 : ∃ a b : Fin p, a < b ∧
      (σ m).symm (Fin.castLEOrderEmb hpq.le b) < (σ m).symm (Fin.castLEOrderEmb hpq.le a)
  · exact ⟨_, isValid_castLE hpq.le _, h1⟩
  push Not at h1
  have h2 : ∀ a b : Fin q, a < b → b.val < p → (σ m).symm a < (σ m).symm b := fun a b hab hb =>
    lt_of_le_of_ne (h1 ⟨a, lt_trans hab hb⟩ ⟨b, hb⟩ hab) fun h3 => hab.ne ((σ m).symm.injective h3)
  let l : Fin q := ⟨p - 2, by omega⟩
  -- some letter `≥ p` comes before the letter `p - 2`
  have h3 : ∃ c : Fin q, p ≤ c.val ∧ (σ m).symm c < (σ m).symm l := by
    by_contra h3
    push Not at h3
    have h4 : ∀ k : Fin q, k ≤ l → ((σ m).symm k).val = k.val := by
      intro k hk
      have h5 := card_filter_rank_lt (σ m).symm k
      have h6 : (Finset.univ.filter fun u => ((σ m).symm u).val < ((σ m).symm k).val) = Finset.Iio k := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio]
        have hk' : k.val ≤ p - 2 := hk
        constructor
        · intro hu
          by_contra h7
          rcases (not_lt.1 h7).lt_or_eq with h8 | rfl
          · rcases Nat.lt_or_ge u.val p with h9 | h9
            · exact lt_asymm (h2 k u h8 h9) hu
            · have h10 : (σ m).symm k ≤ (σ m).symm l := by
                rcases hk.lt_or_eq with h11 | rfl
                · exact (h2 k l h11 (by change p - 2 < p; omega)).le
                · exact le_rfl
              exact absurd (lt_of_lt_of_le (show (σ m).symm u < (σ m).symm k from hu) h10)
                (not_lt.2 (h3 u h9))
          · exact lt_irrefl _ hu
        · exact fun hu => h2 u k hu (by omega)
      rw [← h5, h6, Fin.card_Iio]
    refine hne ?_
    have h5 : (σ m).symm i₀ = i₀ := Fin.ext (h4 i₀ (Fin.le_def.2 (by change _ ≤ p - 2; omega)))
    rw [Equiv.symm_apply_eq] at h5
    exact congrArg Fin.val h5.symm
  obtain ⟨c₀, hc₀⟩ := h3
  obtain ⟨j, hj, hj'⟩ := Finset.exists_min_image
    (Finset.univ.filter fun c : Fin q => p ≤ c.val ∧ (σ m).symm c < (σ m).symm l) id ⟨c₀, by simpa using hc₀⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, id] at hj hj'
  let f : Fin p → Fin q := fun a => if a.val < p - 1 then Fin.castLE hpq.le a else j
  have hf : ∀ a : Fin p, a.val < p - 1 → f a = Fin.castLE hpq.le a := fun a ha => ite_eq_left ha
  have hf' : ∀ a : Fin p, ¬ a.val < p - 1 → f a = j := fun a ha => ite_eq_right ha
  have hmono : StrictMono f := by
    intro a b hab
    have hab' : a.val < b.val := hab
    rw [hf a (by omega)]
    by_cases hb : b.val < p - 1
    · rw [hf b hb]
      exact hab
    · rw [hf' b hb]
      exact Fin.lt_def.2 (lt_of_lt_of_le a.2 hj.1)
  refine ⟨OrderEmbedding.ofStrictMono f hmono, ?_, ⟨p - 2, by omega⟩, ⟨p - 1, by omega⟩,
    Fin.lt_def.2 (by change p - 2 < p - 1; omega), ?_⟩
  · rintro c hc ⟨a, ha⟩
    change ∀ a, f a ≠ c at hc
    change (σ m).symm c < (σ m).symm (f a) at ha
    have h4 : (σ m).symm (f a) ≤ (σ m).symm l := by
      by_cases h5 : a.val < p - 1
      · rw [hf a h5]
        rcases Nat.lt_or_ge a.val (p - 2) with h6 | h6
        · exact (h2 _ _ (Fin.lt_def.2 h6) (by change p - 2 < p; omega)).le
        · have : Fin.castLE hpq.le a = l := Fin.ext (by change a.val = p - 2; omega)
          rw [this]
      · rw [hf' a h5]
        exact hj.2.le
    have h5 := lt_of_lt_of_le ha h4
    have h6 : p ≤ c.val := by
      by_contra h6
      rcases Nat.lt_or_ge c.val (p - 1) with h7 | h7
      · exact hc ⟨c.val, by omega⟩ (hf _ h7)
      · exact lt_asymm h5 (h2 l c (Fin.lt_def.2 (by change p - 2 < _; omega)) (by omega))
    have h7 : j < c := lt_of_le_of_ne (hj' c ⟨h6, h5⟩) fun h7 =>
      hc ⟨p - 1, by omega⟩ (by rw [hf' _ (by simp), h7])
    intro b
    change f b < c
    by_cases hb : b.val < p - 1
    · rw [hf b hb]
      exact Fin.lt_def.2 (lt_of_lt_of_le b.2 h6)
    · rw [hf' b hb]
      exact h7
  · change (σ m).symm (f _) < (σ m).symm (f _)
    rw [hf' _ (by simp), hf _ (by change p - 2 < p - 1; omega)]
    exact hj.2

/-- Necessity in Theorem II, (A'). -/
theorem one_of_settles (hp : 4 ≤ p) (hq : 4 ≤ q) (h : SettlesFromEmpty (fun _ => True) σ) :
    ∀ m, σ m = 1 := by
  classical
  intro m
  by_contra hm
  obtain ⟨a, b, hab, hinv⟩ := exists_inversion hm
  obtain ⟨S, hS, -, hcard⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ ({a, b} : Finset (Fin q)))
    ((Finset.card_le_two).trans (by omega : 2 ≤ 4)) (by simpa using hq)
  let e : Fin 4 ↪o Fin q := S.orderEmbOfFin hcard
  have hr : Set.range e = S := Finset.range_orderEmbOfFin S hcard
  obtain ⟨a', ha'⟩ : a ∈ Set.range e := by rw [hr]; exact hS (by simp)
  obtain ⟨b', hb'⟩ : b ∈ Set.range e := by rw [hr]; exact hS (by simp)
  obtain ⟨i, hi, g, rfl⟩ := exists_men (by omega) hp m
  choose t ht using fun k => exists_pattern (σ k) e
  refine restrict_refusals hq hi (fun _ => e) (fun g => ht _) (not_settles_square le_rfl ⟨g, ?_⟩) h
  refine ne_one_of_inversion (a := a') (b := b') ?_ ((ht _ _ _).2 ?_)
  · rw [← e.lt_iff_lt, ha', hb']
    exact hab
  · rw [ha', hb']
    exact hinv

end PriorityOrdersThatForceStableMatching
