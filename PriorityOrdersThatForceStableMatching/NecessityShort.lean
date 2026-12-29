/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module


public import PriorityOrdersThatForceStableMatching.NecessityFour
public import PriorityOrdersThatForceStableMatching.CertShort
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fin.Basic

/-!
# Necessity for short lists

`blocked_women` is Lemma 18 of the written proof: a market whose run from the empty matching does not settle
is extended by couples, so that the short types of its men become words of at least the original lengths
that contain the old ones as patterns, and every new man has a prescribed short type of length at least `1`.
`short_lists_not_settle` applies this to the markets of Lemma 23, for a word of length at least `3` and a word that is not an identity (Section 11).
-/

@[expose] public section

namespace PriorityOrdersThatForceStableMatching

/-- A ranking and an order of the pairs of one man for a prescribed word on prescribed women. The function `W`
gives the women by their ranks. -/
theorem exists_ranking {L q : ℕ} (hL : L ≤ q) (v : Equiv.Perm (Fin L)) {W : Fin L → Fin q}
    (hW : Function.Injective W) : ∃ mr pos : Equiv.Perm (Fin q),
      (∀ r, (mr (W r)).val = r.val) ∧ (∀ r, (pos (W r)).val = (v.symm r).val) ∧
      ∃ f : Fin L ↪ Fin q, (∀ w, (∃ r, W r = w) ↔ w ∈ Set.range f) ∧
        (StrictMono fun a => pos (f a)) ∧ ∀ a b, v a < v b ↔ mr (f a) < mr (f b) := by
  obtain ⟨mr, h1⟩ := exists_perm_extend hW (Fin.castLE_injective hL)
  obtain ⟨pos, h2⟩ := exists_perm_extend hW ((Fin.castLE_injective hL).comp v.symm.injective)
  refine ⟨mr, pos, fun r => by rw [h1]; rfl, fun r => by rw [h2]; rfl,
    ⟨fun a => W (v a), hW.comp v.injective⟩, fun w => ?_, fun a b hab => ?_, fun a b => ?_⟩
  · constructor
    · rintro ⟨r, rfl⟩
      exact ⟨v.symm r, by simp⟩
    · rintro ⟨a, rfl⟩
      exact ⟨v a, rfl⟩
  · change pos (W (v a)) < pos (W (v b))
    rw [h2, h2]
    simpa using hab
  · change _ ↔ mr (W (v a)) < mr (W (v b))
    rw [h1, h1]
    simp

/-- Lemma 18. The words `u g` are the short types in the small market, `s g` the prescribed words, possibly of the
same lengths. -/
theorem blocked_women {p₀ q₀ : ℕ} {M₀ : Market p₀ q₀} {P₀ : Priority p₀ q₀}
    (h₀ : ¬ Settles M₀ P₀ fun _ => none) {u s : Fin p₀ → Σ L : ℕ, Equiv.Perm (Fin L)}
    (hu : ∀ g, HasWord M₀ P₀ g (u g)) (e : ∀ g, Fin (u g).1 ↪o Fin (s g).1)
    (pat : ∀ g, IsPattern (s g).2 (u g).2 (e g)) (t : Σ L : ℕ, Equiv.Perm (Fin L)) (ht : 1 ≤ t.1) :
    ∃ (p q : ℕ) (M : Market p q) (P : Priority p q) (i : Fin p₀ → Fin p), Function.Injective i ∧
      (∀ g, HasWord M P (i g) (s g)) ∧ (∀ m, (∀ g, i g ≠ m) → HasWord M P m t) ∧
      ¬ Settles M P fun _ => none := by
  classical
  choose f hf hfP hfr using hu
  let N := t.1 + ∑ g, (s g).1
  have hsN : ∀ g, (s g).1 ≤ N := fun g =>
    (Finset.single_le_sum (f := fun g => (s g).1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ g)).trans
      (Nat.le_add_left _ _)
  have htN : t.1 ≤ N := Nat.le_add_right _ _
  -- rankings, orders and acceptable women of the old men
  have hold : ∀ g : Fin p₀, ∃ (mr pos : Equiv.Perm (Fin (q₀ + N))) (ok : Fin (q₀ + N) → Prop),
      (∀ v, ok (Fin.castAdd N v) ↔ M₀.ok g v) ∧
      (∀ v w, M₀.ok g v → M₀.ok g w →
        (mr (Fin.castAdd N v) < mr (Fin.castAdd N w) ↔ M₀.mrank g v < M₀.mrank g w)) ∧
      (∀ v w, M₀.ok g v → M₀.ok g w →
        (pos (Fin.castAdd N v) < pos (Fin.castAdd N w) ↔ P₀ (g, v) < P₀ (g, w))) ∧
      ∃ f : Fin (s g).1 ↪ Fin (q₀ + N), (∀ w, ok w ↔ w ∈ Set.range f) ∧
        (StrictMono fun a => pos (f a)) ∧ ∀ a b, (s g).2 a < (s g).2 b ↔ mr (f a) < mr (f b) := by
    intro g
    let W : Fin (s g).1 → Fin (q₀ + N) := fun r =>
      if h : ∃ x, e g x = r then Fin.castAdd N (f g ((u g).2.symm h.choose))
      else Fin.natAdd q₀ (Fin.castLE (hsN g) r)
    have hW1 : ∀ a, W (e g ((u g).2 a)) = Fin.castAdd N (f g a) := fun a => by
      have h : ∃ x, e g x = e g ((u g).2 a) := ⟨_, rfl⟩
      have h1 := (e g).injective h.choose_spec
      dsimp only [W]
      rw [dite_eq_left h, h1, Equiv.symm_apply_apply]
    have hW2 : ∀ r, (¬ ∃ x, e g x = r) → W r = Fin.natAdd q₀ (Fin.castLE (hsN g) r) := fun r h =>
      dite_eq_right h
    have hcases : ∀ r, (∃ a, r = e g ((u g).2 a)) ∨ ¬ ∃ x, e g x = r := fun r => by
      by_cases h : ∃ x, e g x = r
      · obtain ⟨x, rfl⟩ := h
        exact .inl ⟨(u g).2.symm x, by simp⟩
      · exact .inr h
    have hne : ∀ (a : Fin q₀) (b : Fin N), Fin.castAdd N a ≠ Fin.natAdd q₀ b := fun a b h => by
      have h1 := congrArg Fin.val h
      have h2 := a.2
      simp only [Fin.val_castAdd, Fin.val_natAdd] at h1
      omega
    have hW : Function.Injective W := by
      intro r r' h
      rcases hcases r with ⟨a, rfl⟩ | h1 <;> rcases hcases r' with ⟨a', rfl⟩ | h2
      · rw [hW1, hW1] at h
        rw [(f g).injective (Fin.castAdd_injective _ _ h)]
      · rw [hW1, hW2 _ h2] at h
        exact absurd h (hne _ _)
      · rw [hW1, hW2 _ h1] at h
        exact absurd h.symm (hne _ _)
      · rw [hW2 _ h1, hW2 _ h2] at h
        have h3 := congrArg Fin.val h
        simp only [Fin.val_natAdd, Fin.val_castLE] at h3
        exact Fin.ext (by omega)
    obtain ⟨mr, pos, h1, h2, h3⟩ := exists_ranking ((hsN g).trans (Nat.le_add_left _ _)) (s g).2 hW
    refine ⟨mr, pos, fun w => ∃ r, W r = w, fun v => ?_, fun v w hv hw => ?_, fun v w hv hw => ?_, h3⟩
    · rw [hf g v]
      constructor
      · rintro ⟨r, hr⟩
        rcases hcases r with ⟨a, rfl⟩ | h4
        · rw [hW1] at hr
          exact ⟨a, Fin.castAdd_injective _ _ hr⟩
        · rw [hW2 _ h4] at hr
          exact absurd hr.symm (hne _ _)
      · rintro ⟨a, rfl⟩
        exact ⟨_, hW1 a⟩
    · obtain ⟨a, rfl⟩ := (hf g v).1 hv
      obtain ⟨b, rfl⟩ := (hf g w).1 hw
      rw [← hfr g a b, ← hW1, ← hW1, Fin.lt_def, h1, h1]
      exact (e g).lt_iff_lt
    · obtain ⟨a, rfl⟩ := (hf g v).1 hv
      obtain ⟨b, rfl⟩ := (hf g w).1 hw
      rw [← hW1, ← hW1, Fin.lt_def, h2, h2, (hfP g).lt_iff_lt]
      have h4 := pat g ((u g).2 a) ((u g).2 b)
      rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply] at h4
      exact h4.symm
  -- rankings, orders and acceptable women of the men of the couples
  have hnew : ∀ k : Fin N, ∃ (mr pos : Equiv.Perm (Fin (q₀ + N))) (ok : Fin (q₀ + N) → Prop),
      ok (Fin.natAdd q₀ k) ∧ (mr (Fin.natAdd q₀ k)).val = 0 ∧
      ∃ f : Fin t.1 ↪ Fin (q₀ + N), (∀ w, ok w ↔ w ∈ Set.range f) ∧
        (StrictMono fun a => pos (f a)) ∧ ∀ a b, t.2 a < t.2 b ↔ mr (f a) < mr (f b) := by
    intro k
    have hN : 0 < N := by omega
    let W : Fin t.1 → Fin (q₀ + N) := fun r => Fin.natAdd q₀ ⟨(k.val + r.val) % N, Nat.mod_lt _ hN⟩
    have hW : Function.Injective W := by
      intro r r' h
      have h1 := congrArg Fin.val h
      simp only [W, Fin.val_natAdd, Nat.add_left_cancel_iff] at h1
      have h2 : r.val % N = r'.val % N := Nat.ModEq.add_left_cancel' k.val h1
      rw [Nat.mod_eq_of_lt (r.2.trans_le htN), Nat.mod_eq_of_lt (r'.2.trans_le htN)] at h2
      exact Fin.ext h2
    have hW0 : W ⟨0, ht⟩ = Fin.natAdd q₀ k := by
      simp only [W, add_zero, Nat.mod_eq_of_lt k.2]
    obtain ⟨mr, pos, h1, -, h3⟩ := exists_ranking (htN.trans (Nat.le_add_left _ _)) t.2 hW
    exact ⟨mr, pos, fun w => ∃ r, W r = w, ⟨_, hW0⟩, by rw [← hW0, h1], h3⟩
  choose mr₁ pos₁ ok₁ ho1 ho2 ho3 ho4 using hold
  choose mr₂ pos₂ ok₂ hn1 hn2 hn3 using hnew
  have hwr₁ : ∀ v : Fin q₀, ∃ π : Equiv.Perm (Fin (p₀ + N)), ∀ g,
      π (Fin.castAdd N g) = Fin.castAdd N (M₀.wrank v g) := fun v =>
    exists_perm_extend (Fin.castAdd_injective _ _)
      ((Fin.castAdd_injective _ _).comp (M₀.wrank v).injective)
  choose wr₁ hwr₁ using hwr₁
  let M : Market (p₀ + N) (q₀ + N) :=
    ⟨Fin.addCases mr₁ mr₂, Fin.addCases wr₁ fun k => Equiv.swap (Fin.natAdd p₀ k) ⟨0, by have := k.2; omega⟩,
      Fin.addCases ok₁ ok₂, M₀.men_pos.trans (Nat.le_add_right _ _),
      M₀.women_pos.trans (Nat.le_add_right _ _)⟩
  obtain ⟨P, hP, hS⟩ := not_settles_of_parts M (Fin.addCases pos₁ pos₂) h₀
    (Fin.castAdd_injective p₀ N) (Fin.castAdd_injective q₀ N) (Fin.natAdd_injective N p₀)
    (Fin.natAdd_injective N q₀)
    (fun k g h => by
      have h1 := congrArg Fin.val h
      have h2 := g.2
      simp only [Fin.val_castAdd, Fin.val_natAdd] at h1
      omega)
    (fun k g h => by
      have h1 := congrArg Fin.val h
      have h2 := g.2
      simp only [Fin.val_castAdd, Fin.val_natAdd] at h1
      omega)
    (fun g v w hv hw => by simpa [M] using ho2 g v w hv hw)
    (fun v g h => by
      simp only [M, Fin.addCases_left, hwr₁]
      exact Iff.rfl)
    (fun g v => by simpa [M] using ho1 g v)
    (fun g v w hv hw => by simpa using ho3 g v w hv hw)
    (fun k => by simpa [M] using hn1 k) (fun k => by simpa [M] using hn2 k) (fun k => by simp [M])
    (fun g w _ hw => by
      left
      induction w using Fin.addCases with
      | left v => exact absurd rfl (hw v)
      | right k => exact ⟨k, rfl⟩)
  refine ⟨_, _, M, P, Fin.castAdd N, Fin.castAdd_injective _ _, fun g => ?_, fun m hm => ?_, hS⟩
  · obtain ⟨f', h1, h2, h3⟩ := ho4 g
    exact ⟨f', fun w => by simpa [M] using h1 w, fun a b hab => (hP _ _ _).2 (by simpa using h2 hab),
      fun a b => by simpa [M] using h3 a b⟩
  · induction m using Fin.addCases with
    | left g => exact absurd rfl (hm g)
    | right k =>
      obtain ⟨f', h1, h2, h3⟩ := hn3 k
      exact ⟨f', fun w => by simpa [M] using h1 w, fun a b hab => (hP _ _ _).2 (by simpa using h2 hab),
        fun a b => by simpa [M] using h3 a b⟩

/-- Section 11 of the written proof. -/
theorem short_lists_not_settle (s t : Σ L : ℕ, Equiv.Perm (Fin L)) (hs : 3 ≤ s.1) (ht : t.2 ≠ 1) :
    ∃ (p q : ℕ) (M : Market p q) (P : Priority p q),
      (∀ m, HasWord M P m s ∨ HasWord M P m t) ∧ ¬ Settles M P fun _ => none := by
  obtain ⟨w, hw⟩ := exists_pattern s.2 (Fin.castLEOrderEmb hs)
  obtain ⟨p, q, M₀, P₀, h₀, h1, h2⟩ := short_market w
  obtain ⟨a, b, hab, hinv⟩ := exists_inversion ht
  let e₂ : Fin 2 ↪o Fin t.1 := OrderEmbedding.ofStrictMono ![a, b] (by
    intro x y h
    fin_cases x <;> fin_cases y <;> simp_all)
  have hpat : IsPattern t.2 word10 e₂ := by
    intro x y
    have e0 : e₂ 0 = a := rfl
    have e1 : e₂ 1 = b := rfl
    fin_cases x <;> fin_cases y
    · simp
    · change word10.symm 0 < word10.symm 1 ↔ t.2.symm (e₂ 0) < t.2.symm (e₂ 1)
      rw [e0, e1]
      exact ⟨fun h => absurd h (by decide), fun h => absurd h (lt_asymm hinv)⟩
    · change word10.symm 1 < word10.symm 0 ↔ t.2.symm (e₂ 1) < t.2.symm (e₂ 0)
      rw [e0, e1]
      exact ⟨fun _ => hinv, fun _ => by decide⟩
    · simp
  obtain ⟨p', q', M, P, i, -, h3, h4, h5⟩ := blocked_women (M₀ := M₀) (P₀ := P₀) h₀
    (u := Fin.cons ⟨3, w⟩ fun _ => ⟨2, word10⟩) (s := Fin.cons s fun _ => t)
    (by
      intro g
      induction g using Fin.cases with
      | zero => exact h1
      | succ g => exact h2 g)
    (Fin.cons (Fin.castLEOrderEmb hs) fun _ => e₂)
    (by
      intro g
      induction g using Fin.cases with
      | zero => exact hw
      | succ g => exact hpat) t (lt_of_le_of_lt (Nat.zero_le _) a.2)
  refine ⟨p', q', M, P, fun m => ?_, h5⟩
  by_cases hm : ∃ g, i g = m
  · obtain ⟨g, rfl⟩ := hm
    have h6 := h3 g
    induction g using Fin.cases with
    | zero => exact .inl h6
    | succ g => exact .inr h6
  · push Not at hm
    exact .inr (h4 m hm)

end PriorityOrdersThatForceStableMatching
