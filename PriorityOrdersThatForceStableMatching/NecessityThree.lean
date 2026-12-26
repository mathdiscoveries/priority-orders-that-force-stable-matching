/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module


public import PriorityOrdersThatForceStableMatching.ThreeByThree
public import PriorityOrdersThatForceStableMatching.Cert4

/-!
# Necessity when one side has three members

For all `p, q ≥ 3`: a profile that settles from the empty matching without refusals satisfies condition (B) of
Theorem I (`heads_of_settles`), and a profile that settles from the empty matching with refusals allowed
satisfies condition (B') of Theorem II (`words_of_settles`). `head_cases` is Lemma 22 of the written proof, stated for all words of length
`q ≥ 3`, good heads included.
-/

@[expose] public section

namespace PriorityOrdersThatForceStableMatching

variable {q : ℕ}

/-- Three letters in increasing order. -/
def letters3 {a b c : Fin q} (hab : a < b) (hbc : b < c) : Fin 3 ↪o Fin q :=
  OrderEmbedding.ofStrictMono ![a, b, c] (by
    intro x y h
    fin_cases x <;> fin_cases y <;> simp_all [hab.trans hbc])

/-- Four letters in increasing order. -/
def letters4 {a b c d : Fin q} (hab : a < b) (hbc : b < c) (hcd : c < d) : Fin 4 ↪o Fin q :=
  OrderEmbedding.ofStrictMono ![a, b, c, d] (by
    intro x y h
    fin_cases x <;> fin_cases y <;>
      simp_all [hab.trans hbc, hbc.trans hcd, (hab.trans hbc).trans hcd])

/-- The set `{0, …, k - 1}` is valid for every word. -/
theorem isValid_castLE {k : ℕ} (h : k ≤ q) (s : Equiv.Perm (Fin q)) : IsValid s (Fin.castLEOrderEmb h) := by
  intro c hc _ a
  by_contra h1
  have h2 : c.val < k := lt_of_le_of_lt (not_lt.1 h1) a.2
  exact hc ⟨c, h2⟩ rfl

/-- The first letter of a nonempty set that a word lists. -/
theorem exists_first_letter (s : Equiv.Perm (Fin q)) (F : Fin q → Prop) (h : ∃ x, F x) :
    ∃ e, F e ∧ ∀ f, F f → s.symm e ≤ s.symm f := by
  classical
  obtain ⟨e, he, h1⟩ := Finset.exists_min_image (Finset.univ.filter F) s.symm (by
    obtain ⟨x, hx⟩ := h
    exact ⟨x, by simp [hx]⟩)
  exact ⟨e, by simpa using he, fun f hf => h1 f (by simp [hf])⟩

/-- The cases for one word. The last two cases are (i) and (ii) of Lemma 22. -/
theorem head_cases (hq : 3 ≤ q) (s : Equiv.Perm (Fin q)) :
    Head s 0 1 ∨ Head s 1 0 ∨ Head s 1 2 ∨
      (∃ e : Fin 3 ↪o Fin q, IsValid s e ∧ s.symm (e 2) < s.symm (e 1)) ∨
      ∃ e : Fin 3 ↪o Fin q, IsValid s e ∧ s.symm (e 1) < s.symm (e 2) ∧ s.symm (e 2) < s.symm (e 0) ∧
        ∃ e' : Fin 4 ↪o Fin q, IsValid s e' ∧ s.symm (e' 1) < s.symm (e' 3) ∧
          s.symm (e' 3) < s.symm (e' 0) ∧ s.symm (e' 0) < s.symm (e' 2) := by
  classical
  let p0 : Fin q := ⟨0, by omega⟩
  let p1 : Fin q := ⟨1, by omega⟩
  have hpos : ∀ c, c ≠ s p0 → c ≠ s p1 → p1 < s.symm c := by
    intro c h0 h1
    have h2 : s.symm c ≠ p0 := fun h => h0 (by rw [← h]; simp)
    have h3 : s.symm c ≠ p1 := fun h => h1 (by rw [← h]; simp)
    have h4 : (s.symm c).val ≠ 0 := fun h => h2 (Fin.ext h)
    have h5 : (s.symm c).val ≠ 1 := fun h => h3 (Fin.ext h)
    exact Fin.lt_def.2 (by change 1 < _; omega)
  have hhead : ∀ a b : ℕ, (s p0).val = a → (s p1).val = b → Head s a b := by
    intro a b ha hb i
    refine ⟨fun h => ?_, fun h => ?_⟩
    · obtain rfl : i = p0 := Fin.ext h
      exact ha
    · obtain rfl : i = p1 := Fin.ext h
      exact hb
  have hne : s p0 ≠ s p1 := fun h => by simpa [p0, p1] using s.injective h
  have hne' : (s p0).val ≠ (s p1).val := fun h => hne (Fin.ext h)
  have e0 : s.symm (s p0) = p0 := by simp
  have e1 : s.symm (s p1) = p1 := by simp
  have h01 : p0 < p1 := Fin.lt_def.2 Nat.zero_lt_one
  set x := s p0 with hx
  set t := s p1 with ht
  rcases Nat.lt_or_ge 1 x.val with hx2 | hx2
  · -- the word begins with a letter `x ≥ 2`
    right; right; right; left
    obtain ⟨e, he, he'⟩ := exists_first_letter s (fun c => c < x) ⟨p0, Fin.lt_def.2 (by change 0 < _; omega)⟩
    obtain ⟨f, ⟨hf, hfe⟩, hf'⟩ := exists_first_letter s (fun c => c < x ∧ c ≠ e) (by
      by_cases h : e = p0
      · exact ⟨p1, hx2, by rw [h]; exact h01.ne'⟩
      · exact ⟨p0, Fin.lt_def.2 (by change 0 < _; omega), Ne.symm h⟩)
    have hef : s.symm e < s.symm f := lt_of_le_of_ne (he' f hf) fun h => hfe (s.symm.injective h).symm
    have hx0 : ∀ c, c ≠ x → s.symm x < s.symm c := fun c hc => by
      rw [e0]
      refine Fin.lt_def.2 (Nat.pos_of_ne_zero fun h => hc ?_)
      rw [hx, ← show s.symm c = p0 from Fin.ext h]
      simp
    have hval : ∀ c, c ≠ e → c ≠ f → c ≠ x → s.symm c < s.symm f → x < c := by
      intro c h1 h2 h3 h4
      by_contra h5
      exact absurd (hf' c ⟨lt_of_le_of_ne (not_lt.1 h5) h3, h1⟩) (not_le.2 h4)
    rcases lt_or_gt_of_ne hfe with h | h
    · refine ⟨letters3 h he, fun c hc => ?_, hx0 e he.ne⟩
      rintro ⟨a, ha⟩
      have h1 := hval c (Ne.symm (hc 1)) (Ne.symm (hc 0)) (Ne.symm (hc 2)) (by
        fin_cases a
        exacts [ha, ha.trans hef, ha.trans (hx0 f hf.ne)])
      intro b
      fin_cases b
      exacts [hf.trans h1, he.trans h1, h1]
    · refine ⟨letters3 h hf, fun c hc => ?_, hx0 f hf.ne⟩
      rintro ⟨a, ha⟩
      have h1 := hval c (Ne.symm (hc 0)) (Ne.symm (hc 1)) (Ne.symm (hc 2)) (by
        fin_cases a
        exacts [ha.trans hef, ha, ha.trans (hx0 f hf.ne)])
      intro b
      fin_cases b
      exacts [he.trans h1, hf.trans h1, h1]
  rcases Nat.lt_or_ge 0 x.val with hx1 | hx1
  · -- the word begins with `1`
    have hx1 : x.val = 1 := by omega
    rcases Nat.lt_or_ge t.val 3 with ht3 | ht3
    · rcases Nat.lt_or_ge t.val 1 with ht0 | ht0
      · exact .inr (.inl (hhead _ _ hx1 (by omega)))
      · exact .inr (.inr (.inl (hhead _ _ hx1 (by omega))))
    right; right; right
    let l2 : Fin q := ⟨2, by omega⟩
    have hxe : x = p1 := Fin.ext hx1
    obtain ⟨e, ⟨he1, het⟩, he'⟩ := exists_first_letter s (fun c => x < c ∧ c < t)
      ⟨l2, Fin.lt_def.2 (by change _ < 2; omega), Fin.lt_def.2 (by change 2 < _; omega)⟩
    have hte : s.symm t < s.symm e := by
      rw [e1]
      exact hpos e he1.ne' het.ne
    have h0x : p0 < x := Fin.lt_def.2 (by change 0 < _; omega)
    have h0t : p0 < t := Fin.lt_def.2 (by change 0 < _; omega)
    have hxt : x < t := he1.trans het
    have ht0 : s.symm t < s.symm p0 := by
      rw [e1]
      exact hpos p0 h0x.ne h0t.ne
    have hxst : s.symm x < s.symm t := by rw [e0, e1]; exact h01
    have hval : ∀ c, c ≠ p0 → c ≠ x → c ≠ t → s.symm c < s.symm e → t < c := by
      intro c h1 h2 h3 h4
      by_contra h5
      refine absurd (he' c ⟨?_, lt_of_le_of_ne (not_lt.1 h5) h3⟩) (not_le.2 h4)
      refine Fin.lt_def.2 ?_
      have h6 : c.val ≠ 0 := fun h => h1 (Fin.ext h)
      have h7 : c.val ≠ x.val := fun h => h2 (Fin.ext h)
      omega
    rcases lt_or_ge (s.symm e) (s.symm p0) with h | h
    · left
      refine ⟨letters3 he1 het, fun c hc => ?_, hte⟩
      rintro ⟨a, ha⟩
      have h2 : s.symm c < s.symm e := by
        fin_cases a
        exacts [ha.trans (hxst.trans hte), ha, ha.trans hte]
      have h1 := hval c (fun h3 => absurd h2 (by rw [h3]; exact not_lt.2 h.le)) (Ne.symm (hc 0))
        (Ne.symm (hc 2)) h2
      intro b
      fin_cases b
      exacts [hxt.trans h1, het.trans h1, h1]
    · right
      have h : s.symm p0 < s.symm e :=
        lt_of_le_of_ne h fun h1 => absurd (s.symm.injective h1) (h0x.trans he1).ne
      refine ⟨letters3 h0x hxt, fun c hc => ?_, hxst, ht0, letters4 h0x he1 het, fun c hc => ?_, hxst, ht0,
        h⟩
      · rintro ⟨a, ha⟩
        have h1 := hval c (Ne.symm (hc 0)) (Ne.symm (hc 1)) (Ne.symm (hc 2)) (by
          fin_cases a
          exacts [ha.trans h, ha.trans (hxst.trans hte), ha.trans hte])
        intro b
        fin_cases b
        exacts [h0t.trans h1, hxt.trans h1, h1]
      · rintro ⟨a, ha⟩
        have h1 := hval c (Ne.symm (hc 0)) (Ne.symm (hc 1)) (Ne.symm (hc 3)) (by
          fin_cases a
          exacts [ha.trans h, ha.trans (hxst.trans hte), ha, ha.trans hte])
        intro b
        fin_cases b
        exacts [h0t.trans h1, hxt.trans h1, het.trans h1, h1]
  · -- the word begins with `0`
    have hx0 : x.val = 0 := by omega
    rcases Nat.lt_or_ge t.val 2 with ht2 | ht2
    · exact .inl (hhead _ _ hx0 (by omega))
    right; right; right; left
    obtain ⟨e, ⟨he1, het⟩, he'⟩ := exists_first_letter s (fun c => x < c ∧ c < t)
      ⟨p1, Fin.lt_def.2 (by change _ < 1; omega), Fin.lt_def.2 (by change 1 < _; omega)⟩
    have hte : s.symm t < s.symm e := by
      rw [e1]
      exact hpos e he1.ne' het.ne
    have hxst : s.symm x < s.symm t := by rw [e0, e1]; exact h01
    refine ⟨letters3 he1 het, fun c hc => ?_, hte⟩
    rintro ⟨a, ha⟩
    have h2 : s.symm c < s.symm e := by
      fin_cases a
      exacts [ha.trans (hxst.trans hte), ha, ha.trans hte]
    have h1 : t < c := by
      by_contra h5
      refine absurd (he' c ⟨?_, lt_of_le_of_ne (not_lt.1 h5) (Ne.symm (hc 2))⟩) (not_le.2 h2)
      have h7 : c.val ≠ x.val := fun h => hc 0 (Fin.ext h.symm)
      exact Fin.lt_def.2 (by omega)
    intro b
    fin_cases b
    exacts [(he1.trans het).trans h1, het.trans h1, h1]

/-- The order in which a word with a known head lists the letters `0`, `1` and another letter. -/
theorem Head.symm_eq {s : Equiv.Perm (Fin q)} {a b : ℕ} (h : Head s a b) (hq : 3 ≤ q) :
    ∀ c : Fin q, (c.val = a → (s.symm c).val = 0) ∧ (c.val = b → (s.symm c).val = 1) ∧
      (c.val ≠ a → c.val ≠ b → 1 < (s.symm c).val) := by
  intro c
  let p0 : Fin q := ⟨0, by omega⟩
  let p1 : Fin q := ⟨1, by omega⟩
  have h0 : (s p0).val = a := (h p0).1 rfl
  have h1 : (s p1).val = b := (h p1).2 rfl
  refine ⟨fun hc => ?_, fun hc => ?_, fun hc hc' => ?_⟩
  · obtain rfl : c = s p0 := Fin.ext (hc.trans h0.symm)
    simp [p0]
  · obtain rfl : c = s p1 := Fin.ext (hc.trans h1.symm)
    simp [p1]
  · have h2 : (s.symm c).val ≠ 0 := fun h2 => hc (by
      rw [← h0, ← show s.symm c = p0 from Fin.ext h2]; simp)
    have h3 : (s.symm c).val ≠ 1 := fun h3 => hc' (by
      rw [← h1, ← show s.symm c = p1 from Fin.ext h3]; simp)
    omega

theorem word_0123_or_0132 : ∀ t : Equiv.Perm (Fin 4), t.symm 0 < t.symm 1 → t.symm 1 < t.symm 2 →
    t.symm 1 < t.symm 3 → t = ⟨![0, 1, 2, 3], ![0, 1, 2, 3], by decide, by decide⟩ ∨
      t = ⟨![0, 1, 3, 2], ![0, 1, 3, 2], by decide, by decide⟩ := by decide +kernel

theorem word_1302 : ∀ t : Equiv.Perm (Fin 4), t.symm 1 < t.symm 3 → t.symm 3 < t.symm 0 →
    t.symm 0 < t.symm 2 → t = ⟨![1, 3, 0, 2], ![2, 0, 3, 1], by decide, by decide⟩ := by decide +kernel

/-- Lemma 20, for all four profiles at once. -/
theorem not_settles_34 {τ : Fin 3 → Equiv.Perm (Fin 4)}
    (h : ∀ g, g ≠ 2 → (τ g).symm 0 < (τ g).symm 1 ∧ (τ g).symm 1 < (τ g).symm 2 ∧
      (τ g).symm 1 < (τ g).symm 3)
    (h2 : (τ 2).symm 1 < (τ 2).symm 3 ∧ (τ 2).symm 3 < (τ 2).symm 0 ∧ (τ 2).symm 0 < (τ 2).symm 2) :
    ¬ SettlesFromEmpty Complete τ := by
  have e : τ = ![τ 0, τ 1, τ 2] := by
    funext g
    fin_cases g <;> rfl
  obtain ⟨a1, a2, a3⟩ := h 0 (by decide)
  obtain ⟨b1, b2, b3⟩ := h 1 (by decide)
  have h3 := word_1302 _ h2.1 h2.2.1 h2.2.2
  rcases word_0123_or_0132 _ a1 a2 a3 with h0 | h0 <;> rcases word_0123_or_0132 _ b1 b2 b3 with h1 | h1 <;>
    rw [e, h0, h1, h3]
  exacts [cert34_00, cert34_01, cert34_10, cert34_11]

/-- Necessity in Theorem I, (B). For `q = 3` this is Section 9.2 of the written proof, for `p = 3` it is
Section 9.3. -/
theorem heads_of_settles {p : ℕ} (hp : 3 ≤ p) (hq : 3 ≤ q) {σ : Fin p → Equiv.Perm (Fin q)}
    (h : SettlesFromEmpty Complete σ) :
    (∀ m, Head (σ m) 0 1 ∨ Head (σ m) 1 0) ∨
      ∃ m, Head (σ m) 1 2 ∧ ∀ m', m' ≠ m → Head (σ m') 0 1 := by
  classical
  let E : Fin 3 ↪o Fin q := Fin.castLEOrderEmb hq
  have hE : ∀ s : Equiv.Perm (Fin q), IsValid s E := isValid_castLE hq
  have hc := fun m => head_cases hq (σ m)
  -- no word satisfies (i)
  have h1 : ∀ m, ¬ ∃ e : Fin 3 ↪o Fin q, IsValid (σ m) e ∧ (σ m).symm (e 2) < (σ m).symm (e 1) := by
    rintro m ⟨e, he, he'⟩
    refine not_settles_of_three hp hq (Function.update (fun _ => E) m e) (fun k => ?_)
      (.inl ⟨m, by simpa using he'⟩) h
    by_cases hk : k = m
    · subst hk
      simpa using he
    · simpa [hk] using hE _
  -- a valid set for each man, and what it shows
  have h2 : ∀ m, ∃ e : Fin 3 ↪o Fin q, IsValid (σ m) e ∧
      (¬ (Head (σ m) 0 1 ∨ Head (σ m) 1 0) → (σ m).symm (e 2) < (σ m).symm (e 0)) ∧
      (¬ Head (σ m) 0 1 → (σ m).symm (e 1) < (σ m).symm (e 0)) := by
    intro m
    rcases hc m with h3 | h3 | h3 | h3 | ⟨e, he, h4, h5, -⟩
    · exact ⟨E, hE _, fun h4 => absurd (.inl h3) h4, fun h4 => absurd h3 h4⟩
    · refine ⟨E, hE _, fun h4 => absurd (.inr h3) h4, fun _ => Fin.lt_def.2 ?_⟩
      rw [(h3.symm_eq hq (E 1)).1 rfl, (h3.symm_eq hq (E 0)).2.1 rfl]
      exact Nat.zero_lt_one
    · have h6 := (h3.symm_eq hq (E 0)).2.2 (by simp [E]) (by simp [E])
      refine ⟨E, hE _, fun _ => Fin.lt_def.2 ?_, fun _ => Fin.lt_def.2 ?_⟩
      · rwa [(h3.symm_eq hq (E 2)).2.1 rfl]
      · rw [(h3.symm_eq hq (E 1)).1 rfl]
        omega
    · exact absurd h3 (h1 m)
    · exact ⟨e, he, fun _ => h5, fun _ => h4.trans h5⟩
  choose A hA hA2 hA1 using h2
  by_cases h3 : ∀ m, Head (σ m) 0 1 ∨ Head (σ m) 1 0
  · exact .inl h3
  right
  obtain ⟨m, hm⟩ := not_forall.1 h3
  have h4 : ∀ m', m' ≠ m → Head (σ m') 0 1 := fun m' hne => by
    by_contra h5
    exact not_settles_of_three hp hq A hA (.inr ⟨m, m', hne.symm, hA2 m hm, hA1 m' h5⟩) h
  refine ⟨m, ?_, h4⟩
  rcases hc m with h5 | h5 | h5 | h5 | ⟨-, -, -, -, e, he, h6, h7, h8⟩
  · exact absurd (.inl h5) hm
  · exact absurd (.inr h5) hm
  · exact h5
  · exact absurd h5 (h1 m)
  -- the word lists `1, t, 0, e`, and all other heads are `01`
  exfalso
  have hq4 : 4 ≤ q := by simpa using Fintype.card_le_of_injective e e.injective
  obtain ⟨m', hm'⟩ : ∃ m', m ≠ m' := by
    by_contra hc
    push Not at hc
    have h1 := hc ⟨0, by omega⟩
    have h2 := hc ⟨1, by omega⟩
    rw [h1] at h2
    simp at h2
  obtain ⟨i, hi, h0, -⟩ := exists_three hp hm'
  let B : Fin p → Fin 4 ↪o Fin q := fun k => if k = m then e else Fin.castLEOrderEmb hq4
  choose t ht using fun k => exists_pattern (σ k) (B k)
  have hi' : Function.Injective (i ∘ Equiv.swap (0 : Fin 3) 2) := hi.comp (Equiv.injective _)
  have hB : B m = e := ite_eq_left rfl
  refine restrict_complete hq4 hi' (fun g => B _) (τ := fun g => t (i (Equiv.swap (0 : Fin 3) 2 g)))
    (fun g => ht _) (fun g => ?_) (not_settles_34 (fun g hg => ?_) ?_) h
  · dsimp only [Function.comp_apply, B]
    split_ifs with h9
    · rw [h9]
      exact he
    · exact isValid_castLE hq4 _
  · have h9 : i (Equiv.swap (0 : Fin 3) 2 g) ≠ m := fun h10 => by
      rw [← h0] at h10
      have h11 := hi h10
      exact hg (by rw [Equiv.swap_apply_eq_iff] at h11; simpa using h11)
    have h10 : B (i (Equiv.swap (0 : Fin 3) 2 g)) = Fin.castLEOrderEmb hq4 := ite_eq_right h9
    have h11 := h4 _ h9
    simp only [ht _ _ _, h10, Fin.lt_def]
    rw [(h11.symm_eq hq _).1 rfl, (h11.symm_eq hq _).2.1 rfl]
    exact ⟨Nat.zero_lt_one, (h11.symm_eq hq _).2.2 (by simp) (by simp),
      (h11.symm_eq hq _).2.2 (by simp) (by simp)⟩
  · have h9 : i (Equiv.swap (0 : Fin 3) 2 2) = m := by simpa using h0
    simp only [ht _ _ _, h9, hB]
    exact ⟨h6, h7, h8⟩

/-- Necessity in Theorem II, (B'): Section 10 of the written proof for `min p q = 3`. -/
theorem words_of_settles {p : ℕ} (hp : 3 ≤ p) (hq : 3 ≤ q) {σ : Fin p → Equiv.Perm (Fin q)}
    (h : SettlesFromEmpty (fun _ => True) σ) :
    (∀ m, AlmostIncreasing (σ m)) ∧ ((∀ m, DelayLeOne (σ m)) ∨ ∃! m, DelayPos (σ m)) := by
  classical
  let E : Fin 3 ↪o Fin q := Fin.castLEOrderEmb hq
  have hAI : ∀ m, AlmostIncreasing (σ m) := by
    intro m a b hab ha hb
    by_contra hc
    have h1 : σ m b < σ m a := lt_of_le_of_ne (not_lt.1 hc) fun h1 => hab.ne' ((σ m).injective h1)
    have h2 : (⟨0, by omega⟩ : Fin q) < σ m b := Fin.lt_def.2 (Nat.pos_of_ne_zero hb)
    refine not_settles_of_three_refusals hp hq (Function.update (fun _ => E) m (letters3 h2 h1))
      (.inl ⟨m, ?_⟩) h
    simp only [Function.update_self]
    change (σ m).symm (σ m a) < (σ m).symm (σ m b)
    simpa using hab
  refine ⟨hAI, ?_⟩
  by_contra hc
  push Not at hc
  obtain ⟨⟨m, hm⟩, hu⟩ := hc
  simp only [DelayLeOne, not_forall, not_le] at hm
  obtain ⟨z, hz, hz1⟩ := hm
  -- letters at places before the letter `0` are smaller than a letter that comes after it
  have key : ∀ (k : Fin p) (y a c : Fin q), (σ k y).val = 0 → a < y → c.val ≠ 0 →
      ¬ (σ k).symm c < y → (σ k a).val ≠ 0 ∧ (σ k a).val < c.val := by
    intro k y a c hy hay hc hcy
    have h1 : (σ k a).val ≠ 0 := fun h1 => hay.ne ((σ k).injective (Fin.ext (h1.trans hy.symm)))
    refine ⟨h1, ?_⟩
    have h2 := hAI k a ((σ k).symm c) (lt_of_lt_of_le hay (not_lt.1 hcy)) h1 (by simpa using hc)
    rw [Equiv.apply_symm_apply] at h2
    exact h2
  have hpos : ∀ (k : Fin p) (y : Fin q), (σ k y).val = 0 → (σ k).symm (E 0) = y := fun k y hy => by
    rw [Equiv.symm_apply_eq]
    exact Fin.ext hy.symm
  have hone : ∀ k, DelayPos (σ k) → (σ k).symm (E 1) < (σ k).symm (E 0) := by
    rintro k ⟨y, hy, hy1⟩
    rw [hpos k y hy]
    by_contra h1
    obtain ⟨h2, h3⟩ := key k y ⟨0, by omega⟩ (E 1) hy (Fin.lt_def.2 hy1) (by simp [E]) h1
    exact h2 (Nat.lt_one_iff.1 h3)
  have hmd : DelayPos (σ m) := ⟨z, hz, by omega⟩
  obtain ⟨m', hm', hne⟩ : ∃ m', DelayPos (σ m') ∧ m' ≠ m := by
    by_contra h1
    push Not at h1
    exact hu ⟨m, hmd, h1⟩
  refine not_settles_of_three_refusals hp hq (fun _ => E) (.inr ⟨m, m', hne.symm, ?_, hone m' hm'⟩) h
  rw [hpos m z hz]
  by_contra h1
  obtain ⟨h2, h3⟩ := key m z ⟨0, by omega⟩ (E 2) hz (Fin.lt_def.2 (by change 0 < _; omega)) (by simp [E]) h1
  obtain ⟨h4, h5⟩ := key m z ⟨1, by omega⟩ (E 2) hz (Fin.lt_def.2 (by change 1 < _; omega)) (by simp [E]) h1
  have h6 : (E 2).val = 2 := rfl
  have h7 := (σ m).injective (Fin.ext (show (σ m ⟨0, by omega⟩).val = (σ m ⟨1, by omega⟩).val by omega))
  exact absurd (congrArg Fin.val h7) Nat.zero_ne_one

end PriorityOrdersThatForceStableMatching
