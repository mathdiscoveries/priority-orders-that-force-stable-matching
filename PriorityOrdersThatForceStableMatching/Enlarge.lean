/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module


public import PriorityOrdersThatForceStableMatching.Simulation
public import Mathlib.Data.Fintype.Sort
public import Mathlib.Order.Prod.Lex.Basic
public import Mathlib.Logic.Equiv.Fintype

/-!
# Building a large market around a small one

`exists_perm_extend` completes a partial ranking. `listKey` describes a priority list built from a small list
`P₀` and from the order in which each man's own pairs shall come: the pairs of the men of the couples first,
then the acceptable pairs of the small market in the order `P₀`, each other pair of an old man directly before
his next pair of the small market, and all remaining pairs at the end. `not_settles_of_parts` combines this
with the simulation: if the small market does not settle from the empty matching and the large market agrees
with it as its hypotheses say, then the large market with such a list does not settle from the empty matching
either.
-/

@[expose] public section

namespace PriorityOrdersThatForceStableMatching

/-- Completes a ranking that is prescribed on some people. -/
theorem exists_perm_extend {k n : ℕ} {f g : Fin k → Fin n} (hf : Function.Injective f)
    (hg : Function.Injective g) : ∃ π : Equiv.Perm (Fin n), ∀ x, π (f x) = g x := by
  classical
  let e : {x // x ∈ Set.range f} ≃ {x // x ∈ Set.range g} :=
    (Equiv.ofInjective f hf).symm.trans (Equiv.ofInjective g hg)
  refine ⟨e.extendSubtype, fun x => ?_⟩
  rw [Equiv.extendSubtype_apply_of_mem e (f x) ⟨x, rfl⟩]
  have : (Equiv.ofInjective f hf).symm ⟨f x, x, rfl⟩ = x := by
    rw [Equiv.symm_apply_eq]
    rfl
  simp [e, this]

/-- Every injective key gives a priority list. -/
theorem exists_priority_of_key {p q : ℕ} {L : Type} [LinearOrder L] (key : Fin p × Fin q → L)
    (hk : Function.Injective key) : ∃ P : Priority p q, ∀ a b, P a < P b ↔ key a < key b := by
  classical
  let f := Equiv.ofInjective key hk
  let _ : Fintype (Set.range key) := Fintype.ofEquiv _ f
  let e := Fintype.orderIsoFinOfCardEq (Set.range key) (k := p * q) (by
    rw [← Fintype.card_congr f]
    simp)
  exact ⟨f.trans e.symm.toEquiv, fun a b => e.symm.lt_iff_lt (x := f a) (y := f b)⟩

/-- The order of the keys, written out. -/
theorem key_lt_iff (a b c d a' b' c' d' : ℕ) :
    toLex (a, toLex (b, toLex (c, d))) < toLex (a', toLex (b', toLex (c', d'))) ↔
      a < a' ∨ a = a' ∧ (b < b' ∨ b = b' ∧ (c < c' ∨ c = c' ∧ d < d')) := by
  simp [Prod.Lex.toLex_lt_toLex]

open Classical in
/-- The key of a pair: its block of the list, its place in the block, the man, and the place of the pair among
the pairs of this man. -/
noncomputable def listKey {p q p₀ q₀ N : ℕ} (P₀ : Priority p₀ q₀) (ok₀ : Fin p₀ → Fin q₀ → Prop)
    (i : Fin p₀ → Fin p) (j : Fin q₀ → Fin q) (c : Fin N → Fin p) (pos : Fin p → Equiv.Perm (Fin q))
    (x : Fin p × Fin q) : ℕ ×ₗ ℕ ×ₗ ℕ ×ₗ ℕ :=
  if h : ∃ t, c t = x.1 then toLex (0, toLex (h.choose.val, toLex (x.1.val, (pos x.1 x.2).val)))
  else if h : ∃ n g v, i g = x.1 ∧ ok₀ g v ∧ pos x.1 x.2 ≤ pos x.1 (j v) ∧ (P₀ (g, v)).val = n then
    toLex (1, toLex (Nat.find h, toLex (x.1.val, (pos x.1 x.2).val)))
  else toLex (2, toLex (0, toLex (x.1.val, (pos x.1 x.2).val)))

section

variable {p q p₀ q₀ N : ℕ} {P₀ : Priority p₀ q₀} {ok₀ : Fin p₀ → Fin q₀ → Prop}
  {i : Fin p₀ → Fin p} {j : Fin q₀ → Fin q} {c : Fin N → Fin p} {pos : Fin p → Equiv.Perm (Fin q)}

theorem listKey_injective : Function.Injective (listKey P₀ ok₀ i j c pos) := by
  have aux : ∀ x, ∃ a b : ℕ, listKey P₀ ok₀ i j c pos x =
      toLex (a, toLex (b, toLex (x.1.val, (pos x.1 x.2).val))) := by
    intro x
    unfold listKey
    split_ifs
    exacts [⟨_, _, rfl⟩, ⟨_, _, rfl⟩, ⟨_, _, rfl⟩]
  rintro ⟨m, w⟩ ⟨m', w'⟩ h
  obtain ⟨a, b, h1⟩ := aux (m, w)
  obtain ⟨a', b', h2⟩ := aux (m', w')
  rw [h1, h2] at h
  simp only [toLex_inj, Prod.mk.injEq] at h
  obtain ⟨-, -, h3, h4⟩ := h
  obtain rfl := Fin.ext h3
  rw [(pos m).injective (Fin.ext h4)]

theorem listKey_front (hc : Function.Injective c) (t : Fin N) (w : Fin q) :
    listKey P₀ ok₀ i j c pos (c t, w) = toLex (0, toLex (t.val, toLex ((c t).val, (pos (c t) w).val))) := by
  have h : ∃ s, c s = c t := ⟨t, rfl⟩
  unfold listKey
  rw [dite_eq_left h, hc h.choose_spec]

theorem listKey_late {m : Fin p} {w : Fin q} (h : ∀ t, c t ≠ m)
    (h' : ∀ g v, i g = m → ok₀ g v → pos m (j v) < pos m w) :
    listKey P₀ ok₀ i j c pos (m, w) = toLex (2, toLex (0, toLex (m.val, (pos m w).val))) := by
  unfold listKey
  rw [dite_eq_right (by push Not; exact h), dite_eq_right]
  rintro ⟨-, g, v, h1, h2, h3, -⟩
  exact absurd h3 (not_le.2 (h' g v h1 h2))

/-- The place of a pair of an old man that comes before some pair of the small market. -/
theorem listKey_mid (hi : Function.Injective i) (hci : ∀ t g, c t ≠ i g) {g : Fin p₀} {w : Fin q}
    {v₀ : Fin q₀} (h : ok₀ g v₀) (h' : pos (i g) w ≤ pos (i g) (j v₀)) :
    ∃ v, ok₀ g v ∧ pos (i g) w ≤ pos (i g) (j v) ∧
      (∀ u, ok₀ g u → pos (i g) w ≤ pos (i g) (j u) → P₀ (g, v) ≤ P₀ (g, u)) ∧
      listKey P₀ ok₀ i j c pos (i g, w) =
        toLex (1, toLex ((P₀ (g, v)).val, toLex ((i g).val, (pos (i g) w).val))) := by
  classical
  have hex : ∃ n g' v, i g' = i g ∧ ok₀ g' v ∧ pos (i g) w ≤ pos (i g) (j v) ∧ (P₀ (g', v)).val = n :=
    ⟨_, g, v₀, rfl, h, h', rfl⟩
  obtain ⟨g', v, h1, h2, h3, h4⟩ := Nat.find_spec hex
  obtain rfl := hi h1
  refine ⟨v, h2, h3, fun u hu hu' => ?_, ?_⟩
  · have := Nat.find_min' hex ⟨g', u, rfl, hu, hu', rfl⟩
    rw [← h4] at this
    exact this
  · unfold listKey
    rw [dite_eq_right (by push Not; exact fun t => hci t g'), dite_eq_left hex, h4]

theorem listKey_old (hi : Function.Injective i) (hci : ∀ t g, c t ≠ i g)
    (compat : ∀ g v w, ok₀ g v → ok₀ g w →
      (pos (i g) (j v) < pos (i g) (j w) ↔ P₀ (g, v) < P₀ (g, w)))
    {g : Fin p₀} {v : Fin q₀} (h : ok₀ g v) :
    listKey P₀ ok₀ i j c pos (i g, j v) =
      toLex (1, toLex ((P₀ (g, v)).val, toLex ((i g).val, (pos (i g) (j v)).val))) := by
  obtain ⟨u, h1, h2, h3, h4⟩ := listKey_mid (P₀ := P₀) (pos := pos) (c := c) hi hci h le_rfl
  rw [h4]
  have h5 := h3 v h le_rfl
  have h6 : ¬ P₀ (g, u) < P₀ (g, v) := fun h7 => absurd ((compat g u v h1 h).2 h7) (not_lt.2 h2)
  rw [le_antisymm h5 (not_lt.1 h6)]

/-- The order inside one man's part of the list. -/
theorem listKey_lt (hi : Function.Injective i) (hc : Function.Injective c) (hci : ∀ t g, c t ≠ i g)
    {m : Fin p} {w w' : Fin q} (h : pos m w < pos m w') :
    listKey P₀ ok₀ i j c pos (m, w) < listKey P₀ ok₀ i j c pos (m, w') := by
  have hv : (pos m w).val < (pos m w').val := h
  by_cases h1 : ∃ t, c t = m
  · obtain ⟨t, rfl⟩ := h1
    rw [listKey_front hc, listKey_front hc]
    rw [key_lt_iff]
    omega
  · push Not at h1
    by_cases h2 : ∃ g v, i g = m ∧ ok₀ g v ∧ pos m w' ≤ pos m (j v)
    · obtain ⟨g, v, rfl, h3, h4⟩ := h2
      obtain ⟨u, h5, h6, h7, h8⟩ := listKey_mid (P₀ := P₀) (pos := pos) (c := c) hi hci h3 h4
      obtain ⟨u', -, -, h7', h8'⟩ :=
        listKey_mid (P₀ := P₀) (pos := pos) (c := c) hi hci h3 (h.le.trans h4)
      have h9 : (P₀ (g, u')).val ≤ (P₀ (g, u)).val := h7' u h5 (h.le.trans h6)
      rw [h8, h8']
      rw [key_lt_iff]
      omega
    · push Not at h2
      rw [listKey_late (w := w') h1 h2]
      by_cases h3 : ∃ g v, i g = m ∧ ok₀ g v ∧ pos m w ≤ pos m (j v)
      · obtain ⟨g, v, rfl, h4, h5⟩ := h3
        obtain ⟨u, -, -, -, h8⟩ := listKey_mid (P₀ := P₀) (pos := pos) (c := c) hi hci h4 h5
        rw [h8]
        simp [key_lt_iff]
      · push Not at h3
        rw [listKey_late h1 h3]
        rw [key_lt_iff]
        omega

end

/-- The common part of Lemmas 14 to 18: a small market without settling, placed in a larger one together with
couples `(c t, β t)` of new people. -/
theorem not_settles_of_parts {p q p₀ q₀ N : ℕ} (M : Market p q) (pos : Fin p → Equiv.Perm (Fin q))
    {M₀ : Market p₀ q₀} {P₀ : Priority p₀ q₀} (h₀ : ¬ Settles M₀ P₀ fun _ => none)
    {i : Fin p₀ → Fin p} {j : Fin q₀ → Fin q} (hi : Function.Injective i) (hj : Function.Injective j)
    {c : Fin N → Fin p} {β : Fin N → Fin q} (hc : Function.Injective c) (hβ : Function.Injective β)
    (hci : ∀ t g, c t ≠ i g) (hβj : ∀ t v, β t ≠ j v)
    (mrank : ∀ g v w, M₀.ok g v → M₀.ok g w →
      (M.mrank (i g) (j v) < M.mrank (i g) (j w) ↔ M₀.mrank g v < M₀.mrank g w))
    (wrank : ∀ v g h, M.wrank (j v) (i g) < M.wrank (j v) (i h) ↔ M₀.wrank v g < M₀.wrank v h)
    (ok : ∀ g v, M.ok (i g) (j v) ↔ M₀.ok g v)
    (compat : ∀ g v w, M₀.ok g v → M₀.ok g w →
      (pos (i g) (j v) < pos (i g) (j w) ↔ P₀ (g, v) < P₀ (g, w)))
    (cok : ∀ t, M.ok (c t) (β t)) (cm : ∀ t, (M.mrank (c t) (β t)).val = 0)
    (cw : ∀ t, (M.wrank (β t) (c t)).val = 0)
    (new : ∀ g w, M.ok (i g) w → (∀ v, j v ≠ w) → (∃ t, β t = w) ∨
      (∀ v, M₀.ok g v → pos (i g) (j v) < pos (i g) w) ∨
      ∀ v, M₀.ok g v → M.mrank (i g) (j v) < M.mrank (i g) w) :
    ∃ P : Priority p q, (∀ m w w', P (m, w) < P (m, w') ↔ pos m w < pos m w') ∧
      ¬ Settles M P fun _ => none := by
  obtain ⟨P, hP⟩ := exists_priority_of_key (listKey P₀ M₀.ok i j c pos) listKey_injective
  have hlt : ∀ m w w', pos m w < pos m w' → P (m, w) < P (m, w') := fun m w w' h =>
    (hP _ _).2 (listKey_lt hi hc hci h)
  have hold : ∀ g v, M₀.ok g v → _ := fun g v h => listKey_old (P₀ := P₀) (c := c) hi hci compat h
  refine ⟨P, fun m w w' => ⟨fun h => ?_, hlt m w w'⟩, fun hS => ?_⟩
  · by_contra h1
    rcases (not_lt.1 h1).lt_or_eq with h2 | h2
    · exact lt_asymm h (hlt m w' w h2)
    · rw [(pos m).injective h2] at h
      exact lt_irrefl _ h
  obtain ⟨μ, hr, hμ⟩ := exists_frozen (M := M) (P := P) hc hβ cok
    (fun t w => Fin.le_def.2 (by rw [cm]; exact Nat.zero_le _))
    (fun t w => Fin.le_def.2 (by rw [cw]; exact Nat.zero_le _)) (fun t w m w' h => by
      rw [hP, listKey_front hc]
      by_cases h1 : ∃ s, c s = m
      · obtain ⟨s, rfl⟩ := h1
        have h2 : t < s := not_le.1 fun h2 => h s h2 rfl
        rw [listKey_front hc]
        rw [key_lt_iff]
        have : t.val < s.val := h2
        omega
      · push Not at h1
        by_cases h2 : ∃ g v, i g = m ∧ M₀.ok g v ∧ pos m w' ≤ pos m (j v)
        · obtain ⟨g, v, rfl, h4, h5⟩ := h2
          obtain ⟨u, -, -, -, h8⟩ := listKey_mid (P₀ := P₀) (pos := pos) (c := c) hi hci h4 h5
          rw [h8]
          simp [key_lt_iff]
        · push Not at h2
          rw [listKey_late h1 h2]
          simp [key_lt_iff])
  have late : ∀ m w, (∀ t, c t ≠ m) → (∀ g v, i g = m → M₀.ok g v → pos m (j v) < pos m w) →
      ∀ g v, M₀.ok g v → P (i g, j v) < P (m, w) := fun m w h h' g v hv => by
    rw [hP, listKey_late h h', hold g v hv]
    simp [key_lt_iff]
  refine Embeds.not_settles (P := P) (fz := fun m w => ∃ t, c t = m ∧ β t = w)
    ⟨hi, hj, mrank, wrank, ok, fun g v h w h1 h2 => ?_, ?_, ?_, ?_, ?_, fun m w hok hn => ?_⟩ h₀ hμ
    (hS.of_reach hr)
  · rw [hP, hold g v h1, hold h w h2]
    rw [key_lt_iff, Fin.lt_def]
    constructor
    · intro h3
      by_contra h4
      have h5 : (P₀ (g, v)).val = (P₀ (h, w)).val := by omega
      have h6 := P₀.injective (Fin.ext h5)
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h6
      omega
    · intro h3
      omega
  · rintro _ _ ⟨t, rfl, rfl⟩ w
    exact Fin.le_def.2 (by rw [cm]; exact Nat.zero_le _)
  · rintro _ _ ⟨t, rfl, rfl⟩ w
    exact Fin.le_def.2 (by rw [cw]; exact Nat.zero_le _)
  · rintro _ _ ⟨t, rfl, rfl⟩ g h
    exact hci t g h.symm
  · rintro _ _ ⟨t, rfl, rfl⟩ v h
    exact hβj t v h.symm
  · by_cases h1 : ∃ t, c t = m
    · obtain ⟨t, rfl⟩ := h1
      exact .inl ⟨_, t, rfl, rfl⟩
    push Not at h1
    by_cases h2 : ∃ g, i g = m
    · obtain ⟨g, rfl⟩ := h2
      have h3 : ∀ v, j v ≠ w := fun v h => hn ⟨g, v, rfl, h⟩
      rcases new g w hok h3 with ⟨t, rfl⟩ | h | h
      · exact .inr (.inl ⟨_, t, rfl, rfl⟩)
      · refine .inr (.inr (.inl (late _ _ h1 fun g' v h4 h5 => ?_)))
        obtain rfl := hi h4
        exact h v h5
      · exact .inr (.inr (.inr ⟨g, rfl, h3, h⟩))
    · push Not at h2
      exact .inr (.inr (.inl (late _ _ h1 fun g _ h4 => absurd h4 (h2 g))))

end PriorityOrdersThatForceStableMatching
