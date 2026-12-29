/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module


public import PriorityOrdersThatForceStableMatching.Enlarge
public import Mathlib.Data.Fin.SuccPred
public import Mathlib.Order.Fin.Basic

/-!
# The reduction lemmas

`e : Fin k ↪o Fin q` names a set of `k` letters by listing it in increasing order, and `IsPattern s t e` says
that the word `t` is the pattern of the word `s` on this set. `IsValid s e` says that the set is valid
for `s`: every other letter that `s` lists before some letter of the set is larger than all letters of
the set.

* `restrict_complete`: Lemmas 14 and 15. If a profile of patterns on valid sets of letters for some of the men
  does not settle from the empty matching without refusals, neither does the whole profile.
* `restrict_refusals`: Lemma 17. If a profile of patterns on any sets of letters for some of the men does not
  settle from the empty matching without refusals, then the whole profile does not settle from the empty
  matching with refusals allowed.
* `extra_couple`: Lemma 16, for one more man and one more woman.

Lemma 18, for short types, is `blocked_women` in `NecessityShort.lean`.
-/

@[expose] public section

namespace PriorityOrdersThatForceStableMatching

/-- The word `t` is the pattern of the word `s` on the set of letters listed increasingly by `e`: the letters
`e a` come in `s` in the same order as the letters `a` in `t`. -/
def IsPattern {k q : ℕ} (s : Equiv.Perm (Fin q)) (t : Equiv.Perm (Fin k)) (e : Fin k ↪o Fin q) : Prop :=
  ∀ a b, t.symm a < t.symm b ↔ s.symm (e a) < s.symm (e b)

/-- The set of letters listed by `e` is valid for the word `s`: every letter outside the set that `s` lists
before some letter of the set is larger than all letters of the set. -/
def IsValid {k q : ℕ} (s : Equiv.Perm (Fin q)) (e : Fin k ↪o Fin q) : Prop :=
  ∀ c, (∀ a, e a ≠ c) → (∃ a, s.symm c < s.symm (e a)) → ∀ a, e a < c

/-- Order types from the order of each man's pairs. -/
theorem hasType_of_pos {p q : ℕ} {M : Market p q} {P : Priority p q} {σ : Fin p → Equiv.Perm (Fin q)}
    (h : ∀ m w w', P (m, w) < P (m, w') ↔
      ((M.mrank m).trans (σ m).symm) w < ((M.mrank m).trans (σ m).symm) w') : HasType M P σ := by
  intro m a b hab
  rw [h]
  simpa using hab

section

variable {p q p₀ q₀ : ℕ} {σ : Fin p → Equiv.Perm (Fin q)} {τ : Fin p₀ → Equiv.Perm (Fin q₀)}

/-- The market used for Lemmas 14, 15 and 17; `ok` is the set of acceptable pairs of the large market. -/
theorem restrict_aux (R : Market p q → Prop) (hq : q₀ ≤ q) {i : Fin p₀ → Fin p}
    (hi : Function.Injective i) (e : Fin p₀ → Fin q₀ ↪o Fin q)
    (pat : ∀ g, IsPattern (σ (i g)) (τ g) (e g)) (ok : Fin p → Fin q → Prop)
    (hok : ∀ g v, ok (i g) (Fin.castLE hq v))
    (new : ∀ g w, ok (i g) w → (∀ v, Fin.castLE hq v ≠ w) → IsValid (σ (i g)) (e g))
    (hR : ∀ mr wr hp₁ hq₁, R ⟨mr, wr, ok, hp₁, hq₁⟩) (h : ¬ SettlesFromEmpty Complete τ) : ¬ SettlesFromEmpty R σ := by
  classical
  unfold SettlesFromEmpty at h
  push Not at h
  obtain ⟨M₀, P₀, hC, hT, h₀⟩ := h
  have hp : p₀ ≤ p := by simpa using Fintype.card_le_of_injective i hi
  have hj : Function.Injective (Fin.castLE hq) := Fin.castLE_injective hq
  have h1 : ∀ m, ∃ π : Equiv.Perm (Fin q), ∀ g, i g = m → ∀ v, π (Fin.castLE hq v) = e g (M₀.mrank g v) := by
    intro m
    by_cases hm : ∃ g, i g = m
    · obtain ⟨g, rfl⟩ := hm
      obtain ⟨π, hπ⟩ := exists_perm_extend hj ((e g).injective.comp (M₀.mrank g).injective)
      refine ⟨π, fun g' hg => ?_⟩
      obtain rfl := hi hg
      exact hπ
    · exact ⟨1, fun g hg => absurd ⟨g, hg⟩ hm⟩
  choose mr hmr using h1
  have h2 : ∀ w, ∃ π : Equiv.Perm (Fin p), ∀ v, Fin.castLE hq v = w → ∀ g,
      π (i g) = Fin.castLE hp (M₀.wrank v g) := by
    intro w
    by_cases hw : ∃ v, Fin.castLE hq v = w
    · obtain ⟨v, rfl⟩ := hw
      obtain ⟨π, hπ⟩ := exists_perm_extend hi ((Fin.castLE_injective hp).comp (M₀.wrank v).injective)
      refine ⟨π, fun v' hv => ?_⟩
      obtain rfl := hj hv
      exact hπ
    · exact ⟨1, fun v hv => absurd ⟨v, hv⟩ hw⟩
  choose wr hwr using h2
  obtain ⟨P, hP, hS⟩ := not_settles_of_parts (N := 0)
    ⟨mr, wr, ok, M₀.men_pos.trans hp, M₀.women_pos.trans hq⟩ (fun m => (mr m).trans (σ m).symm) h₀ hi hj
    (c := Fin.elim0) (β := Fin.elim0) (fun a => a.elim0) (fun a => a.elim0) (fun a => a.elim0)
    (fun a => a.elim0) (fun g v w _ _ => by simp [hmr _ g rfl])
    (fun v g h => by simp [hwr _ v rfl]) (fun g v => ⟨fun _ => hC g v, fun _ => hok g v⟩)
    (fun g v w _ _ => by
      simp only [Equiv.trans_apply, hmr _ g rfl]
      rw [← pat g]
      have h3 := (hT g).lt_iff_lt (a := (τ g).symm (M₀.mrank g v)) (b := (τ g).symm (M₀.mrank g w))
      simp only [Equiv.apply_symm_apply, Equiv.symm_apply_apply] at h3
      exact h3.symm)
    (fun a => a.elim0) (fun a => a.elim0) (fun a => a.elim0)
    (fun g w hw hn => by
      right
      by_cases h3 : ∀ v, (σ (i g)).symm (mr (i g) (Fin.castLE hq v)) < (σ (i g)).symm (mr (i g) w)
      · exact .inl fun v _ => h3 v
      · right
        push Not at h3
        obtain ⟨v, hv⟩ := h3
        have h4 : ∀ a, e g a ≠ mr (i g) w := fun a ha => by
          have h5 := hmr _ g rfl ((M₀.mrank g).symm a)
          rw [Equiv.apply_symm_apply, ha] at h5
          exact hn _ ((mr (i g)).injective h5)
        intro u _
        have h6 := new g w hw hn (mr (i g) w) h4 ⟨M₀.mrank g v, by
          rw [← hmr _ g rfl v]
          exact lt_of_le_of_ne hv fun h7 => hn v ((mr (i g)).injective ((σ (i g)).symm.injective h7)).symm⟩
        change mr (i g) (Fin.castLE hq u) < mr (i g) w
        rw [hmr _ g rfl u]
        exact h6 _)
  exact fun hset => hS (hset _ P (hR mr wr (M₀.men_pos.trans hp) (M₀.women_pos.trans hq)) (hasType_of_pos hP))

theorem restrict_complete (hq : q₀ ≤ q) {i : Fin p₀ → Fin p} (hi : Function.Injective i)
    (e : Fin p₀ → Fin q₀ ↪o Fin q) (pat : ∀ g, IsPattern (σ (i g)) (τ g) (e g))
    (val : ∀ g, IsValid (σ (i g)) (e g)) (h : ¬ SettlesFromEmpty Complete τ) :
    ¬ SettlesFromEmpty Complete σ :=
  restrict_aux _ hq hi e pat (fun _ _ => True) (fun _ _ => trivial) (fun g _ _ _ => val g)
    (fun _ _ _ _ _ _ => trivial) h

theorem restrict_refusals (hq : q₀ ≤ q) {i : Fin p₀ → Fin p} (hi : Function.Injective i)
    (e : Fin p₀ → Fin q₀ ↪o Fin q) (pat : ∀ g, IsPattern (σ (i g)) (τ g) (e g))
    (h : ¬ SettlesFromEmpty Complete τ) : ¬ SettlesFromEmpty (fun _ => True) σ :=
  restrict_aux _ hq hi e pat (fun _ w => ∃ v, Fin.castLE hq v = w) (fun _ v => ⟨v, rfl⟩)
    (fun _ _ hw hn => absurd hw (by push Not; exact hn)) (fun _ _ _ _ => trivial) h

end

/-- One more couple `(m*, w*)` of mutual favourites. The letter `r g` is the rank that the man `g` gives to
the new woman. -/
theorem extra_couple {n : ℕ} {σ : Fin (n + 1) → Equiv.Perm (Fin (n + 1))} (m : Fin (n + 1))
    (r : Fin n → Fin (n + 1)) {τ : Fin n → Equiv.Perm (Fin n)}
    (pat : ∀ g, IsPattern (σ (m.succAbove g)) (τ g) (r g).succAboveOrderEmb)
    (h : ¬ SettlesFromEmpty Complete τ) : ¬ SettlesFromEmpty Complete σ := by
  classical
  unfold SettlesFromEmpty at h
  push Not at h
  obtain ⟨M₀, P₀, hC, hT, h₀⟩ := h
  have hi : Function.Injective m.succAbove := Fin.succAbove_right_injective
  have hj : Function.Injective (Fin.succ : Fin n → Fin (n + 1)) := Fin.succ_injective n
  have h1 : ∀ k, ∃ π : Equiv.Perm (Fin (n + 1)), (∀ g, m.succAbove g = k →
      ∀ v : Fin n, π v.succ = (r g).succAbove (M₀.mrank g v)) ∧ (k = m → π 0 = 0) := by
    intro k
    by_cases hk : ∃ g, m.succAbove g = k
    · obtain ⟨g, rfl⟩ := hk
      obtain ⟨π, hπ⟩ := exists_perm_extend hj
        ((Fin.succAbove_right_injective (p := r g)).comp (M₀.mrank g).injective)
      refine ⟨π, fun g' hg => ?_, fun h2 => absurd h2 (Fin.succAbove_ne m g)⟩
      obtain rfl := hi hg
      exact hπ
    · exact ⟨1, fun g hg => absurd ⟨g, hg⟩ hk, fun _ => rfl⟩
  choose mr hmr hmr0 using h1
  have h2 : ∀ w, ∃ π : Equiv.Perm (Fin (n + 1)), (∀ v : Fin n, v.succ = w → ∀ g,
      π (m.succAbove g) = (M₀.wrank v g).castSucc) ∧ (w = 0 → π m = 0) := by
    intro w
    by_cases hw : ∃ v : Fin n, v.succ = w
    · obtain ⟨v, rfl⟩ := hw
      obtain ⟨π, hπ⟩ := exists_perm_extend hi ((Fin.castSucc_injective n).comp (M₀.wrank v).injective)
      refine ⟨π, fun v' hv => ?_, fun h3 => absurd h3 (Fin.succ_ne_zero v)⟩
      obtain rfl := hj hv
      exact hπ
    · exact ⟨Equiv.swap m 0, fun v hv => absurd ⟨v, hv⟩ hw, fun _ => Equiv.swap_apply_left _ _⟩
  choose wr hwr hwr0 using h2
  obtain ⟨P, hP, hS⟩ := not_settles_of_parts (N := 1) ⟨mr, wr, fun _ _ => True, Nat.succ_pos _, Nat.succ_pos _⟩
    (fun k => (mr k).trans (σ k).symm) h₀ hi hj
    (c := fun _ => m) (β := fun _ => 0) (Function.injective_of_subsingleton _)
    (Function.injective_of_subsingleton _) (fun _ g => (Fin.succAbove_ne m g).symm)
    (fun _ v => (Fin.succ_ne_zero v).symm) (fun g v w _ _ => by simp [hmr _ g rfl])
    (fun v g h => by simp [hwr _ v rfl]) (fun g v => ⟨fun _ => hC g v, fun _ => trivial⟩)
    (fun g v w _ _ => by
      simp only [Equiv.trans_apply, hmr _ g rfl]
      have h4 := pat g (M₀.mrank g v) (M₀.mrank g w)
      simp only [Fin.succAboveOrderEmb_apply] at h4
      rw [← h4]
      have h3 := (hT g).lt_iff_lt (a := (τ g).symm (M₀.mrank g v)) (b := (τ g).symm (M₀.mrank g w))
      simp only [Equiv.apply_symm_apply, Equiv.symm_apply_apply] at h3
      exact h3.symm)
    (fun _ => trivial) (fun _ => by simp [hmr0 m rfl]) (fun _ => by simp [hwr0 0 rfl])
    (fun g w _ hn => by
      left
      rcases Fin.eq_zero_or_eq_succ w with rfl | ⟨v, rfl⟩
      · exact ⟨0, rfl⟩
      · exact absurd rfl (hn v))
  exact fun hset => hS (hset _ P (fun _ _ => trivial) (hasType_of_pos hP))

end PriorityOrdersThatForceStableMatching
