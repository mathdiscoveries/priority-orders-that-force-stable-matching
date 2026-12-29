/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PriorityOrdersThatForceStableMatching.Cycles

/-!
# Two small markets that settle

`waitMarket` has one man and two women. The priority list has his pair with the worse woman first, so his
order type is `10`. From the empty matching he is matched to the worse woman and then to the better one.
`agreeMarket` has two men and two women who all rank the other side in the same way, and a priority list
that follows the men's preferences.
-/

@[expose] public section

namespace PriorityOrdersThatForceStableMatching

/-- One man and two women, no refusals. He prefers woman `0`. -/
def waitMarket : Market 1 2 where
  men_pos := by decide
  women_pos := by decide
  mrank := fun _ => 1
  wrank := fun _ => 1
  ok := fun _ _ => True

/-- The priority list with the pair of woman `1` first. -/
def waitOrder : Priority 1 2 where
  toFun x := (![1, 0] : Fin 2 → Fin (1 * 2)) x.2
  invFun := ![(0, 1), (0, 0)]
  left_inv := by decide
  right_inv := by decide

/-- The word `10`. -/
def swapWord : Equiv.Perm (Fin 2) := ⟨![1, 0], ![1, 0], by decide, by decide⟩

instance : ∀ m w, Decidable (waitMarket.ok m w) := fun _ _ => inferInstanceAs (Decidable True)

theorem wait_hasType : HasType waitMarket waitOrder fun _ => swapWord := by
  have h : ∀ i j, i < j → waitOrder (0, (waitMarket.mrank 0).symm (swapWord i)) <
      waitOrder (0, (waitMarket.mrank 0).symm (swapWord j)) := by decide
  intro m i j hij
  obtain rfl : m = 0 := Subsingleton.elim _ _
  exact h i j hij

theorem wait_isStable : IsStable waitMarket fun _ => some 0 := by
  refine ⟨⟨fun _ _ _ => trivial, fun m m' _ _ _ => Subsingleton.elim m m'⟩, ?_⟩
  decide

theorem wait_settles : Settles waitMarket waitOrder fun _ => none :=
  ⟨fun _ => some 0, (Relation.ReflTransGen.single (b := fun _ => some 1) (by decide)).tail (by decide),
    wait_isStable⟩

theorem wait_hasWord : HasWord waitMarket waitOrder 0 ⟨2, swapWord⟩ := by
  refine ⟨swapWord.toEmbedding, fun w => ⟨fun _ => ⟨swapWord.symm w, by simp⟩, fun _ => trivial⟩, ?_, ?_⟩
  · have h : ∀ i j, i < j → waitOrder (0, swapWord i) < waitOrder (0, swapWord j) := by decide
    exact fun i j hij => h i j hij
  · intro i j
    exact Iff.rfl

theorem wait_not_hasWord : ¬ HasWord waitMarket waitOrder 0 ⟨2, 1⟩ := by
  rintro ⟨f, -, hP, hr⟩
  have h1 : waitOrder (0, f 0) < waitOrder (0, f 1) := hP (by decide : (0 : Fin 2) < 1)
  have h2 : waitMarket.mrank 0 (f 0) < waitMarket.mrank 0 (f 1) := (hr 0 1).1 (by decide)
  have h : ∀ a b : Fin 2, waitOrder (0, a) < waitOrder (0, b) →
      ¬ waitMarket.mrank 0 a < waitMarket.mrank 0 b := by decide
  exact h _ _ h1 h2

/-- Two men and two women, no refusals; everybody prefers partner `0`. -/
def agreeMarket : Market 2 2 where
  men_pos := by decide
  women_pos := by decide
  mrank := fun _ => 1
  wrank := fun _ => 1
  ok := fun _ _ => True

/-- The priority list `(0, 0), (0, 1), (1, 0), (1, 1)`. -/
def agreeOrder : Priority 2 2 where
  toFun x := (![![0, 1], ![2, 3]] : Fin 2 → Fin 2 → Fin (2 * 2)) x.1 x.2
  invFun := ![(0, 0), (0, 1), (1, 0), (1, 1)]
  left_inv := by decide
  right_inv := by decide

theorem agree_follows_preferences (m w w' : Fin 2) :
    agreeMarket.mrank m w < agreeMarket.mrank m w' → agreeOrder (m, w) < agreeOrder (m, w') := by
  revert m w w'
  decide

theorem isMatching_empty {p q : ℕ} (M : Market p q) : IsMatching M fun _ => none :=
  ⟨fun _ _ h => by simp at h, fun _ _ _ h => by simp at h⟩

/-- With one man and one woman every run settles, for every profile and every kind of market. -/
theorem one_one_settlesFromEvery (R : Market 1 1 → Prop) (σ : Fin 1 → Equiv.Perm (Fin 1)) :
    SettlesFromEvery R σ := by
  intro M P _ _ μ₀ hμ₀
  by_cases hb : ∃ m w, Blocks M μ₀ m w
  · obtain ⟨m, w, hb⟩ := hb
    have hm : ∀ k : Fin 1, k = m := fun k => Subsingleton.elim _ _
    have hw : ∀ k : Fin 1, k = w := fun k => Subsingleton.elim _ _
    refine ⟨fun _ => some w, Relation.ReflTransGen.single ⟨m, w, hb, fun m' w' _ => ?_, ?_⟩, ?_, ?_⟩
    · rw [hm m', hw w']
    · funext k
      simp [hm k]
    · exact ⟨fun a b _ => by rw [hm a, hw b]; exact hb.1, fun a b _ _ _ => Subsingleton.elim a b⟩
    · intro a b h
      have := h.2.1 w rfl
      rw [hw b] at this
      exact lt_irrefl _ this
  · push Not at hb
    exact ⟨μ₀, .refl, hμ₀, hb⟩

end PriorityOrdersThatForceStableMatching
