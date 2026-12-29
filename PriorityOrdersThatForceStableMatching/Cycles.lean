/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PriorityOrdersThatForceStableMatching.Runs

/-!
# Six concrete cycles

For each market: the rankings, the acceptable pairs, the priority list, the order types and the run from the
empty matching up to its first repetition. The kernel checks that the priority list has these order types
and that every step of the run is a step of the dynamics. The market `three` is the first of the
certificates for three men and three women. The markets `exA` to `exE` are the five examples of
`concrete_cycles`, in this order.
-/

@[expose] public section

namespace PriorityOrdersThatForceStableMatching

/-! ### No refusals, `3 × 3`, words `012, 012, 021` -/

/-- The market. -/
def threeMarket : Market 3 3 where
  men_pos := by decide
  women_pos := by decide
  mrank := ![⟨![0, 2, 1], ![0, 2, 1], by decide, by decide⟩,
    ⟨![1, 2, 0], ![2, 0, 1], by decide, by decide⟩,
    ⟨![0, 1, 2], ![0, 1, 2], by decide, by decide⟩]
  wrank := ![⟨![1, 0, 2], ![1, 0, 2], by decide, by decide⟩,
    ⟨![0, 2, 1], ![0, 2, 1], by decide, by decide⟩,
    ⟨![1, 2, 0], ![2, 0, 1], by decide, by decide⟩]
  ok := fun _ _ => True

/-- The priority list. -/
def threeOrder : Priority 3 3 where
  toFun x := (![![4, 8, 5], ![3, 7, 1], ![0, 6, 2]] :
    Fin 3 → Fin 3 → Fin (3 * 3)) x.1 x.2
  invFun := ![(2, 0), (1, 2), (2, 2), (1, 0), (0, 0), (0, 2), (2, 1), (1, 1), (0, 1)]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

/-- The order types. -/
def threeTypes : Fin 3 → Equiv.Perm (Fin 3) :=
  ![⟨![0, 1, 2], ![0, 1, 2], by decide, by decide⟩,
    ⟨![0, 1, 2], ![0, 1, 2], by decide, by decide⟩,
    ⟨![0, 2, 1], ![0, 2, 1], by decide, by decide⟩]

/-- The run from the empty matching, up to the first repetition. -/
def threeRun (n : ℕ) : Fin 3 → Option (Fin 3) :=
  [![none, none, none],
    ![none, none, some 0],
    ![none, some 2, some 0],
    ![some 0, some 2, none],
    ![some 0, none, some 2],
    ![none, some 0, some 2],
    ![none, some 0, some 1],
    ![none, some 2, some 1],
    ![none, some 2, some 0]].getD n fun _ => none

instance : ∀ m w, Decidable (threeMarket.ok m w) := fun _ _ => inferInstanceAs (Decidable True)

theorem three_hasType : HasType threeMarket threeOrder threeTypes := by
  have h : ∀ m i j, i < j → threeOrder (m, (threeMarket.mrank m).symm (threeTypes m i)) <
      threeOrder (m, (threeMarket.mrank m).symm (threeTypes m j)) := by decide +kernel
  exact fun m i j hij => h m i j hij

theorem three_entersCycle : EntersCycle threeMarket threeOrder (fun _ => none) 6 :=
  entersCycle_of_table threeRun 2 6 (by decide +kernel) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

/-! ### No refusals, `3 × 4`, words `0123, 0123, 1302` -/

/-- The market. -/
def exAMarket : Market 3 4 where
  men_pos := by decide
  women_pos := by decide
  mrank := ![⟨![1, 0, 2, 3], ![1, 0, 2, 3], by decide, by decide⟩,
    ⟨![2, 1, 0, 3], ![2, 1, 0, 3], by decide, by decide⟩,
    ⟨![0, 1, 3, 2], ![0, 1, 3, 2], by decide, by decide⟩]
  wrank := ![⟨![0, 1, 2], ![0, 1, 2], by decide, by decide⟩,
    ⟨![1, 0, 2], ![1, 0, 2], by decide, by decide⟩,
    ⟨![1, 2, 0], ![2, 0, 1], by decide, by decide⟩,
    ⟨![2, 1, 0], ![2, 1, 0], by decide, by decide⟩]
  ok := fun _ _ => True

/-- The priority list. -/
def exAOrder : Priority 3 4 where
  toFun x := (![![6, 5, 7, 8], ![2, 1, 0, 3], ![10, 4, 9, 11]] :
    Fin 3 → Fin 4 → Fin (3 * 4)) x.1 x.2
  invFun := ![(1, 2), (1, 1), (1, 0), (1, 3), (2, 1), (0, 1), (0, 0), (0, 2), (0, 3), (2, 2), (2, 0), (2, 3)]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

/-- The order types. -/
def exATypes : Fin 3 → Equiv.Perm (Fin 4) :=
  ![⟨![0, 1, 2, 3], ![0, 1, 2, 3], by decide, by decide⟩,
    ⟨![0, 1, 2, 3], ![0, 1, 2, 3], by decide, by decide⟩,
    ⟨![1, 3, 0, 2], ![2, 0, 3, 1], by decide, by decide⟩]

/-- The run from the empty matching, up to the first repetition. -/
def exARun (n : ℕ) : Fin 3 → Option (Fin 4) :=
  [![none, none, none],
    ![none, some 2, none],
    ![none, some 2, some 1],
    ![some 1, some 2, none],
    ![some 1, none, some 2],
    ![none, some 1, some 2],
    ![some 0, some 1, some 2],
    ![some 0, some 1, some 3],
    ![some 0, some 2, some 3],
    ![some 0, some 2, some 1],
    ![some 1, some 2, none]].getD n fun _ => none

instance : ∀ m w, Decidable (exAMarket.ok m w) := fun _ _ => inferInstanceAs (Decidable True)

theorem exA_hasType : HasType exAMarket exAOrder exATypes := by
  have h : ∀ m i j, i < j → exAOrder (m, (exAMarket.mrank m).symm (exATypes m i)) <
      exAOrder (m, (exAMarket.mrank m).symm (exATypes m j)) := by decide +kernel
  exact fun m i j hij => h m i j hij

theorem exA_entersCycle : EntersCycle exAMarket exAOrder (fun _ => none) 7 :=
  entersCycle_of_table exARun 3 7 (by decide +kernel) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

/-! ### No refusals, `4 × 4`, words `1023, 0123, 0123, 0123` -/

/-- The market. -/
def exBMarket : Market 4 4 where
  men_pos := by decide
  women_pos := by decide
  mrank := ![⟨![3, 2, 1, 0], ![3, 2, 1, 0], by decide, by decide⟩,
    ⟨![0, 1, 3, 2], ![0, 1, 3, 2], by decide, by decide⟩,
    ⟨![2, 0, 1, 3], ![1, 2, 0, 3], by decide, by decide⟩,
    ⟨![0, 2, 3, 1], ![0, 3, 1, 2], by decide, by decide⟩]
  wrank := ![⟨![0, 3, 1, 2], ![0, 2, 3, 1], by decide, by decide⟩,
    ⟨![1, 2, 3, 0], ![3, 0, 1, 2], by decide, by decide⟩,
    ⟨![2, 0, 3, 1], ![1, 3, 0, 2], by decide, by decide⟩,
    ⟨![2, 1, 0, 3], ![2, 1, 0, 3], by decide, by decide⟩]
  ok := fun _ _ => True

/-- The priority list. -/
def exBOrder : Priority 4 4 where
  toFun x := (![![13, 12, 10, 11], ![1, 3, 14, 4], ![9, 0, 7, 15], ![2, 6, 8, 5]] :
    Fin 4 → Fin 4 → Fin (4 * 4)) x.1 x.2
  invFun := ![(2, 1), (1, 0), (3, 0), (1, 1), (1, 3), (3, 3), (3, 1), (2, 2), (3, 2), (2, 0), (0, 2), (0, 3), (0, 1), (0, 0), (1, 2), (2, 3)]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

/-- The order types. -/
def exBTypes : Fin 4 → Equiv.Perm (Fin 4) :=
  ![⟨![1, 0, 2, 3], ![1, 0, 2, 3], by decide, by decide⟩,
    ⟨![0, 1, 2, 3], ![0, 1, 2, 3], by decide, by decide⟩,
    ⟨![0, 1, 2, 3], ![0, 1, 2, 3], by decide, by decide⟩,
    ⟨![0, 1, 2, 3], ![0, 1, 2, 3], by decide, by decide⟩]

/-- The run from the empty matching, up to the first repetition. -/
def exBRun (n : ℕ) : Fin 4 → Option (Fin 4) :=
  [![none, none, none, none],
    ![none, none, some 1, none],
    ![none, some 0, some 1, none],
    ![none, none, some 1, some 0],
    ![none, some 1, none, some 0],
    ![none, some 1, some 2, some 0],
    ![some 2, some 1, none, some 0],
    ![some 2, some 1, some 0, none],
    ![some 2, some 1, some 0, some 3],
    ![some 3, some 1, some 0, none],
    ![some 3, none, some 0, some 1],
    ![none, some 3, some 0, some 1],
    ![none, some 3, some 2, some 1],
    ![none, some 0, some 2, some 1],
    ![none, none, some 2, some 0],
    ![none, none, some 1, some 0]].getD n fun _ => none

instance : ∀ m w, Decidable (exBMarket.ok m w) := fun _ _ => inferInstanceAs (Decidable True)

theorem exB_hasType : HasType exBMarket exBOrder exBTypes := by
  have h : ∀ m i j, i < j → exBOrder (m, (exBMarket.mrank m).symm (exBTypes m i)) <
      exBOrder (m, (exBMarket.mrank m).symm (exBTypes m j)) := by decide +kernel
  exact fun m i j hij => h m i j hij

theorem exB_entersCycle : EntersCycle exBMarket exBOrder (fun _ => none) 12 :=
  entersCycle_of_table exBRun 3 12 (by decide +kernel) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

/-! ### No refusals, `4 × 5`, words `01324, 01234, 01234, 01234` -/

/-- The market. -/
def exCMarket : Market 4 5 where
  men_pos := by decide
  women_pos := by decide
  mrank := ![⟨![0, 2, 3, 1, 4], ![0, 3, 1, 2, 4], by decide, by decide⟩,
    ⟨![3, 1, 2, 0, 4], ![3, 1, 2, 0, 4], by decide, by decide⟩,
    ⟨![0, 2, 1, 3, 4], ![0, 2, 1, 3, 4], by decide, by decide⟩,
    ⟨![1, 2, 0, 3, 4], ![2, 0, 1, 3, 4], by decide, by decide⟩]
  wrank := ![⟨![3, 2, 1, 0], ![3, 2, 1, 0], by decide, by decide⟩,
    ⟨![1, 3, 0, 2], ![2, 0, 3, 1], by decide, by decide⟩,
    ⟨![0, 3, 1, 2], ![0, 2, 3, 1], by decide, by decide⟩,
    ⟨![3, 0, 1, 2], ![1, 2, 3, 0], by decide, by decide⟩,
    ⟨![1, 3, 2, 0], ![3, 0, 2, 1], by decide, by decide⟩]
  ok := fun _ _ => True

/-- The priority list. -/
def exCOrder : Priority 4 5 where
  toFun x := (![![4, 11, 7, 6, 18], ![3, 1, 2, 0, 16], ![9, 13, 10, 14, 19], ![8, 12, 5, 15, 17]] :
    Fin 4 → Fin 5 → Fin (4 * 5)) x.1 x.2
  invFun := ![(1, 3), (1, 1), (1, 2), (1, 0), (0, 0), (3, 2), (0, 3), (0, 2), (3, 0), (2, 0), (2, 2), (0, 1), (3, 1), (2, 1), (2, 3), (3, 3), (1, 4), (3, 4), (0, 4), (2, 4)]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

/-- The order types. -/
def exCTypes : Fin 4 → Equiv.Perm (Fin 5) :=
  ![⟨![0, 1, 3, 2, 4], ![0, 1, 3, 2, 4], by decide, by decide⟩,
    ⟨![0, 1, 2, 3, 4], ![0, 1, 2, 3, 4], by decide, by decide⟩,
    ⟨![0, 1, 2, 3, 4], ![0, 1, 2, 3, 4], by decide, by decide⟩,
    ⟨![0, 1, 2, 3, 4], ![0, 1, 2, 3, 4], by decide, by decide⟩]

/-- The run from the empty matching, up to the first repetition. -/
def exCRun (n : ℕ) : Fin 4 → Option (Fin 5) :=
  [![none, none, none, none],
    ![none, some 3, none, none],
    ![some 0, some 3, none, none],
    ![some 0, some 3, none, some 2],
    ![none, some 3, some 0, some 2],
    ![some 2, some 3, some 0, none],
    ![some 2, some 3, none, some 0],
    ![some 1, some 3, none, some 0],
    ![some 1, some 3, none, some 2],
    ![some 0, some 3, none, some 2]].getD n fun _ => none

instance : ∀ m w, Decidable (exCMarket.ok m w) := fun _ _ => inferInstanceAs (Decidable True)

theorem exC_hasType : HasType exCMarket exCOrder exCTypes := by
  have h : ∀ m i j, i < j → exCOrder (m, (exCMarket.mrank m).symm (exCTypes m i)) <
      exCOrder (m, (exCMarket.mrank m).symm (exCTypes m j)) := by decide +kernel
  exact fun m i j hij => h m i j hij

theorem exC_entersCycle : EntersCycle exCMarket exCOrder (fun _ => none) 6 :=
  entersCycle_of_table exCRun 3 6 (by decide +kernel) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

/-! ### With refusals, `3 × 4`, words `0123, 0123, 0132` -/

/-- The market. -/
def exDMarket : Market 3 4 where
  men_pos := by decide
  women_pos := by decide
  mrank := ![⟨![0, 2, 1, 3], ![0, 2, 1, 3], by decide, by decide⟩,
    ⟨![1, 2, 0, 3], ![2, 0, 1, 3], by decide, by decide⟩,
    ⟨![0, 2, 3, 1], ![0, 3, 1, 2], by decide, by decide⟩]
  wrank := ![⟨![1, 0, 2], ![1, 0, 2], by decide, by decide⟩,
    ⟨![0, 2, 1], ![0, 2, 1], by decide, by decide⟩,
    ⟨![1, 2, 0], ![2, 0, 1], by decide, by decide⟩,
    ⟨![0, 1, 2], ![0, 1, 2], by decide, by decide⟩]
  ok := fun _ w => w ≠ 3

/-- The priority list. -/
def exDOrder : Priority 3 4 where
  toFun x := (![![5, 10, 6, 11], ![4, 8, 2, 9], ![0, 7, 3, 1]] :
    Fin 3 → Fin 4 → Fin (3 * 4)) x.1 x.2
  invFun := ![(2, 0), (2, 3), (1, 2), (2, 2), (1, 0), (0, 0), (0, 2), (2, 1), (1, 1), (1, 3), (0, 1), (0, 3)]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

/-- The order types. -/
def exDTypes : Fin 3 → Equiv.Perm (Fin 4) :=
  ![⟨![0, 1, 2, 3], ![0, 1, 2, 3], by decide, by decide⟩,
    ⟨![0, 1, 2, 3], ![0, 1, 2, 3], by decide, by decide⟩,
    ⟨![0, 1, 3, 2], ![0, 1, 3, 2], by decide, by decide⟩]

/-- The run from the empty matching, up to the first repetition. -/
def exDRun (n : ℕ) : Fin 3 → Option (Fin 4) :=
  [![none, none, none],
    ![none, none, some 0],
    ![none, some 2, some 0],
    ![some 0, some 2, none],
    ![some 0, none, some 2],
    ![none, some 0, some 2],
    ![none, some 0, some 1],
    ![none, some 2, some 1],
    ![none, some 2, some 0]].getD n fun _ => none

instance : ∀ m w, Decidable (exDMarket.ok m w) := fun m w => inferInstanceAs (Decidable ((fun _ w => w ≠ 3) m w))

theorem exD_hasType : HasType exDMarket exDOrder exDTypes := by
  have h : ∀ m i j, i < j → exDOrder (m, (exDMarket.mrank m).symm (exDTypes m i)) <
      exDOrder (m, (exDMarket.mrank m).symm (exDTypes m j)) := by decide +kernel
  exact fun m i j hij => h m i j hij

theorem exD_entersCycle : EntersCycle exDMarket exDOrder (fun _ => none) 6 :=
  entersCycle_of_table exDRun 2 6 (by decide +kernel) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

/-! ### Short lists, `4 × 4`, short types `012, 10, 10, 10` -/

/-- The market. -/
def exEMarket : Market 4 4 where
  men_pos := by decide
  women_pos := by decide
  mrank := ![⟨![3, 1, 0, 2], ![2, 1, 3, 0], by decide, by decide⟩,
    ⟨![2, 1, 3, 0], ![3, 1, 0, 2], by decide, by decide⟩,
    ⟨![0, 2, 1, 3], ![0, 2, 1, 3], by decide, by decide⟩,
    ⟨![1, 0, 2, 3], ![1, 0, 2, 3], by decide, by decide⟩]
  wrank := ![⟨![1, 2, 3, 0], ![3, 0, 1, 2], by decide, by decide⟩,
    ⟨![3, 0, 1, 2], ![1, 2, 3, 0], by decide, by decide⟩,
    ⟨![1, 2, 0, 3], ![2, 0, 1, 3], by decide, by decide⟩,
    ⟨![0, 1, 2, 3], ![0, 1, 2, 3], by decide, by decide⟩]
  ok := fun m w => w ∈ (![[2, 1, 3], [3, 1], [0, 2], [1, 0]] : Fin 4 → List (Fin 4)) m

/-- The priority list. -/
def exEOrder : Priority 4 4 where
  toFun x := (![![4, 2, 1, 3], ![10, 0, 11, 9], ![6, 7, 5, 8], ![12, 13, 14, 15]] :
    Fin 4 → Fin 4 → Fin (4 * 4)) x.1 x.2
  invFun := ![(1, 1), (0, 2), (0, 1), (0, 3), (0, 0), (2, 2), (2, 0), (2, 1), (2, 3), (1, 3), (1, 0), (1, 2), (3, 0), (3, 1), (3, 2), (3, 3)]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

/-- The order types. -/
def exETypes : Fin 4 → Equiv.Perm (Fin 4) :=
  ![⟨![0, 1, 2, 3], ![0, 1, 2, 3], by decide, by decide⟩,
    ⟨![1, 0, 2, 3], ![1, 0, 2, 3], by decide, by decide⟩,
    ⟨![1, 0, 2, 3], ![1, 0, 2, 3], by decide, by decide⟩,
    ⟨![1, 0, 2, 3], ![1, 0, 2, 3], by decide, by decide⟩]

/-- The run from the empty matching, up to the first repetition. -/
def exERun (n : ℕ) : Fin 4 → Option (Fin 4) :=
  [![none, none, none, none],
    ![none, some 1, none, none],
    ![some 2, some 1, none, none],
    ![none, some 1, some 2, none],
    ![some 3, some 1, some 2, none],
    ![some 3, some 1, some 0, none],
    ![some 2, some 1, some 0, none],
    ![some 2, some 3, some 0, none],
    ![some 2, some 3, none, some 0],
    ![none, some 3, some 2, some 0],
    ![some 1, some 3, some 2, some 0],
    ![none, some 3, some 2, some 1],
    ![some 3, none, some 2, some 1],
    ![some 3, some 1, some 2, none]].getD n fun _ => none

instance : ∀ m w, Decidable (exEMarket.ok m w) := fun m w => inferInstanceAs (Decidable ((fun m w => w ∈ (![[2, 1, 3], [3, 1], [0, 2], [1, 0]] : Fin 4 → List (Fin 4)) m) m w))

theorem exE_hasType : HasType exEMarket exEOrder exETypes := by
  have h : ∀ m i j, i < j → exEOrder (m, (exEMarket.mrank m).symm (exETypes m i)) <
      exEOrder (m, (exEMarket.mrank m).symm (exETypes m j)) := by decide +kernel
  exact fun m i j hij => h m i j hij

theorem exE_entersCycle : EntersCycle exEMarket exEOrder (fun _ => none) 9 :=
  entersCycle_of_table exERun 4 9 (by decide +kernel) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

end PriorityOrdersThatForceStableMatching
