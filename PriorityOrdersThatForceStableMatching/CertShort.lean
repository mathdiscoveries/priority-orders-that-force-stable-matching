/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PriorityOrdersThatForceStableMatching.Certificates
public import Mathlib.Tactic.FinCases

/-!
# Certificates for short lists

The six markets of Lemma 23 of the written proof. In each of them one man has three acceptable women, and the
word on them is one of the six words of length `3`; every other man has two acceptable women, and his short
type is `10`. The run from the empty matching does not settle. `short_market` collects the six cases.
-/

@[expose] public section

namespace PriorityOrdersThatForceStableMatching

/-- The market with the given rankings in which the acceptable women of the man `m` are those in `lists m`. -/
def listMarket {p q : ℕ} [NeZero p] [NeZero q] (mr : Fin p → Equiv.Perm (Fin q)) (wr : Fin q → Equiv.Perm (Fin p))
    (lists : Fin p → List (Fin q)) : Market p q :=
  ⟨mr, wr, fun m w => w ∈ lists m, Nat.pos_of_ne_zero (NeZero.ne p), Nat.pos_of_ne_zero (NeZero.ne q)⟩

instance {p q : ℕ} [NeZero p] [NeZero q] (mr : Fin p → Equiv.Perm (Fin q)) (wr : Fin q → Equiv.Perm (Fin p))
    (lists : Fin p → List (Fin q)) (m : Fin p) (w : Fin q) :
    Decidable ((listMarket mr wr lists).ok m w) := inferInstanceAs (Decidable (w ∈ lists m))

theorem hasWord_of_table {p q L : ℕ} {M : Market p q} {P : Priority p q} {m : Fin p}
    {s : Equiv.Perm (Fin L)} (f : Fin L → Fin q) (hf : ∀ a b, f a = f b → a = b)
    (hok : ∀ w, M.ok m w ↔ ∃ a, f a = w) (hP : ∀ a b, a < b → P (m, f a) < P (m, f b))
    (hs : ∀ a b, s a < s b ↔ M.mrank m (f a) < M.mrank m (f b)) : HasWord M P m ⟨L, s⟩ :=
  ⟨⟨f, fun a b h => hf a b h⟩, hok, fun a b h => hP a b h, hs⟩

/-- The word `10`. -/
def word10 : Equiv.Perm (Fin 2) := ⟨![1, 0], ![1, 0], by decide, by decide⟩

theorem hasWord_of_table_succ {p q L : ℕ} {M : Market (p + 1) q} {P : Priority (p + 1) q}
    {s : Equiv.Perm (Fin L)} (f : Fin p → Fin L → Fin q) (hf : ∀ g a b, f g a = f g b → a = b)
    (hok : ∀ g w, M.ok (Fin.succ g) w ↔ ∃ a, f g a = w)
    (hP : ∀ g a b, a < b → P (Fin.succ g, f g a) < P (Fin.succ g, f g b))
    (hs : ∀ g a b, s a < s b ↔ M.mrank (Fin.succ g) (f g a) < M.mrank (Fin.succ g) (f g b)) (g : Fin p) :
    HasWord M P g.succ ⟨L, s⟩ :=
  hasWord_of_table (f g) (hf g) (hok g) (hP g) (hs g)

/-- The statement of Lemma 23 for the word `w`. -/
def ShortMarket (w : Equiv.Perm (Fin 3)) : Prop :=
  ∃ (p q : ℕ) (M : Market (p + 1) q) (P : Priority (p + 1) q), (¬ Settles M P fun _ => none) ∧
    HasWord M P 0 ⟨3, w⟩ ∧ ∀ g : Fin p, HasWord M P g.succ ⟨2, word10⟩

/-- The row for the word `021`. -/
theorem short_1 : ShortMarket (word3 1) :=
  ⟨2, 3, listMarket ![word3 1, word3 2, word3 2] ![word3 3, word3 0, word3 2] ![[0, 2, 1], [1, 0], [1,
    0]],
    ⟨fun x => (![![1, 2, 5], ![3, 6, 7], ![0, 4, 8]] : Fin 3 → Fin 3 → Fin (3 * 3)) x.1 x.2,
      ![(2, 0), (0, 0), (0, 1), (1, 0), (2, 1), (0, 2), (1, 1), (1, 2), (2, 2)],
      by decide +kernel, by decide +kernel⟩,
    not_settles_of_table
      (fun n => [![none, none, none], ![none, none, some 0], ![some 1, none, some 0], ![some 2, none, some 0],
        ![some 2, none, some 1], ![some 0, none, some 1], ![some 0, some 1, none], ![none, some 1, some 0],
        ![some 1, none, some 0]].getD n fun _ => none)
      2 6 (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    hasWord_of_table ![0, 1, 2] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel),
    hasWord_of_table_succ (![![0, 1], ![0, 1]] : Fin 2 → Fin 2 → Fin 3)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

/-- The row for the word `201`. -/
theorem short_4 : ShortMarket (word3 4) :=
  ⟨2, 3, listMarket ![word3 2, word3 5, word3 4] ![word3 0, word3 4, word3 0] ![[1, 0, 2], [2, 1], [1,
    2]],
    ⟨fun x => (![![5, 4, 0], ![7, 1, 2], ![8, 6, 3]] : Fin 3 → Fin 3 → Fin (3 * 3)) x.1 x.2,
      ![(0, 2), (1, 1), (1, 2), (2, 2), (0, 1), (0, 0), (2, 1), (1, 0), (2, 0)],
      by decide +kernel, by decide +kernel⟩,
    not_settles_of_table
      (fun n => [![none, none, none], ![some 2, none, none], ![some 2, some 1, none], ![some 0, some 1, none],
        ![some 0, some 2, none], ![some 1, some 2, none], ![none, some 2, some 1], ![some 2, none, some 1],
        ![some 2, some 1, none]].getD n fun _ => none)
      2 6 (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    hasWord_of_table ![2, 1, 0] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel),
    hasWord_of_table_succ (![![1, 2], ![2, 1]] : Fin 2 → Fin 2 → Fin 3)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

/-- The row for the word `210`. -/
theorem short_5 : ShortMarket (word3 5) :=
  ⟨2, 3, listMarket ![word3 4, word3 5, word3 0] ![word3 1, word3 5, word3 2] ![[1, 2, 0], [2, 1], [0,
    1]],
    ⟨fun x => (![![0, 3, 2], ![7, 5, 6], ![4, 1, 8]] : Fin 3 → Fin 3 → Fin (3 * 3)) x.1 x.2,
      ![(0, 0), (2, 1), (0, 2), (0, 1), (2, 0), (1, 1), (1, 2), (1, 0), (2, 2)],
      by decide +kernel, by decide +kernel⟩,
    not_settles_of_table
      (fun n => [![none, none, none], ![some 0, none, none], ![some 0, none, some 1], ![some 2, none, some 1],
        ![some 2, none, some 0], ![some 1, none, some 0], ![none, some 1, some 0], ![some 0, some 1, none],
        ![some 0, none, some 1]].getD n fun _ => none)
      2 6 (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    hasWord_of_table ![0, 2, 1] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel),
    hasWord_of_table_succ (![![1, 2], ![1, 0]] : Fin 2 → Fin 2 → Fin 3)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

/-- The row for the word `120`. -/
theorem short_3 : ShortMarket (word3 3) :=
  ⟨2, 3, listMarket ![word3 5, word3 0, word3 4] ![word3 0, word3 4, word3 3] ![[2, 1, 0], [0, 1], [1,
    2]],
    ⟨fun x => (![![2, 1, 4], ![3, 0, 7], ![8, 6, 5]] : Fin 3 → Fin 3 → Fin (3 * 3)) x.1 x.2,
      ![(1, 1), (0, 1), (0, 0), (1, 0), (0, 2), (2, 2), (2, 1), (1, 2), (2, 0)],
      by decide +kernel, by decide +kernel⟩,
    not_settles_of_table
      (fun n => [![none, none, none], ![none, some 1, none], ![some 0, some 1, none], ![some 2, some 1, none],
        ![some 2, some 0, none], ![none, some 0, some 2], ![some 1, some 0, some 2],
        ![none, some 0, some 1], ![some 0, none, some 1], ![some 0, some 1, none]].getD n fun _ => none)
      2 7 (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    hasWord_of_table ![1, 0, 2] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel),
    hasWord_of_table_succ (![![1, 0], ![2, 1]] : Fin 2 → Fin 2 → Fin 3)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

/-- The row for the word `102`. -/
theorem short_2 : ShortMarket (word3 2) :=
  ⟨3, 4, listMarket ![⟨![1, 0, 2, 3], ![1, 0, 2, 3], by decide, by decide⟩, ⟨![2, 3, 0, 1], ![2, 3, 0, 1],
    by decide, by decide⟩, ⟨![1, 2, 0, 3], ![2, 0, 1, 3], by decide, by decide⟩, ⟨![2, 1, 3, 0],
    ![3, 1, 0, 2], by decide, by decide⟩] ![⟨![3, 0, 2, 1], ![1, 3, 2, 0], by decide, by decide⟩,
    ⟨![3, 2, 0, 1], ![2, 3, 1, 0], by decide, by decide⟩, ⟨![1, 2, 3, 0], ![3, 0, 1, 2], by decide, by
    decide⟩, ⟨![2, 0, 3, 1], ![1, 3, 0, 2], by decide, by decide⟩] ![[1, 0, 2], [2, 3], [2, 0], [3, 1]],
    ⟨fun x => (![![1, 2, 3, 9], ![10, 11, 8, 7], ![4, 12, 5, 13], ![14, 0, 15, 6]] : Fin 4 → Fin 4 → Fin
      (4 * 4)) x.1 x.2,
      ![(3, 1), (0, 0), (0, 1), (0, 2), (2, 0), (2, 2), (3, 3), (1, 3), (1, 2), (0, 3), (1, 0), (1, 1), (2, 1), (2, 3), (3, 0), (3, 2)],
      by decide +kernel, by decide +kernel⟩,
    not_settles_of_table
      (fun n => [![none, none, none, none], ![none, none, none, some 1], ![some 0, none, none, some 1],
        ![none, none, some 0, some 1], ![some 2, none, some 0, some 1], ![some 2, none, some 0, some 3],
        ![some 1, none, some 0, some 3], ![some 1, none, some 2, some 3], ![some 1, some 3, some 2, none],
        ![none, some 3, some 2, some 1], ![some 0, some 3, some 2, some 1], ![some 0, some 2, none, some 1],
        ![none, some 2, some 0, some 1], ![some 2, none, some 0, some 1]].getD n fun _ => none)
      4 9 (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    hasWord_of_table ![0, 1, 2] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel),
    hasWord_of_table_succ (![![3, 2], ![0, 2], ![1, 3]] : Fin 3 → Fin 2 → Fin 4)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

/-- The row for the word `012`. -/
theorem short_0 : ShortMarket (word3 0) :=
  ⟨3, 4, listMarket ![⟨![3, 1, 0, 2], ![2, 1, 3, 0], by decide, by decide⟩, ⟨![2, 1, 3, 0], ![3, 1, 0, 2],
    by decide, by decide⟩, ⟨![0, 2, 1, 3], ![0, 2, 1, 3], by decide, by decide⟩, ⟨![1, 0, 2, 3],
    ![1, 0, 2, 3], by decide, by decide⟩] ![⟨![1, 2, 3, 0], ![3, 0, 1, 2], by decide, by decide⟩,
    ⟨![3, 0, 1, 2], ![1, 2, 3, 0], by decide, by decide⟩, ⟨![1, 2, 0, 3], ![2, 0, 1, 3], by decide, by
    decide⟩, ⟨![0, 1, 2, 3], ![0, 1, 2, 3], by decide, by decide⟩] ![[2, 1, 3], [3, 1], [0, 2], [1, 0]],
    ⟨fun x => (![![9, 2, 1, 3], ![10, 0, 11, 6], ![5, 12, 4, 13], ![7, 8, 14, 15]] : Fin 4 → Fin 4 → Fin
      (4 * 4)) x.1 x.2,
      ![(1, 1), (0, 2), (0, 1), (0, 3), (2, 2), (2, 0), (1, 3), (3, 0), (3, 1), (0, 0), (1, 0), (1, 2), (2, 1), (2, 3), (3, 2), (3, 3)],
      by decide +kernel, by decide +kernel⟩,
    not_settles_of_table
      (fun n => [![none, none, none, none], ![none, some 1, none, none], ![some 2, some 1, none, none],
        ![none, some 1, some 2, none], ![some 3, some 1, some 2, none], ![some 3, some 1, some 0, none],
        ![some 2, some 1, some 0, none], ![some 2, some 3, some 0, none], ![some 2, some 3, none, some 0],
        ![none, some 3, some 2, some 0], ![some 1, some 3, some 2, some 0], ![none, some 3, some 2, some 1],
        ![some 3, none, some 2, some 1], ![some 3, some 1, some 2, none]].getD n fun _ => none)
      4 9 (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
    hasWord_of_table ![2, 1, 3] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel),
    hasWord_of_table_succ (![![1, 3], ![2, 0], ![0, 1]] : Fin 3 → Fin 2 → Fin 4)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

theorem short_market (w : Equiv.Perm (Fin 3)) : ShortMarket w := by
  obtain ⟨k, rfl⟩ := word3_surjective w
  fin_cases k
  exacts [short_0, short_1, short_2, short_3, short_4, short_5]

end PriorityOrdersThatForceStableMatching
