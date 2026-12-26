/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PriorityOrdersThatForceStableMatching.Certificates

/-!
# Certificates for four women

`cert34` gives the four markets of Lemma 20 of the written proof, with three men, and `cert44` the six markets of
Lemma 21, with four men.
-/

@[expose] public section

namespace PriorityOrdersThatForceStableMatching

theorem cert34_00 :
    ¬ SettlesFromEmpty Complete ![⟨![0, 1, 2, 3], ![0, 1, 2, 3], by decide, by decide⟩, ⟨![0, 1, 2, 3],
      ![0, 1, 2, 3], by decide, by decide⟩, ⟨![1, 3, 0, 2], ![2, 0, 3, 1], by decide, by decide⟩] :=
  not_settlesFromEmpty_of_table
    ![⟨![1, 0, 2, 3], ![1, 0, 2, 3], by decide, by decide⟩, ⟨![2, 1, 0, 3], ![2, 1, 0, 3], by decide, by
      decide⟩, ⟨![0, 1, 3, 2], ![0, 1, 3, 2], by decide, by decide⟩]
    ![word3 0, word3 2, word3 3, word3 5]
    ⟨fun x => (![![6, 5, 7, 8], ![2, 1, 0, 3], ![10, 4, 9, 11]] : Fin 3 → Fin 4 → Fin (3 * 4)) x.1 x.2,
      ![(1, 2), (1, 1), (1, 0), (1, 3), (2, 1), (0, 1), (0, 0), (0, 2), (0, 3), (2, 2), (2, 0), (2, 3)],
      by decide +kernel, by decide +kernel⟩
    (fun n => [![none, none, none], ![none, some 2, none], ![none, some 2, some 1], ![some 1, some 2, none],
      ![some 1, none, some 2], ![none, some 1, some 2], ![some 0, some 1, some 2],
      ![some 0, some 1, some 3], ![some 0, some 2, some 3], ![some 0, some 2, some 1],
      ![some 1, some 2, none]].getD n fun _ => none)
    3 7 (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem cert34_01 :
    ¬ SettlesFromEmpty Complete ![⟨![0, 1, 2, 3], ![0, 1, 2, 3], by decide, by decide⟩, ⟨![0, 1, 3, 2],
      ![0, 1, 3, 2], by decide, by decide⟩, ⟨![1, 3, 0, 2], ![2, 0, 3, 1], by decide, by decide⟩] :=
  not_settlesFromEmpty_of_table
    ![⟨![1, 0, 2, 3], ![1, 0, 2, 3], by decide, by decide⟩, ⟨![3, 1, 0, 2], ![2, 1, 3, 0], by decide, by
      decide⟩, ⟨![0, 1, 3, 2], ![0, 1, 3, 2], by decide, by decide⟩]
    ![word3 0, word3 2, word3 3, word3 5]
    ⟨fun x => (![![6, 5, 7, 8], ![2, 1, 0, 3], ![10, 4, 9, 11]] : Fin 3 → Fin 4 → Fin (3 * 4)) x.1 x.2,
      ![(1, 2), (1, 1), (1, 0), (1, 3), (2, 1), (0, 1), (0, 0), (0, 2), (0, 3), (2, 2), (2, 0), (2, 3)],
      by decide +kernel, by decide +kernel⟩
    (fun n => [![none, none, none], ![none, some 2, none], ![none, some 2, some 1], ![some 1, some 2, none],
      ![some 1, none, some 2], ![none, some 1, some 2], ![some 0, some 1, some 2],
      ![some 0, some 1, some 3], ![some 0, some 2, some 3], ![some 0, some 2, some 1],
      ![some 1, some 2, none]].getD n fun _ => none)
    3 7 (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem cert34_10 :
    ¬ SettlesFromEmpty Complete ![⟨![0, 1, 3, 2], ![0, 1, 3, 2], by decide, by decide⟩, ⟨![0, 1, 2, 3],
      ![0, 1, 2, 3], by decide, by decide⟩, ⟨![1, 3, 0, 2], ![2, 0, 3, 1], by decide, by decide⟩] :=
  not_settlesFromEmpty_of_table
    ![⟨![1, 0, 3, 2], ![1, 0, 3, 2], by decide, by decide⟩, ⟨![2, 1, 0, 3], ![2, 1, 0, 3], by decide, by
      decide⟩, ⟨![0, 1, 3, 2], ![0, 1, 3, 2], by decide, by decide⟩]
    ![word3 0, word3 2, word3 3, word3 5]
    ⟨fun x => (![![6, 5, 7, 8], ![2, 1, 0, 3], ![10, 4, 9, 11]] : Fin 3 → Fin 4 → Fin (3 * 4)) x.1 x.2,
      ![(1, 2), (1, 1), (1, 0), (1, 3), (2, 1), (0, 1), (0, 0), (0, 2), (0, 3), (2, 2), (2, 0), (2, 3)],
      by decide +kernel, by decide +kernel⟩
    (fun n => [![none, none, none], ![none, some 2, none], ![none, some 2, some 1], ![some 1, some 2, none],
      ![some 1, none, some 2], ![none, some 1, some 2], ![some 0, some 1, some 2],
      ![some 0, some 1, some 3], ![some 0, some 2, some 3], ![some 0, some 2, some 1],
      ![some 1, some 2, none]].getD n fun _ => none)
    3 7 (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem cert34_11 :
    ¬ SettlesFromEmpty Complete ![⟨![0, 1, 3, 2], ![0, 1, 3, 2], by decide, by decide⟩, ⟨![0, 1, 3, 2],
      ![0, 1, 3, 2], by decide, by decide⟩, ⟨![1, 3, 0, 2], ![2, 0, 3, 1], by decide, by decide⟩] :=
  not_settlesFromEmpty_of_table
    ![⟨![1, 0, 3, 2], ![1, 0, 3, 2], by decide, by decide⟩, ⟨![3, 1, 0, 2], ![2, 1, 3, 0], by decide, by
      decide⟩, ⟨![0, 1, 3, 2], ![0, 1, 3, 2], by decide, by decide⟩]
    ![word3 0, word3 2, word3 3, word3 5]
    ⟨fun x => (![![6, 5, 7, 8], ![2, 1, 0, 3], ![10, 4, 9, 11]] : Fin 3 → Fin 4 → Fin (3 * 4)) x.1 x.2,
      ![(1, 2), (1, 1), (1, 0), (1, 3), (2, 1), (0, 1), (0, 0), (0, 2), (0, 3), (2, 2), (2, 0), (2, 3)],
      by decide +kernel, by decide +kernel⟩
    (fun n => [![none, none, none], ![none, some 2, none], ![none, some 2, some 1], ![some 1, some 2, none],
      ![some 1, none, some 2], ![none, some 1, some 2], ![some 0, some 1, some 2],
      ![some 0, some 1, some 3], ![some 0, some 2, some 3], ![some 0, some 2, some 1],
      ![some 1, some 2, none]].getD n fun _ => none)
    3 7 (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem cert44_0 :
    ¬ SettlesFromEmpty Complete ![⟨![0, 1, 2, 3], ![0, 1, 2, 3], by decide, by decide⟩, ⟨![0, 1, 2, 3],
      ![0, 1, 2, 3], by decide, by decide⟩, ⟨![0, 1, 2, 3], ![0, 1, 2, 3], by decide, by decide⟩,
      ⟨![1, 0, 2, 3], ![1, 0, 2, 3], by decide, by decide⟩] :=
  not_settlesFromEmpty_of_table
    ![⟨![3, 1, 0, 2], ![2, 1, 3, 0], by decide, by decide⟩, ⟨![1, 3, 2, 0], ![3, 0, 2, 1], by decide, by
      decide⟩, ⟨![2, 3, 1, 0], ![3, 2, 0, 1], by decide, by decide⟩, ⟨![0, 1, 2, 3], ![0, 1, 2, 3], by
      decide, by decide⟩]
    ![⟨![3, 2, 0, 1], ![2, 3, 1, 0], by decide, by decide⟩, ⟨![2, 3, 1, 0], ![3, 2, 0, 1], by decide, by
      decide⟩, ⟨![3, 1, 2, 0], ![3, 1, 2, 0], by decide, by decide⟩, ⟨![0, 1, 3, 2], ![0, 1, 3, 2], by
      decide, by decide⟩]
    ⟨fun x => (![![14, 8, 0, 9], ![4, 12, 5, 2], ![6, 7, 3, 1], ![11, 10, 13, 15]] : Fin 4 → Fin 4 → Fin
      (4 * 4)) x.1 x.2,
      ![(0, 2), (2, 3), (1, 3), (2, 2), (1, 0), (1, 2), (2, 0), (2, 1), (0, 1), (0, 3), (3, 1), (3, 0), (1, 1), (3, 2), (0, 0), (3, 3)],
      by decide +kernel, by decide +kernel⟩
    (fun n => [![none, none, none, none], ![some 2, none, none, none], ![some 2, none, some 3, none],
      ![some 2, some 3, none, none], ![none, some 3, some 2, none], ![some 1, some 3, some 2, none],
      ![none, some 3, some 2, some 1], ![some 3, none, some 2, some 1], ![some 3, some 0, some 2, some 1],
      ![some 3, none, some 2, some 0], ![some 3, some 2, none, some 0], ![some 3, some 2, some 0, none],
      ![some 1, some 2, some 0, none], ![some 1, some 2, some 3, none], ![some 1, some 3, none, none],
      ![some 2, some 3, none, none]].getD n fun _ => none)
    3 12 (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem cert44_1 :
    ¬ SettlesFromEmpty Complete ![⟨![0, 1, 2, 3], ![0, 1, 2, 3], by decide, by decide⟩, ⟨![0, 1, 2, 3],
      ![0, 1, 2, 3], by decide, by decide⟩, ⟨![0, 1, 2, 3], ![0, 1, 2, 3], by decide, by decide⟩,
      ⟨![1, 2, 0, 3], ![2, 0, 1, 3], by decide, by decide⟩] :=
  not_settlesFromEmpty_of_table
    ![⟨![1, 3, 0, 2], ![2, 0, 3, 1], by decide, by decide⟩, ⟨![0, 3, 2, 1], ![0, 3, 2, 1], by decide, by
      decide⟩, ⟨![1, 2, 0, 3], ![2, 0, 1, 3], by decide, by decide⟩, ⟨![0, 2, 1, 3], ![0, 2, 1, 3], by
      decide, by decide⟩]
    ![⟨![0, 2, 3, 1], ![0, 3, 1, 2], by decide, by decide⟩, ⟨![0, 1, 3, 2], ![0, 1, 3, 2], by decide, by
      decide⟩, ⟨![1, 0, 3, 2], ![1, 0, 3, 2], by decide, by decide⟩, ⟨![2, 1, 0, 3], ![2, 1, 0, 3], by
      decide, by decide⟩]
    ⟨fun x => (![![4, 13, 2, 6], ![5, 12, 8, 7], ![3, 9, 0, 10], ![14, 11, 1, 15]] : Fin 4 → Fin 4 → Fin
      (4 * 4)) x.1 x.2,
      ![(2, 2), (3, 2), (0, 2), (2, 0), (0, 0), (1, 0), (0, 3), (1, 3), (1, 2), (2, 1), (2, 3), (3, 1), (1, 1), (0, 1), (3, 0), (3, 3)],
      by decide +kernel, by decide +kernel⟩
    (fun n => [![none, none, none, none], ![none, none, some 2, none], ![none, none, none, some 2],
      ![some 2, none, none, none], ![some 2, none, some 0, none], ![some 2, some 0, none, none],
      ![some 2, some 0, some 1, none], ![some 2, some 0, none, some 1], ![some 2, some 0, some 3, some 1],
      ![some 2, none, some 3, some 0], ![none, some 2, some 3, some 0], ![some 0, some 2, some 3, none],
      ![some 0, some 2, some 1, none], ![some 0, some 3, some 1, none], ![some 0, some 3, some 2, none],
      ![some 0, some 3, none, some 2], ![some 2, some 3, none, none], ![some 2, some 3, some 0, none],
      ![some 2, some 0, none, none]].getD n fun _ => none)
    5 13 (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem cert44_2 :
    ¬ SettlesFromEmpty Complete ![⟨![0, 1, 2, 3], ![0, 1, 2, 3], by decide, by decide⟩, ⟨![0, 1, 2, 3],
      ![0, 1, 2, 3], by decide, by decide⟩, ⟨![0, 1, 2, 3], ![0, 1, 2, 3], by decide, by decide⟩,
      ⟨![1, 2, 3, 0], ![3, 0, 1, 2], by decide, by decide⟩] :=
  not_settlesFromEmpty_of_table
    ![⟨![0, 1, 2, 3], ![0, 1, 2, 3], by decide, by decide⟩, ⟨![0, 2, 3, 1], ![0, 3, 1, 2], by decide, by
      decide⟩, ⟨![2, 3, 0, 1], ![2, 3, 0, 1], by decide, by decide⟩, ⟨![1, 2, 3, 0], ![3, 0, 1, 2], by
      decide, by decide⟩]
    ![⟨![2, 1, 0, 3], ![2, 1, 0, 3], by decide, by decide⟩, ⟨![1, 3, 2, 0], ![3, 0, 2, 1], by decide, by
      decide⟩, ⟨![0, 1, 3, 2], ![0, 1, 3, 2], by decide, by decide⟩, ⟨![1, 0, 3, 2], ![1, 0, 3, 2], by
      decide, by decide⟩]
    ⟨fun x => (![![5, 7, 8, 12], ![4, 9, 10, 6], ![3, 14, 0, 2], ![1, 11, 13, 15]] : Fin 4 → Fin 4 → Fin
      (4 * 4)) x.1 x.2,
      ![(2, 2), (3, 0), (2, 3), (2, 0), (1, 0), (0, 0), (1, 3), (0, 1), (0, 2), (1, 1), (1, 2), (3, 1), (0, 3), (3, 2), (2, 1), (3, 3)],
      by decide +kernel, by decide +kernel⟩
    (fun n => [![none, none, none, none], ![none, none, some 2, none], ![none, none, some 2, some 0],
      ![none, some 0, some 2, none], ![some 1, some 0, some 2, none], ![none, some 0, some 2, some 1],
      ![some 2, some 0, none, some 1], ![some 2, some 0, some 3, some 1], ![some 2, some 0, none, some 3],
      ![some 2, none, some 0, some 3], ![some 2, some 3, some 0, none], ![some 1, some 3, some 0, none],
      ![some 1, some 3, some 2, none], ![some 1, some 3, some 2, some 0],
      ![some 1, some 0, some 2, none]].getD n fun _ => none)
    4 10 (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem cert44_3 :
    ¬ SettlesFromEmpty Complete ![⟨![0, 1, 2, 3], ![0, 1, 2, 3], by decide, by decide⟩, ⟨![0, 1, 2, 3],
      ![0, 1, 2, 3], by decide, by decide⟩, ⟨![1, 0, 2, 3], ![1, 0, 2, 3], by decide, by decide⟩,
      ⟨![1, 0, 2, 3], ![1, 0, 2, 3], by decide, by decide⟩] :=
  not_settlesFromEmpty_of_table
    ![⟨![1, 2, 3, 0], ![3, 0, 1, 2], by decide, by decide⟩, ⟨![2, 0, 1, 3], ![1, 2, 0, 3], by decide, by
      decide⟩, ⟨![3, 0, 2, 1], ![1, 3, 2, 0], by decide, by decide⟩, ⟨![3, 2, 1, 0], ![3, 2, 1, 0], by
      decide, by decide⟩]
    ![⟨![3, 0, 1, 2], ![1, 2, 3, 0], by decide, by decide⟩, ⟨![0, 3, 1, 2], ![0, 2, 3, 1], by decide, by
      decide⟩, ⟨![2, 1, 3, 0], ![3, 1, 0, 2], by decide, by decide⟩, ⟨![3, 1, 0, 2], ![2, 1, 3, 0], by
      decide, by decide⟩]
    ⟨fun x => (![![2, 3, 8, 1], ![9, 0, 5, 11], ![14, 7, 12, 4], ![15, 13, 6, 10]] : Fin 4 → Fin 4 → Fin
      (4 * 4)) x.1 x.2,
      ![(1, 1), (0, 3), (0, 0), (0, 1), (2, 3), (1, 2), (3, 2), (2, 1), (0, 2), (1, 0), (3, 3), (1, 3), (2, 2), (3, 1), (2, 0), (3, 0)],
      by decide +kernel, by decide +kernel⟩
    (fun n => [![none, none, none, none], ![none, some 1, none, none], ![some 3, some 1, none, none],
      ![none, some 1, some 3, none], ![some 0, some 1, some 3, none], ![some 0, some 1, some 3, some 2],
      ![some 0, none, some 1, some 2], ![some 3, none, some 1, some 2], ![some 3, some 0, some 1, some 2],
      ![none, some 0, some 1, some 3], ![some 1, some 0, none, some 3], ![some 1, some 0, some 3, none],
      ![some 1, some 2, some 3, none], ![some 0, some 2, some 3, none],
      ![some 0, some 1, some 3, none]].getD n fun _ => none)
    4 10 (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem cert44_4 :
    ¬ SettlesFromEmpty Complete ![⟨![0, 1, 2, 3], ![0, 1, 2, 3], by decide, by decide⟩, ⟨![1, 0, 2, 3],
      ![1, 0, 2, 3], by decide, by decide⟩, ⟨![1, 0, 2, 3], ![1, 0, 2, 3], by decide, by decide⟩,
      ⟨![1, 0, 2, 3], ![1, 0, 2, 3], by decide, by decide⟩] :=
  not_settlesFromEmpty_of_table
    ![⟨![0, 3, 2, 1], ![0, 3, 2, 1], by decide, by decide⟩, ⟨![3, 1, 0, 2], ![2, 1, 3, 0], by decide, by
      decide⟩, ⟨![3, 0, 2, 1], ![1, 3, 2, 0], by decide, by decide⟩, ⟨![1, 3, 0, 2], ![2, 0, 3, 1], by
      decide, by decide⟩]
    ![⟨![3, 2, 0, 1], ![2, 3, 1, 0], by decide, by decide⟩, ⟨![3, 0, 1, 2], ![1, 2, 3, 0], by decide, by
      decide⟩, ⟨![1, 2, 0, 3], ![2, 0, 1, 3], by decide, by decide⟩, ⟨![1, 2, 0, 3], ![2, 0, 1, 3], by
      decide, by decide⟩]
    ⟨fun x => (![![0, 11, 4, 2], ![15, 7, 9, 13], ![14, 6, 8, 5], ![1, 12, 3, 10]] : Fin 4 → Fin 4 → Fin
      (4 * 4)) x.1 x.2,
      ![(0, 0), (3, 0), (0, 3), (3, 2), (0, 2), (2, 3), (2, 1), (1, 1), (2, 2), (1, 2), (3, 3), (0, 1), (3, 1), (1, 3), (2, 0), (1, 0)],
      by decide +kernel, by decide +kernel⟩
    (fun n => [![none, none, none, none], ![some 0, none, none, none], ![none, none, none, some 0],
      ![some 3, none, none, some 0], ![some 3, none, none, some 2], ![some 0, none, none, some 2],
      ![some 0, none, some 3, some 2], ![some 0, none, some 1, some 2], ![some 0, some 1, none, some 2],
      ![some 0, some 1, some 3, some 2], ![some 0, some 2, some 3, none], ![none, some 2, some 3, some 0],
      ![some 2, none, some 3, some 0], ![some 2, none, some 1, some 0], ![some 3, none, some 1, some 0],
      ![some 3, none, some 1, some 2], ![some 0, none, some 1, some 2]].getD n fun _ => none)
    7 9 (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem cert44_5 :
    ¬ SettlesFromEmpty Complete ![⟨![1, 0, 2, 3], ![1, 0, 2, 3], by decide, by decide⟩, ⟨![1, 0, 2, 3],
      ![1, 0, 2, 3], by decide, by decide⟩, ⟨![1, 0, 2, 3], ![1, 0, 2, 3], by decide, by decide⟩,
      ⟨![1, 0, 2, 3], ![1, 0, 2, 3], by decide, by decide⟩] :=
  not_settlesFromEmpty_of_table
    ![⟨![2, 1, 0, 3], ![2, 1, 0, 3], by decide, by decide⟩, ⟨![2, 1, 3, 0], ![3, 1, 0, 2], by decide, by
      decide⟩, ⟨![1, 0, 3, 2], ![1, 0, 3, 2], by decide, by decide⟩, ⟨![3, 0, 1, 2], ![1, 2, 3, 0], by
      decide, by decide⟩]
    ![⟨![1, 0, 2, 3], ![1, 0, 2, 3], by decide, by decide⟩, ⟨![3, 0, 2, 1], ![1, 3, 2, 0], by decide, by
      decide⟩, ⟨![1, 2, 3, 0], ![3, 0, 1, 2], by decide, by decide⟩, ⟨![0, 3, 2, 1], ![0, 3, 2, 1], by
      decide, by decide⟩]
    ⟨fun x => (![![10, 0, 6, 12], ![7, 3, 15, 5], ![1, 2, 8, 4], ![14, 11, 9, 13]] : Fin 4 → Fin 4 → Fin
      (4 * 4)) x.1 x.2,
      ![(0, 1), (2, 0), (2, 1), (1, 1), (2, 3), (1, 3), (0, 2), (1, 0), (2, 2), (3, 2), (0, 0), (3, 1), (0, 3), (3, 3), (3, 0), (1, 2)],
      by decide +kernel, by decide +kernel⟩
    (fun n => [![none, none, none, none], ![some 1, none, none, none], ![some 1, none, some 0, none],
      ![none, none, some 1, none], ![none, some 1, none, none], ![none, some 1, some 0, none],
      ![none, some 3, some 0, none], ![some 1, some 3, some 0, none], ![none, some 3, some 1, none],
      ![some 2, some 3, some 1, none], ![none, some 3, some 1, some 2], ![some 0, some 3, some 1, some 2],
      ![some 0, some 3, none, some 1], ![some 0, none, some 3, some 1], ![some 0, some 1, some 3, none],
      ![some 2, some 1, some 3, none], ![some 2, some 1, some 0, none], ![some 2, some 3, some 0, none],
      ![some 2, some 3, some 1, none]].getD n fun _ => none)
    9 9 (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

end PriorityOrdersThatForceStableMatching
