/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PriorityOrdersThatForceStableMatching.Certificates

/-!
# Certificates for three men and three women, part 1

Markets 1 to 17 of Lemma 19 of the written proof, in the order of its table. The name `cert_abc` gives the
numbers `a`, `b`, `c` of the three words in the list `word3`.
-/

@[expose] public section

namespace PriorityOrdersThatForceStableMatching

theorem cert_001 :
    ¬ SettlesFromEmpty Complete ![word3 0, word3 0, word3 1] :=
  not_settlesFromEmpty_of_table
    ![word3 1, word3 3, word3 0]
    ![word3 2, word3 1, word3 3]
    ⟨fun x => (![![4, 8, 5], ![3, 7, 1], ![0, 6, 2]] : Fin 3 → Fin 3 → Fin (3 * 3)) x.1 x.2,
      ![(2, 0), (1, 2), (2, 2), (1, 0), (0, 0), (0, 2), (2, 1), (1, 1), (0, 1)],
      by decide +kernel, by decide +kernel⟩
    (fun n => [![none, none, none], ![none, none, some 0], ![none, some 2, some 0], ![some 0, some 2, none],
      ![some 0, none, some 2], ![none, some 0, some 2], ![none, some 0, some 1], ![none, some 2, some 1],
      ![none, some 2, some 0]].getD n fun _ => none)
    2 6 (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem cert_004 :
    ¬ SettlesFromEmpty Complete ![word3 0, word3 0, word3 4] :=
  not_settlesFromEmpty_of_table
    ![word3 0, word3 2, word3 4]
    ![word3 4, word3 0, word3 2]
    ⟨fun x => (![![0, 4, 8], ![6, 3, 7], ![1, 2, 5]] : Fin 3 → Fin 3 → Fin (3 * 3)) x.1 x.2,
      ![(0, 0), (2, 0), (2, 1), (1, 1), (0, 1), (2, 2), (1, 0), (1, 2), (0, 2)],
      by decide +kernel, by decide +kernel⟩
    (fun n => [![none, none, none], ![some 0, none, none], ![none, none, some 0], ![none, none, some 1],
      ![some 0, none, some 1], ![some 0, some 1, none], ![none, some 1, some 0], ![some 1, none, some 0],
      ![some 1, none, some 2], ![some 0, none, some 2], ![some 0, none, some 1]].getD n fun _ => none)
    4 6 (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem cert_005 :
    ¬ SettlesFromEmpty Complete ![word3 0, word3 0, word3 5] :=
  not_settlesFromEmpty_of_table
    ![word3 5, word3 4, word3 2]
    ![word3 0, word3 1, word3 5]
    ⟨fun x => (![![4, 3, 0], ![8, 2, 7], ![5, 6, 1]] : Fin 3 → Fin 3 → Fin (3 * 3)) x.1 x.2,
      ![(0, 2), (2, 2), (1, 1), (0, 1), (0, 0), (2, 0), (2, 1), (1, 2), (1, 0)],
      by decide +kernel, by decide +kernel⟩
    (fun n => [![none, none, none], ![some 2, none, none], ![none, none, some 2], ![none, some 1, some 2],
      ![some 1, none, some 2], ![some 1, none, some 0], ![some 2, none, some 0], ![some 2, some 1, some 0],
      ![some 2, none, some 1], ![none, some 2, some 1], ![some 1, some 2, none],
      ![some 1, none, some 2]].getD n fun _ => none)
    4 7 (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem cert_011 :
    ¬ SettlesFromEmpty Complete ![word3 0, word3 1, word3 1] :=
  not_settlesFromEmpty_of_table
    ![word3 3, word3 1, word3 0]
    ![word3 0, word3 1, word3 4]
    ⟨fun x => (![![2, 5, 1], ![4, 7, 8], ![0, 6, 3]] : Fin 3 → Fin 3 → Fin (3 * 3)) x.1 x.2,
      ![(2, 0), (0, 2), (0, 0), (2, 2), (1, 0), (0, 1), (2, 1), (1, 1), (1, 2)],
      by decide +kernel, by decide +kernel⟩
    (fun n => [![none, none, none], ![none, none, some 0], ![some 2, none, some 0], ![some 2, some 0, none],
      ![none, some 0, some 2], ![some 0, none, some 2], ![some 0, none, some 1], ![some 2, none, some 1],
      ![some 2, none, some 0]].getD n fun _ => none)
    2 6 (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem cert_012 :
    ¬ SettlesFromEmpty Complete ![word3 0, word3 1, word3 2] :=
  not_settlesFromEmpty_of_table
    ![word3 2, word3 4, word3 0]
    ![word3 4, word3 3, word3 1]
    ⟨fun x => (![![2, 1, 4], ![3, 0, 5], ![7, 6, 8]] : Fin 3 → Fin 3 → Fin (3 * 3)) x.1 x.2,
      ![(1, 1), (0, 1), (0, 0), (1, 0), (0, 2), (1, 2), (2, 1), (2, 0), (2, 2)],
      by decide +kernel, by decide +kernel⟩
    (fun n => [![none, none, none], ![none, some 1, none], ![some 1, none, none], ![some 1, some 0, none],
      ![some 1, some 2, none], ![none, some 2, some 1], ![some 0, some 2, some 1], ![none, some 2, some 0],
      ![none, some 1, some 0], ![some 1, none, some 0], ![some 1, some 0, none]].getD n fun _ => none)
    3 7 (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem cert_013 :
    ¬ SettlesFromEmpty Complete ![word3 0, word3 1, word3 3] :=
  not_settlesFromEmpty_of_table
    ![word3 3, word3 0, word3 5]
    ![word3 3, word3 0, word3 4]
    ⟨fun x => (![![2, 8, 1], ![3, 7, 5], ![4, 0, 6]] : Fin 3 → Fin 3 → Fin (3 * 3)) x.1 x.2,
      ![(2, 1), (0, 2), (0, 0), (1, 0), (2, 0), (1, 2), (2, 2), (1, 1), (0, 1)],
      by decide +kernel, by decide +kernel⟩
    (fun n => [![none, none, none], ![none, none, some 1], ![some 2, none, some 1], ![some 2, some 0, some 1],
      ![none, some 0, some 2], ![some 0, none, some 2], ![some 0, some 2, none], ![some 0, some 2, some 1],
      ![some 0, some 1, none], ![some 2, some 1, none], ![some 2, some 0, none],
      ![some 2, some 0, some 1]].getD n fun _ => none)
    3 8 (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem cert_014 :
    ¬ SettlesFromEmpty Complete ![word3 0, word3 1, word3 4] :=
  not_settlesFromEmpty_of_table
    ![word3 1, word3 5, word3 5]
    ![word3 4, word3 5, word3 0]
    ⟨fun x => (![![3, 7, 6], ![4, 5, 2], ![0, 8, 1]] : Fin 3 → Fin 3 → Fin (3 * 3)) x.1 x.2,
      ![(2, 0), (2, 2), (1, 2), (0, 0), (1, 0), (1, 1), (0, 2), (0, 1), (2, 1)],
      by decide +kernel, by decide +kernel⟩
    (fun n => [![none, none, none], ![none, none, some 0], ![none, none, some 2], ![none, some 2, none],
      ![none, some 2, some 0], ![some 2, none, some 0], ![some 2, some 0, none], ![some 2, some 1, none],
      ![some 2, some 1, some 0], ![some 2, none, some 1], ![some 0, none, some 1], ![some 0, none, some 2],
      ![some 0, some 2, none], ![none, some 2, some 0]].getD n fun _ => none)
    4 9 (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem cert_015 :
    ¬ SettlesFromEmpty Complete ![word3 0, word3 1, word3 5] :=
  not_settlesFromEmpty_of_table
    ![word3 3, word3 0, word3 5]
    ![word3 3, word3 5, word3 4]
    ⟨fun x => (![![6, 7, 1], ![0, 8, 3], ![2, 4, 5]] : Fin 3 → Fin 3 → Fin (3 * 3)) x.1 x.2,
      ![(1, 0), (0, 2), (2, 0), (1, 2), (2, 1), (2, 2), (0, 0), (0, 1), (1, 1)],
      by decide +kernel, by decide +kernel⟩
    (fun n => [![none, none, none], ![none, some 0, none], ![some 2, some 0, none], ![some 2, none, some 0],
      ![none, some 2, some 0], ![none, some 2, some 1], ![none, some 0, some 1], ![some 2, some 0, some 1],
      ![none, some 0, some 2], ![some 0, none, some 2], ![some 0, some 2, none],
      ![none, some 2, some 0]].getD n fun _ => none)
    4 7 (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem cert_023 :
    ¬ SettlesFromEmpty Complete ![word3 0, word3 2, word3 3] :=
  not_settlesFromEmpty_of_table
    ![word3 5, word3 2, word3 0]
    ![word3 4, word3 0, word3 3]
    ⟨fun x => (![![2, 1, 0], ![6, 7, 8], ![5, 3, 4]] : Fin 3 → Fin 3 → Fin (3 * 3)) x.1 x.2,
      ![(0, 2), (0, 1), (0, 0), (2, 1), (2, 2), (2, 0), (1, 0), (1, 1), (1, 2)],
      by decide +kernel, by decide +kernel⟩
    (fun n => [![none, none, none], ![some 2, none, none], ![some 2, none, some 1], ![some 2, none, some 0],
      ![some 2, some 0, none], ![some 2, some 0, some 1], ![some 2, some 1, none], ![none, some 1, some 2],
      ![some 1, none, some 2], ![some 1, none, some 0], ![some 2, none, some 0]].getD n fun _ => none)
    3 7 (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem cert_024 :
    ¬ SettlesFromEmpty Complete ![word3 0, word3 2, word3 4] :=
  not_settlesFromEmpty_of_table
    ![word3 2, word3 5, word3 2]
    ![word3 2, word3 2, word3 3]
    ⟨fun x => (![![6, 4, 8], ![7, 0, 5], ![3, 2, 1]] : Fin 3 → Fin 3 → Fin (3 * 3)) x.1 x.2,
      ![(1, 1), (2, 2), (2, 1), (2, 0), (0, 1), (1, 2), (0, 0), (1, 0), (0, 2)],
      by decide +kernel, by decide +kernel⟩
    (fun n => [![none, none, none], ![none, some 1, none], ![none, some 1, some 2], ![none, some 1, some 0],
      ![none, some 2, some 0], ![none, some 2, some 1], ![some 1, some 2, none], ![some 1, none, some 2],
      ![none, some 1, some 2]].getD n fun _ => none)
    2 6 (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem cert_025 :
    ¬ SettlesFromEmpty Complete ![word3 0, word3 2, word3 5] :=
  not_settlesFromEmpty_of_table
    ![word3 5, word3 2, word3 2]
    ![word3 3, word3 0, word3 4]
    ⟨fun x => (![![4, 2, 1], ![0, 7, 8], ![5, 6, 3]] : Fin 3 → Fin 3 → Fin (3 * 3)) x.1 x.2,
      ![(1, 0), (0, 2), (0, 1), (2, 2), (0, 0), (2, 0), (2, 1), (1, 1), (1, 2)],
      by decide +kernel, by decide +kernel⟩
    (fun n => [![none, none, none], ![none, some 0, none], ![some 2, some 0, none], ![none, some 0, some 2],
      ![some 1, some 0, some 2], ![some 1, none, some 0], ![some 2, none, some 0], ![some 2, none, some 1],
      ![some 2, some 0, some 1], ![some 2, some 1, none], ![none, some 1, some 2], ![some 1, none, some 2],
      ![some 1, some 0, some 2]].getD n fun _ => none)
    4 8 (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem cert_033 :
    ¬ SettlesFromEmpty Complete ![word3 0, word3 3, word3 3] :=
  not_settlesFromEmpty_of_table
    ![word3 5, word3 0, word3 3]
    ![word3 5, word3 3, word3 4]
    ⟨fun x => (![![6, 2, 1], ![4, 0, 3], ![5, 7, 8]] : Fin 3 → Fin 3 → Fin (3 * 3)) x.1 x.2,
      ![(1, 1), (0, 2), (0, 1), (1, 2), (1, 0), (2, 0), (0, 0), (2, 1), (2, 2)],
      by decide +kernel, by decide +kernel⟩
    (fun n => [![none, none, none], ![none, some 1, none], ![some 2, some 1, none], ![some 2, some 0, none],
      ![some 2, none, some 0], ![some 2, some 1, some 0], ![none, some 1, some 2], ![some 1, none, some 2],
      ![some 1, some 2, none], ![some 1, some 0, none], ![some 2, some 0, none]].getD n fun _ => none)
    3 7 (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem cert_034 :
    ¬ SettlesFromEmpty Complete ![word3 0, word3 3, word3 4] :=
  not_settlesFromEmpty_of_table
    ![word3 0, word3 5, word3 1]
    ![word3 4, word3 3, word3 3]
    ⟨fun x => (![![3, 5, 6], ![2, 0, 8], ![4, 1, 7]] : Fin 3 → Fin 3 → Fin (3 * 3)) x.1 x.2,
      ![(1, 1), (2, 1), (1, 0), (0, 0), (2, 0), (0, 1), (0, 2), (2, 2), (1, 2)],
      by decide +kernel, by decide +kernel⟩
    (fun n => [![none, none, none], ![none, some 1, none], ![none, none, some 1], ![none, some 0, some 1],
      ![some 2, some 0, some 1], ![none, some 0, some 2], ![none, some 1, some 2],
      ![some 0, some 1, some 2], ![none, some 1, some 0], ![some 1, none, some 0], ![some 1, some 0, none],
      ![none, some 0, some 1]].getD n fun _ => none)
    3 8 (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem cert_035 :
    ¬ SettlesFromEmpty Complete ![word3 0, word3 3, word3 5] :=
  not_settlesFromEmpty_of_table
    ![word3 5, word3 1, word3 2]
    ![word3 4, word3 2, word3 5]
    ⟨fun x => (![![7, 6, 0], ![8, 4, 1], ![3, 5, 2]] : Fin 3 → Fin 3 → Fin (3 * 3)) x.1 x.2,
      ![(0, 2), (1, 2), (2, 2), (2, 0), (1, 1), (2, 1), (0, 1), (0, 0), (1, 0)],
      by decide +kernel, by decide +kernel⟩
    (fun n => [![none, none, none], ![some 2, none, none], ![none, some 2, none], ![none, none, some 2],
      ![none, none, some 0], ![some 2, none, some 0], ![none, some 2, some 0], ![none, some 2, some 1],
      ![some 1, some 2, none], ![some 1, none, some 2], ![some 1, none, some 0],
      ![some 2, none, some 0]].getD n fun _ => none)
    5 6 (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem cert_044 :
    ¬ SettlesFromEmpty Complete ![word3 0, word3 4, word3 4] :=
  not_settlesFromEmpty_of_table
    ![word3 3, word3 4, word3 0]
    ![word3 0, word3 3, word3 4]
    ⟨fun x => (![![3, 6, 0], ![5, 7, 8], ![2, 4, 1]] : Fin 3 → Fin 3 → Fin (3 * 3)) x.1 x.2,
      ![(0, 2), (2, 2), (2, 0), (0, 0), (2, 1), (1, 0), (0, 1), (1, 1), (1, 2)],
      by decide +kernel, by decide +kernel⟩
    (fun n => [![none, none, none], ![some 2, none, none], ![none, none, some 2], ![none, none, some 0],
      ![some 2, none, some 0], ![some 2, some 0, none], ![none, some 0, some 2], ![some 0, none, some 2],
      ![some 0, none, some 1], ![some 2, none, some 1], ![some 2, none, some 0]].getD n fun _ => none)
    4 6 (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem cert_045 :
    ¬ SettlesFromEmpty Complete ![word3 0, word3 4, word3 5] :=
  not_settlesFromEmpty_of_table
    ![word3 0, word3 0, word3 4]
    ![word3 5, word3 0, word3 5]
    ⟨fun x => (![![2, 5, 6], ![7, 8, 1], ![0, 4, 3]] : Fin 3 → Fin 3 → Fin (3 * 3)) x.1 x.2,
      ![(2, 0), (1, 2), (0, 0), (2, 2), (2, 1), (0, 1), (0, 2), (1, 0), (1, 1)],
      by decide +kernel, by decide +kernel⟩
    (fun n => [![none, none, none], ![none, none, some 0], ![none, some 2, some 0], ![none, none, some 2],
      ![some 0, none, some 2], ![some 0, none, some 1], ![some 0, some 2, some 1], ![none, some 0, some 1],
      ![some 1, some 0, none], ![some 1, none, some 0], ![some 1, some 2, some 0], ![some 1, none, some 2],
      ![some 0, none, some 2]].getD n fun _ => none)
    4 8 (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem cert_055 :
    ¬ SettlesFromEmpty Complete ![word3 0, word3 5, word3 5] :=
  not_settlesFromEmpty_of_table
    ![word3 0, word3 5, word3 4]
    ![word3 4, word3 1, word3 5]
    ⟨fun x => (![![0, 4, 6], ![2, 3, 5], ![1, 8, 7]] : Fin 3 → Fin 3 → Fin (3 * 3)) x.1 x.2,
      ![(0, 0), (2, 0), (1, 0), (1, 1), (0, 1), (1, 2), (0, 2), (2, 2), (2, 1)],
      by decide +kernel, by decide +kernel⟩
    (fun n => [![none, none, none], ![some 0, none, none], ![none, none, some 0], ![none, some 0, none],
      ![none, some 1, none], ![some 0, some 1, none], ![none, some 1, some 0], ![some 1, none, some 0],
      ![some 1, some 0, none], ![some 1, some 2, none], ![some 0, some 2, none], ![none, some 2, some 0],
      ![some 1, some 2, some 0], ![some 1, none, some 2], ![some 0, none, some 2], ![none, some 0, some 2],
      ![none, some 1, some 2], ![some 0, some 1, some 2], ![some 0, none, some 1], ![none, some 0, some 1],
      ![some 1, some 0, none]].getD n fun _ => none)
    8 12 (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

end PriorityOrdersThatForceStableMatching
