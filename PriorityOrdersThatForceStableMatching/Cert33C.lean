/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PriorityOrdersThatForceStableMatching.Certificates

/-!
# Certificates for three men and three women, part 3

Markets 35 to 51 of Lemma 19 of the written proof, in the order of its table. The name `cert_abc` gives the
numbers `a`, `b`, `c` of the three words in the list `word3`.
-/

@[expose] public section

namespace PriorityOrdersThatForceStableMatching

theorem cert_225 :
    ¬ SettlesFromEmpty Complete ![word3 2, word3 2, word3 5] :=
  not_settlesFromEmpty_of_table
    ![word3 5, word3 2, word3 2]
    ![word3 1, word3 0, word3 3]
    ⟨fun x => (![![8, 2, 3], ![0, 6, 7], ![4, 5, 1]] : Fin 3 → Fin 3 → Fin (3 * 3)) x.1 x.2,
      ![(1, 0), (2, 2), (0, 1), (0, 2), (2, 0), (2, 1), (1, 1), (1, 2), (0, 0)],
      by decide +kernel, by decide +kernel⟩
    (fun n => [![none, none, none], ![none, some 0, none], ![none, some 0, some 2], ![some 1, some 0, some 2],
      ![some 1, none, some 0], ![some 2, none, some 0], ![some 2, none, some 1], ![some 2, some 0, some 1],
      ![some 2, some 1, none], ![none, some 1, some 2], ![some 1, none, some 2],
      ![some 1, some 0, some 2]].getD n fun _ => none)
    3 8 (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem cert_233 :
    ¬ SettlesFromEmpty Complete ![word3 2, word3 3, word3 3] :=
  not_settlesFromEmpty_of_table
    ![word3 2, word3 4, word3 3]
    ![word3 2, word3 5, word3 4]
    ⟨fun x => (![![1, 2, 7], ![6, 8, 5], ![0, 3, 4]] : Fin 3 → Fin 3 → Fin (3 * 3)) x.1 x.2,
      ![(2, 0), (0, 0), (0, 1), (2, 1), (2, 2), (1, 2), (1, 0), (0, 2), (1, 1)],
      by decide +kernel, by decide +kernel⟩
    (fun n => [![none, none, none], ![none, none, some 0], ![some 0, none, none], ![some 1, none, none],
      ![some 1, none, some 0], ![some 1, none, some 2], ![some 1, some 2, none], ![some 1, some 2, some 0],
      ![none, some 1, some 0], ![some 0, some 1, none], ![some 0, none, some 1], ![some 0, none, some 2],
      ![some 1, none, some 2]].getD n fun _ => none)
    5 7 (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem cert_234 :
    ¬ SettlesFromEmpty Complete ![word3 2, word3 3, word3 4] :=
  not_settlesFromEmpty_of_table
    ![word3 4, word3 1, word3 3]
    ![word3 4, word3 5, word3 1]
    ⟨fun x => (![![8, 3, 2], ![7, 6, 0], ![5, 1, 4]] : Fin 3 → Fin 3 → Fin (3 * 3)) x.1 x.2,
      ![(1, 2), (2, 1), (0, 2), (0, 1), (2, 2), (2, 0), (1, 1), (1, 0), (0, 0)],
      by decide +kernel, by decide +kernel⟩
    (fun n => [![none, none, none], ![none, some 2, none], ![none, some 2, some 1], ![some 2, none, some 1],
      ![some 2, none, some 0], ![some 1, none, some 0], ![some 1, some 2, some 0], ![some 1, none, some 2],
      ![none, some 1, some 2], ![some 2, some 1, none], ![some 2, none, some 1]].getD n fun _ => none)
    3 7 (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem cert_235 :
    ¬ SettlesFromEmpty Complete ![word3 2, word3 3, word3 5] :=
  not_settlesFromEmpty_of_table
    ![word3 0, word3 3, word3 4]
    ![word3 3, word3 4, word3 4]
    ⟨fun x => (![![2, 1, 3], ![0, 7, 8], ![4, 6, 5]] : Fin 3 → Fin 3 → Fin (3 * 3)) x.1 x.2,
      ![(1, 0), (0, 1), (0, 0), (0, 2), (2, 0), (2, 2), (2, 1), (1, 1), (1, 2)],
      by decide +kernel, by decide +kernel⟩
    (fun n => [![none, none, none], ![none, some 0, none], ![some 1, some 0, none], ![some 0, none, none],
      ![none, none, some 0], ![some 1, none, some 0], ![some 1, none, some 2], ![some 1, some 0, some 2],
      ![some 0, none, some 2], ![some 0, none, some 1], ![some 0, some 1, none], ![none, some 1, some 0],
      ![some 2, some 1, some 0], ![none, some 1, some 2], ![none, some 0, some 2],
      ![some 1, some 0, some 2]].getD n fun _ => none)
    7 8 (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem cert_244 :
    ¬ SettlesFromEmpty Complete ![word3 2, word3 4, word3 4] :=
  not_settlesFromEmpty_of_table
    ![word3 3, word3 4, word3 0]
    ![word3 2, word3 5, word3 5]
    ⟨fun x => (![![0, 4, 1], ![5, 6, 8], ![3, 7, 2]] : Fin 3 → Fin 3 → Fin (3 * 3)) x.1 x.2,
      ![(0, 0), (0, 2), (2, 2), (2, 0), (0, 1), (1, 0), (1, 1), (2, 1), (1, 2)],
      by decide +kernel, by decide +kernel⟩
    (fun n => [![none, none, none], ![some 0, none, none], ![some 2, none, none], ![none, none, some 2],
      ![some 0, none, some 2], ![none, some 0, some 2], ![some 1, some 0, some 2], ![none, some 1, some 2],
      ![some 0, some 1, some 2], ![some 0, none, some 1], ![some 2, none, some 1], ![some 2, none, some 0],
      ![some 2, some 0, none], ![none, some 0, some 2]].getD n fun _ => none)
    5 8 (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem cert_245 :
    ¬ SettlesFromEmpty Complete ![word3 2, word3 4, word3 5] :=
  not_settlesFromEmpty_of_table
    ![word3 2, word3 1, word3 5]
    ![word3 1, word3 2, word3 5]
    ⟨fun x => (![![2, 4, 5], ![1, 0, 6], ![3, 7, 8]] : Fin 3 → Fin 3 → Fin (3 * 3)) x.1 x.2,
      ![(1, 1), (1, 0), (0, 0), (2, 0), (0, 1), (0, 2), (1, 2), (2, 1), (2, 2)],
      by decide +kernel, by decide +kernel⟩
    (fun n => [![none, none, none], ![none, some 1, none], ![none, some 0, none], ![some 0, none, none],
      ![some 0, some 1, none], ![some 0, some 2, none], ![some 1, some 2, none], ![some 1, some 0, none],
      ![some 1, none, some 0], ![none, some 1, some 0], ![some 0, some 1, none]].getD n fun _ => none)
    4 6 (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem cert_255 :
    ¬ SettlesFromEmpty Complete ![word3 2, word3 5, word3 5] :=
  not_settlesFromEmpty_of_table
    ![word3 0, word3 4, word3 5]
    ![word3 4, word3 3, word3 5]
    ⟨fun x => (![![4, 2, 8], ![0, 3, 1], ![5, 6, 7]] : Fin 3 → Fin 3 → Fin (3 * 3)) x.1 x.2,
      ![(1, 0), (1, 2), (0, 1), (1, 1), (0, 0), (2, 0), (2, 1), (2, 2), (0, 2)],
      by decide +kernel, by decide +kernel⟩
    (fun n => [![none, none, none], ![none, some 0, none], ![none, some 2, none], ![some 1, some 2, none],
      ![some 0, some 2, none], ![some 0, some 1, none], ![none, some 1, some 0], ![some 1, none, some 0],
      ![some 1, some 0, none], ![some 1, some 2, none]].getD n fun _ => none)
    3 6 (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem cert_333 :
    ¬ SettlesFromEmpty Complete ![word3 3, word3 3, word3 3] :=
  not_settlesFromEmpty_of_table
    ![word3 3, word3 4, word3 0]
    ![word3 4, word3 0, word3 3]
    ⟨fun x => (![![4, 5, 6], ![3, 8, 2], ![7, 0, 1]] : Fin 3 → Fin 3 → Fin (3 * 3)) x.1 x.2,
      ![(2, 1), (2, 2), (1, 2), (1, 0), (0, 0), (0, 1), (0, 2), (2, 0), (1, 1)],
      by decide +kernel, by decide +kernel⟩
    (fun n => [![none, none, none], ![none, none, some 1], ![none, some 2, some 1], ![some 0, some 2, some 1],
      ![some 2, none, some 1], ![some 2, some 0, some 1], ![some 2, some 1, none], ![none, some 1, some 2],
      ![some 0, some 1, some 2], ![none, some 1, some 0], ![some 1, none, some 0],
      ![some 1, some 2, some 0], ![some 2, none, some 0], ![some 2, some 0, none],
      ![some 2, some 0, some 1]].getD n fun _ => none)
    5 9 (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem cert_334 :
    ¬ SettlesFromEmpty Complete ![word3 3, word3 3, word3 4] :=
  not_settlesFromEmpty_of_table
    ![word3 5, word3 2, word3 5]
    ![word3 3, word3 4, word3 2]
    ⟨fun x => (![![6, 1, 7], ![0, 8, 4], ![2, 5, 3]] : Fin 3 → Fin 3 → Fin (3 * 3)) x.1 x.2,
      ![(1, 0), (0, 1), (2, 0), (2, 2), (1, 2), (2, 1), (0, 0), (0, 2), (1, 1)],
      by decide +kernel, by decide +kernel⟩
    (fun n => [![none, none, none], ![none, some 0, none], ![some 1, some 0, none], ![some 1, none, some 0],
      ![some 1, none, some 2], ![some 1, some 0, some 2], ![some 2, some 0, none], ![some 2, none, some 0],
      ![none, some 2, some 0], ![some 1, some 2, some 0], ![none, some 2, some 1], ![none, some 0, some 1],
      ![none, some 0, some 2], ![some 1, some 0, some 2]].getD n fun _ => none)
    5 8 (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem cert_335 :
    ¬ SettlesFromEmpty Complete ![word3 3, word3 3, word3 5] :=
  not_settlesFromEmpty_of_table
    ![word3 5, word3 1, word3 2]
    ![word3 4, word3 4, word3 3]
    ⟨fun x => (![![1, 0, 5], ![8, 7, 3], ![4, 6, 2]] : Fin 3 → Fin 3 → Fin (3 * 3)) x.1 x.2,
      ![(0, 1), (0, 0), (2, 2), (1, 2), (2, 0), (0, 2), (2, 1), (1, 1), (1, 0)],
      by decide +kernel, by decide +kernel⟩
    (fun n => [![none, none, none], ![some 1, none, none], ![some 1, none, some 2], ![some 1, none, some 0],
      ![some 1, some 2, some 0], ![some 2, none, some 0], ![some 2, none, some 1], ![some 2, some 1, none],
      ![none, some 1, some 2], ![some 0, some 1, some 2], ![none, some 1, some 0], ![none, some 2, some 0],
      ![some 1, some 2, some 0]].getD n fun _ => none)
    4 8 (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem cert_344 :
    ¬ SettlesFromEmpty Complete ![word3 3, word3 4, word3 4] :=
  not_settlesFromEmpty_of_table
    ![word3 1, word3 5, word3 0]
    ![word3 2, word3 4, word3 5]
    ⟨fun x => (![![4, 3, 0], ![5, 8, 6], ![2, 7, 1]] : Fin 3 → Fin 3 → Fin (3 * 3)) x.1 x.2,
      ![(0, 2), (2, 2), (2, 0), (0, 1), (0, 0), (1, 0), (1, 2), (2, 1), (1, 1)],
      by decide +kernel, by decide +kernel⟩
    (fun n => [![none, none, none], ![some 2, none, none], ![none, none, some 2], ![none, none, some 0],
      ![some 2, none, some 0], ![some 0, none, none], ![some 0, none, some 2], ![none, some 0, some 2],
      ![some 1, some 0, some 2], ![none, some 0, some 1], ![some 2, some 0, some 1],
      ![none, some 2, some 1], ![none, some 2, some 0], ![some 1, some 2, some 0], ![some 0, some 2, none],
      ![some 0, none, some 2]].getD n fun _ => none)
    6 9 (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem cert_345 :
    ¬ SettlesFromEmpty Complete ![word3 3, word3 4, word3 5] :=
  not_settlesFromEmpty_of_table
    ![word3 3, word3 1, word3 5]
    ![word3 5, word3 0, word3 5]
    ⟨fun x => (![![0, 5, 6], ![3, 2, 7], ![1, 4, 8]] : Fin 3 → Fin 3 → Fin (3 * 3)) x.1 x.2,
      ![(0, 0), (2, 0), (1, 1), (1, 0), (2, 1), (0, 1), (0, 2), (1, 2), (2, 2)],
      by decide +kernel, by decide +kernel⟩
    (fun n => [![none, none, none], ![some 0, none, none], ![none, none, some 0], ![none, some 1, some 0],
      ![some 1, none, some 0], ![some 2, none, some 0], ![some 2, some 1, some 0], ![none, some 2, some 0],
      ![none, some 2, some 1], ![some 0, some 2, some 1], ![none, some 0, some 1], ![some 1, some 0, none],
      ![some 1, none, some 0]].getD n fun _ => none)
    4 8 (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem cert_355 :
    ¬ SettlesFromEmpty Complete ![word3 3, word3 5, word3 5] :=
  not_settlesFromEmpty_of_table
    ![word3 2, word3 0, word3 3]
    ![word3 5, word3 0, word3 2]
    ⟨fun x => (![![0, 8, 5], ![7, 6, 4], ![2, 1, 3]] : Fin 3 → Fin 3 → Fin (3 * 3)) x.1 x.2,
      ![(0, 0), (2, 1), (2, 0), (2, 2), (1, 2), (0, 2), (1, 1), (1, 0), (0, 1)],
      by decide +kernel, by decide +kernel⟩
    (fun n => [![none, none, none], ![some 0, none, none], ![some 0, none, some 1], ![none, none, some 0],
      ![none, none, some 2], ![some 0, none, some 2], ![some 0, some 2, none], ![some 0, some 2, some 1],
      ![none, some 2, some 0], ![none, some 1, some 0], ![none, some 1, some 2], ![some 0, some 1, some 2],
      ![none, some 0, some 2], ![some 2, some 0, none], ![some 2, some 0, some 1], ![some 2, none, some 0],
      ![none, some 2, some 0]].getD n fun _ => none)
    8 8 (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem cert_444 :
    ¬ SettlesFromEmpty Complete ![word3 4, word3 4, word3 4] :=
  not_settlesFromEmpty_of_table
    ![word3 5, word3 1, word3 0]
    ![word3 0, word3 4, word3 4]
    ⟨fun x => (![![3, 6, 5], ![2, 0, 4], ![7, 8, 1]] : Fin 3 → Fin 3 → Fin (3 * 3)) x.1 x.2,
      ![(1, 1), (2, 2), (1, 0), (0, 0), (1, 2), (0, 2), (0, 1), (2, 0), (2, 1)],
      by decide +kernel, by decide +kernel⟩
    (fun n => [![none, none, none], ![none, some 1, none], ![none, some 1, some 2], ![none, some 0, some 2],
      ![some 0, none, some 2], ![some 0, some 1, some 2], ![some 0, some 2, none], ![some 1, some 2, none],
      ![some 1, some 0, none], ![some 1, some 0, some 2], ![none, some 0, some 1], ![some 0, none, some 1],
      ![some 0, some 1, none], ![some 0, some 1, some 2]].getD n fun _ => none)
    5 8 (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem cert_445 :
    ¬ SettlesFromEmpty Complete ![word3 4, word3 4, word3 5] :=
  not_settlesFromEmpty_of_table
    ![word3 0, word3 5, word3 3]
    ![word3 2, word3 1, word3 1]
    ⟨fun x => (![![5, 6, 4], ![0, 8, 3], ![2, 1, 7]] : Fin 3 → Fin 3 → Fin (3 * 3)) x.1 x.2,
      ![(1, 0), (2, 1), (2, 0), (1, 2), (0, 2), (0, 0), (0, 1), (2, 2), (1, 1)],
      by decide +kernel, by decide +kernel⟩
    (fun n => [![none, none, none], ![none, some 0, none], ![none, some 0, some 1], ![none, some 2, some 1],
      ![none, some 2, some 0], ![some 2, none, some 0], ![some 2, some 0, none], ![some 2, some 0, some 1],
      ![some 1, some 0, none], ![some 1, some 2, none], ![some 1, some 2, some 0], ![some 0, some 2, none],
      ![some 0, some 2, some 1], ![some 0, none, some 2], ![none, some 0, some 2],
      ![some 2, some 0, none]].getD n fun _ => none)
    6 9 (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem cert_455 :
    ¬ SettlesFromEmpty Complete ![word3 4, word3 5, word3 5] :=
  not_settlesFromEmpty_of_table
    ![word3 1, word3 2, word3 3]
    ![word3 5, word3 1, word3 1]
    ⟨fun x => (![![2, 0, 3], ![4, 5, 1], ![7, 6, 8]] : Fin 3 → Fin 3 → Fin (3 * 3)) x.1 x.2,
      ![(0, 1), (1, 2), (0, 0), (0, 2), (1, 0), (1, 1), (2, 1), (2, 0), (2, 2)],
      by decide +kernel, by decide +kernel⟩
    (fun n => [![none, none, none], ![some 1, none, none], ![some 1, some 2, none], ![some 0, some 2, none],
      ![none, some 0, none], ![some 1, some 0, none], ![some 2, some 0, none], ![some 2, some 1, none],
      ![some 0, some 1, none], ![some 0, none, some 1], ![some 0, some 2, some 1], ![none, some 0, some 1],
      ![some 1, some 0, none]].getD n fun _ => none)
    5 7 (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem cert_555 :
    ¬ SettlesFromEmpty Complete ![word3 5, word3 5, word3 5] :=
  not_settlesFromEmpty_of_table
    ![word3 5, word3 3, word3 4]
    ![word3 5, word3 4, word3 3]
    ⟨fun x => (![![0, 2, 8], ![5, 4, 6], ![1, 7, 3]] : Fin 3 → Fin 3 → Fin (3 * 3)) x.1 x.2,
      ![(0, 0), (2, 0), (0, 1), (2, 2), (1, 1), (1, 0), (1, 2), (2, 1), (0, 2)],
      by decide +kernel, by decide +kernel⟩
    (fun n => [![none, none, none], ![some 0, none, none], ![none, none, some 0], ![some 1, none, some 0],
      ![some 1, none, some 2], ![none, some 1, some 2], ![some 0, some 1, some 2], ![none, some 0, some 2],
      ![some 1, some 0, some 2], ![none, some 0, some 1], ![none, some 2, some 1],
      ![some 0, some 2, some 1], ![some 2, none, some 1], ![some 2, some 1, none],
      ![some 2, some 1, some 0], ![none, some 1, some 2]].getD n fun _ => none)
    5 10 (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

end PriorityOrdersThatForceStableMatching
