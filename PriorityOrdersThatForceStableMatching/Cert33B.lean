/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PriorityOrdersThatForceStableMatching.Certificates

/-!
# Certificates for three men and three women, part 2

Markets 18 to 34 of Lemma 19 of the written proof, in the order of its table. The name `cert_abc` gives the
numbers `a`, `b`, `c` of the three words in the list `word3`.
-/

@[expose] public section

namespace PriorityOrdersThatForceStableMatching

theorem cert_111 :
    ¬ SettlesFromEmpty Complete ![word3 1, word3 1, word3 1] :=
  not_settlesFromEmpty_of_table
    ![word3 2, word3 3, word3 2]
    ![word3 1, word3 2, word3 3]
    ⟨fun x => (![![7, 3, 4], ![6, 2, 0], ![8, 1, 5]] : Fin 3 → Fin 3 → Fin (3 * 3)) x.1 x.2,
      ![(1, 2), (2, 1), (1, 1), (0, 1), (0, 2), (2, 2), (1, 0), (0, 0), (2, 0)],
      by decide +kernel, by decide +kernel⟩
    (fun n => [![none, none, none], ![none, some 2, none], ![none, some 2, some 1], ![some 1, some 2, none],
      ![some 1, none, some 2], ![none, some 1, some 2], ![none, some 0, some 2], ![none, some 0, some 1],
      ![none, some 2, some 1]].getD n fun _ => none)
    2 6 (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem cert_112 :
    ¬ SettlesFromEmpty Complete ![word3 1, word3 1, word3 2] :=
  not_settlesFromEmpty_of_table
    ![word3 5, word3 3, word3 4]
    ![word3 4, word3 2, word3 5]
    ⟨fun x => (![![6, 7, 5], ![8, 3, 2], ![4, 1, 0]] : Fin 3 → Fin 3 → Fin (3 * 3)) x.1 x.2,
      ![(2, 2), (2, 1), (1, 2), (1, 1), (2, 0), (0, 2), (0, 0), (0, 1), (1, 0)],
      by decide +kernel, by decide +kernel⟩
    (fun n => [![none, none, none], ![none, none, some 2], ![none, none, some 1], ![none, some 2, some 1],
      ![some 0, some 2, some 1], ![some 1, some 2, none], ![some 1, none, some 2], ![none, some 1, some 2],
      ![some 0, some 1, some 2], ![none, some 0, some 2], ![none, some 0, some 1],
      ![none, some 2, some 1]].getD n fun _ => none)
    3 8 (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem cert_113 :
    ¬ SettlesFromEmpty Complete ![word3 1, word3 1, word3 3] :=
  not_settlesFromEmpty_of_table
    ![word3 1, word3 5, word3 1]
    ![word3 2, word3 0, word3 1]
    ⟨fun x => (![![4, 5, 6], ![7, 8, 0], ![3, 2, 1]] : Fin 3 → Fin 3 → Fin (3 * 3)) x.1 x.2,
      ![(1, 2), (2, 2), (2, 1), (2, 0), (0, 0), (0, 1), (0, 2), (1, 0), (1, 1)],
      by decide +kernel, by decide +kernel⟩
    (fun n => [![none, none, none], ![none, some 2, none], ![none, none, some 2], ![none, none, some 0],
      ![none, some 2, some 0], ![some 0, some 2, none], ![some 0, none, some 2], ![none, some 0, some 2],
      ![some 1, some 0, some 2], ![some 2, some 0, none], ![some 2, some 0, some 1],
      ![some 2, some 1, none], ![some 2, some 1, some 0], ![some 0, some 1, none],
      ![some 0, some 2, none]].getD n fun _ => none)
    5 9 (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem cert_114 :
    ¬ SettlesFromEmpty Complete ![word3 1, word3 1, word3 4] :=
  not_settlesFromEmpty_of_table
    ![word3 5, word3 3, word3 4]
    ![word3 5, word3 2, word3 5]
    ⟨fun x => (![![6, 7, 0], ![8, 5, 2], ![1, 3, 4]] : Fin 3 → Fin 3 → Fin (3 * 3)) x.1 x.2,
      ![(0, 2), (2, 0), (1, 2), (2, 1), (2, 2), (1, 1), (0, 0), (0, 1), (1, 0)],
      by decide +kernel, by decide +kernel⟩
    (fun n => [![none, none, none], ![some 2, none, none], ![some 2, none, some 0], ![none, some 2, some 0],
      ![none, some 2, some 1], ![some 0, some 2, some 1], ![some 1, some 2, none],
      ![some 1, some 2, some 0], ![some 1, none, some 2], ![none, some 1, some 2],
      ![some 0, some 1, some 2], ![none, some 0, some 2], ![none, some 0, some 1],
      ![some 2, some 0, some 1], ![none, some 2, some 1]].getD n fun _ => none)
    4 10 (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem cert_115 :
    ¬ SettlesFromEmpty Complete ![word3 1, word3 1, word3 5] :=
  not_settlesFromEmpty_of_table
    ![word3 2, word3 5, word3 2]
    ![word3 3, word3 4, word3 3]
    ⟨fun x => (![![8, 0, 3], ![5, 6, 2], ![4, 7, 1]] : Fin 3 → Fin 3 → Fin (3 * 3)) x.1 x.2,
      ![(0, 1), (2, 2), (1, 2), (0, 2), (2, 0), (1, 0), (1, 1), (2, 1), (0, 0)],
      by decide +kernel, by decide +kernel⟩
    (fun n => [![none, none, none], ![some 1, none, none], ![some 1, none, some 2], ![some 1, none, some 0],
      ![some 1, some 2, some 0], ![none, some 2, some 1], ![some 2, none, some 1],
      ![some 2, some 0, some 1], ![some 2, some 1, none], ![none, some 1, some 2], ![none, some 1, some 0],
      ![none, some 2, some 0], ![some 1, some 2, some 0]].getD n fun _ => none)
    4 8 (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem cert_122 :
    ¬ SettlesFromEmpty Complete ![word3 1, word3 2, word3 2] :=
  not_settlesFromEmpty_of_table
    ![word3 3, word3 1, word3 4]
    ![word3 4, word3 1, word3 5]
    ⟨fun x => (![![2, 1, 0], ![7, 8, 3], ![6, 5, 4]] : Fin 3 → Fin 3 → Fin (3 * 3)) x.1 x.2,
      ![(0, 2), (0, 1), (0, 0), (1, 2), (2, 2), (2, 1), (2, 0), (1, 0), (1, 1)],
      by decide +kernel, by decide +kernel⟩
    (fun n => [![none, none, none], ![some 2, none, none], ![none, some 2, none], ![some 1, some 2, none],
      ![some 0, some 2, none], ![some 0, none, some 2], ![some 0, none, some 1], ![some 2, none, some 1],
      ![none, some 2, some 1], ![some 1, some 2, none]].getD n fun _ => none)
    3 6 (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem cert_123 :
    ¬ SettlesFromEmpty Complete ![word3 1, word3 2, word3 3] :=
  not_settlesFromEmpty_of_table
    ![word3 1, word3 3, word3 2]
    ![word3 5, word3 1, word3 0]
    ⟨fun x => (![![0, 1, 8], ![3, 6, 5], ![2, 7, 4]] : Fin 3 → Fin 3 → Fin (3 * 3)) x.1 x.2,
      ![(0, 0), (0, 1), (2, 0), (1, 0), (2, 2), (1, 2), (1, 1), (2, 1), (0, 2)],
      by decide +kernel, by decide +kernel⟩
    (fun n => [![none, none, none], ![some 0, none, none], ![none, none, some 0], ![some 1, none, some 0],
      ![some 1, some 2, some 0], ![some 2, none, some 0], ![some 2, some 1, some 0],
      ![some 2, none, some 1], ![some 0, none, some 1], ![none, some 0, some 1], ![some 1, some 0, none],
      ![some 1, none, some 0]].getD n fun _ => none)
    3 8 (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem cert_124 :
    ¬ SettlesFromEmpty Complete ![word3 1, word3 2, word3 4] :=
  not_settlesFromEmpty_of_table
    ![word3 1, word3 2, word3 2]
    ![word3 4, word3 0, word3 0]
    ⟨fun x => (![![0, 7, 8], ![3, 4, 5], ![6, 2, 1]] : Fin 3 → Fin 3 → Fin (3 * 3)) x.1 x.2,
      ![(0, 0), (2, 2), (2, 1), (1, 0), (1, 1), (1, 2), (2, 0), (0, 1), (0, 2)],
      by decide +kernel, by decide +kernel⟩
    (fun n => [![none, none, none], ![some 0, none, none], ![some 0, none, some 2], ![some 0, none, some 1],
      ![none, some 0, some 1], ![none, some 1, none], ![some 0, some 1, none], ![some 0, some 1, some 2],
      ![none, some 1, some 0], ![some 1, none, some 0], ![some 1, some 0, none], ![some 1, some 0, some 2],
      ![some 2, some 0, none], ![some 2, some 0, some 1], ![some 2, some 1, none],
      ![some 0, some 1, none]].getD n fun _ => none)
    6 9 (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem cert_125 :
    ¬ SettlesFromEmpty Complete ![word3 1, word3 2, word3 5] :=
  not_settlesFromEmpty_of_table
    ![word3 0, word3 2, word3 4]
    ![word3 5, word3 5, word3 0]
    ⟨fun x => (![![1, 5, 2], ![3, 6, 8], ![0, 7, 4]] : Fin 3 → Fin 3 → Fin (3 * 3)) x.1 x.2,
      ![(2, 0), (0, 0), (0, 2), (1, 0), (2, 2), (0, 1), (1, 1), (2, 1), (1, 2)],
      by decide +kernel, by decide +kernel⟩
    (fun n => [![none, none, none], ![none, none, some 0], ![some 2, none, some 0], ![some 1, none, some 0],
      ![some 1, none, some 2], ![some 0, none, some 2], ![none, some 0, some 2], ![some 2, some 0, none],
      ![some 2, none, some 0]].getD n fun _ => none)
    2 6 (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem cert_133 :
    ¬ SettlesFromEmpty Complete ![word3 1, word3 3, word3 3] :=
  not_settlesFromEmpty_of_table
    ![word3 4, word3 3, word3 3]
    ![word3 1, word3 2, word3 0]
    ⟨fun x => (![![2, 1, 5], ![0, 4, 7], ![3, 6, 8]] : Fin 3 → Fin 3 → Fin (3 * 3)) x.1 x.2,
      ![(1, 0), (0, 1), (0, 0), (2, 0), (1, 1), (0, 2), (2, 1), (1, 2), (2, 2)],
      by decide +kernel, by decide +kernel⟩
    (fun n => [![none, none, none], ![none, some 0, none], ![some 1, some 0, none], ![some 1, none, some 0],
      ![none, some 1, some 0], ![some 0, some 1, none], ![some 2, some 1, none], ![some 2, some 0, none],
      ![some 1, some 0, none]].getD n fun _ => none)
    2 6 (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem cert_134 :
    ¬ SettlesFromEmpty Complete ![word3 1, word3 3, word3 4] :=
  not_settlesFromEmpty_of_table
    ![word3 5, word3 2, word3 3]
    ![word3 0, word3 2, word3 4]
    ⟨fun x => (![![6, 7, 1], ![0, 8, 5], ![4, 2, 3]] : Fin 3 → Fin 3 → Fin (3 * 3)) x.1 x.2,
      ![(1, 0), (0, 2), (2, 1), (2, 2), (2, 0), (1, 2), (0, 0), (0, 1), (1, 1)],
      by decide +kernel, by decide +kernel⟩
    (fun n => [![none, none, none], ![none, some 0, none], ![some 2, some 0, none], ![some 2, some 0, some 1],
      ![none, some 0, some 2], ![some 0, none, some 2], ![some 0, some 2, none], ![some 0, some 2, some 1],
      ![some 1, some 2, none], ![some 1, some 0, none], ![some 2, some 0, none]].getD n fun _ => none)
    2 8 (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem cert_135 :
    ¬ SettlesFromEmpty Complete ![word3 1, word3 3, word3 5] :=
  not_settlesFromEmpty_of_table
    ![word3 0, word3 3, word3 3]
    ![word3 5, word3 1, word3 0]
    ⟨fun x => (![![0, 8, 7], ![2, 5, 6], ![3, 1, 4]] : Fin 3 → Fin 3 → Fin (3 * 3)) x.1 x.2,
      ![(0, 0), (2, 1), (1, 0), (2, 0), (2, 2), (1, 1), (1, 2), (0, 2), (0, 1)],
      by decide +kernel, by decide +kernel⟩
    (fun n => [![none, none, none], ![some 0, none, none], ![some 0, none, some 1], ![none, some 0, some 1],
      ![none, none, some 0], ![none, none, some 2], ![some 0, none, some 2], ![none, some 0, some 2],
      ![none, some 2, none], ![some 0, some 2, none], ![some 0, some 2, some 1], ![none, some 2, some 0],
      ![some 2, none, some 0], ![some 2, some 1, some 0], ![some 1, none, some 0], ![some 1, none, some 2],
      ![some 0, none, some 2]].getD n fun _ => none)
    6 10 (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem cert_144 :
    ¬ SettlesFromEmpty Complete ![word3 1, word3 4, word3 4] :=
  not_settlesFromEmpty_of_table
    ![word3 0, word3 3, word3 0]
    ![word3 4, word3 2, word3 0]
    ⟨fun x => (![![0, 5, 3], ![8, 4, 7], ![2, 6, 1]] : Fin 3 → Fin 3 → Fin (3 * 3)) x.1 x.2,
      ![(0, 0), (2, 2), (2, 0), (0, 2), (1, 1), (0, 1), (2, 1), (1, 2), (1, 0)],
      by decide +kernel, by decide +kernel⟩
    (fun n => [![none, none, none], ![some 0, none, none], ![some 0, none, some 2], ![none, none, some 0],
      ![some 2, none, some 0], ![some 2, some 1, some 0], ![some 2, some 0, none], ![some 1, some 0, none],
      ![some 1, some 0, some 2], ![some 1, some 2, none], ![some 0, some 2, none], ![none, some 2, some 0],
      ![some 2, none, some 0]].getD n fun _ => none)
    4 8 (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem cert_145 :
    ¬ SettlesFromEmpty Complete ![word3 1, word3 4, word3 5] :=
  not_settlesFromEmpty_of_table
    ![word3 3, word3 2, word3 5]
    ![word3 4, word3 1, word3 2]
    ⟨fun x => (![![5, 1, 0], ![7, 4, 3], ![2, 6, 8]] : Fin 3 → Fin 3 → Fin (3 * 3)) x.1 x.2,
      ![(0, 2), (0, 1), (2, 0), (1, 2), (1, 1), (0, 0), (2, 1), (1, 0), (2, 2)],
      by decide +kernel, by decide +kernel⟩
    (fun n => [![none, none, none], ![some 2, none, none], ![some 2, none, some 0], ![none, some 2, some 0],
      ![some 1, some 2, some 0], ![some 1, some 0, none], ![some 2, some 0, none], ![some 2, some 1, none],
      ![some 2, some 1, some 0], ![some 2, none, some 1], ![none, some 2, some 1], ![some 1, some 2, none],
      ![some 1, some 2, some 0]].getD n fun _ => none)
    4 8 (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem cert_155 :
    ¬ SettlesFromEmpty Complete ![word3 1, word3 5, word3 5] :=
  not_settlesFromEmpty_of_table
    ![word3 5, word3 4, word3 2]
    ![word3 0, word3 4, word3 3]
    ⟨fun x => (![![2, 3, 0], ![5, 8, 6], ![4, 7, 1]] : Fin 3 → Fin 3 → Fin (3 * 3)) x.1 x.2,
      ![(0, 2), (2, 2), (0, 0), (0, 1), (2, 0), (1, 0), (1, 2), (2, 1), (1, 1)],
      by decide +kernel, by decide +kernel⟩
    (fun n => [![none, none, none], ![some 2, none, none], ![none, none, some 2], ![some 0, none, some 2],
      ![some 1, none, some 2], ![some 1, none, some 0], ![some 2, none, some 0], ![some 2, some 0, none],
      ![none, some 0, some 2], ![some 0, none, some 2]].getD n fun _ => none)
    3 6 (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem cert_223 :
    ¬ SettlesFromEmpty Complete ![word3 2, word3 2, word3 3] :=
  not_settlesFromEmpty_of_table
    ![word3 4, word3 2, word3 3]
    ![word3 0, word3 3, word3 1]
    ⟨fun x => (![![8, 7, 5], ![1, 3, 6], ![0, 2, 4]] : Fin 3 → Fin 3 → Fin (3 * 3)) x.1 x.2,
      ![(2, 0), (1, 0), (2, 1), (1, 1), (2, 2), (0, 2), (1, 2), (0, 1), (0, 0)],
      by decide +kernel, by decide +kernel⟩
    (fun n => [![none, none, none], ![none, none, some 0], ![none, some 0, none], ![none, some 0, some 1],
      ![none, some 0, some 2], ![none, some 1, some 2], ![some 2, some 1, none], ![some 2, some 1, some 0],
      ![some 1, none, some 0], ![some 1, some 0, none], ![none, some 0, some 1]].getD n fun _ => none)
    3 7 (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem cert_224 :
    ¬ SettlesFromEmpty Complete ![word3 2, word3 2, word3 4] :=
  not_settlesFromEmpty_of_table
    ![word3 3, word3 3, word3 0]
    ![word3 4, word3 3, word3 3]
    ⟨fun x => (![![5, 8, 7], ![0, 4, 1], ![3, 6, 2]] : Fin 3 → Fin 3 → Fin (3 * 3)) x.1 x.2,
      ![(1, 0), (1, 2), (2, 2), (2, 0), (1, 1), (0, 0), (2, 1), (0, 2), (0, 1)],
      by decide +kernel, by decide +kernel⟩
    (fun n => [![none, none, none], ![none, some 0, none], ![none, some 2, none], ![none, none, some 2],
      ![none, some 0, some 2], ![none, some 0, some 1], ![none, some 2, some 1], ![none, some 2, some 0],
      ![some 2, none, some 0], ![some 2, some 0, none], ![none, some 0, some 2]].getD n fun _ => none)
    4 6 (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

end PriorityOrdersThatForceStableMatching
