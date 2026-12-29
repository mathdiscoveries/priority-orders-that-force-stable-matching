/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.Push

/-!
# Periodic runs

`Cyc A B` is a periodic run of the priority dynamics with set of men `A` and set of women `B`: who is matched
with whom at each time `n`, and the pair `(a n, b n)` that is formed between the times `n` and `n + 1`.
Rankings and priorities are functions to `ℕ`, and smaller is better or earlier. The structure is symmetric
in the two sides, and `Cyc.dual` exchanges them.

The file has the tools that all later arguments use: a woman's situation gets worse only when her partner
switches away from her, a cycle contains a switch, a partner is lost by leaving or by being dumped, and the
pair of lowest priority among the pairs formed in the cycle.
-/

@[expose] public section

namespace PriorityOrdersThatForceStableMatching

/-- A periodic run. `mt n g v` says that `g` and `v` are matched at time `n`, `pm` and `pw` are the rankings
of the men and of the women, `pr` is the priority of the pairs, `ok` is acceptability, `T` is a period, and
`(a n, b n)` is the first blocking pair at time `n`, which is formed next. -/
structure Cyc (A B : Type) where
  mt : ℕ → A → B → Prop
  pm : A → B → ℕ
  pw : B → A → ℕ
  pr : A → B → ℕ
  ok : A → B → Prop
  a : ℕ → A
  b : ℕ → B
  T : ℕ
  T_pos : 0 < T
  pm_inj : ∀ g v w, pm g v = pm g w → v = w
  pw_inj : ∀ v g h, pw v g = pw v h → g = h
  pr_inj : ∀ g v h w, pr g v = pr h w → g = h ∧ v = w
  uniq_w : ∀ n g v w, mt n g v → mt n g w → v = w
  uniq_m : ∀ n g h v, mt n g v → mt n h v → g = h
  mt_ok : ∀ n g v, mt n g v → ok g v
  per_mt : ∀ n g v, mt (n + T) g v ↔ mt n g v
  per_a : ∀ n, a (n + T) = a n
  per_b : ∀ n, b (n + T) = b n
  step : ∀ n g v, mt (n + 1) g v ↔ (g = a n ∧ v = b n) ∨ (mt n g v ∧ g ≠ a n ∧ v ≠ b n)
  blk_ok : ∀ n, ok (a n) (b n)
  blk_m : ∀ n w, mt n (a n) w → pm (a n) (b n) < pm (a n) w
  blk_w : ∀ n g, mt n g (b n) → pw (b n) (a n) < pw (b n) g
  first : ∀ n g v, ok g v → (∀ w, mt n g w → pm g v < pm g w) → (∀ h, mt n h v → pw v g < pw v h) →
    pr (a n) (b n) ≤ pr g v

namespace Cyc

variable {A B : Type} (C : Cyc A B)

/-- The same run with the two sides exchanged. -/
def dual : Cyc B A where
  mt n v g := C.mt n g v
  pm := C.pw
  pw := C.pm
  pr v g := C.pr g v
  ok v g := C.ok g v
  a := C.b
  b := C.a
  T := C.T
  T_pos := C.T_pos
  pm_inj := C.pw_inj
  pw_inj := C.pm_inj
  pr_inj g v h w e := (C.pr_inj _ _ _ _ e).symm
  uniq_w n g v w := C.uniq_m n v w g
  uniq_m n g h v := C.uniq_w n v g h
  mt_ok n g v := C.mt_ok n v g
  per_mt n g v := C.per_mt n v g
  per_a := C.per_b
  per_b := C.per_a
  step n g v := by
    rw [C.step]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2, h3⟩)
      exacts [.inl ⟨h2, h1⟩, .inr ⟨h1, h3, h2⟩]
    · rintro (⟨h1, h2⟩ | ⟨h1, h2, h3⟩)
      exacts [.inl ⟨h2, h1⟩, .inr ⟨h1, h3, h2⟩]
  blk_ok := C.blk_ok
  blk_m := C.blk_w
  blk_w := C.blk_m
  first n g v h1 h2 h3 := C.first n v g h1 h3 h2

/-- The woman `v` accepts the man `g` at time `n`: the pair is acceptable and `v` is single or prefers `g`
to her partner. -/
def Acc (n : ℕ) (g : A) (v : B) : Prop := C.ok g v ∧ ∀ h, C.mt n h v → C.pw v g < C.pw v h

/-- The step at time `n` is a switch: the man who forms the pair was matched before. -/
def Sw (n : ℕ) : Prop := ∃ y, C.mt n (C.a n) y

/-- `g` ranks `v` at least as high as every acceptable woman. The definition does not ask that `v` herself is
acceptable. -/
def Fav (g : A) (v : B) : Prop := ∀ w, C.ok g w → C.pm g v ≤ C.pm g w

variable {C}

theorem per_mt' (n j : ℕ) (g : A) (v : B) : C.mt (n + j * C.T) g v ↔ C.mt n g v := by
  induction j with
  | zero => simp
  | succ j ih => rw [Nat.succ_mul, ← add_assoc, C.per_mt, ih]

theorem per_a' (n j : ℕ) : C.a (n + j * C.T) = C.a n := by
  induction j with
  | zero => simp
  | succ j ih => rw [Nat.succ_mul, ← add_assoc, C.per_a, ih]

theorem per_b' (n j : ℕ) : C.b (n + j * C.T) = C.b n := by
  induction j with
  | zero => simp
  | succ j ih => rw [Nat.succ_mul, ← add_assoc, C.per_b, ih]

/-- Every time recurs arbitrarily late. -/
theorem recur (C : Cyc A B) (n N : ℕ) : ∃ n', N ≤ n' ∧ C.a n' = C.a n ∧ C.b n' = C.b n ∧
    ∀ g v, C.mt n' g v ↔ C.mt n g v := by
  refine ⟨n + N * C.T, ?_, per_a' n N, per_b' n N, per_mt' n N⟩
  have := Nat.le_mul_of_pos_right N C.T_pos
  omega

theorem mt_formed (C : Cyc A B) (n : ℕ) : C.mt (n + 1) (C.a n) (C.b n) :=
  (C.step n _ _).2 (.inl ⟨rfl, rfl⟩)

theorem acc_formed (C : Cyc A B) (n : ℕ) : C.Acc n (C.a n) (C.b n) := ⟨C.blk_ok n, C.blk_w n⟩

theorem Acc.not_mt {n : ℕ} {g : A} {v : B} (h : C.Acc n g v) : ¬ C.mt n g v :=
  fun h' => lt_irrefl _ (h.2 g h')

/-- The first blocking pair in terms of `Acc`. -/
theorem Acc.first {n : ℕ} {g : A} {v : B} (h : C.Acc n g v)
    (hg : ∀ w, C.mt n g w → C.pm g v < C.pm g w) : C.pr (C.a n) (C.b n) ≤ C.pr g v :=
  C.first n g v h.1 hg h.2

theorem Acc.of_lt {n : ℕ} {g h : A} {v : B} (hh : C.Acc n h v) (hg : C.ok g v)
    (hl : C.pw v g < C.pw v h) : C.Acc n g v :=
  ⟨hg, fun k hk => hl.trans (hh.2 k hk)⟩

/-- Used to name the partner of a woman who refuses a man. -/
theorem exists_better_of_not_acc {n : ℕ} {g : A} {v : B} (hok : C.ok g v) (h : ¬ C.Acc n g v)
    (hg : ¬ C.mt n g v) : ∃ h, C.mt n h v ∧ C.pw v h < C.pw v g := by
  by_contra hc
  push Not at hc
  exact h ⟨hok, fun k hk => lt_of_le_of_ne (hc k hk) fun e => hg (C.pw_inj _ _ _ e ▸ hk)⟩

/-- Monotonicity for one step. -/
theorem Acc.pred {n : ℕ} {g : A} {v : B} (h : C.Acc (n + 1) g v) (hs : ¬ C.mt n (C.a n) v) :
    C.Acc n g v := by
  refine ⟨h.1, fun k hk => ?_⟩
  have hka : k ≠ C.a n := fun e => hs (e ▸ hk)
  by_cases hv : v = C.b n
  · subst hv
    exact (h.2 _ (C.mt_formed n)).trans (C.blk_w n k hk)
  · exact h.2 k ((C.step n k v).2 (.inr ⟨hk, hka, hv⟩))

/-- Monotonicity: if nobody switches away from `v` from time `s` to time `t`, a man whom she accepts at time
`t` was accepted at time `s`. -/
theorem Acc.mono {s t : ℕ} {g : A} {v : B} (h : C.Acc t g v) (hst : s ≤ t)
    (hs : ∀ u, s ≤ u → u < t → ¬ C.mt u (C.a u) v) : C.Acc s g v := by
  induction t, hst using Nat.le_induction with
  | base => exact h
  | succ t hst ih => exact ih (h.pred (hs t hst (Nat.lt_succ_self t))) fun u h1 h2 => hs u h1 (by omega)

theorem Acc.mono_of_no_switch {s t : ℕ} {g : A} {v : B} (h : C.Acc t g v) (hst : s ≤ t)
    (hs : ∀ u, s ≤ u → u < t → ¬ C.Sw u) : C.Acc s g v :=
  h.mono hst fun u h1 h2 h3 => hs u h1 h2 ⟨v, h3⟩

/-- The first time from `N` on with a property. -/
theorem exists_first {Q : ℕ → Prop} {N : ℕ} (h : ∃ n, N ≤ n ∧ Q n) :
    ∃ n, N ≤ n ∧ Q n ∧ ∀ u, N ≤ u → u < n → ¬ Q u := by
  classical
  refine ⟨Nat.find h, (Nat.find_spec h).1, (Nat.find_spec h).2, fun u h1 h2 h3 => ?_⟩
  exact Nat.find_min h h2 ⟨h1, h3⟩

/-- The woman taken in the cycle is left by a partner at some later time. -/
theorem exists_left (C : Cyc A B) (n N : ℕ) :
    ∃ u, N ≤ u ∧ C.mt u (C.a u) (C.b n) := by
  obtain ⟨n', hn', ha, hb, -⟩ := C.recur n N
  by_contra hc
  push Not at hc
  have h1 : C.Acc (n' + C.T) (C.a n') (C.b n') := by
    have := C.acc_formed (n' + C.T)
    rwa [C.per_a, C.per_b] at this
  have h2 := h1.mono (s := n' + 1) (by have := C.T_pos; omega) fun u h1 _ => hb ▸ hc u (by omega)
  exact h2.not_mt (C.mt_formed n')

/-- Lemma 1 of the written proof: switches occur arbitrarily late. -/
theorem exists_switch (C : Cyc A B) (N : ℕ) : ∃ n, N ≤ n ∧ C.Sw n := by
  obtain ⟨u, hu, h⟩ := C.exists_left 0 N
  exact ⟨u, hu, _, h⟩

/-- The first time at which a partner is lost. -/
theorem leave {s t : ℕ} {g : A} {v : B} (hs : C.mt s g v) (hst : s ≤ t) (ht : ¬ C.mt t g v) :
    ∃ u, s ≤ u ∧ u < t ∧ (∀ i, s ≤ i → i ≤ u → C.mt i g v) ∧ ¬ C.mt (u + 1) g v := by
  obtain ⟨n, h1, h2, h3⟩ := exists_first (Q := fun n => ¬ C.mt n g v) ⟨t, hst, ht⟩
  have hn : n ≠ s := by rintro rfl; exact h2 hs
  have hnt : n ≤ t := by
    by_contra hc
    exact h3 t hst (by omega) ht
  refine ⟨n - 1, by omega, by omega, fun i hi hi' => ?_, ?_⟩
  · by_contra hc
    exact h3 i hi (by omega) hc
  · rwa [Nat.sub_add_cancel (by omega)]

theorem leave_cases {t : ℕ} {g : A} {v : B} (h : C.mt t g v) (h' : ¬ C.mt (t + 1) g v) :
    (C.a t = g ∧ C.b t ≠ v) ∨ (C.a t ≠ g ∧ C.b t = v) := by
  rw [C.step] at h'
  push Not at h'
  by_cases h1 : g = C.a t
  · exact .inl ⟨h1.symm, fun h2 => h'.1 h1 h2.symm⟩
  · exact .inr ⟨fun h2 => h1 h2.symm, (h'.2 h h1).symm⟩

/-- A man at his favourite does not move. -/
theorem Fav.not_move {t : ℕ} {g : A} {v : B} (hf : C.Fav g v) (h : C.mt t g v) : C.a t ≠ g := by
  rintro rfl
  exact absurd (C.blk_m t v h) (not_lt.2 (hf _ (C.blk_ok t)))

/-- A man loses his favourite only by being dumped. -/
theorem Fav.leave {s t : ℕ} {g : A} {v : B} (hf : C.Fav g v) (hs : C.mt s g v) (hst : s ≤ t)
    (ht : ¬ C.mt t g v) :
    ∃ u, s ≤ u ∧ u < t ∧ (∀ i, s ≤ i → i ≤ u → C.mt i g v) ∧ C.a u ≠ g ∧ C.b u = v ∧
      ¬ C.mt (u + 1) g v := by
  obtain ⟨u, h1, h2, h3, h4⟩ := Cyc.leave hs hst ht
  have h5 := hf.not_move (h3 u h1 le_rfl)
  rcases leave_cases (h3 u h1 le_rfl) h4 with h | h
  · exact absurd h.1 h5
  · exact ⟨u, h1, h2, h3, h5, h.2, h4⟩

/-- The last formation of a pair that is matched at time `t` and was not matched at time `s`. -/
theorem formed {s t : ℕ} {g : A} {v : B} (hs : ¬ C.mt s g v) (hst : s ≤ t) (ht : C.mt t g v) :
    ∃ u, s ≤ u ∧ u < t ∧ C.a u = g ∧ C.b u = v ∧ ∀ i, u < i → i ≤ t → C.mt i g v := by
  induction t, hst using Nat.le_induction with
  | base => exact absurd ht hs
  | succ t hst ih =>
    rcases (C.step t g v).1 ht with ⟨h1, h2⟩ | ⟨h1, -, -⟩
    · exact ⟨t, hst, Nat.lt_succ_self t, h1.symm, h2.symm, fun i hi hi' =>
        (show i = t + 1 by omega) ▸ ht⟩
    · obtain ⟨u, h2, h3, h4, h5, h6⟩ := ih h1
      refine ⟨u, h2, by omega, h4, h5, fun i hi hi' => ?_⟩
      rcases Nat.lt_or_ge t i with h | h
      · exact (show i = t + 1 by omega) ▸ ht
      · exact h6 i hi h

/-- If `v` is not left between two times at which she holds `g`, she holds him all the time. -/
theorem stay {s t : ℕ} {g : A} {v : B} (hs : C.mt s g v) (ht : C.mt t g v)
    (h : ∀ u, s ≤ u → u < t → ¬ C.mt u (C.a u) v) {i : ℕ} (hi : s ≤ i) (hi' : i ≤ t) :
    C.mt i g v := by
  by_contra hc
  obtain ⟨u, h1, h2, h3, h4, -⟩ := formed hc hi' ht
  have : C.Acc u g v := h3 ▸ h4 ▸ C.acc_formed u
  exact (this.mono (hi.trans h1) fun j h5 h6 => h j h5 (by omega)).not_mt hs

/-- Among the steps with a periodic property there is one whose pair comes last on the priority list. -/
theorem exists_last (C : Cyc A B) {S : ℕ → Prop} (hS : ∀ n, S (n + C.T) ↔ S n) (h : ∃ n, S n) :
    ∃ k, S k ∧ ∀ n, S n → C.pr (C.a n) (C.b n) ≤ C.pr (C.a k) (C.b k) := by
  classical
  have hmod : ∀ n, S (n % C.T) ∧ C.a (n % C.T) = C.a n ∧ C.b (n % C.T) = C.b n ∨ ¬ S n := by
    intro n
    have hS' : ∀ i j, S (i + j * C.T) ↔ S i := by
      intro i j
      induction j with
      | zero => simp
      | succ j ih => rw [Nat.succ_mul, ← add_assoc, hS, ih]
    have h1 := hS' (n % C.T) (n / C.T)
    have h2 := per_a' (C := C) (n % C.T) (n / C.T)
    have h3 := per_b' (C := C) (n % C.T) (n / C.T)
    rw [Nat.mod_add_div'] at h1 h2 h3
    by_cases hn : S n
    · exact .inl ⟨h1.1 hn, h2.symm, h3.symm⟩
    · exact .inr hn
  obtain ⟨n₀, hn₀⟩ := h
  have hne : ((Finset.range C.T).filter S).Nonempty := by
    refine ⟨n₀ % C.T, Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.mod_lt _ C.T_pos), ?_⟩⟩
    exact ((hmod n₀).resolve_right (not_not.2 hn₀)).1
  obtain ⟨k, hk, hmax⟩ := Finset.exists_max_image _ (fun n => C.pr (C.a n) (C.b n)) hne
  refine ⟨k, (Finset.mem_filter.1 hk).2, fun n hn => ?_⟩
  obtain ⟨h1, h2, h3⟩ := (hmod n).resolve_right (not_not.2 hn)
  have := hmax (n % C.T) (Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.mod_lt _ C.T_pos), h1⟩)
  rwa [h2, h3] at this

/-- The best partner of a woman who is taken in the cycle leaves her for a better woman. -/
theorem exists_best (C : Cyc A B) (n N : ℕ) :
    ∃ h t, N ≤ t ∧ C.a t = h ∧ C.mt t h (C.b n) ∧ C.pm h (C.b t) < C.pm h (C.b n) ∧
      ∀ i g, C.mt i g (C.b n) → C.pw (C.b n) h ≤ C.pw (C.b n) g := by
  classical
  have hex : ∃ r i g, C.mt i g (C.b n) ∧ C.pw (C.b n) g = r := ⟨_, n + 1, C.a n, C.mt_formed n, rfl⟩
  obtain ⟨i, h, hi, hr⟩ := Nat.find_spec hex
  have hbest : ∀ i g, C.mt i g (C.b n) → C.pw (C.b n) h ≤ C.pw (C.b n) g := fun i' g' h' => by
    rw [hr]
    exact Nat.find_min' hex ⟨i', g', h', rfl⟩
  obtain ⟨i', hi', -, -, hmt⟩ := C.recur i N
  obtain ⟨n', hn', ha, hb, -⟩ := C.recur n i'
  have h1 : C.mt i' h (C.b n) := (hmt _ _).2 hi
  have h2 : ¬ C.mt n' h (C.b n) := fun hc => by
    have h3 := C.blk_w n' h (hb ▸ hc)
    have h4 := hbest (n + 1) _ (C.mt_formed n)
    rw [ha, hb] at h3
    omega
  obtain ⟨u, h3, -, h5, h6⟩ := leave h1 hn' h2
  have h7 := h5 u h3 le_rfl
  rcases leave_cases h7 h6 with ⟨h8, -⟩ | ⟨-, h8⟩
  · subst h8
    exact ⟨_, u, by omega, rfl, h7, C.blk_m u _ h7, hbest⟩
  · have h9 := C.blk_w u h (h8 ▸ h7)
    have h10 := hbest (u + 1) _ (h8 ▸ C.mt_formed u)
    rw [h8] at h9
    omega

/-! ### Normal form -/

/-- Lemma 2 of the written proof, the normal form: only the pairs formed in the cycle are acceptable. -/
def Normal (C : Cyc A B) : Prop := ∀ g v, C.ok g v → ∃ n, C.a n = g ∧ C.b n = v

/-- The same run in which only the pairs formed in the cycle count. Pairs that are matched all the time are
erased. -/
def normal (C : Cyc A B) : Cyc A B where
  mt n g v := C.mt n g v ∧ ∃ i, C.a i = g ∧ C.b i = v
  pm := C.pm
  pw := C.pw
  pr := C.pr
  ok g v := ∃ i, C.a i = g ∧ C.b i = v
  a := C.a
  b := C.b
  T := C.T
  T_pos := C.T_pos
  pm_inj := C.pm_inj
  pw_inj := C.pw_inj
  pr_inj := C.pr_inj
  uniq_w n g v w h1 h2 := C.uniq_w n g v w h1.1 h2.1
  uniq_m n g h v h1 h2 := C.uniq_m n g h v h1.1 h2.1
  mt_ok n g v h := h.2
  per_mt n g v := by rw [C.per_mt]
  per_a := C.per_a
  per_b := C.per_b
  step n g v := by
    rw [C.step]
    constructor
    · rintro ⟨h1 | h1, h2⟩
      exacts [.inl h1, .inr ⟨⟨h1.1, h2⟩, h1.2⟩]
    · rintro (h1 | h1)
      exacts [⟨.inl h1, n, h1.1.symm, h1.2.symm⟩, ⟨.inr ⟨h1.1.1, h1.2⟩, h1.1.2⟩]
  blk_ok n := ⟨n, rfl, rfl⟩
  blk_m n w h := C.blk_m n w h.1
  blk_w n g h := C.blk_w n g h.1
  first := by
    have key : ∀ n i g v, C.mt n g v → (C.a i = g ∨ C.b i = v) → ∃ j, C.a j = g ∧ C.b j = v := by
      intro n i g v h hi
      obtain ⟨i', hi', ha, hb, -⟩ := C.recur i n
      obtain ⟨n', hn', -, -, hmt⟩ := C.recur n (i' + 1)
      by_cases h1 : C.mt (i' + 1) g v
      · rcases (C.step i' g v).1 h1 with h2 | h2
        · exact ⟨i', h2.1.symm, h2.2.symm⟩
        · rcases hi with h3 | h3
          · exact absurd (ha.trans h3).symm h2.2.1
          · exact absurd (hb.trans h3).symm h2.2.2
      · obtain ⟨u, -, -, h2, h3, -⟩ := formed h1 hn' ((hmt _ _).2 h)
        exact ⟨u, h2, h3⟩
    rintro n g v ⟨i, rfl, rfl⟩ h1 h2
    exact C.first n _ _ (C.blk_ok i) (fun w hw => h1 w ⟨hw, key n i _ _ hw (.inl rfl)⟩)
      fun h hh => h2 h ⟨hh, key n i _ _ hh (.inr rfl)⟩

theorem normal_normal (C : Cyc A B) : C.normal.Normal := fun _ _ h => h

theorem ok_of_normal (C : Cyc A B) {g : A} {v : B} (h : C.normal.ok g v) : C.ok g v := by
  obtain ⟨i, rfl, rfl⟩ := h
  exact C.blk_ok i

/-- The pair formed at time `k` has the lowest priority among all acceptable pairs. In normal form these are the
pairs formed in the cycle. -/
def IsLast (C : Cyc A B) (k : ℕ) : Prop := ∀ g v, C.ok g v → C.pr g v ≤ C.pr (C.a k) (C.b k)

theorem Normal.exists_isLast (h : C.Normal) : ∃ k, C.IsLast k := by
  obtain ⟨k, -, hk⟩ := C.exists_last (S := fun _ => True) (fun _ => Iff.rfl) ⟨0, trivial⟩
  refine ⟨k, fun g v hg => ?_⟩
  obtain ⟨n, rfl, rfl⟩ := h g v hg
  exact hk n trivial

/-- The property marked (∗) in Section 1 of the written proof. -/
theorem IsLast.star {k : ℕ} (hk : C.IsLast k) {g : A} {v : B} (h : C.Acc k g v)
    (hne : ¬ (g = C.a k ∧ v = C.b k)) : ∃ w, C.mt k g w ∧ C.pm g w < C.pm g v := by
  by_contra hc
  push Not at hc
  have h1 := h.first fun w hw => lt_of_le_of_ne (hc w hw) fun e => by
    obtain rfl := C.pm_inj _ _ _ e
    exact h.not_mt hw
  exact hne (C.pr_inj _ _ _ _ (le_antisymm (hk g v h.1) h1))

end Cyc

end PriorityOrdersThatForceStableMatching
