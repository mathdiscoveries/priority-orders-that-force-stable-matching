/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module


public import PriorityOrdersThatForceStableMatching.FreeTail
public import Mathlib.Data.Fintype.EquivFin

/-!
# Markets without refusals and fewer men than women

`Cyc.restrict` deletes the men who never move and the women whom they hold; this is Lemma 10 of the written
proof, for all such men at once. `Cyc.false_of_top` is Theorem 13: there is no periodic run without refusals
if there are at most as many men as women and the priority list has, for each man, his best `p - 1` women first
and in his preference order, where `p` is the number of men. `Cyc.false_of_three_core` is Theorem 12, for
three men.
-/

@[expose] public section

namespace PriorityOrdersThatForceStableMatching

namespace Cyc

variable {A B : Type}

/-- The man `g` moves at some time of the cycle. -/
def Active (C : Cyc A B) (g : A) : Prop := ∃ n, C.a n = g

/-- The woman `v` is never held by a man who does not move. -/
def Free (C : Cyc A B) (v : B) : Prop := ∀ n g, C.mt n g v → C.Active g

variable {C : Cyc A B}

theorem mt_of_not_active {n : ℕ} {g : A} {v : B} (hg : ¬ C.Active g) (h : C.mt n g v) (n' : ℕ) :
    C.mt n' g v := by
  by_contra hc
  obtain ⟨i, hi, -, -, hmt⟩ := C.recur n n'
  obtain ⟨u, -, -, hu, -⟩ := formed hc hi ((hmt _ _).2 h)
  exact hg ⟨u, hu⟩

theorem free_iff {n : ℕ} {g : A} {v : B} (h : C.mt n g v) : C.Free v ↔ C.Active g := by
  refine ⟨fun hv => hv n g h, fun hg n' g' h' => ?_⟩
  by_contra hc
  exact hc (C.uniq_m _ _ _ _ h (mt_of_not_active hc h' n) ▸ hg)

theorem free_formed (C : Cyc A B) (n : ℕ) : C.Free (C.b n) :=
  (free_iff (C.mt_formed n)).2 ⟨n, rfl⟩

/-- The run of the men who move and of the women whom no other man holds. -/
def restrict (C : Cyc A B) : Cyc {g // C.Active g} {v // C.Free v} where
  mt n g v := C.mt n g v
  pm g v := C.pm g v
  pw v g := C.pw v g
  pr g v := C.pr g v
  ok g v := C.ok g v
  a n := ⟨C.a n, n, rfl⟩
  b n := ⟨C.b n, C.free_formed n⟩
  T := C.T
  T_pos := C.T_pos
  pm_inj g v w h := Subtype.ext (C.pm_inj _ _ _ h)
  pw_inj v g h e := Subtype.ext (C.pw_inj _ _ _ e)
  pr_inj g v h w e := ⟨Subtype.ext (C.pr_inj _ _ _ _ e).1, Subtype.ext (C.pr_inj _ _ _ _ e).2⟩
  uniq_w n g v w h1 h2 := Subtype.ext (C.uniq_w _ _ _ _ h1 h2)
  uniq_m n g h v h1 h2 := Subtype.ext (C.uniq_m _ _ _ _ h1 h2)
  mt_ok n g v h := C.mt_ok _ _ _ h
  per_mt n g v := C.per_mt _ _ _
  per_a n := Subtype.ext (C.per_a n)
  per_b n := Subtype.ext (C.per_b n)
  step n g v := by simp only [C.step, ne_eq, Subtype.ext_iff]
  blk_ok n := C.blk_ok n
  blk_m n w h := C.blk_m n w h
  blk_w n g h := C.blk_w n g h
  first n g v h1 h2 h3 := C.first n g v h1
    (fun w hw => h2 ⟨w, (free_iff hw).2 g.2⟩ hw) fun h hh => h3 ⟨h, (free_iff hh).1 v.2⟩ hh

theorem restrict_active (g : {g // C.Active g}) : ∃ n, C.restrict.a n = g := by
  obtain ⟨g, n, rfl⟩ := g
  exact ⟨n, rfl⟩

/-- No fewer women than men are left if there were no fewer before. -/
theorem card_restrict [Fintype A] [Fintype B] [Fintype {g // C.Active g}] [Fintype {v // C.Free v}] :
    Fintype.card B + Fintype.card {g // C.Active g} ≤
      Fintype.card A + Fintype.card {v // C.Free v} := by
  classical
  have h1 := Fintype.card_subtype_compl C.Active
  have h2 := Fintype.card_subtype_compl C.Free
  have h3 := Fintype.card_subtype_le C.Active
  have h4 := Fintype.card_subtype_le C.Free
  have h5 : Fintype.card {v // ¬ C.Free v} ≤ Fintype.card {g // ¬ C.Active g} := by
    have : ∀ v : {v // ¬ C.Free v}, ∃ g : {g // ¬ C.Active g}, C.mt 0 g v := by
      rintro ⟨v, hv⟩
      simp only [Free, not_forall] at hv
      obtain ⟨n, g, h, hg⟩ := hv
      exact ⟨⟨g, hg⟩, mt_of_not_active hg h 0⟩
    choose f hf using this
    exact Fintype.card_le_of_injective f fun v w e =>
      Subtype.ext (C.uniq_w _ _ _ _ (hf v) (e ▸ hf w))
  omega

/-- Used to count the best women of a man. -/
theorem card_rank_lt {X : Type} [Fintype X] {f : X → ℕ} (hf : Function.Injective f) {j : ℕ}
    (hj : j ≤ Fintype.card X) :
    (Finset.univ.filter fun v => (Finset.univ.filter fun u => f u < f v).card < j).card = j := by
  classical
  let r : X → ℕ := fun v => (Finset.univ.filter fun u => f u < f v).card
  have hmono : ∀ v w, f v < f w → r v < r w := by
    intro v w h
    refine Finset.card_lt_card (Finset.ssubset_iff_of_subset ?_ |>.2 ⟨v, by simpa using h, by simp⟩)
    intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    exact hu.trans h
  have hinj : Function.Injective r := by
    intro v w e
    by_contra hne
    rcases lt_trichotomy (f v) (f w) with h | h | h
    · have := hmono v w h; omega
    · exact hne (hf h)
    · have := hmono w v h; omega
  have hlt : ∀ v, r v < Fintype.card X := by
    intro v
    refine Finset.card_lt_univ_of_notMem (x := v) (by simp)
  have himg : Finset.univ.image r = Finset.range (Fintype.card X) := by
    refine Finset.eq_of_subset_of_card_le (fun i hi => ?_) ?_
    · obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hi
      exact Finset.mem_range.2 (hlt v)
    · rw [Finset.card_image_of_injective _ hinj, Finset.card_range, Finset.card_univ]
  have h1 : (Finset.univ.filter fun v => r v < j).image r = Finset.range j := by
    ext i
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact hv
    · intro hi
      have : i ∈ Finset.univ.image r := himg ▸ Finset.mem_range.2 (by omega)
      obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 this
      exact ⟨v, hi, rfl⟩
  have h2 := congrArg Finset.card h1
  rwa [Finset.card_image_of_injective _ hinj, Finset.card_range] at h2

/-- Theorem 13 of the written proof. -/
theorem false_of_top [Fintype A] [Fintype B] (C : Cyc A B) (hfree : ∀ g v, C.ok g v)
    (hcard : Fintype.card A ≤ Fintype.card B)
    (htop : ∀ g v w, C.pm g v < C.pm g w →
      (Finset.univ.filter fun u => C.pm g u < C.pm g v).card + 1 < Fintype.card A →
      C.pr g v < C.pr g w) : False := by
  classical
  have hcr := card_restrict (C := C)
  have hpos : 0 < Fintype.card {g // C.Active g} := Fintype.card_pos_iff.2 ⟨⟨_, 0, rfl⟩⟩
  let core : {g // C.Active g} → Finset {v // C.Free v} := fun g => Finset.univ.filter fun v =>
    (Finset.univ.filter fun u => C.restrict.pm g u < C.restrict.pm g v).card <
      Fintype.card {g // C.Active g} - 1
  have hmem : ∀ g v, v ∈ core g ↔
      (Finset.univ.filter fun u => C.restrict.pm g u < C.restrict.pm g v).card <
        Fintype.card {g // C.Active g} - 1 := fun g v => by simp [core]
  have hdown : ∀ g v w, w ∈ core g → C.restrict.pm g v ≤ C.restrict.pm g w → v ∈ core g := by
    intro g v w hw h
    rw [hmem] at hw ⊢
    refine lt_of_le_of_lt (Finset.card_le_card fun u hu => ?_) hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    exact lt_of_lt_of_le hu h
  have hpr : ∀ g v w, v ∈ core g → C.restrict.pm g v < C.restrict.pm g w →
      C.restrict.pr g v < C.restrict.pr g w := by
    intro g v w hv h
    refine htop g v w h ?_
    rw [hmem] at hv
    -- the women better than `v` are the free ones and at most `card B - card {v // C.Free v}` others
    have h1 : (Finset.univ.filter fun u => C.pm g u < C.pm g v).card ≤
        (Finset.univ.filter fun u => C.restrict.pm g u < C.restrict.pm g v).card +
          (Finset.univ.filter fun u => ¬ C.Free u).card := by
      rw [← Finset.card_image_of_injective (Finset.univ.filter fun u =>
        C.restrict.pm g u < C.restrict.pm g v) Subtype.val_injective]
      refine le_trans (Finset.card_le_card fun u hu => ?_) (Finset.card_union_le _ _)
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      by_cases hf : C.Free u
      · exact .inl ⟨⟨u, hf⟩, hu, rfl⟩
      · exact .inr hf
    have h2 := Fintype.card_subtype_compl C.Free
    have h3 : (Finset.univ.filter fun u => ¬ C.Free u).card = Fintype.card {v // ¬ C.Free v} :=
      (Fintype.card_subtype _).symm
    have h4 := Fintype.card_subtype_le C.Free
    omega
  refine Core.false_of_incr (C := C.restrict) (core := core) ⟨fun g v => hfree _ _, fun g => ?_,
    fun g v c hv hc => ?_, fun g v hv => .inr fun c hc => ?_, fun g u v w hw h1 h2 => ?_⟩
    restrict_active fun g v w hw h => ?_
  · have := card_rank_lt (f := C.restrict.pm g) (fun v w e => C.restrict.pm_inj _ _ _ e)
      (j := Fintype.card {g // C.Active g} - 1) (by omega)
    change (Finset.univ.filter _).card + 1 = _
    rw [this]
    omega
  · refine hpr g c v hc ?_
    by_contra h
    exact hv (hdown g v c hc (not_lt.1 h))
  · by_contra h
    exact hv (hdown g v c hc (not_lt.1 h))
  · exact hpr g v w (hdown g v w hw h2.le) h2
  · exact hpr g v w (hdown g v w hw h.le) h

/-- Theorem 12 of the written proof. The last condition says that every man other than one who has his
favourite after another core woman on the list has his two best women as core women. -/
theorem false_of_three_core [Fintype A] (C : Cyc A B) {core : A → Finset B} (hC : C.Core core)
    (hA : Fintype.card A = 3)
    (htop : ∀ m x z, C.Fav m x → z ∈ core m → C.pr m z < C.pr m x → ∀ g, g ≠ m →
      ∀ c ∈ core g, ∀ v, v ∉ core g → C.pm g c < C.pm g v) : False := by
  classical
  by_cases hact : ∀ g, ∃ i, C.a i = g
  swap
  · -- at most two men move
    push Not at hact
    obtain ⟨g₀, hg₀⟩ := hact
    have h1 : Fintype.card {g // C.Active g} ≤ 2 := by
      have := Fintype.card_subtype_lt (p := C.Active) (x := g₀) fun ⟨i, hi⟩ => hg₀ i hi
      omega
    let x : {g // C.Active g} := ⟨C.a 0, 0, rfl⟩
    by_cases h2 : ∃ y, y ≠ x
    · obtain ⟨y, hy⟩ := h2
      refine C.restrict.false_of_two_men (x := x) (y := y) fun v => ?_
      by_contra hc
      push Not at hc
      have := (Fintype.two_lt_card_iff).2 ⟨v, x, y, hc.1, hc.2, hy.symm⟩
      omega
    · push Not at h2
      exact C.restrict.false_of_two_men (x := x) (y := x) fun v => .inl (h2 v)
  have hall : ∀ m a : A, a ≠ m → ∃ b, b ≠ m ∧ b ≠ a ∧ ∀ c, c = m ∨ c = a ∨ c = b := by
    intro m a ham
    have h1 : ((Finset.univ.erase m).erase a).card = 1 := by
      rw [Finset.card_erase_of_mem (by simp [ham]), Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, hA]
    obtain ⟨b, hb⟩ := Finset.card_eq_one.1 h1
    have h2 : ∀ c, c ∈ (Finset.univ.erase m).erase a ↔ c = b := by simp [hb]
    simp only [Finset.mem_erase, Finset.mem_univ, and_true] at h2
    refine ⟨b, ((h2 b).2 rfl).2, ((h2 b).2 rfl).1, fun c => ?_⟩
    by_cases h3 : c = m
    · exact .inl h3
    · by_cases h4 : c = a
      · exact .inr (.inl h4)
      · exact .inr (.inr ((h2 c).1 ⟨h4, h3⟩))
  obtain ⟨k, z, -, hmax, hz, hzc, hfx, hzx⟩ := hC.last_pair hact
  have hbestc := htop _ _ _ hfx hzc hzx
  have hrec : ∀ N, ∃ n, N ≤ n ∧ C.a n = C.a k ∧ C.b n = C.b k := fun N => by
    obtain ⟨n, h1, h2, h3, -⟩ := C.recur k N
    exact ⟨n, h1, h2, h3⟩
  have hpz := C.blk_m k z hz
  have hstar : ∀ g v, C.Acc k g v → C.pr g v < C.pr (C.a k) (C.b k) →
      ∃ w, C.mt k g w ∧ C.pm g w < C.pm g v := by
    intro g v h1 h2
    by_contra hc
    push Not at hc
    have := h1.first fun w hw => lt_of_le_of_ne (hc w hw) fun e =>
      h1.not_mt (C.pm_inj _ _ _ e ▸ hw)
    omega
  -- a man other than `m` who takes a woman from another man takes a core woman
  have htake : ∀ n g h, C.a n = g → g ≠ C.a k → C.mt n h (C.b n) →
      C.b n ∈ core g ∧ C.pr g (C.b n) < C.pr (C.a k) (C.b k) := by
    rintro n g h rfl hg hh
    have hhn : h ≠ C.a n := fun e => by
      have := C.blk_w n h hh
      rw [e] at this
      exact lt_irrefl _ this
    have h1 : C.b n ∈ core (C.a n) := by
      by_contra hbo
      refine hC.outer_free hbo (fun y hy hyc => ?_) hhn hbo hh
      have h2 := hbestc _ hg y hyc _ hbo
      have h3 := C.blk_m n y hy
      omega
    exact ⟨h1, lt_of_le_of_ne (hmax n fun h => h.2 h1) fun e => hg (C.pr_inj _ _ _ _ e).1⟩
  -- for a man other than `C.a k`, at most one woman outranks any given core woman in his preferences
  have hsecond : ∀ g, g ≠ C.a k → ∀ v c c', v ∈ core g → C.pm g c < C.pm g v → C.pm g c' < C.pm g v →
      c = c' := by
    intro g hg v c c' hv h1 h2
    by_contra hne
    have h3 : ({v, c, c'} : Finset B) ⊆ core g := by
      intro u hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl
      · exact hv
      · by_contra h; have := hbestc g hg v hv u h; omega
      · by_contra h; have := hbestc g hg v hv u h; omega
    have h4 := Finset.card_le_card h3
    rw [Finset.card_eq_three.2 ⟨v, c, c', by rintro rfl; omega, by rintro rfl; omega, hne, rfl⟩] at h4
    have := hC.card g
    omega
  have hmx := C.mt_formed k
  have haccmx := C.acc_formed k
  have hfree := hC.free
  generalize hm : C.a k = m at *
  generalize hx : C.b k = x at *
  have hxz : x ≠ z := by rintro rfl; omega
  -- `a` takes `x` from `m` at time `t`
  obtain ⟨n₁, hn₁, hn₁a, hn₁b⟩ := hrec (k + 1)
  have hn₁x : ¬ C.mt n₁ m x := fun h1 => (hn₁a ▸ hn₁b ▸ C.acc_formed n₁).not_mt h1
  obtain ⟨t, hkt, -, hmt, htm, htx, -⟩ := hfx.leave hmx hn₁ hn₁x
  have hta := C.acc_formed t
  have htw := fun w => C.blk_m t w
  have hax := htake t _ m rfl htm (htx.symm ▸ hmt t hkt le_rfl)
  rw [htx] at hta htw hax
  generalize ha : C.a t = a at *
  obtain ⟨b, hbm, hba, hthree⟩ := hall m a htm
  have haxm : C.pw x a < C.pw x m := hta.2 m (hmt t hkt le_rfl)
  obtain ⟨y, hay, hyx⟩ := hstar a x (haccmx.of_lt (hfree _ _) haxm) hax.2
  have hyx' : y ≠ x := by rintro rfl; omega
  have hyz : y ≠ z := by rintro rfl; exact htm (C.uniq_m _ _ _ _ hay hz)
  have hbest : ∀ c, C.pm a c < C.pm a x → c = y := fun c hc => hsecond a htm x c y hax.1 hc hyx
  have hfay : C.Fav a y := fun w _ => by
    by_contra hc
    push Not at hc
    have := hbest w (hc.trans hyx)
    subst this
    omega
  -- `b` takes `y` from `a` at time `r`
  have hty : ¬ C.mt t a y := fun h1 => by have := htw y h1; omega
  obtain ⟨r, hkr, hrt, har, hra, hry, -⟩ := hfay.leave hay (by omega) hty
  have hkr' : k < r := lt_of_le_of_ne hkr (by rintro rfl; exact hyx' (hry.symm.trans hx))
  have hrm : C.a r ≠ m := fun h1 => (hfx.not_move (hmt r hkr' (by omega))) h1
  have hrb : C.a r = b := ((hthree _).resolve_left hrm).resolve_left hra
  have hrb' := C.acc_formed r
  have hrw := fun w => C.blk_m r w
  have hby := htake r b a hrb hbm (hry.symm ▸ har r hkr le_rfl)
  rw [hrb, hry] at hrb'
  rw [hrb, hry] at hrw
  rw [hry] at hby
  have hbya : C.pw y b < C.pw y a := hrb'.2 a (har r hkr le_rfl)
  obtain ⟨u, hbu, huy⟩ := hstar b y ⟨hfree _ _, fun g hg => C.uniq_m _ _ _ _ hay hg ▸ hbya⟩ hby.2
  have hux : u = x := by
    by_contra hux
    have h1 : C.dual.Acc r y b := ⟨hfree _ _, hrw⟩
    have h2 := h1.mono (s := k) hkr fun i h3 h4 h5 => by
      have h5 : C.mt i b (C.b i) := h5
      have h6 := C.blk_w i b h5
      rcases hthree (C.a i) with h7 | h7 | h7
      · rcases Nat.eq_or_lt_of_le h3 with rfl | h3
        · rw [hx] at h5
          exact hux (C.uniq_w _ _ _ _ hbu h5)
        · exact hfx.not_move (hmt i h3 (by omega)) h7
      · exact hfay.not_move (har i h3 h4.le) h7
      · rw [h7] at h6
        exact lt_irrefl _ h6
    have : C.pm b y < C.pm b u := h2.2 u hbu
    omega
  subst hux
  have hmb : C.pw u m < C.pw u b := haccmx.2 b hbu
  have hmr := hmt r hkr' hrt.le
  have hbest' : ∀ c, C.pm b c < C.pm b y → c = u := fun c hc => hsecond b hbm y c u hby.1 hc huy
  -- the run after `r`
  have hb1 : C.mt (r + 1) b y := hrb ▸ hry ▸ C.mt_formed r
  have hm1 : C.mt (r + 1) m u := hmt (r + 1) (by omega) (by omega)
  have ha1 : ∀ v, ¬ C.mt (r + 1) a v := by
    intro v hv
    rcases (C.step r a v).1 hv with h1 | h1
    · exact hra h1.1.symm
    · have := C.uniq_w _ _ _ _ h1.1 (har r hkr le_rfl)
      exact h1.2.2 (this.trans hry.symm)
  have hnext : C.a (r + 1) = a ∧ C.b (r + 1) = u := by
    have h1 := C.acc_formed (r + 1)
    have h2 := fun w => C.blk_m (r + 1) w
    have h4 : C.a (r + 1) = a := by
      rcases hthree (C.a (r + 1)) with h5 | h5 | h5
      · exact absurd h5 (hfx.not_move hm1)
      · exact h5
      · exfalso
        rw [h5] at h1 h2
        have h6 := hbest' _ (h2 y hb1)
        rw [h6] at h1
        have := h1.2 m hm1
        omega
    refine ⟨h4, ?_⟩
    rw [h4] at h1 h2
    by_contra h5
    have h6 : C.Acc (r + 1) a u := ⟨hfree _ _, fun g hg => C.uniq_m _ _ _ _ hm1 hg ▸ haxm⟩
    have h7 := h6.first fun w hw => absurd hw (ha1 w)
    rw [h4] at h7
    have h8 : C.b (r + 1) ≠ y := fun h8 => by
      rw [h8] at h1
      have := h1.2 b hb1
      omega
    have h9 : C.b (r + 1) ∉ core a := fun h9 => by
      have h10 : C.pm a u < C.pm a (C.b (r + 1)) := by
        refine lt_of_le_of_ne ?_ fun e => h5 (C.pm_inj _ _ _ e).symm
        by_contra h
        push Not at h
        exact h8 (hbest _ h)
      exact hyx' (hsecond a htm _ y u h9 (hyx.trans h10) h10)
    have := hC.early _ _ _ h9 hax.1
    omega
  -- from now on only `m` moves
  have hinv : ∀ n, r + 2 ≤ n → C.mt n a u ∧ C.mt n b y := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base =>
      refine ⟨hnext.1 ▸ hnext.2 ▸ C.mt_formed (r + 1), (C.step (r + 1) _ _).2 (.inr ⟨hb1, ?_, ?_⟩)⟩
      · rw [hnext.1]; exact hba
      · rw [hnext.2]; exact hyx'
    | succ n hn ih =>
      obtain ⟨h1, h2⟩ := ih
      have h3 := C.acc_formed n
      have h4 := fun w => C.blk_m n w
      have hnm : C.a n = m := by
        rcases hthree (C.a n) with h5 | h5 | h5
        · exact h5
        · exfalso
          rw [h5] at h3 h4
          have h6 := hbest _ (h4 u h1)
          rw [h6] at h3
          have := h3.2 b h2
          omega
        · exfalso
          rw [h5] at h3 h4
          have h6 := hbest' _ (h4 y h2)
          rw [h6] at h3
          have := h3.2 a h1
          omega
      rw [hnm] at h3 h4
      have hnu : C.b n ≠ u := fun h5 => by
        rw [h5] at h3
        have := h3.2 a h1
        omega
      have hny : C.b n ≠ y := fun h5 => by
        rw [h5] at h3 h4
        have h6 := h3.2 b h2
        have hacc : C.Acc k m y :=
          ⟨hfree _ _, fun g hg => C.uniq_m _ _ _ _ hay hg ▸ h6.trans hbya⟩
        have huy' : C.pm m u < C.pm m y := lt_of_le_of_ne (hfx y (hfree _ _)) fun e =>
          hyx' (C.pm_inj _ _ _ e).symm
        have hwy : C.pm m z < C.pm m y := by
          refine lt_of_le_of_ne ?_ fun e => hyz (C.pm_inj _ _ _ e).symm
          by_contra h7
          push Not at h7
          have h8 := hC.incr _ _ _ _ hzc huy' h7
          obtain ⟨w, hw, hwlt⟩ := hstar m y hacc (h8.trans hzx)
          rw [C.uniq_w _ _ _ _ hw hz] at hwlt
          omega
        have h7 : C.pr m z < C.pr m y := by
          by_cases hyc : y ∈ core m
          · exact hC.incr _ _ _ _ hyc hpz hwy
          · exact hC.early _ _ _ hyc hzc
        have h8 : C.Acc n m z := ⟨hfree _ _, fun g hg => by
          exfalso
          rcases hthree g with rfl | rfl | rfl
          · have := h4 z hg
            omega
          · exact hxz (C.uniq_w _ _ _ _ h1 hg)
          · exact hyz (C.uniq_w _ _ _ _ h2 hg)⟩
        have h9 := h8.first fun v hv => hwy.trans (h4 v hv)
        rw [hnm, h5] at h9
        omega
      refine ⟨(C.step n _ _).2 (.inr ⟨h1, ?_, hnu.symm⟩), (C.step n _ _).2 (.inr ⟨h2, ?_, hny.symm⟩)⟩
      · rw [hnm]; exact htm
      · rw [hnm]; exact hbm
  obtain ⟨n, hn, h1, h2⟩ := hrec (r + 2)
  have h3 := C.blk_w n a (h2.symm ▸ (hinv n hn).1)
  rw [h1, h2] at h3
  omega

end Cyc

end PriorityOrdersThatForceStableMatching
