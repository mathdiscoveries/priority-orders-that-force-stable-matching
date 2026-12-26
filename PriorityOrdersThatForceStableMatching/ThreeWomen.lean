/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module


public import PriorityOrdersThatForceStableMatching.ThreeMen

/-!
# Three women

`Cyc.first_switch` is Lemma 7 of the written proof, on the first switch after the last pair is formed.
`Cyc.false_of_three_women` is Theorem 8: under the condition `Cyc.Mild` there is no periodic run with three
women and any number of men. Women who do not move in the cycle are allowed, so Proposition 3 is not needed
here.
-/

@[expose] public section

namespace PriorityOrdersThatForceStableMatching

namespace Cyc

variable {A B : Type} {C : Cyc A B}

theorem first_switch {k : ℕ} (hk : C.IsLast k) (hAI : ∀ g, C.AI g)
    (hgood : ∀ g, g ≠ C.a k → C.Good g) {z : B} (hz : C.mt k (C.a k) z)
    (hfx : C.Fav (C.a k) (C.b k)) :
    ∃ t y, k < t ∧ (∀ u, k < u → u < t → ¬ C.Sw u) ∧ C.a t ≠ C.a k ∧ C.b t = z ∧ C.mt t (C.a t) y ∧
      C.mt k (C.a t) y ∧ y ≠ C.b k ∧ y ≠ z ∧ C.pw z (C.a k) < C.pw z (C.a t) := by
  obtain ⟨t, hkt, ⟨y, hy⟩, hfirst⟩ := exists_first (C.exists_switch (k + 1))
  have hlt := C.blk_m t y hy
  have hacct := C.acc_formed t
  have hoky := C.mt_ok _ _ _ hy
  have hmx := C.mt_formed k
  -- property (2) of the written proof
  have h2 : ∀ g v, v ≠ z → ∀ n, k ≤ n → n ≤ t → C.Acc n g v → C.Acc k g v := by
    intro g v hv n h1 h3 h4
    refine h4.mono h1 fun u h5 h6 h7 => ?_
    rcases Nat.eq_or_lt_of_le h5 with rfl | h5
    · exact hv (C.uniq_w _ _ _ _ h7 hz)
    · exact hfirst u h5 (by omega) ⟨v, h7⟩
  have hstar : ∀ g v, C.Acc k g v → g ≠ C.a k → ∃ w, C.mt k g w ∧ C.pm g w < C.pm g v :=
    fun g v h1 h3 => hk.star h1 fun h => h3 h.1
  have hsince : C.mt (k + 1) (C.a t) y := by
    by_contra hc
    obtain ⟨u, hu1, hu2, hua, hub, -⟩ := formed hc hkt hy
    have hns := hfirst u hu1 hu2
    have h1 : C.Acc u (C.a t) (C.b t) := hacct.mono_of_no_switch hu2.le fun i h3 h4 =>
      hfirst i (by omega) h4
    have h3 := h1.first fun w hw => absurd ⟨w, hua.symm ▸ hw⟩ hns
    rw [hua, hub] at h3
    have h3' : C.pr (C.a t) y < C.pr (C.a t) (C.b t) := lt_of_le_of_ne h3 fun e => by
      rw [← (C.pr_inj _ _ _ _ e).2] at hlt
      exact lt_irrefl _ hlt
    by_cases hd : C.a t = C.a k
    · have h4 : C.b t ≠ C.b k := fun e => by
        have := h1.mono_of_no_switch hu1 fun i h5 h6 => hfirst i h5 (by omega)
        rw [hd, e] at this
        exact this.not_mt hmx
      have h5 : C.pm (C.a t) (C.b k) < C.pm (C.a t) (C.b t) :=
        lt_of_le_of_ne (hd ▸ hfx _ (hd ▸ hacct.1)) fun e => h4 (C.pm_inj _ _ _ e).symm
      have := hAI _ _ _ _ (hd ▸ C.blk_ok k) hacct.1 hoky h5 hlt
      omega
    · have h4 : ∀ c, C.ok (C.a t) c → C.pm (C.a t) c < C.pm (C.a t) y → c = C.b t := by
        intro c hc h5
        by_contra h6
        rcases Nat.lt_or_ge (C.pm (C.a t) c) (C.pm (C.a t) (C.b t)) with h7 | h7
        · have := (hgood _ hd c _ y hc hacct.1 hoky h7 hlt).1
          omega
        · have h8 : C.pm (C.a t) (C.b t) < C.pm (C.a t) c :=
            lt_of_le_of_ne h7 fun e => h6 (C.pm_inj _ _ _ e).symm
          have := (hgood _ hd _ c y hacct.1 hc hoky h8 h5).2
          omega
      have h5 : C.b t = z := by
        by_contra h5
        obtain ⟨w, hw, hwlt⟩ := hstar _ _ (h2 _ _ h5 u (by omega) hu2.le h1) hd
        have := h4 w (C.mt_ok _ _ _ hw) (hwlt.trans hlt)
        rw [this] at hwlt
        exact lt_irrefl _ hwlt
      have h6 : y ≠ z := fun e => by rw [e, h5] at hlt; exact lt_irrefl _ hlt
      obtain ⟨w, hw, hwlt⟩ := hstar _ _ (h2 _ _ h6 u (by omega) hu2.le (hua ▸ hub ▸ C.acc_formed u)) hd
      have h7 := h4 w (C.mt_ok _ _ _ hw) hwlt
      rw [h7, h5] at hw
      exact hd (C.uniq_m _ _ _ _ hw hz)
  have hd : C.a t ≠ C.a k := fun hd => by
    have := C.uniq_w _ _ _ _ (hd ▸ hsince) hmx
    subst this
    have := hfx _ (hd ▸ hacct.1)
    rw [hd] at hlt
    omega
  have hky : C.mt k (C.a t) y := by
    rcases (C.step k _ _).1 hsince with h | h
    · exact absurd h.1 hd
    · exact h.1
  have hyx : y ≠ C.b k := fun e => hd (C.uniq_m _ _ _ _ (e ▸ hsince) hmx)
  have hyz : y ≠ z := fun e => hd (C.uniq_m _ _ _ _ (e ▸ hky) hz)
  have hbt : C.b t = z := by
    by_contra h5
    obtain ⟨w, hw, hwlt⟩ := hstar _ _ (h2 _ _ h5 t (by omega) le_rfl hacct) hd
    rw [C.uniq_w _ _ _ _ hw hky] at hwlt
    omega
  refine ⟨t, y, hkt, fun u h1 h3 => hfirst u h1 h3, hd, hbt, hy, hky, hyx, hyz, ?_⟩
  by_contra hc
  push Not at hc
  have h5 : C.Acc k (C.a t) z := ⟨hbt ▸ hacct.1, fun h hh => by
    rw [C.uniq_m _ _ _ _ hh hz]
    exact lt_of_le_of_ne hc fun e => hd (C.pw_inj _ _ _ e)⟩
  obtain ⟨w, hw, hwlt⟩ := hstar _ _ h5 hd
  rw [C.uniq_w _ _ _ _ hw hky, ← hbt] at hwlt
  omega

theorem Normal.false_of_three_women (hN : C.Normal)
    (hB : ∀ x z : B, x ≠ z → ∀ y, y ≠ x → y ≠ z → ∀ c, c = x ∨ c = y ∨ c = z) (h : C.Mild) :
    False := by
  obtain ⟨k, hk⟩ := hN.exists_isLast
  obtain ⟨z, hz, hzx, hfx, hgood⟩ := h.last_pair hk
  obtain ⟨t, y, hkt, hns, ham, hbt, hty, hky, hyx, hyz, hmza⟩ := first_switch hk h.ai hgood hz hfx
  have hrec : ∀ N, ∃ n, N ≤ n ∧ C.a n = C.a k ∧ C.b n = C.b k := fun N => by
    obtain ⟨n, h1, h2, h3, -⟩ := C.recur k N
    exact ⟨n, h1, h2, h3⟩
  obtain ⟨a', e, -, hea, hex, hex', hbest⟩ := C.exists_best k 0
  have hpz := C.blk_m k z hz
  have hstar : ∀ g v, C.Acc k g v → g ≠ C.a k ∨ v ≠ C.b k → ∃ w, C.mt k g w ∧ C.pm g w < C.pm g v :=
    fun g v h1 h2 => hk.star h1 fun h3 => h2.elim (fun h => h h3.1) fun h => h h3.2
  have hmx := C.mt_formed k
  have haccmx := C.acc_formed k
  have hokmx := C.blk_ok k
  have hacct := C.acc_formed t
  have htmt := C.mt_formed t
  have hzy := C.blk_m t y hty
  rw [hbt] at hacct hzy htmt
  generalize hm : C.a k = m at *
  generalize hx : C.b k = x at *
  generalize ha : C.a t = a at *
  have hxz : x ≠ z := by rintro rfl; omega
  have hW := hB x z hxz y hyx hyz
  -- Step 1
  have ha' : a' = a := by
    have h1 : a' ≠ m := by
      rintro rfl
      have := hfx _ (hea ▸ C.blk_ok e)
      omega
    have h2 : C.pw x a' < C.pw x m := lt_of_le_of_ne (hbest _ _ hmx) fun e => h1 (C.pw_inj _ _ _ e)
    obtain ⟨w, hw, hwx⟩ := hstar a' x (haccmx.of_lt (C.mt_ok _ _ _ hex) h2) (.inl h1)
    rcases hW w with rfl | rfl | rfl
    · omega
    · exact C.uniq_m _ _ _ _ hw hky
    · exact absurd (C.uniq_m _ _ _ _ hw hz) h1
  subst ha'
  have hokax := C.mt_ok _ _ _ hex
  have hokay := C.mt_ok _ _ _ hky
  have haxm : C.pw x a' < C.pw x m :=
    lt_of_le_of_ne (hbest _ _ hmx) fun e => ham (C.pw_inj _ _ _ e)
  have hyltx : C.pm a' y < C.pm a' x := by
    obtain ⟨w, hw, hwx⟩ := hstar a' x (haccmx.of_lt hokax haxm) (.inl ham)
    rwa [C.uniq_w _ _ _ _ hw hky] at hwx
  -- the men other than `m`, `a` and the partner of `x` are single at time `k`
  have hF1 : ∀ g v, C.ok g v → g ≠ m → g ≠ a' → ¬ C.mt k g x → ∃ i, C.mt k i v ∧ C.pw v i < C.pw v g := by
    intro g v h1 h2 h3 h4
    have hsingle : ∀ w, ¬ C.mt k g w := by
      intro w hw
      rcases hW w with rfl | rfl | rfl
      · exact h4 hw
      · exact h3 (C.uniq_m _ _ _ _ hw hky)
      · exact h2 (C.uniq_m _ _ _ _ hw hz)
    refine exists_better_of_not_acc h1 (fun h5 => ?_) (hsingle v)
    obtain ⟨w, hw, -⟩ := hstar g v h5 (.inl h2)
    exact hsingle w hw
  have hF2 : ∀ n, C.b n = x → C.mt n m x → C.a n = a' := by
    intro n h1 h2
    have h3 := C.blk_w n m (h1.symm ▸ h2)
    have h4 := C.blk_ok n
    rw [h1] at h3 h4
    by_contra h5
    by_cases h6 : C.mt k (C.a n) x
    · have := haccmx.2 _ h6
      omega
    · obtain ⟨i, hi, hlt⟩ := hF1 _ x h4 (fun e => by rw [e] at h3; omega) h5 h6
      have := haccmx.2 _ hi
      omega
  -- Step 2: `a` stays at `y` and `m` at `x` up to the switch at time `t`
  have hayt : ∀ i, k + 1 ≤ i → i ≤ t → C.mt i a' y := fun i h1 h2 => by
    have h3 : C.mt (k + 1) a' y := (C.step k _ _).2 (.inr ⟨hky, by rwa [hm], by rwa [hx]⟩)
    exact stay h3 hty (fun u h4 h5 h6 => hns u h4 h5 ⟨_, h6⟩) h1 h2
  have hmxt : C.mt (t + 1) m x := by
    by_contra hc
    obtain ⟨u, h1, h2, h3, -, h5, -⟩ := hfx.leave hmx (by omega) hc
    have h6 := hF2 u h5 (h3 u h1 le_rfl)
    rcases Nat.lt_or_ge u t with h7 | h7
    · have := C.blk_m u y (h6 ▸ hayt u h1 h7.le)
      rw [h6, h5] at this
      omega
    · have : u = t := by omega
      subst this
      exact hxz (h5.symm.trans hbt)
  have hyempty : ∀ g, ¬ C.mt (t + 1) g y := by
    intro g hg
    rcases (C.step t g y).1 hg with h1 | h1
    · exact hyz (h1.2.trans hbt)
    · exact h1.2.1 ((C.uniq_m _ _ _ _ h1.1 hty).trans ha.symm)
  -- Step 3: `a` takes `x` from `m` at time `s`
  obtain ⟨n₁, hn₁, hn₁a, hn₁b⟩ := hrec (t + 1)
  have hn₁x : ¬ C.mt n₁ m x := fun h1 => (hn₁a ▸ hn₁b ▸ C.acc_formed n₁).not_mt h1
  obtain ⟨s, hts, -, hms, -, hsx, -⟩ := hfx.leave hmxt hn₁ hn₁x
  have hsa := hF2 s hsx (hms s hts le_rfl)
  have hokaz := hacct.1
  have hasingle : ∀ w, ¬ C.mt s a' w := by
    intro w hw
    have := C.blk_m s w (hsa.symm ▸ hw)
    rw [hsa, hsx] at this
    rcases hW w with rfl | rfl | rfl <;> omega
  have hsfirst : ∀ v, C.Acc s a' v → C.pr a' x ≤ C.pr a' v := fun v hv => by
    have := hv.first fun w hw => absurd hw (hasingle w)
    rwa [hsa, hsx] at this
  have hga := hgood a' ham z y x hokaz hokay hokax hzy hyltx
  have hsy : ¬ C.Acc s a' y := fun h1 => by have := hsfirst y h1; omega
  have hsz : ¬ C.Acc s a' z := fun h1 => by have := hsfirst z h1; omega
  obtain ⟨b, hby, hbya⟩ := exists_better_of_not_acc hokay hsy (hasingle y)
  obtain ⟨c, hcz, hcza⟩ := exists_better_of_not_acc hokaz hsz (hasingle z)
  have hmsx := hms s hts le_rfl
  have hbm : b ≠ m := by rintro rfl; exact hyx (C.uniq_w _ _ _ _ hby hmsx)
  have hba : b ≠ a' := by rintro rfl; exact hasingle _ hby
  have hcm : c ≠ m := by rintro rfl; exact hxz (C.uniq_w _ _ _ _ hmsx hcz)
  have hca : c ≠ a' := by rintro rfl; exact hasingle _ hcz
  have hokby := C.mt_ok _ _ _ hby
  have hbx : C.mt k b x := by
    by_contra h1
    obtain ⟨i, hi, hlt⟩ := hF1 b y hokby hbm hba h1
    rw [C.uniq_m _ _ _ _ hi hky] at hlt
    omega
  have hokbx := C.mt_ok _ _ _ hbx
  have hbxy : C.pm b x < C.pm b y := by
    obtain ⟨w, hw, hlt⟩ := hstar b y
      ⟨hokby, fun g hg => C.uniq_m _ _ _ _ hky hg ▸ hbya⟩ (.inl hbm)
    rwa [C.uniq_w _ _ _ _ hw hbx] at hlt
  have hcx : ¬ C.mt k c x := fun h1 => by
    have := C.uniq_m _ _ _ _ h1 hbx
    subst this
    exact hyz (C.uniq_w _ _ _ _ hby hcz)
  have hmzc : C.pw z m < C.pw z c := by
    obtain ⟨i, hi, hlt⟩ := hF1 c z (C.mt_ok _ _ _ hcz) hcm hca hcx
    rwa [C.uniq_m _ _ _ _ hi hz] at hlt
  -- Step 4: the first switch after time `s`
  obtain ⟨t₂, hst₂, hsw₂, hns₂⟩ := exists_first (C.exists_switch s)
  have hst₂' : s < t₂ := lt_of_le_of_ne hst₂ fun e => by
    obtain ⟨w, hw⟩ := hsw₂
    rw [← e, hsa] at hw
    exact hasingle w hw
  have hxa : ∀ n, s + 1 ≤ n → n ≤ t₂ → C.mt n a' x := by
    intro n h1 h2
    have h3 : C.mt (s + 1) a' x := hsa ▸ hsx ▸ C.mt_formed s
    by_contra hc
    obtain ⟨u, h4, h5, h6, h7⟩ := Cyc.leave h3 h1 hc
    have h8 := h6 u h4 le_rfl
    rcases leave_cases h8 h7 with h9 | h9
    · exact hns₂ u (by omega) (by omega) ⟨x, h9.1.symm ▸ h8⟩
    · have h10 := C.blk_w u a' (h9.2.symm ▸ h8)
      rw [h9.2] at h10
      have := hbest (u + 1) _ (h9.2 ▸ C.mt_formed u)
      omega
  have hynt : ∀ n, s + 1 ≤ n → n ≤ t₂ → C.mt n b y → C.b n ≠ y := by
    intro n h1 h2 h3 h4
    have h5 := C.acc_formed n
    have h6 := fun w => C.blk_m n w
    have h7 := fun g v => C.first n g v
    rw [h4] at h5 h6
    have h8 := h5.2 b h3
    have hgm : C.a n = m := by
      by_contra hgm
      have hgb : C.a n ≠ b := fun e => by rw [e] at h8; omega
      obtain ⟨i, hi, hlt⟩ := hF1 (C.a n) y h5.1 hgm (fun e => by rw [e] at h8; omega)
        fun e => hgb (C.uniq_m _ _ _ _ e hbx)
      rw [C.uniq_m _ _ _ _ hi hky] at hlt
      omega
    rw [hgm] at h5 h6 h8
    obtain ⟨w, hw, hwy⟩ := hstar m y
      ⟨h5.1, fun g hg => C.uniq_m _ _ _ _ hky hg ▸ h8.trans hbya⟩ (.inr hyx)
    rw [C.uniq_w _ _ _ _ hw hz] at hwy
    have h9 := h.ai m x z y hokmx (C.mt_ok _ _ _ hz) h5.1 hpz hwy
    have hmsingle : ∀ v, ¬ C.mt n m v := by
      intro v hv
      rcases hW v with rfl | rfl | rfl
      · exact ham (C.uniq_m _ _ _ _ (hxa n h1 h2) hv)
      · exact hbm (C.uniq_m _ _ _ _ h3 hv)
      · have := h6 _ hv
        omega
    have h10 : ¬ C.Acc n m z := fun h10 => by
      have := h10.first fun v hv => absurd hv (hmsingle v)
      rw [hgm, h4] at this
      omega
    obtain ⟨i, hi, hlt⟩ := exists_better_of_not_acc (C.mt_ok _ _ _ hz) h10 (hmsingle z)
    have him : i ≠ m := by rintro rfl; omega
    have hia : i ≠ a' := by rintro rfl; omega
    have hib : i ≠ b := by rintro rfl; exact hyz (C.uniq_w _ _ _ _ h3 hi)
    obtain ⟨j, hj, hlt'⟩ := hF1 i z (C.mt_ok _ _ _ hi) him hia fun e => hib (C.uniq_m _ _ _ _ e hbx)
    rw [C.uniq_m _ _ _ _ hj hz] at hlt'
    omega
  have hyb : ∀ n, s + 1 ≤ n → n ≤ t₂ → C.mt n b y := by
    intro n h1 h2
    induction n, h1 using Nat.le_induction with
    | base => exact (C.step s _ _).2 (.inr ⟨hby, by rwa [hsa], by rwa [hsx]⟩)
    | succ n h1 ih =>
      have h3 := ih (by omega)
      exact (C.step n _ _).2 (.inr ⟨h3, fun e => hns₂ n (by omega) (by omega) ⟨y, e ▸ h3⟩,
        (hynt n h1 (by omega) h3).symm⟩)
  have hxa₂ := hxa t₂ hst₂' le_rfl
  have hyb₂ := hyb t₂ hst₂' le_rfl
  have hacc₂ := C.acc_formed t₂
  have hb₂ : C.b t₂ = z := by
    rcases hW (C.b t₂) with h1 | h1 | h1
    · exfalso
      rw [h1] at hacc₂
      have h2 := hacc₂.2 _ hxa₂
      have h3 := hbest (t₂ + 1) _ (h1 ▸ C.mt_formed t₂)
      omega
    · exact absurd h1 (hynt t₂ hst₂' le_rfl hyb₂)
    · exact h1
  rw [hb₂] at hacc₂
  obtain ⟨w, hw⟩ := hsw₂
  have hwlt := C.blk_m t₂ w hw
  rw [hb₂] at hwlt
  rcases hW w with rfl | rfl | rfl
  · -- `a` cannot take `z`
    rw [C.uniq_m _ _ _ _ hw hxa₂] at hacc₂
    exact hsz (hacc₂.mono_of_no_switch hst₂ hns₂)
  · -- `b` cannot take `z`
    rw [C.uniq_m _ _ _ _ hw hyb₂] at hacc₂ hwlt
    obtain ⟨j, hj1, hj2, hja, hjb, hj⟩ := formed (hyempty b) hts hby
    have hjsingle : ∀ v, ¬ C.mt j b v := by
      intro v hv
      have := C.blk_m j v (hja.symm ▸ hv)
      rw [hja, hjb] at this
      rcases hW v with rfl | rfl | rfl <;> omega
    have hpr : C.pr b z < C.pr b w := by
      rcases Nat.lt_or_ge (C.pm b x) (C.pm b z) with h1 | h1
      · exact (hgood b hbm x z w hokbx hacc₂.1 hokby h1 hwlt).1
      · have h2 : C.pm b z < C.pm b x := lt_of_le_of_ne h1 fun e => hxz (C.pm_inj _ _ _ e).symm
        exact (hgood b hbm z x w hacc₂.1 hokbx hokby h2 hbxy).2
    have h1 : C.Acc j b z := by
      refine hacc₂.mono (by omega) fun i h2 h3 h4 => ?_
      have h5 := C.blk_m i z h4
      rcases Nat.lt_or_ge i s with h6 | h6
      · rcases hW (C.b i) with h7 | h7 | h7
        · have h8 := (C.uniq_m _ _ _ _ (h7 ▸ C.mt_formed i) (hms (i + 1) (by omega) (by omega)))
          have := C.uniq_w _ _ _ _ (h8 ▸ h4) (hms i (by omega) h6.le)
          exact hxz this.symm
        · have h8 := (C.uniq_m _ _ _ _ (h7 ▸ C.mt_formed i) (hj (i + 1) (by omega) (by omega)))
          rcases Nat.eq_or_lt_of_le h2 with rfl | h2
          · exact hjsingle _ (hja ▸ h4)
          · exact hyz (C.uniq_w _ _ _ _ (hj i h2 h6.le) (h8 ▸ h4))
        · rw [h7] at h5
          omega
      · exact hns₂ i h6 h3 ⟨_, h4⟩
    have := h1.first fun v hv => absurd hv (hjsingle v)
    rw [hja, hjb] at this
    omega
  · omega

/-- Theorem 8 of the written proof. -/
theorem false_of_three_women (C : Cyc A B)
    (hB : ∀ x z : B, x ≠ z → ∀ y, y ≠ x → y ≠ z → ∀ c, c = x ∨ c = y ∨ c = z) (h : C.Mild) : False :=
  C.normal_normal.false_of_three_women hB h.normal

end Cyc

end PriorityOrdersThatForceStableMatching
