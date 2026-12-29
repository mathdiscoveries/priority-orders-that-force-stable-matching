/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module


public import PriorityOrdersThatForceStableMatching.Dynamics

/-!
# Simulating a small market inside a larger one

`Embeds` says that a market `M` with priority list `P` contains a smaller market `M₀` with list `P₀`: its men
are placed by `i`, its women by `j`. Acceptability and the women's relative rankings of these men agree, and the
men's relative rankings and the priorities agree on the acceptable pairs. Some pairs of new
people may be frozen: each of the two is the favourite of the other. Every acceptable pair that contains a new
person and nobody from a frozen pair either comes later on the list than all acceptable pairs of the small
market, or consists of an old man and a new woman who is worse for him than all women of the small market whom he accepts.

`Embeds.not_settles`: if the small market does not settle from the empty matching, the large one does not
settle from the matching that consists of the frozen pairs. `exists_frozen` says when that matching is
reached from the empty one. These are the arguments in Lemmas 14 to 18 of the written proof.
-/

@[expose] public section

namespace PriorityOrdersThatForceStableMatching

variable {p q p₀ q₀ : ℕ}

/-- The market `M₀` with the list `P₀` sits inside `M` with the list `P`; `fz` are the frozen pairs. -/
structure Embeds (M : Market p q) (P : Priority p q) (M₀ : Market p₀ q₀) (P₀ : Priority p₀ q₀)
    (i : Fin p₀ → Fin p) (j : Fin q₀ → Fin q) (fz : Fin p → Fin q → Prop) : Prop where
  i_inj : Function.Injective i
  j_inj : Function.Injective j
  mrank : ∀ g v w, M₀.ok g v → M₀.ok g w → (M.mrank (i g) (j v) < M.mrank (i g) (j w) ↔ M₀.mrank g v < M₀.mrank g w)
  wrank : ∀ v g h, M.wrank (j v) (i g) < M.wrank (j v) (i h) ↔ M₀.wrank v g < M₀.wrank v h
  ok : ∀ g v, M.ok (i g) (j v) ↔ M₀.ok g v
  prio : ∀ g v h w, M₀.ok g v → M₀.ok h w →
    (P (i g, j v) < P (i h, j w) ↔ P₀ (g, v) < P₀ (h, w))
  fz_m : ∀ m w, fz m w → ∀ w', M.mrank m w ≤ M.mrank m w'
  fz_w : ∀ m w, fz m w → ∀ m', M.wrank w m ≤ M.wrank w m'
  fz_i : ∀ m w, fz m w → ∀ g, i g ≠ m
  fz_j : ∀ m w, fz m w → ∀ v, j v ≠ w
  new : ∀ m w, M.ok m w → (¬ ∃ g v, i g = m ∧ j v = w) →
    (∃ w', fz m w') ∨ (∃ m', fz m' w) ∨ (∀ g v, M₀.ok g v → P (i g, j v) < P (m, w)) ∨
      ∃ g, i g = m ∧ (∀ v, j v ≠ w) ∧ ∀ v, M₀.ok g v → M.mrank m (j v) < M.mrank m w

variable {M : Market p q} {P : Priority p q} {M₀ : Market p₀ q₀} {P₀ : Priority p₀ q₀}
  {i : Fin p₀ → Fin p} {j : Fin q₀ → Fin q} {fz : Fin p → Fin q → Prop}

/-- What holds along the run of the large market: the frozen pairs are matched, any matched old women
are held by old men, an old man who holds a new woman prefers all his acceptable old ones, and the
matched old pairs form a matching `ν` on the run of the small market. -/
structure Follows (M : Market p q) (M₀ : Market p₀ q₀) (P₀ : Priority p₀ q₀) (i : Fin p₀ → Fin p)
    (j : Fin q₀ → Fin q) (fz : Fin p → Fin q → Prop) (μ : Fin p → Option (Fin q))
    (ν : Fin p₀ → Option (Fin q₀)) : Prop where
  run : Relation.ReflTransGen (Step M₀ P₀) (fun _ => none) ν
  old : ∀ g v, μ (i g) = some (j v) ↔ ν g = some v
  frozen : ∀ m w, fz m w → μ m = some w
  men : ∀ g w, μ (i g) = some w → (∃ v, j v = w) ∨
    ∀ v, M₀.ok g v → M.mrank (i g) (j v) < M.mrank (i g) w
  women : ∀ m v, μ m = some (j v) → ∃ g, i g = m

theorem reach_isMatching {μ₀ ν : Fin p → Option (Fin q)} (h₀ : IsMatching M μ₀)
    (h : Relation.ReflTransGen (Step M P) μ₀ ν) : IsMatching M ν := by
  induction h with
  | refl => exact h₀
  | tail _ hs ih => exact hs.isMatching ih

theorem Embeds.blocks_iff (E : Embeds M P M₀ P₀ i j fz) {μ : Fin p → Option (Fin q)}
    {ν : Fin p₀ → Option (Fin q₀)} (F : Follows M M₀ P₀ i j fz μ ν) (g : Fin p₀) (v : Fin q₀) :
    Blocks M μ (i g) (j v) ↔ Blocks M₀ ν g v := by
  have hν := reach_isMatching (isMatching_none M₀) F.run
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨(E.ok g v).1 h1, fun v' h => (E.mrank g v v' ((E.ok g v).1 h1) (hν.1 _ _ h)).1 (h2 _ ((F.old g v').2 h)),
      fun h hh => (E.wrank v g h).1 (h3 _ ((F.old h v).2 hh))⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨(E.ok g v).2 h1, fun w hw => ?_, fun m hm => ?_⟩
    · rcases F.men g w hw with ⟨v', rfl⟩ | h
      · exact (E.mrank g v v' h1 (hν.1 _ _ ((F.old g v').1 hw))).2 (h2 _ ((F.old g v').1 hw))
      · exact h v h1
    · obtain ⟨h, rfl⟩ := F.women m v hm
      exact (E.wrank v g h).2 (h3 _ ((F.old h v).1 hm))

theorem Embeds.step (E : Embeds M P M₀ P₀ i j fz) (h₀ : ¬ Settles M₀ P₀ fun _ => none)
    {μ μ' : Fin p → Option (Fin q)} {ν : Fin p₀ → Option (Fin q₀)} (F : Follows M M₀ P₀ i j fz μ ν)
    (h : Step M P μ μ') : ∃ ν', Follows M M₀ P₀ i j fz μ' ν' := by
  have hν := reach_isMatching (isMatching_none M₀) F.run
  obtain ⟨g₀, v₀, hb₀⟩ : ∃ g v, Blocks M₀ ν g v := by
    by_contra hc
    push Not at hc
    exact h₀ ⟨ν, F.run, hν, hc⟩
  obtain ⟨m, w, hb, hf, rfl⟩ := h
  have hle := hf _ _ ((E.blocks_iff F g₀ v₀).2 hb₀)
  -- frozen people are in no blocking pair
  have hfm : ∀ w', ¬ fz m w' := fun w' h =>
    absurd (hb.2.1 w' (F.frozen _ _ h)) (not_lt.2 (E.fz_m _ _ h w))
  have hfw : ∀ m', ¬ fz m' w := fun m' h =>
    absurd (hb.2.2 m' (F.frozen _ _ h)) (not_lt.2 (E.fz_w _ _ h m))
  have hfrozen : ∀ m' w', fz m' w' →
      (if m' = m then some w else if μ m' = some w then none else μ m') = some w' := by
    intro m' w' h
    have h1 : m' ≠ m := by rintro rfl; exact hfm _ h
    have h2 : w' ≠ w := by rintro rfl; exact hfw _ h
    rw [ite_eq_right h1, F.frozen _ _ h, ite_eq_right fun e => h2 (Option.some.inj e)]
  by_cases hold : ∃ g v, i g = m ∧ j v = w
  · obtain ⟨g, v, rfl, rfl⟩ := hold
    refine ⟨fun k => if k = g then some v else if ν k = some v then none else ν k,
      F.run.tail ⟨g, v, (E.blocks_iff F g v).1 hb, fun g' v' hb' => ?_, rfl⟩, fun h u => ?_, hfrozen,
      fun h u hu => ?_, fun k u hu => ?_⟩
    · by_contra hc
      exact absurd (hf _ _ ((E.blocks_iff F g' v').2 hb')) (not_le.2 ((E.prio _ _ _ _ hb'.1
        ((E.ok g v).1 hb.1)).2 (not_le.1 hc)))
    · by_cases h1 : h = g
      · subst h1
        simp only [ite_true, Option.some.injEq]
        exact E.j_inj.eq_iff
      · rw [ite_eq_right h1, ite_eq_right fun e => h1 (E.i_inj e)]
        by_cases h2 : ν h = some v
        · rw [ite_eq_left h2, ite_eq_left ((F.old _ _).2 h2)]
          simp
        · rw [ite_eq_right h2, ite_eq_right fun e => h2 ((F.old _ _).1 e)]
          exact F.old _ _
    · split_ifs at hu with h1 h2
      · exact .inl ⟨v, Option.some.inj hu⟩
      · exact F.men _ _ hu
    · split_ifs at hu with h1 h2
      · exact ⟨g, h1.symm⟩
      · exact F.women _ _ hu
  · rcases E.new m w hb.1 hold with ⟨w', h1⟩ | ⟨m', h1⟩ | h1 | ⟨g, rfl, h1, h2⟩
    · exact absurd h1 (hfm w')
    · exact absurd h1 (hfw m')
    · exact absurd hle (not_le.2 (h1 g₀ v₀ hb₀.1))
    · refine ⟨ν, F.run, fun h u => ?_, hfrozen, fun h u hu => ?_, fun k u hu => ?_⟩
      · by_cases h3 : i h = i g
        · obtain rfl := E.i_inj h3
          rw [ite_eq_left rfl]
          refine ⟨fun e => absurd (Option.some.inj e).symm (h1 u), fun e => ?_⟩
          have h4 := hb.2.1 _ ((F.old _ _).2 e)
          exact absurd (h2 u (hν.1 _ _ e)) (not_lt.2 h4.le)
        · rw [ite_eq_right h3]
          by_cases h4 : μ (i h) = some w
          · rw [ite_eq_left h4]
            refine ⟨fun e => by simp at e, fun e => ?_⟩
            have h5 := (F.old _ _).2 e
            rw [h4] at h5
            exact absurd (Option.some.inj h5).symm (h1 u)
          · rw [ite_eq_right h4]
            exact F.old _ _
      · split_ifs at hu with h3 h4
        · obtain rfl := E.i_inj h3
          obtain rfl := Option.some.inj hu
          exact .inr h2
        · exact F.men _ _ hu
      · split_ifs at hu with h3 h4
        · exact absurd (Option.some.inj hu).symm (h1 u)
        · exact F.women _ _ hu

theorem Embeds.not_settles (E : Embeds M P M₀ P₀ i j fz) (h₀ : ¬ Settles M₀ P₀ fun _ => none)
    {μ : Fin p → Option (Fin q)} (hμ : ∀ m w, μ m = some w ↔ fz m w) : ¬ Settles M P μ := by
  rintro ⟨ν, hr, hs⟩
  have F₀ : Follows M M₀ P₀ i j fz μ fun _ => none :=
    ⟨.refl, fun g v => by
        simp only [reduceCtorEq, iff_false]
        exact fun h => E.fz_i _ _ ((hμ _ _).1 h) g rfl,
      fun m w h => (hμ _ _).2 h, fun g w h => absurd rfl (E.fz_i _ _ ((hμ _ _).1 h) g),
      fun m v h => absurd rfl (E.fz_j _ _ ((hμ _ _).1 h) v)⟩
  have hF : ∃ ν₀, Follows M M₀ P₀ i j fz ν ν₀ := by
    clear hs
    induction hr with
    | refl => exact ⟨_, F₀⟩
    | tail _ hs ih =>
      obtain ⟨ν₀, F⟩ := ih
      exact E.step h₀ F hs
  obtain ⟨ν₀, F⟩ := hF
  refine h₀ ⟨ν₀, F.run, reach_isMatching (isMatching_none M₀) F.run, fun g v hb => ?_⟩
  exact hs.2 _ _ ((E.blocks_iff F g v).2 hb)

/-- Settling passes to later matchings of the run. -/
theorem Settles.of_reach {μ μ' : Fin p → Option (Fin q)} (h : Settles M P μ)
    (hr : Relation.ReflTransGen (Step M P) μ μ') : Settles M P μ' := by
  induction hr with
  | refl => exact h
  | tail _ hs ih =>
    obtain ⟨ν, hν, hst⟩ := ih
    rcases Relation.ReflTransGen.cases_head hν with rfl | ⟨μ₁, h1, h2⟩
    · exact absurd hst (not_isStable_of_step hs)
    · exact ⟨ν, hs.unique h1 ▸ h2, hst⟩

/-- Couples `(c t, β t)` who are each other's favourites and whose men come first on the list, one after the
other, are all formed at the beginning of the run from the empty matching. -/
theorem exists_frozen {N : ℕ} {c : Fin N → Fin p} {β : Fin N → Fin q} (hc : Function.Injective c)
    (hβ : Function.Injective β) (hok : ∀ t, M.ok (c t) (β t))
    (hm : ∀ t w, M.mrank (c t) (β t) ≤ M.mrank (c t) w)
    (hw : ∀ t m, M.wrank (β t) (c t) ≤ M.wrank (β t) m)
    (hP : ∀ t w m w', (∀ s, s ≤ t → c s ≠ m) → P (c t, w) < P (m, w')) :
    ∃ μ, Relation.ReflTransGen (Step M P) (fun _ => none) μ ∧
      ∀ m w, μ m = some w ↔ ∃ t, c t = m ∧ β t = w := by
  have key : ∀ k, k ≤ N → ∃ μ, Relation.ReflTransGen (Step M P) (fun _ => none) μ ∧ IsMatching M μ ∧
      ∀ m w, μ m = some w ↔ ∃ t : Fin N, t.val < k ∧ c t = m ∧ β t = w := by
    intro k
    induction k with
    | zero => exact fun _ => ⟨_, .refl, isMatching_none M, by simp⟩
    | succ k ih =>
      intro hk
      obtain ⟨μ, hr, hmat, hμ⟩ := ih (by omega)
      let t₀ : Fin N := ⟨k, by omega⟩
      -- as long as the next man is not with his favourite, only he moves, and he improves
      have step : ∀ μ : Fin p → Option (Fin q), IsMatching M μ → μ (c t₀) ≠ some (β t₀) →
          (∀ t : Fin N, t.val < k → μ (c t) = some (β t)) →
          (∀ m w, μ m = some w → m = c t₀ ∨ ∃ t : Fin N, t.val < k ∧ c t = m ∧ β t = w) →
          ∃ μ' w, Step M P μ μ' ∧ μ' (c t₀) = some w ∧
            (∀ w', μ (c t₀) = some w' → M.mrank (c t₀) w < M.mrank (c t₀) w') ∧
            (∀ t : Fin N, t.val < k → μ' (c t) = some (β t)) ∧
            ∀ m w, μ' m = some w → m = c t₀ ∨ ∃ t : Fin N, t.val < k ∧ c t = m ∧ β t = w := by
        intro μ hmat hne h1 h2
        have hb : Blocks M μ (c t₀) (β t₀) := by
          refine ⟨hok _, fun w hw' => lt_of_le_of_ne (hm _ _) fun e => ?_, fun m hm' => ?_⟩
          · rw [← (M.mrank (c t₀)).injective e] at hw'
            exact hne hw'
          · exfalso
            rcases h2 m _ hm' with rfl | ⟨t, ht, -, h3⟩
            · exact hne hm'
            · have := hβ h3
              subst this
              exact lt_irrefl _ ht
        obtain ⟨μ', hs⟩ := exists_step (P := P) hmat fun hs => hs.2 _ _ hb
        obtain ⟨m, w, hb', hf, rfl⟩ := id hs
        have hle := hf _ _ hb
        have hmc : m = c t₀ := by
          by_contra hmc
          have h3 : ∃ s, s ≤ t₀ ∧ c s = m := by
            by_contra h3
            push Not at h3
            exact absurd hle (not_le.2 (hP t₀ _ m w h3))
          obtain ⟨s, h3, rfl⟩ := h3
          have h4 : s.val < k := lt_of_le_of_ne h3 fun e => hmc (congrArg c (Fin.ext e))
          exact absurd (hb'.2.1 _ (h1 s h4)) (not_lt.2 (hm s w))
        subst hmc
        have h5 : ∀ t : Fin N, t.val < k → β t ≠ w := by
          rintro t ht rfl
          exact absurd (hb'.2.2 _ (h1 t ht)) (not_lt.2 (hw t _))
        refine ⟨_, w, hs, by simp, fun w' hw' => hb'.2.1 _ hw', fun t ht => ?_, fun m w' hm' => ?_⟩
        · have h6 : c t ≠ c t₀ := fun e => by
            have := hc e
            subst this
            exact lt_irrefl _ ht
          rw [ite_eq_right h6, h1 t ht, ite_eq_right fun e => h5 t ht (Option.some.inj e)]
        · split_ifs at hm' with h6 h7
          · exact .inl h6
          · exact h2 _ _ hm'
      have inner : ∀ n (μ : Fin p → Option (Fin q)), (∃ w, μ (c t₀) = some w) →
          (∀ w, μ (c t₀) = some w → (M.mrank (c t₀) w).val < n) →
          Relation.ReflTransGen (Step M P) (fun _ => none) μ → IsMatching M μ →
          (∀ t : Fin N, t.val < k → μ (c t) = some (β t)) →
          (∀ m w, μ m = some w → m = c t₀ ∨ ∃ t : Fin N, t.val < k ∧ c t = m ∧ β t = w) →
          ∃ μ', Relation.ReflTransGen (Step M P) (fun _ => none) μ' ∧ IsMatching M μ' ∧
            (∀ t : Fin N, t.val < k → μ' (c t) = some (β t)) ∧
            (∀ m w, μ' m = some w → m = c t₀ ∨ ∃ t : Fin N, t.val < k ∧ c t = m ∧ β t = w) ∧
            μ' (c t₀) = some (β t₀) := by
        intro n
        induction n with
        | zero =>
          intro μ h0 h1 hr hmat h2 h3
          obtain ⟨w, hw'⟩ := h0
          exact absurd (h1 w hw') (Nat.not_lt_zero _)
        | succ n ihn =>
          intro μ h0 h1 hr hmat h2 h3
          by_cases hne : μ (c t₀) = some (β t₀)
          · exact ⟨μ, hr, hmat, h2, h3, hne⟩
          · obtain ⟨μ', w, hs, h5, h6, h7, h8⟩ := step μ hmat hne h2 h3
            obtain ⟨w', hw'⟩ := h0
            refine ihn μ' ⟨w, h5⟩ (fun u hu => ?_) (hr.tail hs) (hs.isMatching hmat) h7 h8
            rw [h5] at hu
            obtain rfl := Option.some.inj hu
            have h9 := h6 w' hw'
            have h10 := h1 w' hw'
            omega
      have h2 : ∀ t : Fin N, t.val < k → μ (c t) = some (β t) := fun t ht => (hμ _ _).2 ⟨t, ht, rfl, rfl⟩
      have h3 : ∀ m w, μ m = some w → m = c t₀ ∨ ∃ t : Fin N, t.val < k ∧ c t = m ∧ β t = w :=
        fun m w h => .inr ((hμ _ _).1 h)
      have hne : μ (c t₀) ≠ some (β t₀) := fun h => by
        obtain ⟨t, ht, h4, -⟩ := (hμ _ _).1 h
        have := hc h4
        subst this
        exact lt_irrefl _ ht
      obtain ⟨μ₁, w, hs, h5, -, h7, h8⟩ := step μ hmat hne h2 h3
      obtain ⟨μ', hr', hmat', h9, h10, h11⟩ := inner q μ₁ ⟨w, h5⟩ (fun _ _ => Fin.is_lt _)
        (hr.tail hs) (hs.isMatching hmat) h7 h8
      refine ⟨μ', hr', hmat', fun m w => ⟨fun h => ?_, ?_⟩⟩
      · rcases h10 m w h with rfl | ⟨t, ht, h12⟩
        · rw [h11] at h
          exact ⟨t₀, Nat.lt_succ_self k, rfl, Option.some.inj h⟩
        · exact ⟨t, by omega, h12⟩
      · rintro ⟨t, ht, rfl, rfl⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 ht with h | h
        · exact h9 t h
        · obtain rfl : t = t₀ := Fin.ext h
          exact h11
  obtain ⟨μ, hr, -, hμ⟩ := key N le_rfl
  exact ⟨μ, hr, fun m w => by rw [hμ]; exact ⟨fun ⟨t, _, h⟩ => ⟨t, h⟩, fun ⟨t, h⟩ => ⟨t, t.2, h⟩⟩⟩

end PriorityOrdersThatForceStableMatching
