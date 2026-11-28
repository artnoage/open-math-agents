import OMAStatements.S_mo_258308



namespace Helper_mo_258308

open OMA.S_mo_258308




open Classical in
noncomputable def ind (x : ℝ) : ℝ := if x ∈ Set.range ((↑) : ℚ → ℝ) then 1 else 0

lemma ind_nowhere : ∀ x ∈ Set.Icc (0:ℝ) 1, ¬ ContinuousWithinAt ind (Set.Icc 0 1) x := by
  intro x hx h
  rw [Metric.continuousWithinAt_iff] at h
  obtain ⟨δ, hδ, h⟩ := h (1/2) (by norm_num)
  have hlt : max 0 (x - δ) < min 1 (x + δ) := by
    rw [max_lt_iff, lt_min_iff, lt_min_iff]
    obtain ⟨h0, h1⟩ := hx
    refine ⟨⟨by norm_num, by linarith⟩, by linarith, by linarith⟩
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlt
  obtain ⟨z, hz, hz1, hz2⟩ := exists_irrational_btwn hlt
  rw [max_lt_iff] at hq1 hz1
  rw [lt_min_iff] at hq2 hz2
  have a := h (show (q:ℝ) ∈ Set.Icc (0:ℝ) 1 from ⟨by linarith [hq1.1], by linarith [hq2.1]⟩)
    (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hq1.2, hq2.2])
  have b := h (show z ∈ Set.Icc (0:ℝ) 1 from ⟨by linarith [hz1.1], by linarith [hz2.1]⟩)
    (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hz1.2, hz2.2])
  have hzn : z ∉ Set.range ((↑) : ℚ → ℝ) := by
    rintro ⟨r, hr⟩; exact hz ⟨r, hr⟩
  have e1 : ind (q:ℝ) = 1 := by simp [ind]
  have e2 : ind z = 0 := by simp [ind, hzn]
  rw [e1, Real.dist_eq] at a
  rw [e2, Real.dist_eq] at b
  have hx0 : ind x = 0 ∨ ind x = 1 := by unfold ind; split_ifs <;> simp
  rcases hx0 with h0 | h0
  · rw [h0] at a; norm_num at a
  · rw [h0] at b; norm_num at b

lemma cover_le (ε : ℝ) (hε : 0 < ε) :
    coverNum (graphOn ind) ε ≤ 2 * (⌈1/ε⌉₊ + 1) := by
  classical
  let U : ℕ × ℕ → Set (ℝ × ℝ) := fun p =>
    {z | z.1 ∈ Set.Icc ((p.1:ℝ) * ε) ((p.1 + 1) * ε) ∧ z.2 = (p.2 : ℝ)}
  let t : Finset (Set (ℝ × ℝ)) := (Finset.range (⌈1/ε⌉₊ + 1) ×ˢ Finset.range 2).image U
  have hcard : t.card ≤ 2 * (⌈1/ε⌉₊ + 1) := by
    calc t.card ≤ (Finset.range (⌈1/ε⌉₊ + 1) ×ˢ Finset.range 2).card := Finset.card_image_le
      _ = _ := by simp [mul_comm]
  have hdiam : ∀ V ∈ t, Metric.ediam V ≤ ENNReal.ofReal ε := by
    intro V hV
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hV
    apply Metric.ediam_le
    intro a ha b hb
    rw [Prod.edist_eq]
    refine max_le ?_ ?_
    · rw [edist_dist]
      apply ENNReal.ofReal_le_ofReal
      rw [Real.dist_eq, abs_le]
      constructor <;> nlinarith [ha.1.1, ha.1.2, hb.1.1, hb.1.2]
    · rw [ha.2, hb.2]; simp
  have hcov : graphOn ind ⊆ ⋃ V ∈ t, V := by
    rintro z ⟨x, hx, rfl⟩
    have hx0 : 0 ≤ x / ε := div_nonneg hx.1 hε.le
    have hk : ⌊x / ε⌋₊ < ⌈1/ε⌉₊ + 1 := by
      have h1 : ⌊x / ε⌋₊ ≤ ⌊1 / ε⌋₊ :=
        Nat.floor_mono (div_le_div_of_nonneg_right hx.2 hε.le)
      have := Nat.floor_le_ceil (1/ε)
      omega
    have hb : (if x ∈ Set.range ((↑) : ℚ → ℝ) then 1 else 0 : ℕ) < 2 := by split_ifs <;> norm_num
    simp only [Set.mem_iUnion]
    refine ⟨U (⌊x / ε⌋₊, if x ∈ Set.range ((↑) : ℚ → ℝ) then 1 else 0), ?_, ?_, ?_⟩
    · exact Finset.mem_image.2 ⟨_, Finset.mem_product.2 ⟨Finset.mem_range.2 hk, Finset.mem_range.2 hb⟩, rfl⟩
    · constructor
      · have := Nat.floor_le hx0
        rw [le_div_iff₀ hε] at this
        exact this
      · have := Nat.lt_floor_add_one (x / ε)
        rw [div_lt_iff₀ hε] at this
        exact this.le
    · show ind x = _
      unfold ind; split_ifs <;> simp
  exact le_trans (Nat.sInf_le ⟨t, rfl, hdiam, hcov⟩) hcard

lemma val_le (ε : ℝ) (h0 : 0 < ε) (h1 : ε < 1) :
    Real.log (coverNum (graphOn ind) ε) / (-Real.log ε) ≤ 1 + Real.log 6 / (-Real.log ε) := by
  have hl : 0 < -Real.log ε := by
    have := Real.log_neg h0 h1; linarith
  have hc := cover_le ε h0
  have hinv : 1 < 1 / ε := by rw [lt_div_iff₀ h0]; linarith
  have hceil : (⌈1/ε⌉₊ : ℝ) < 1 / ε + 1 := Nat.ceil_lt_add_one (by positivity)
  have hN : (coverNum (graphOn ind) ε : ℝ) ≤ 6 / ε := by
    have : (coverNum (graphOn ind) ε : ℝ) ≤ 2 * ((⌈1/ε⌉₊ : ℝ) + 1) := by exact_mod_cast hc
    have h4 : 4 / ε ≤ 6 / ε - 2 / ε := by ring_nf; rfl
    have : 1 / ε ≤ 1 / ε := le_refl _
    have e : 2 * (1 / ε + 2) = 2 / ε + 4 := by ring
    have f : 4 ≤ 4 / ε := by rw [le_div_iff₀ h0]; linarith
    have g : 6 / ε = 2 / ε + 4 / ε := by ring
    nlinarith
  have hlog : Real.log (coverNum (graphOn ind) ε) ≤ Real.log 6 + -Real.log ε := by
    have hr : Real.log (6 / ε) = Real.log 6 + -Real.log ε := by
      rw [Real.log_div (by norm_num) h0.ne']; ring
    rcases Nat.eq_zero_or_pos (coverNum (graphOn ind) ε) with hz | hp
    · rw [hz, Nat.cast_zero, Real.log_zero, ← hr]; apply Real.log_nonneg
      rw [le_div_iff₀ h0]; linarith
    · rw [← hr]; exact Real.log_le_log (by exact_mod_cast hp) hN
  calc _ ≤ (Real.log 6 + -Real.log ε) / (-Real.log ε) :=
        div_le_div_of_nonneg_right hlog hl.le
    _ = _ := by rw [add_div, div_self hl.ne', add_comm]

lemma liminf_le : lowerBoxDim (graphOn ind) ≤ 1 := by
  by_contra h
  rw [not_le] at h
  obtain ⟨c, h1, h2⟩ := EReal.lt_iff_exists_real_btwn.1 h
  have hc : 1 < c := by exact_mod_cast h1
  have E1 : ∀ᶠ ε in nhdsWithin (0:ℝ) (Set.Ioi 0),
      (c : EReal) < ((Real.log (coverNum (graphOn ind) ε) / (-Real.log ε) : ℝ) : EReal) :=
    Filter.eventually_lt_of_lt_liminf h2
  have E2 : ∀ᶠ ε in nhdsWithin (0:ℝ) (Set.Ioi 0), ε < 1 :=
    eventually_nhdsWithin_of_eventually_nhds (Iio_mem_nhds one_pos)
  have E3 : ∀ᶠ ε in nhdsWithin (0:ℝ) (Set.Ioi 0), 0 < ε := self_mem_nhdsWithin
  have T := Filter.tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
  have E4 := T.eventually_gt_atTop (Real.log 6 / (c - 1) + 1)
  obtain ⟨ε, a1, a2, a3, a4⟩ := (E1.and (E2.and (E3.and E4))).exists
  have a1' : c < Real.log (coverNum (graphOn ind) ε) / (-Real.log ε) := by exact_mod_cast a1
  have b := val_le ε a3 a2
  simp only [Function.comp] at a4
  have hpos : 0 < c - 1 := by linarith
  have h6 : 0 < Real.log 6 := Real.log_pos (by norm_num)
  have hq : 0 < Real.log 6 / (c - 1) := by positivity
  have hl : 0 < -Real.log ε := by linarith
  have : Real.log 6 / (-Real.log ε) < c - 1 := by
    rw [div_lt_iff₀ hl]
    have := (div_lt_iff₀ hpos).1 (show Real.log 6 / (c - 1) < -Real.log ε by linarith)
    linarith
  linarith

theorem sonnet_result : ¬ (∀ φ : ℝ → ℝ, (∀ x ∈ Set.Icc (0:ℝ) 1, ¬ ContinuousWithinAt φ (Set.Icc 0 1) x) →
    (1 : EReal) < lowerBoxDim (graphOn φ)) := by
  intro H
  exact absurd (H ind ind_nowhere) (not_lt.2 liminf_le)


end Helper_mo_258308

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_258308.main) := Helper_mo_258308.sonnet_result
