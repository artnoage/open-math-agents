import OMAStatements.S_mo_450451

open MeasureTheory Set
open scoped ENNReal NNReal

namespace UniformDiffCounterexample

open OMA.S_mo_450451

noncomputable def unitMeasure : Measure ℝ := volume.restrict (Icc 0 1)

lemma finite_unitMeasure : IsFiniteMeasure unitMeasure :=
  MeasureTheory.isFiniteMeasure_restrict.2 (by simp [Real.volume_Icc])

noncomputable def step : ℝ → ℝ≥0 := (Ici (1 / 2 : ℝ)).indicator (fun _ ↦ 1)

lemma step_measurable : Measurable step := measurable_const.indicator measurableSet_Ici

lemma step_le_one (x : ℝ) : step x ≤ 1 := by
  unfold step
  by_cases hx : x ∈ Ici (1 / 2 : ℝ)
  · rw [Set.indicator_of_mem hx]
  · rw [Set.indicator_of_notMem hx]
    exact zero_le

lemma centeredAverage_le_one (μ : Measure ℝ) (r x : ℝ) :
    centeredAverage μ r step x ≤ 1 := by
  unfold centeredAverage
  calc
    _ ≤ μ (Icc (x - r) (x + r)) / μ (Icc (x - r) (x + r)) := by
      apply ENNReal.div_le_div_right
      calc
        _ ≤ ∫⁻ _ in Icc (x - r) (x + r), (1 : ℝ≥0∞) ∂μ := by
          apply lintegral_mono
          intro y
          change (step y : ℝ≥0∞) ≤ (1 : ℝ≥0∞)
          exact_mod_cast (show step y ≤ (1 : ℝ≥0) from step_le_one y)
        _ = _ := by simp
    _ ≤ 1 := ENNReal.div_self_le_one

lemma unitMeasure_eq_volume {s : Set ℝ} (hs : MeasurableSet s) (hsub : s ⊆ Icc 0 1) :
    unitMeasure s = volume s := by
  rw [unitMeasure, Measure.restrict_apply hs, inter_eq_left.mpr hsub]

lemma step_average_lower {r x : ℝ} (hr : 0 < r) (hr' : r ≤ 1 / 2)
    (hx : x ∈ Ico (1 / 2 - r / 2) (1 / 2)) :
    ENNReal.ofReal (1 / 4) ≤ centeredAverage unitMeasure r step x := by
  let J := Icc (x - r) (x + r)
  let T := Icc (1 / 2 : ℝ) (1 / 2 + r / 2)
  have ht : MeasurableSet T := measurableSet_Icc
  have ht_unit : T ⊆ Icc 0 1 := by
    intro y hy
    exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have ht_J : T ⊆ J := by
    intro y hy
    exact ⟨by linarith [hx.2, hy.1], by linarith [hx.1, hy.2]⟩
  have hnum : ENNReal.ofReal (r / 2) ≤ ∫⁻ y in J, (step y : ℝ≥0∞) ∂unitMeasure := by
    calc
      ENNReal.ofReal (r / 2) = unitMeasure T := by
        rw [unitMeasure_eq_volume ht ht_unit]
        simp only [T, Real.volume_Icc]
        congr 1
        ring
      _ = ∫⁻ _ in T, (1 : ℝ≥0∞) ∂unitMeasure := by simp
      _ = ∫⁻ y in T, (step y : ℝ≥0∞) ∂unitMeasure := by
        apply lintegral_congr_ae
        filter_upwards [ae_restrict_mem ht (μ := unitMeasure)] with y hy
        have hm : y ∈ Ici (1 / 2 : ℝ) := hy.1
        rw [step, Set.indicator_of_mem hm, ENNReal.coe_one]
      _ ≤ ∫⁻ y in J, (step y : ℝ≥0∞) ∂unitMeasure :=
        lintegral_mono_set ht_J
  have hden : unitMeasure J ≤ ENNReal.ofReal (2 * r) := by
    calc
      unitMeasure J ≤ volume J := Measure.restrict_le_self J
      _ = ENNReal.ofReal (2 * r) := by
        simp only [J, Real.volume_Icc]
        congr 1
        ring
  calc
    ENNReal.ofReal (1 / 4) = ENNReal.ofReal (r / 2) / ENNReal.ofReal (2 * r) := by
      rw [← ENNReal.ofReal_div_of_pos (by positivity)]
      congr 1
      field_simp
      norm_num
    _ ≤ centeredAverage unitMeasure r step x := ENNReal.div_le_div hnum hden

lemma witness {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1 / 2) :
    ∃ f : ℝ → ℝ≥0, Measurable f ∧ (∫⁻ x, (f x : ℝ≥0∞) ∂unitMeasure) = 1 ∧
      (∫⁻ x, (f x : ℝ≥0∞) * (step x : ℝ≥0∞) ∂unitMeasure) = 0 ∧
      1 / 4 ≤ (∫⁻ x, (f x : ℝ≥0∞) * centeredAverage unitMeasure r step x
        ∂unitMeasure).toReal := by
  let S := Ico (1 / 2 - r / 2) (1 / 2)
  let c := (r / 2).toNNReal
  let f : ℝ → ℝ≥0 := S.indicator (fun _ ↦ c⁻¹)
  have hs : MeasurableSet S := measurableSet_Ico
  have hc : c ≠ 0 := by dsimp [c]; positivity
  have hmass : unitMeasure S = (c : ℝ≥0∞) := by
    rw [unitMeasure_eq_volume hs]
    · simp only [S, c, Real.volume_Ico]
      congr 2
      ring
    · intro x hx
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hnorm : (∫⁻ x, (f x : ℝ≥0∞) ∂unitMeasure) = 1 := by
    have heq : (fun x ↦ (f x : ℝ≥0∞)) = S.indicator (fun _ ↦ (c : ℝ≥0∞)⁻¹) := by
      funext x
      by_cases hx : x ∈ S <;> simp [f, hx, ENNReal.coe_inv hc]
    rw [heq, lintegral_indicator_const hs, hmass,
      ENNReal.inv_mul_cancel (by exact_mod_cast hc) (by finiteness)]
  have hzero : (∫⁻ x, (f x : ℝ≥0∞) * (step x : ℝ≥0∞) ∂unitMeasure) = 0 := by
    have heq : ∀ x, (f x : ℝ≥0∞) * (step x : ℝ≥0∞) = 0 := by
      intro x
      by_cases hx : x ∈ S
      · have hm : x ∉ Ici (1 / 2 : ℝ) := not_le.mpr hx.2
        rw [step, Set.indicator_of_notMem hm, ENNReal.coe_zero, mul_zero]
      · simp [f, hx]
    simp [heq]
  refine ⟨f, measurable_const.indicator hs, hnorm, hzero, ?_⟩
  have hUpper : (∫⁻ x, (f x : ℝ≥0∞) * centeredAverage unitMeasure r step x
      ∂unitMeasure) ≤ 1 := by
    rw [← hnorm]
    apply lintegral_mono
    intro x
    change (f x : ℝ≥0∞) * centeredAverage unitMeasure r step x ≤ (f x : ℝ≥0∞)
    calc
      _ ≤ (f x : ℝ≥0∞) * 1 := by gcongr; exact centeredAverage_le_one unitMeasure r x
      _ = _ := mul_one _
  have hLower : ENNReal.ofReal (1 / 4) ≤
      ∫⁻ x, (f x : ℝ≥0∞) * centeredAverage unitMeasure r step x ∂unitMeasure := by
    calc
      _ = ∫⁻ x, ENNReal.ofReal (1 / 4) * (f x : ℝ≥0∞) ∂unitMeasure := by
        rw [lintegral_const_mul _ ((measurable_const.indicator hs :
          Measurable f).coe_nnreal_ennreal), hnorm, mul_one]
      _ ≤ _ := by
        apply lintegral_mono
        intro x
        by_cases hx : x ∈ S
        · change ENNReal.ofReal (1 / 4) * (f x : ℝ≥0∞) ≤
              (f x : ℝ≥0∞) * centeredAverage unitMeasure r step x
          rw [mul_comm (ENNReal.ofReal (1 / 4))]
          gcongr
          exact step_average_lower hr hr' hx
        · simp [f, hx]
  have hfinite : (∫⁻ x, (f x : ℝ≥0∞) * centeredAverage unitMeasure r step x
      ∂unitMeasure) ≠ ∞ := ne_of_lt (hUpper.trans_lt ENNReal.one_lt_top)
  simpa using ENNReal.toReal_mono hfinite hLower

end UniformDiffCounterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_450451.main) := by
  open UniformDiffCounterexample in
  intro h
  obtain ⟨δ, hδ, h⟩ := h unitMeasure finite_unitMeasure (1 / 4) (by norm_num)
  let r := min (δ / 2) (1 / 2)
  have hr : 0 < r := lt_min (by positivity) (by norm_num)
  have hr' : r ≤ 1 / 2 := min_le_right _ _
  have hrδ : r < δ := (min_le_left _ _).trans_lt (by linarith)
  obtain ⟨f, hf, hf1, hf0, hfl⟩ := witness hr hr'
  have hfast := h r hr hrδ f step hf step_measurable hf1.le step_le_one
  simp only [hf0, ENNReal.toReal_zero, sub_zero] at hfast
  exact (not_lt_of_ge (hfl.trans (le_abs_self _))) hfast
