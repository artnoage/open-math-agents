import OMAStatements.S_mo_326993

open MeasureTheory Set
open scoped ENNReal

namespace Claude326993

abbrev E3 := EuclideanSpace ℝ (Fin 3)

theorem main326 : ∀ Ω : Set E3, IsOpen Ω → IsConnected Ω → Bornology.IsBounded Ω →
    ∃ f : E3 → ℝ, (∀ x, 0 ≤ f x) ∧ IntegrableOn f Ω ∧
      ∫⁻ x in Ω, ∫⁻ y in Ω, ENNReal.ofReal (f x * f y / ‖x - y‖) = ⊤ := by
  intro Ω hO hC _
  obtain ⟨c, hc⟩ := hC.nonempty
  obtain ⟨R, hR, hball⟩ := Metric.isOpen_iff.1 hO c hc
  set r : ℕ → ℝ := fun k => R / 8 ^ k with hrdef
  have hr : ∀ k, 0 < r k := fun k => by positivity
  have hrR : ∀ k, r k ≤ R := fun k => div_le_self hR.le (one_le_pow₀ (by norm_num))
  set B : ℕ → Set E3 := fun k => Metric.ball c (r k) with hBdef
  have hBsub : ∀ k, B k ⊆ Ω := fun k => (Metric.ball_subset_ball (hrR k)).trans hball
  have hBm : ∀ k, MeasurableSet (B k) := fun k => Metric.isOpen_ball.measurableSet
  have hBtop : ∀ k, volume (B k) ≠ ⊤ := fun k => measure_ball_lt_top.ne
  set v : ℕ → ℝ := fun k => (volume (B k)).toReal with hvdef
  have hv : ∀ k, 0 < v k := fun k =>
    ENNReal.toReal_pos (Metric.measure_ball_pos volume c (hr k)).ne' (hBtop k)
  have hvB : ∀ k, volume (B k) = ENNReal.ofReal (v k) := fun k =>
    (ENNReal.ofReal_toReal (hBtop k)).symm
  set α : ℕ → ℝ := fun k => (1 / 2 : ℝ) ^ k / v k with hαdef
  have hα : ∀ k, 0 < α k := fun k => by have := hv k; positivity
  set T : ℕ → E3 → ℝ≥0∞ := fun k x =>
    ENNReal.ofReal (α k) * (B k).indicator (fun _ => (1 : ℝ≥0∞)) x with hTdef
  have hTm : ∀ k, Measurable (T k) := fun k =>
    (measurable_const.indicator (hBm k)).const_mul _
  set g : E3 → ℝ≥0∞ := fun x => ⨆ k, T k x with hgdef
  have hgm : Measurable g := Measurable.iSup hTm
  have hTint : ∀ k, ∫⁻ x, T k x = ENNReal.ofReal ((1 / 2 : ℝ) ^ k) := by
    intro k
    simp only [hTdef]
    rw [lintegral_const_mul _ (measurable_const.indicator (hBm k)),
      lintegral_indicator_const (hBm k), one_mul, hvB k, ← ENNReal.ofReal_mul (hα k).le]
    congr 1
    simp only [hαdef]
    have := (hv k).ne'
    field_simp
  have hint : ∫⁻ x, g x ≠ ⊤ := by
    have h1 : ∫⁻ x, g x ≤ ∫⁻ x, ∑' k, T k x :=
      lintegral_mono fun x => iSup_le fun k => ENNReal.le_tsum k
    have h2 : ∫⁻ x, ∑' k, T k x = ∑' k, ENNReal.ofReal ((1 / 2 : ℝ) ^ k) := by
      rw [lintegral_tsum fun k => (hTm k).aemeasurable]
      exact tsum_congr hTint
    have hs : Summable fun k : ℕ => (1 / 2 : ℝ) ^ k :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    have h3 : ∑' k, ENNReal.ofReal ((1 / 2 : ℝ) ^ k) ≠ ⊤ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hs]
      exact ENNReal.ofReal_ne_top
    exact ne_top_of_le_ne_top (h2 ▸ h3) h1
  refine ⟨fun x => (g x).toReal, fun x => ENNReal.toReal_nonneg,
    (integrable_toReal_of_lintegral_ne_top hgm.aemeasurable hint).integrableOn, ?_⟩
  have hnull : volume {x | ¬ g x < ⊤} = 0 := ae_iff.1 (ae_lt_top hgm hint)
  set S : ℕ → Set E3 := fun k => B k ∩ {x | g x < ⊤} with hSdef
  have hSm : ∀ k, MeasurableSet (S k) := fun k =>
    (hBm k).inter (measurableSet_lt hgm measurable_const)
  have hSvol : ∀ k, volume (B k) ≤ volume (S k) := by
    intro k
    have hsub : B k ⊆ S k ∪ {x | ¬ g x < ⊤} := by
      intro x hx
      by_cases h : g x < ⊤
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr h
    calc volume (B k) ≤ volume (S k ∪ {x | ¬ g x < ⊤}) := measure_mono hsub
      _ ≤ volume (S k) + volume {x | ¬ g x < ⊤} := measure_union_le _ _
      _ = volume (S k) := by rw [hnull, add_zero]
  have hfS : ∀ k, ∀ x ∈ S k, α k ≤ (g x).toReal := by
    intro k x hx
    have h1 : ENNReal.ofReal (α k) ≤ g x := by
      have : T k x ≤ g x := le_iSup (fun k => T k x) k
      simpa [hTdef, Set.indicator_of_mem hx.1] using this
    have := ENNReal.toReal_mono (ne_of_lt hx.2) h1
    rwa [ENNReal.toReal_ofReal (hα k).le] at this
  set F : E3 → E3 → ℝ≥0∞ := fun x y =>
    ENNReal.ofReal ((g x).toReal * (g y).toReal / ‖x - y‖) with hFdef
  have key : ∀ k, ENNReal.ofReal ((2 : ℝ) ^ k / (2 * R)) ≤ ∫⁻ x in Ω, ∫⁻ y in Ω, F x y := by
    intro k
    set C : ℝ := α k * α k / (2 * r k) with hCdef
    have hpt : ∀ x ∈ S k, ∀ y ∈ S k \ {x}, ENNReal.ofReal C ≤ F x y := by
      intro x hx y hy
      apply ENNReal.ofReal_le_ofReal
      have hxy : 0 < ‖x - y‖ := by
        rw [norm_pos_iff, sub_ne_zero]
        exact fun h => hy.2 h.symm
      have hle : ‖x - y‖ ≤ 2 * r k := by
        have h1 : dist x c < r k := hx.1
        have h2 : dist y c < r k := hy.1.1
        have h3 : dist x y ≤ dist x c + dist y c := dist_triangle_right x y c
        rw [← dist_eq_norm]
        linarith
      have ha := hfS k x hx
      have hb := hfS k y hy.1
      have hak := (hα k).le
      rw [hCdef, div_le_div_iff₀ (by have := hr k; positivity) hxy]
      have h4 : α k * α k ≤ (g x).toReal * (g y).toReal :=
        mul_le_mul ha hb hak (hak.trans ha)
      have h5 : 0 ≤ (g x).toReal * (g y).toReal := mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
      nlinarith [mul_le_mul h4 hle hxy.le h5, mul_nonneg hak hak]
    have hin : ∀ x ∈ S k, ENNReal.ofReal C * volume (B k) ≤ ∫⁻ y in Ω, F x y := by
      intro x hx
      have hsm : MeasurableSet (S k \ {x}) := (hSm k).diff (measurableSet_singleton x)
      have hvol : volume (B k) ≤ volume (S k \ {x}) := by
        rw [measure_sdiff_null (measure_singleton x)]
        exact hSvol k
      calc ENNReal.ofReal C * volume (B k) ≤ ENNReal.ofReal C * volume (S k \ {x}) := by gcongr
        _ = ∫⁻ y in S k \ {x}, ENNReal.ofReal C := by rw [setLIntegral_const]
        _ ≤ ∫⁻ y in S k \ {x}, F x y := setLIntegral_mono' hsm (hpt x hx)
        _ ≤ ∫⁻ y in Ω, F x y :=
          lintegral_mono_set (fun y hy => hBsub k hy.1.1)
    have hout : ENNReal.ofReal C * volume (B k) * volume (B k) ≤ ∫⁻ x in Ω, ∫⁻ y in Ω, F x y := by
      calc ENNReal.ofReal C * volume (B k) * volume (B k)
          ≤ ENNReal.ofReal C * volume (B k) * volume (S k) := mul_le_mul le_rfl (hSvol k) bot_le bot_le
        _ = ∫⁻ x in S k, ENNReal.ofReal C * volume (B k) := by rw [setLIntegral_const]
        _ ≤ ∫⁻ x in S k, ∫⁻ y in Ω, F x y := setLIntegral_mono' (hSm k) hin
        _ ≤ ∫⁻ x in Ω, ∫⁻ y in Ω, F x y := lintegral_mono_set (fun x hx => hBsub k hx.1)
    refine le_trans (le_of_eq ?_) hout
    have hC0 : 0 ≤ C := by have := hr k; have := hα k; positivity
    rw [hvB k, ← ENNReal.ofReal_mul hC0, ← ENNReal.ofReal_mul (mul_nonneg hC0 (hv k).le)]
    congr 1
    simp only [hCdef, hαdef, hrdef]
    have := (hv k).ne'
    have h8 : (8 : ℝ) ^ k = 2 ^ k * 2 ^ k * 2 ^ k := by
      rw [← mul_pow, ← mul_pow]; norm_num
    have h2 : (1 / 2 : ℝ) ^ k = 1 / 2 ^ k := by rw [one_div, inv_pow, one_div]
    rw [h8, h2]
    field_simp
  by_contra hne
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt
    ((∫⁻ x in Ω, ∫⁻ y in Ω, F x y).toReal * (2 * R)) (one_lt_two : (1 : ℝ) < 2)
  have h1 := (ENNReal.ofReal_le_iff_le_toReal hne).1 (key k)
  rw [div_le_iff₀ (by positivity)] at h1
  linarith

end Claude326993

theorem OMA.solution : type_of% @OMA.S_mo_326993.main := Claude326993.main326
