import OMAStatements.S_mo_47656
import Mathlib

namespace Gemini3Mo47656

open MeasureTheory ProbabilityTheory Filter Topology

noncomputable abbrev γ : Measure ℝ := gaussianReal 0 1

lemma exp_abs_le (y : ℝ) : Real.exp |y| ≤ Real.exp y + Real.exp (-y) := by
  rcases le_total y 0 with hy | hy
  · rw [abs_of_nonpos hy]
    linarith [Real.exp_pos y]
  · rw [abs_of_nonneg hy]
    linarith [Real.exp_pos (-y)]

lemma pow_div_factorial_le_exp_sum (n : ℕ) (y : ℝ) :
    |y| ^ n / (n.factorial : ℝ) ≤ Real.exp y + Real.exp (-y) := by
  have h1 : |y| ^ n / (n.factorial : ℝ) ≤ Real.exp |y| :=
    Real.pow_div_factorial_le_exp (|y|) (abs_nonneg y) n
  exact h1.trans (exp_abs_le y)

lemma integrable_exp_sum (ω : ℝ) :
    Integrable (fun x : ℝ => Real.exp (ω * x) + Real.exp ((-ω) * x)) γ :=
  (integrable_exp_mul_gaussianReal ω).add (integrable_exp_mul_gaussianReal (-ω))

lemma integrable_pow_γ (k : ℕ) : Integrable (fun x : ℝ => x ^ k) γ := by
  refine Integrable.mono' ((integrable_exp_sum 1).const_mul (k.factorial : ℝ)) ?_ ?_
  · fun_prop
  · refine ae_of_all _ fun x => ?_
    rw [Real.norm_eq_abs, abs_pow]
    have h := pow_div_factorial_le_exp_sum k x
    have hfac : (0 : ℝ) < (k.factorial : ℝ) := by positivity
    rw [div_le_iff₀ hfac] at h
    simpa [mul_comm] using h

lemma integrable_poly_γ (P : Polynomial ℝ) : Integrable (fun x : ℝ => P.eval x) γ := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.eval_add]
    exact hp.add hq
  | monomial n a =>
    simpa [Polynomial.eval_monomial] using (integrable_pow_γ n).const_mul a

lemma integrable_halfLineInd_γ (a : ℝ) : Integrable (OMA.S_mo_47656.halfLineInd a) γ := by
  refine Integrable.of_bound ?_ 1 ?_
  · exact (measurable_const.indicator measurableSet_Ici).aestronglyMeasurable
  · refine ae_of_all _ fun x => ?_
    unfold OMA.S_mo_47656.halfLineInd
    rw [Real.norm_eq_abs]
    by_cases hx : x ∈ Set.Ici a
    · simp [hx]
    · simp [hx]

lemma integral_sq_γ : ∫ x : ℝ, x ^ 2 ∂γ = 1 := by
  have hvar := variance_fun_id_gaussianReal (μ := (0 : ℝ)) (v := 1)
  rw [variance_eq_integral measurable_id'.aemeasurable] at hvar
  simpa [integral_id_gaussianReal] using hvar

lemma integral_indicator_Ico_le {a δ : ℝ} (hδ : 0 ≤ δ) :
    ∫ x : ℝ, (Set.Ico (a - δ) a).indicator (fun _ => (1 : ℝ)) x ∂γ ≤ δ := by
  have hmeas : MeasurableSet (Set.Ico (a - δ) a) := measurableSet_Ico
  rw [integral_indicator hmeas, setIntegral_const, smul_eq_mul, mul_one]
  rw [Measure.real_def, gaussianReal_apply_eq_integral _ one_ne_zero]
  have hnonneg : 0 ≤ ∫ x in Set.Ico (a - δ) a, gaussianPDFReal 0 1 x :=
    setIntegral_nonneg hmeas fun x _ => gaussianPDFReal_nonneg 0 1 x
  rw [ENNReal.toReal_ofReal hnonneg]
  have hpdf : ∀ x : ℝ, gaussianPDFReal 0 1 x ≤ 1 := by
    intro x
    rw [gaussianPDFReal_def]
    simp only [NNReal.coe_one, mul_one, sub_zero]
    have hpi : (1 : ℝ) ≤ Real.sqrt (2 * Real.pi) := by
      rw [← Real.sqrt_one]
      apply Real.sqrt_le_sqrt
      linarith [Real.two_le_pi]
    have hinv : (Real.sqrt (2 * Real.pi))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hpi
    have hexp : Real.exp (-x ^ 2 / 2) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      nlinarith [sq_nonneg x]
    have hexp0 : 0 ≤ Real.exp (-x ^ 2 / 2) := (Real.exp_pos _).le
    nlinarith
  have hint : IntegrableOn (gaussianPDFReal 0 1) (Set.Ico (a - δ) a) volume :=
    (integrable_gaussianPDFReal 0 1).integrableOn
  have hint1 : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Set.Ico (a - δ) a) volume :=
    integrableOn_const (by simp [Real.volume_Ico]) (by simp)
  calc ∫ x in Set.Ico (a - δ) a, gaussianPDFReal 0 1 x
      ≤ ∫ _ in Set.Ico (a - δ) a, (1 : ℝ) :=
        setIntegral_mono_on hint hint1 hmeas fun x _ => hpdf x
    _ = δ := by
        rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real_def, Real.volume_Ico]
        simp only [sub_sub_cancel]
        rw [ENNReal.toReal_ofReal hδ]

noncomputable def cosTaylor (N : ℕ) (u : ℝ) : ℝ :=
  ∑ k ∈ Finset.range N, (-1 : ℝ) ^ k * u ^ (2 * k) / ((2 * k).factorial : ℝ)

noncomputable def sinTaylor (N : ℕ) (u : ℝ) : ℝ :=
  ∑ k ∈ Finset.range N, (-1 : ℝ) ^ k * u ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ)

lemma hasDerivAt_sinTaylor (N : ℕ) (u : ℝ) : HasDerivAt (sinTaylor N) (cosTaylor N u) u := by
  unfold sinTaylor cosTaylor
  refine HasDerivAt.fun_sum (u := Finset.range N) (x := u)
    (A := fun k x => (-1 : ℝ) ^ k * x ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ))
    (A' := fun k => (-1 : ℝ) ^ k * u ^ (2 * k) / ((2 * k).factorial : ℝ)) ?_
  intro k _
  have hd : HasDerivAt (fun x : ℝ => x ^ (2 * k + 1)) (((2 * k + 1 : ℕ) : ℝ) * u ^ (2 * k)) u := by
    simpa using hasDerivAt_pow (2 * k + 1) u
  have hd2 := (hd.const_mul ((-1 : ℝ) ^ k)).div_const (((2 * k + 1).factorial : ℝ))
  refine hd2.congr_deriv ?_
  rw [Nat.factorial_succ]
  push_cast
  have h1 : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
  have h2 : ((2 * k).factorial : ℝ) ≠ 0 := by positivity
  field_simp

lemma hasDerivAt_cosTaylor_succ (N : ℕ) (u : ℝ) :
    HasDerivAt (cosTaylor (N + 1)) (-sinTaylor N u) u := by
  have hsum : cosTaylor (N + 1) =
      fun x => 1 + ∑ k ∈ Finset.range N,
        (-1 : ℝ) ^ (k + 1) * x ^ (2 * k + 2) / ((2 * k + 2).factorial : ℝ) := by
    ext x
    unfold cosTaylor
    rw [Finset.sum_range_succ']
    simp only [pow_zero, mul_zero, Nat.factorial_zero, Nat.cast_one, mul_one, div_one,
      add_comm (1 : ℝ), mul_add]

  rw [hsum]
  have h : HasDerivAt
      (fun x => ∑ k ∈ Finset.range N,
        (-1 : ℝ) ^ (k + 1) * x ^ (2 * k + 2) / ((2 * k + 2).factorial : ℝ))
      (∑ k ∈ Finset.range N,
        -((-1 : ℝ) ^ k * u ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ))) u := by
    refine HasDerivAt.fun_sum (u := Finset.range N) (x := u) ?_
    intro k _
    have hd : HasDerivAt (fun x : ℝ => x ^ (2 * k + 2))
        (((2 * k + 2 : ℕ) : ℝ) * u ^ (2 * k + 1)) u := by
      simpa using hasDerivAt_pow (2 * k + 2) u
    have hd2 := (hd.const_mul ((-1 : ℝ) ^ (k + 1))).div_const (((2 * k + 2).factorial : ℝ))
    refine hd2.congr_deriv ?_
    rw [show 2 * k + 2 = (2 * k + 1) + 1 by ring, Nat.factorial_succ]
    push_cast
    have h1 : (2 * (k : ℝ) + 2) ≠ 0 := by positivity
    have h2 : ((2 * k + 1).factorial : ℝ) ≠ 0 := by positivity
    rw [pow_succ']
    field_simp
  have hd := (hasDerivAt_const u (1 : ℝ)).add h
  refine hd.congr_deriv ?_
  simp [sinTaylor, Finset.sum_neg_distrib]

lemma bound_of_hasDerivAt_pow_div_factorial {g f : ℝ → ℝ} (hf : Continuous f)
    (hg : ∀ t, HasDerivAt g (f t) t) (hg0 : g 0 = 0) (m : ℕ)
    (hbd : ∀ t, |f t| ≤ |t| ^ m / (m.factorial : ℝ)) (u : ℝ) :
    |g u| ≤ |u| ^ (m + 1) / ((m + 1).factorial : ℝ) := by
  have hint : ∀ a b : ℝ, IntervalIntegrable f volume a b := fun a b =>
    hf.intervalIntegrable a b
  have heq : g u = ∫ t in (0 : ℝ)..u, f t := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hg t) (hint 0 u)
    linarith [hg0]
  rw [heq]
  rcases le_total 0 u with hu | hu
  · rw [abs_of_nonneg hu]
    calc |∫ t in (0 : ℝ)..u, f t|
        ≤ ∫ t in (0 : ℝ)..u, |f t| := intervalIntegral.abs_integral_le_integral_abs hu
      _ ≤ ∫ t in (0 : ℝ)..u, t ^ m / (m.factorial : ℝ) := by
          refine intervalIntegral.integral_mono_on hu (hf.abs.intervalIntegrable 0 u)
            (((continuous_pow m).div_const _).intervalIntegrable 0 u) ?_
          intro t ht
          have ht0 : 0 ≤ t := ht.1
          simpa [abs_of_nonneg ht0] using hbd t
      _ = u ^ (m + 1) / ((m + 1).factorial : ℝ) := by
          rw [intervalIntegral.integral_div, integral_pow, zero_pow (Nat.succ_ne_zero m), sub_zero]
          rw [Nat.factorial_succ]
          push_cast
          have h1 : ((m : ℝ) + 1) ≠ 0 := by positivity
          have h2 : (m.factorial : ℝ) ≠ 0 := by positivity
          field_simp
  · rw [abs_of_nonpos hu, intervalIntegral.integral_symm, abs_neg]
    calc |∫ t in u..0, f t|
        ≤ ∫ t in u..0, |f t| := intervalIntegral.abs_integral_le_integral_abs hu
      _ ≤ ∫ t in u..0, (-t) ^ m / (m.factorial : ℝ) := by
          refine intervalIntegral.integral_mono_on hu (hf.abs.intervalIntegrable u 0)
            (((continuous_neg.pow m).div_const _).intervalIntegrable u 0) ?_
          intro t ht
          have ht0 : t ≤ 0 := ht.2
          simpa [abs_of_nonpos ht0] using hbd t
      _ = (-u) ^ (m + 1) / ((m + 1).factorial : ℝ) := by
          have hc : ∫ t in u..0, (-t) ^ m / (m.factorial : ℝ) =
              (∫ t in u..0, (-t) ^ m) / (m.factorial : ℝ) :=
            intervalIntegral.integral_div _ _
          rw [hc, intervalIntegral.integral_comp_neg (fun t : ℝ => t ^ m), neg_zero]
          rw [integral_pow, zero_pow (Nat.succ_ne_zero m), sub_zero]
          rw [Nat.factorial_succ]
          push_cast
          have h1 : ((m : ℝ) + 1) ≠ 0 := by positivity
          have h2 : (m.factorial : ℝ) ≠ 0 := by positivity
          field_simp

lemma abs_cos_sub_cosTaylor_le (N : ℕ) (u : ℝ) :
    |Real.cos u - cosTaylor N u| ≤ u ^ (2 * N) / ((2 * N).factorial : ℝ) := by
  induction N generalizing u with
  | zero =>
    simp only [cosTaylor, Finset.range_zero, Finset.sum_empty, sub_zero, mul_zero, pow_zero,
      Nat.factorial_zero, Nat.cast_one, div_one]
    exact Real.abs_cos_le_one u
  | succ N ih =>
    have hsin : ∀ t, |Real.sin t - sinTaylor N t| ≤ |t| ^ (2 * N + 1) / ((2 * N + 1).factorial : ℝ) := by
      intro t
      refine bound_of_hasDerivAt_pow_div_factorial
        (g := fun s => Real.sin s - sinTaylor N s)
        (f := fun s => Real.cos s - cosTaylor N s) ?_ ?_ ?_ (2 * N) ?_ t
      · exact Real.continuous_cos.sub (by unfold cosTaylor; fun_prop)
      · intro s
        exact (Real.hasDerivAt_sin s).sub (hasDerivAt_sinTaylor N s)
      · simp [sinTaylor]
      · intro s
        have he := Even.pow_abs (even_two_mul N) s
        rw [he]
        exact ih s
    have hcos : |Real.cos u - cosTaylor (N + 1) u| ≤
        |u| ^ (2 * N + 2) / ((2 * N + 2).factorial : ℝ) := by
      rw [show 2 * N + 2 = (2 * N + 1) + 1 by ring]
      refine bound_of_hasDerivAt_pow_div_factorial
        (g := fun s => Real.cos s - cosTaylor (N + 1) s)
        (f := fun s => -(Real.sin s - sinTaylor N s)) ?_ ?_ ?_ (2 * N + 1) ?_ u
      · exact (Real.continuous_sin.sub (by unfold sinTaylor; fun_prop)).neg
      · intro s
        have h1 := (Real.hasDerivAt_cos s).sub (hasDerivAt_cosTaylor_succ N s)
        refine h1.congr_deriv ?_
        ring
      · unfold cosTaylor
        rw [Finset.sum_range_succ']
        simp [Real.cos_zero]
      · intro s
        simpa [abs_neg, abs_sub_comm] using hsin s
    have he := Even.pow_abs (even_two_mul (N + 1)) u
    rw [← he, show 2 * (N + 1) = 2 * N + 2 by ring]
    exact hcos

lemma abs_sin_sub_sinTaylor_le (N : ℕ) (u : ℝ) :
    |Real.sin u - sinTaylor N u| ≤ |u| ^ (2 * N + 1) / ((2 * N + 1).factorial : ℝ) := by
  refine bound_of_hasDerivAt_pow_div_factorial
    (g := fun s => Real.sin s - sinTaylor N s)
    (f := fun s => Real.cos s - cosTaylor N s) ?_ ?_ ?_ (2 * N) ?_ u
  · exact Real.continuous_cos.sub (by unfold cosTaylor; fun_prop)
  · intro s
    exact (Real.hasDerivAt_sin s).sub (hasDerivAt_sinTaylor N s)
  · simp [sinTaylor]
  · intro s
    have he := Even.pow_abs (even_two_mul N) s
    rw [he]
    exact abs_cos_sub_cosTaylor_le N s

lemma abs_pow_odd_div_le (N : ℕ) (u : ℝ) :
    |u| ^ (2 * N + 1) / ((2 * N + 1).factorial : ℝ) ≤
      u ^ (2 * N) / ((2 * N).factorial : ℝ) + u ^ (2 * N + 2) / ((2 * N + 2).factorial : ℝ) := by
  have he1 : u ^ (2 * N) = |u| ^ (2 * N) := (Even.pow_abs (even_two_mul N) u).symm
  have he2 : u ^ (2 * N + 2) = |u| ^ (2 * N + 2) := (Even.pow_abs (even_two_mul (N + 1)) u).symm
  rw [he1, he2]
  set t := |u|
  have ht : 0 ≤ t := abs_nonneg u
  have hf1 : (0 : ℝ) < ((2 * N).factorial : ℝ) := by positivity
  have hfac1 : ((2 * N + 1).factorial : ℝ) = (2 * N + 1 : ℝ) * ((2 * N).factorial : ℝ) := by
    rw [Nat.factorial_succ]
    push_cast
    ring
  have hfac2 : ((2 * N + 2).factorial : ℝ) =
      (2 * N + 2 : ℝ) * (2 * N + 1 : ℝ) * ((2 * N).factorial : ℝ) := by
    rw [show 2 * N + 2 = (2 * N + 1) + 1 by ring, Nat.factorial_succ]
    push_cast
    rw [hfac1]
    ring
  rw [hfac1, hfac2]
  have hquad : (0 : ℝ) ≤ (2 * (N : ℝ) + 1) * (2 * (N : ℝ) + 2) - (2 * (N : ℝ) + 2) * t + t ^ 2 := by
    nlinarith [sq_nonneg (t - ((N : ℝ) + 1))]
  have hden : (0 : ℝ) < (2 * (N : ℝ) + 2) * (2 * (N : ℝ) + 1) * ((2 * N).factorial : ℝ) := by positivity
  rw [← sub_nonneg]
  have hid :
      t ^ (2 * N) / ((2 * N).factorial : ℝ) +
          t ^ (2 * N + 2) / ((2 * N + 2 : ℝ) * (2 * N + 1) * ((2 * N).factorial : ℝ)) -
          t ^ (2 * N + 1) / ((2 * N + 1 : ℝ) * ((2 * N).factorial : ℝ)) =
        (t ^ (2 * N) * ((2 * (N : ℝ) + 1) * (2 * (N : ℝ) + 2) - (2 * (N : ℝ) + 2) * t + t ^ 2)) /
          ((2 * (N : ℝ) + 2) * (2 * (N : ℝ) + 1) * ((2 * N).factorial : ℝ)) := by
    rw [show 2 * N + 2 = (2 * N) + 2 by ring, pow_add, pow_succ]
    field_simp
    ring
  rw [hid]
  exact div_nonneg (mul_nonneg (pow_nonneg ht _) hquad) hden.le

lemma tendsto_integral_pow_div_factorial (ω : ℝ) :
    Tendsto (fun N : ℕ => ∫ x : ℝ, (ω * x) ^ (2 * N) / ((2 * N).factorial : ℝ) ∂γ)
      atTop (𝓝 0) := by
  have h := tendsto_integral_of_dominated_convergence
    (F := fun N x => (ω * x) ^ (2 * N) / ((2 * N).factorial : ℝ))
    (f := fun _ => (0 : ℝ))
    (fun x => Real.exp (ω * x) + Real.exp ((-ω) * x)) ?_ (integrable_exp_sum ω) ?_ ?_
  · simpa using h
  · intro N
    fun_prop
  · intro N
    refine ae_of_all _ fun x => ?_
    have hnn : 0 ≤ (ω * x) ^ (2 * N) / ((2 * N).factorial : ℝ) :=
      div_nonneg (Even.pow_nonneg (even_two_mul N) _) (by positivity)
    rw [Real.norm_of_nonneg hnn]
    have he := Even.pow_abs (even_two_mul N) (ω * x)
    rw [← he]
    simpa [neg_mul] using pow_div_factorial_le_exp_sum (2 * N) (ω * x)
  · refine ae_of_all _ fun x => ?_
    have h0 : Tendsto (fun k : ℕ => |ω * x| ^ k / (k.factorial : ℝ)) atTop (𝓝 0) :=
      (Real.summable_pow_div_factorial |ω * x|).tendsto_atTop_zero
    have hsub : Tendsto (fun N : ℕ => 2 * N) atTop atTop :=
      tendsto_atTop_atTop.mpr fun b => ⟨b, fun n hn => by omega⟩
    have he : (fun N : ℕ => (ω * x) ^ (2 * N) / ((2 * N).factorial : ℝ)) =
        (fun k : ℕ => |ω * x| ^ k / (k.factorial : ℝ)) ∘ (fun N : ℕ => 2 * N) := by
      ext N
      simp only [Function.comp_apply]
      rw [Even.pow_abs (even_two_mul N) (ω * x)]
    rw [he]
    exact h0.comp hsub

noncomputable def bump (a δ M x : ℝ) : ℝ :=
  min (max 0 (min 1 ((x - (a - δ)) / δ))) (max 0 (min 1 (M + 1 - x)))

lemma bump_nonneg (a δ M x : ℝ) : 0 ≤ bump a δ M x :=
  le_min (le_max_left _ _) (le_max_left _ _)

lemma bump_le_one (a δ M x : ℝ) : bump a δ M x ≤ 1 :=
  (min_le_left _ _).trans (max_le zero_le_one (min_le_left _ _))

lemma bump_continuous (a δ M : ℝ) : Continuous (bump a δ M) := by
  unfold bump
  fun_prop

lemma bump_eq_zero_of_le {a δ M x : ℝ} (hδ : 0 < δ) (hx : x ≤ a - δ) : bump a δ M x = 0 := by
  unfold bump
  have h1 : (x - (a - δ)) / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le
  have h2 : max 0 (min 1 ((x - (a - δ)) / δ)) = 0 := max_eq_left (min_le_of_right_le h1)
  rw [h2]
  exact min_eq_left (le_max_left _ _)

lemma bump_eq_zero_of_ge {a δ M x : ℝ} (hx : M + 1 ≤ x) : bump a δ M x = 0 := by
  unfold bump
  have h1 : M + 1 - x ≤ 0 := by linarith
  have h2 : max 0 (min 1 (M + 1 - x)) = 0 := max_eq_left (min_le_of_right_le h1)
  rw [h2]
  exact min_eq_right (le_max_left _ _)

lemma bump_eq_one_of_mem {a δ M x : ℝ} (hδ : 0 < δ) (ha : a ≤ x) (hM : x ≤ M) :
    bump a δ M x = 1 := by
  unfold bump
  have h1 : 1 ≤ (x - (a - δ)) / δ := by
    rw [one_le_div hδ]
    linarith
  have h2 : 1 ≤ M + 1 - x := by linarith
  have h3 : max 0 (min 1 ((x - (a - δ)) / δ)) = 1 := by
    rw [min_eq_left h1, max_eq_right zero_le_one]
  have h4 : max 0 (min 1 (M + 1 - x)) = 1 := by
    rw [min_eq_left h2, max_eq_right zero_le_one]
  rw [h3, h4, min_self]

lemma bump_le_indicator {a δ M x : ℝ} (hδ : 0 < δ) :
    bump a δ M x ≤
      OMA.S_mo_47656.halfLineInd a x + (Set.Ico (a - δ) a).indicator (fun _ => (1 : ℝ)) x := by
  rcases lt_or_ge x (a - δ) with hx | hx
  · rw [bump_eq_zero_of_le hδ hx.le]
    have h1 : 0 ≤ OMA.S_mo_47656.halfLineInd a x :=
      Set.indicator_nonneg (fun _ _ => zero_le_one) x
    have h2 : 0 ≤ (Set.Ico (a - δ) a).indicator (fun _ => (1 : ℝ)) x :=
      Set.indicator_nonneg (fun _ _ => zero_le_one) x
    linarith
  · rcases lt_or_ge x a with hx' | hx'
    · have hmem : x ∈ Set.Ico (a - δ) a := ⟨hx, hx'⟩
      rw [Set.indicator_of_mem hmem]
      have h1 : 0 ≤ OMA.S_mo_47656.halfLineInd a x :=
        Set.indicator_nonneg (fun _ _ => zero_le_one) x
      linarith [bump_le_one a δ M x]
    · have hmem : x ∈ Set.Ici a := hx'
      unfold OMA.S_mo_47656.halfLineInd
      rw [Set.indicator_of_mem hmem]
      have h2 : 0 ≤ (Set.Ico (a - δ) a).indicator (fun _ => (1 : ℝ)) x :=
        Set.indicator_nonneg (fun _ _ => zero_le_one) x
      linarith [bump_le_one a δ M x]

noncomputable def trigEval (L : ℝ) (c : ℤ →₀ ℂ) (x : ℝ) : ℝ :=
  ∑ n ∈ c.support,
    ((c n).re * Real.cos (2 * Real.pi * (n : ℝ) * x / (2 * L)) +
      (-(c n).im) * Real.sin (2 * Real.pi * (n : ℝ) * x / (2 * L)))

lemma trig_approx {a δ M L η : ℝ} (hδ : 0 < δ) (hL : 0 < L)
    (hL1 : -L ≤ a - δ) (hL2 : M + 1 ≤ L) (hη : 0 < η) :
    ∃ c : ℤ →₀ ℂ,
      (∀ x : ℝ, 0 ≤ trigEval L c x ∧ trigEval L c x ≤ 1 + 2 * η) ∧
      (∀ x ∈ Set.Icc (-L) L, |trigEval L c x - (bump a δ M x + η)| ≤ η) := by
  have hT : Fact (0 < 2 * L) := ⟨by positivity⟩
  let f : ℝ → ℂ := fun x => ((bump a δ M x + η : ℝ) : ℂ)
  have hf_cont : Continuous f := by
    refine Complex.continuous_ofReal.comp ?_
    exact (bump_continuous a δ M).add continuous_const
  have hf_end : f (-L) = f (-L + 2 * L) := by
    have hL' : -L + 2 * L = L := by ring
    rw [hL']
    simp only [f, bump_eq_zero_of_le hδ hL1, bump_eq_zero_of_ge hL2]
  let F : C(AddCircle (2 * L), ℂ) :=
    ⟨AddCircle.liftIco (2 * L) (-L) f, AddCircle.liftIco_continuous hf_end hf_cont.continuousOn⟩
  have hF_mem : F ∈ (Submodule.span ℂ (Set.range (@fourier (2 * L)))).topologicalClosure := by
    rw [span_fourier_closure_eq_top]
    trivial
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe, Metric.mem_closure_iff] at hF_mem
  obtain ⟨H, hH_mem, hdist⟩ := hF_mem η hη
  rw [SetLike.mem_coe, Finsupp.mem_span_range_iff_exists_finsupp] at hH_mem
  obtain ⟨c, hc⟩ := hH_mem
  have hH_eval : ∀ x : ℝ, (H (x : AddCircle (2 * L))).re = trigEval L c x := by
    intro x
    rw [← hc, Finsupp.sum]
    simp only [ContinuousMap.coe_sum, ContinuousMap.coe_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, Complex.re_sum]
    unfold trigEval
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [fourier_coe_apply]
    have harg : (2 * ↑Real.pi * Complex.I * ↑n * ↑x / ↑(2 * L) : ℂ) =
        (((2 * Real.pi * (n : ℝ) * x / (2 * L) : ℝ) : ℂ) * Complex.I) := by
      push_cast
      ring
    rw [harg, Complex.exp_mul_I]
    simp only [← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero]
    ring
  refine ⟨c, ?_, ?_⟩
  · intro x
    let y : AddCircle (2 * L) := (x : AddCircle (2 * L))
    have hnorm : ‖H y - F y‖ < η := by
      calc ‖H y - F y‖ ≤ dist H F := ContinuousMap.norm_coe_le_norm (H - F) y |>.trans_eq (dist_eq_norm H F).symm
        _ < η := by rw [dist_comm]; exact hdist
    have hre_diff : |(H y).re - (F y).re| < η :=
      (Complex.abs_re_le_norm (H y - F y)).trans_lt hnorm
    have hF_bounds : η ≤ (F y).re ∧ (F y).re ≤ 1 + η := by
      let z : ℝ := (AddCircle.equivIco (2 * L) (-L) y).1
      have hFz : F y = f z := by
        change AddCircle.liftIco (2 * L) (-L) f y = f z
        rw [AddCircle.liftIco, Function.comp_apply, Set.domRestrict_apply]
      rw [hFz]
      simp only [f, Complex.ofReal_re]
      exact ⟨by linarith [bump_nonneg a δ M z], by linarith [bump_le_one a δ M z]⟩
    rw [hH_eval x] at hre_diff
    have hre_abs := abs_lt.mp hre_diff
    exact ⟨by linarith, by linarith⟩
  · intro x hx
    have hFx : (F (x : AddCircle (2 * L))).re = bump a δ M x + η := by
      rcases eq_or_lt_of_le hx.2 with hxeq | hxlt
      · rw [hxeq]
        have hcoe : (L : AddCircle (2 * L)) = ((-L : ℝ) : AddCircle (2 * L)) := by
          have hp := AddCircle.coe_add_period (2 * L) (-L)
          rwa [show -L + 2 * L = L by ring] at hp
        change (AddCircle.liftIco (2 * L) (-L) f (L : AddCircle (2 * L))).re = bump a δ M L + η
        rw [hcoe, AddCircle.liftIco, Function.comp_apply,
          AddCircle.equivIco_coe_eq (⟨le_refl (-L), by linarith⟩ : (-L : ℝ) ∈ Set.Ico (-L) (-L + 2 * L))]
        simp only [Set.domRestrict_apply, f, Complex.ofReal_re]
        rw [bump_eq_zero_of_le hδ hL1, bump_eq_zero_of_ge hL2]
      · have hxmem : x ∈ Set.Ico (-L) (-L + 2 * L) := ⟨hx.1, by linarith⟩
        change (AddCircle.liftIco (2 * L) (-L) f (x : AddCircle (2 * L))).re = bump a δ M x + η
        rw [AddCircle.liftIco, Function.comp_apply, AddCircle.equivIco_coe_eq hxmem]
        simp [Set.domRestrict_apply, f]
    have hnorm : ‖H (x : AddCircle (2 * L)) - F (x : AddCircle (2 * L))‖ < η := by
      calc ‖H (x : AddCircle (2 * L)) - F (x : AddCircle (2 * L))‖
          ≤ dist H F := (ContinuousMap.norm_coe_le_norm (H - F) (x : AddCircle (2 * L))).trans_eq
            (dist_eq_norm H F).symm
        _ < η := by rw [dist_comm]; exact hdist
    have hre_diff : |(H (x : AddCircle (2 * L))).re - (F (x : AddCircle (2 * L))).re| ≤ η :=
      ((Complex.abs_re_le_norm (H (x : AddCircle (2 * L)) - F (x : AddCircle (2 * L)))).trans_lt hnorm).le
    rwa [hH_eval x, hFx] at hre_diff

noncomputable def cosTaylorPoly (N : ℕ) (ω : ℝ) : Polynomial ℝ :=
  ∑ k ∈ Finset.range N,
    Polynomial.C ((-1 : ℝ) ^ k * ω ^ (2 * k) / ((2 * k).factorial : ℝ)) * Polynomial.X ^ (2 * k)

lemma eval_cosTaylorPoly (N : ℕ) (ω x : ℝ) :
    (cosTaylorPoly N ω).eval x = cosTaylor N (ω * x) := by
  unfold cosTaylorPoly cosTaylor
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_pow]
  ring

noncomputable def sinTaylorPoly (N : ℕ) (ω : ℝ) : Polynomial ℝ :=
  ∑ k ∈ Finset.range N,
    Polynomial.C ((-1 : ℝ) ^ k * ω ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ)) * Polynomial.X ^ (2 * k + 1)

lemma eval_sinTaylorPoly (N : ℕ) (ω x : ℝ) :
    (sinTaylorPoly N ω).eval x = sinTaylor N (ω * x) := by
  unfold sinTaylorPoly sinTaylor
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_pow]
  ring

noncomputable def remEvenPoly (m : ℕ) (ω : ℝ) : Polynomial ℝ :=
  Polynomial.C (ω ^ (2 * m) / ((2 * m).factorial : ℝ)) * Polynomial.X ^ (2 * m)

lemma eval_remEvenPoly (m : ℕ) (ω x : ℝ) :
    (remEvenPoly m ω).eval x = (ω * x) ^ (2 * m) / ((2 * m).factorial : ℝ) := by
  unfold remEvenPoly
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  rw [mul_pow]
  ring

noncomputable def trigUpperPoly (L : ℝ) (c : ℤ →₀ ℂ) (N : ℕ) : Polynomial ℝ :=
  ∑ n ∈ c.support,
    let ω := 2 * Real.pi * (n : ℝ) / (2 * L)
    let a := (c n).re
    let b := -(c n).im
    Polynomial.C a * cosTaylorPoly N ω + Polynomial.C |a| * remEvenPoly N ω +
      Polynomial.C b * sinTaylorPoly N ω + Polynomial.C |b| * (remEvenPoly N ω + remEvenPoly (N + 1) ω)

lemma le_mul_add_abs_of_abs_sub_le {a f p r : ℝ} (h : |f - p| ≤ r) :
    a * f ≤ a * p + |a| * r := by
  have h1 : a * (f - p) ≤ |a| * r := by
    calc a * (f - p) ≤ |a * (f - p)| := le_abs_self _
      _ = |a| * |f - p| := abs_mul a (f - p)
      _ ≤ |a| * r := mul_le_mul_of_nonneg_left h (abs_nonneg a)
  linarith

lemma mul_add_abs_sub_le_of_abs_sub_le {a f p r : ℝ} (h : |f - p| ≤ r) :
    a * p + |a| * r ≤ a * f + 2 * |a| * r := by
  have h1 : a * (p - f) ≤ |a| * r := by
    calc a * (p - f) ≤ |a * (p - f)| := le_abs_self _
      _ = |a| * |p - f| := abs_mul a (p - f)
      _ = |a| * |f - p| := by rw [abs_sub_comm]
      _ ≤ |a| * r := mul_le_mul_of_nonneg_left h (abs_nonneg a)
  linarith

lemma trigEval_le_trigUpperPoly (L : ℝ) (c : ℤ →₀ ℂ) (N : ℕ) (x : ℝ) :
    trigEval L c x ≤ (trigUpperPoly L c N).eval x := by
  unfold trigEval trigUpperPoly
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    eval_cosTaylorPoly, eval_sinTaylorPoly, eval_remEvenPoly]
  refine Finset.sum_le_sum fun n _ => ?_
  set ω := 2 * Real.pi * (n : ℝ) / (2 * L)
  have harg : 2 * Real.pi * (n : ℝ) * x / (2 * L) = ω * x := by ring
  rw [harg]
  have hcos := le_mul_add_abs_of_abs_sub_le (a := (c n).re) (abs_cos_sub_cosTaylor_le N (ω * x))
  have hsin_bd : |Real.sin (ω * x) - sinTaylor N (ω * x)| ≤
      (ω * x) ^ (2 * N) / ((2 * N).factorial : ℝ) +
        (ω * x) ^ (2 * N + 2) / ((2 * N + 2).factorial : ℝ) :=
    (abs_sin_sub_sinTaylor_le N (ω * x)).trans (abs_pow_odd_div_le N (ω * x))
  have hsin := le_mul_add_abs_of_abs_sub_le (a := -(c n).im) hsin_bd
  rw [show 2 * (N + 1) = 2 * N + 2 by ring]
  linarith

noncomputable def trigRem (L : ℝ) (c : ℤ →₀ ℂ) (N : ℕ) (x : ℝ) : ℝ :=
  ∑ n ∈ c.support,
    let ω := 2 * Real.pi * (n : ℝ) / (2 * L)
    (2 * |(c n).re| * ((ω * x) ^ (2 * N) / ((2 * N).factorial : ℝ)) +
      2 * |-(c n).im| *
        ((ω * x) ^ (2 * N) / ((2 * N).factorial : ℝ) +
          (ω * x) ^ (2 * N + 2) / ((2 * N + 2).factorial : ℝ)))

lemma trigUpperPoly_le_trigEval_add_rem (L : ℝ) (c : ℤ →₀ ℂ) (N : ℕ) (x : ℝ) :
    (trigUpperPoly L c N).eval x ≤ trigEval L c x + trigRem L c N x := by
  unfold trigEval trigUpperPoly trigRem
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    eval_cosTaylorPoly, eval_sinTaylorPoly, eval_remEvenPoly]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun n _ => ?_
  set ω := 2 * Real.pi * (n : ℝ) / (2 * L)
  have harg : 2 * Real.pi * (n : ℝ) * x / (2 * L) = ω * x := by ring
  rw [harg]
  have hcos := mul_add_abs_sub_le_of_abs_sub_le (a := (c n).re) (abs_cos_sub_cosTaylor_le N (ω * x))
  have hsin_bd : |Real.sin (ω * x) - sinTaylor N (ω * x)| ≤
      (ω * x) ^ (2 * N) / ((2 * N).factorial : ℝ) +
        (ω * x) ^ (2 * N + 2) / ((2 * N + 2).factorial : ℝ) :=
    (abs_sin_sub_sinTaylor_le N (ω * x)).trans (abs_pow_odd_div_le N (ω * x))
  have hsin := mul_add_abs_sub_le_of_abs_sub_le (a := -(c n).im) hsin_bd
  rw [show 2 * (N + 1) = 2 * N + 2 by ring]
  linarith

lemma tendsto_integral_trigRem (L : ℝ) (c : ℤ →₀ ℂ) :
    Tendsto (fun N : ℕ => ∫ x : ℝ, trigRem L c N x ∂γ) atTop (𝓝 0) := by
  have hint_term : ∀ (n : ℤ) (N : ℕ),
      Integrable (fun x : ℝ =>
        let ω := 2 * Real.pi * (n : ℝ) / (2 * L)
        (2 * |(c n).re| * ((ω * x) ^ (2 * N) / ((2 * N).factorial : ℝ)) +
          2 * |-(c n).im| *
            ((ω * x) ^ (2 * N) / ((2 * N).factorial : ℝ) +
              (ω * x) ^ (2 * N + 2) / ((2 * N + 2).factorial : ℝ)))) γ := by
    intro n N
    set ω := 2 * Real.pi * (n : ℝ) / (2 * L)
    have h1 : Integrable (fun x : ℝ => (ω * x) ^ (2 * N) / ((2 * N).factorial : ℝ)) γ := by
      simpa [eval_remEvenPoly] using integrable_poly_γ (remEvenPoly N ω)
    have h2 : Integrable (fun x : ℝ => (ω * x) ^ (2 * N + 2) / ((2 * N + 2).factorial : ℝ)) γ := by
      simpa [eval_remEvenPoly, show 2 * (N + 1) = 2 * N + 2 by ring] using
        integrable_poly_γ (remEvenPoly (N + 1) ω)
    exact (h1.const_mul _).add ((h1.add h2).const_mul _)
  have heq : (fun N : ℕ => ∫ x : ℝ, trigRem L c N x ∂γ) =
      fun N => ∑ n ∈ c.support, ∫ x : ℝ,
        (2 * |(c n).re| * (((2 * Real.pi * (n : ℝ) / (2 * L)) * x) ^ (2 * N) / ((2 * N).factorial : ℝ)) +
          2 * |-(c n).im| *
            (((2 * Real.pi * (n : ℝ) / (2 * L)) * x) ^ (2 * N) / ((2 * N).factorial : ℝ) +
              ((2 * Real.pi * (n : ℝ) / (2 * L)) * x) ^ (2 * N + 2) / ((2 * N + 2).factorial : ℝ))) ∂γ := by
    ext N
    unfold trigRem
    exact integral_finsetSum c.support fun n _ => hint_term n N
  rw [heq]
  have hzero : (0 : ℝ) = ∑ _ ∈ c.support, (0 : ℝ) := by simp
  rw [hzero]
  refine tendsto_finsetSum c.support fun n _ => ?_
  set ω := 2 * Real.pi * (n : ℝ) / (2 * L)
  have ht1 : Tendsto (fun N : ℕ => ∫ x : ℝ, (ω * x) ^ (2 * N) / ((2 * N).factorial : ℝ) ∂γ)
      atTop (𝓝 0) := tendsto_integral_pow_div_factorial ω
  have ht2 : Tendsto (fun N : ℕ => ∫ x : ℝ, (ω * x) ^ (2 * N + 2) / ((2 * N + 2).factorial : ℝ) ∂γ)
      atTop (𝓝 0) := by
    have hcomp := ht1.comp (tendsto_add_atTop_nat 1)
    have heq' : (fun N : ℕ => ∫ x : ℝ, (ω * x) ^ (2 * N + 2) / ((2 * N + 2).factorial : ℝ) ∂γ) =
        (fun N : ℕ => ∫ x : ℝ, (ω * x) ^ (2 * N) / ((2 * N).factorial : ℝ) ∂γ) ∘ (fun N => N + 1) := by
      ext N
      simp only [Function.comp_apply, show 2 * (N + 1) = 2 * N + 2 by ring]
    rw [heq']
    exact hcomp
  have hint1 : ∀ N, Integrable (fun x : ℝ => (ω * x) ^ (2 * N) / ((2 * N).factorial : ℝ)) γ := fun N => by
    simpa [eval_remEvenPoly] using integrable_poly_γ (remEvenPoly N ω)
  have hint2 : ∀ N, Integrable (fun x : ℝ => (ω * x) ^ (2 * N + 2) / ((2 * N + 2).factorial : ℝ)) γ := fun N => by
    simpa [eval_remEvenPoly, show 2 * (N + 1) = 2 * N + 2 by ring] using
      integrable_poly_γ (remEvenPoly (N + 1) ω)
  have heq2 : (fun N : ℕ => ∫ x : ℝ,
      (2 * |(c n).re| * ((ω * x) ^ (2 * N) / ((2 * N).factorial : ℝ)) +
        2 * |-(c n).im| *
          ((ω * x) ^ (2 * N) / ((2 * N).factorial : ℝ) +
            (ω * x) ^ (2 * N + 2) / ((2 * N + 2).factorial : ℝ))) ∂γ) =
      fun N => 2 * |(c n).re| * (∫ x : ℝ, (ω * x) ^ (2 * N) / ((2 * N).factorial : ℝ) ∂γ) +
        2 * |-(c n).im| *
          ((∫ x : ℝ, (ω * x) ^ (2 * N) / ((2 * N).factorial : ℝ) ∂γ) +
            (∫ x : ℝ, (ω * x) ^ (2 * N + 2) / ((2 * N + 2).factorial : ℝ) ∂γ)) := by
    ext N
    rw [integral_add (f := fun x => 2 * |(c n).re| * ((ω * x) ^ (2 * N) / ((2 * N).factorial : ℝ)))
        (g := fun x => 2 * |-(c n).im| * ((ω * x) ^ (2 * N) / ((2 * N).factorial : ℝ) +
          (ω * x) ^ (2 * N + 2) / ((2 * N + 2).factorial : ℝ)))
        ((hint1 N).const_mul _) (((hint1 N).add (hint2 N)).const_mul _),
      integral_const_mul, integral_const_mul,
      integral_add (f := fun x => (ω * x) ^ (2 * N) / ((2 * N).factorial : ℝ))
        (g := fun x => (ω * x) ^ (2 * N + 2) / ((2 * N + 2).factorial : ℝ))
        (hint1 N) (hint2 N)]
  rw [heq2]
  have hlim := ((ht1.const_mul (2 * |(c n).re|)).add
    ((ht1.add ht2).const_mul (2 * |-(c n).im|)))
  simpa using hlim

lemma exists_poly_approx (a : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ Q : Polynomial ℝ,
      (∀ x : ℝ, OMA.S_mo_47656.halfLineInd a x ≤ Q.eval x) ∧
      ∫ x : ℝ, Q.eval x ∂γ ≤ ∫ x : ℝ, OMA.S_mo_47656.halfLineInd a x ∂γ + ε := by
  let M : ℝ := max (|a| + 1) (Real.sqrt (6 / ε) + 1)
  have hM1 : 1 ≤ M := le_trans (by linarith [abs_nonneg a]) (le_max_left _ _)
  have hM0 : 0 < M := lt_of_lt_of_le zero_lt_one hM1
  have hMa : a < M := by
    have h1 : a ≤ |a| := le_abs_self a
    have h2 : |a| + 1 ≤ M := le_max_left _ _
    linarith
  have hM_sq : 1 / M ^ 2 < ε / 6 := by
    have hs : Real.sqrt (6 / ε) < M := lt_of_lt_of_le (by linarith) (le_max_right _ _)
    have hs0 : 0 ≤ Real.sqrt (6 / ε) := Real.sqrt_nonneg _
    have hsq : 6 / ε < M ^ 2 := by
      calc 6 / ε = (Real.sqrt (6 / ε)) ^ 2 := (Real.sq_sqrt (by positivity)).symm
        _ < M ^ 2 := sq_lt_sq' (by linarith) hs
    rw [div_lt_iff₀ (by positivity)]
    have : 6 < ε * M ^ 2 := by linarith [(div_lt_iff₀ hε).mp hsq]
    linarith
  let δ : ℝ := min 1 (ε / 6)
  have hδ0 : 0 < δ := lt_min zero_lt_one (by positivity)
  have hδ_le : δ ≤ ε / 6 := min_le_right _ _
  let η : ℝ := min (1 / 2) (ε / 12)
  have hη0 : 0 < η := lt_min (by norm_num) (by positivity)
  have hη_half : η ≤ 1 / 2 := min_le_left _ _
  have hη_le : 2 * η ≤ ε / 6 := by linarith [min_le_right (1 / 2 : ℝ) (ε / 12)]
  let L : ℝ := max (|a - δ| + 1) (max (M + 2) (Real.sqrt (12 / ε) + 1))
  have hL0 : 0 < L := by
    have : M + 2 ≤ L := (le_max_left _ _).trans (le_max_right _ _)
    linarith
  have hL1 : -L ≤ a - δ := by
    have h1 : |a - δ| + 1 ≤ L := le_max_left _ _
    have h2 : -(a - δ) ≤ |a - δ| := neg_le_abs _
    linarith
  have hL2 : M + 1 ≤ L := by
    have h1 : M + 2 ≤ L := (le_max_left _ _).trans (le_max_right _ _)
    linarith
  have hML : M ≤ L := by linarith
  have hL_sq : 2 / L ^ 2 < ε / 6 := by
    have hs : Real.sqrt (12 / ε) < L := by
      have h1 : Real.sqrt (12 / ε) + 1 ≤ L := (le_max_right _ _).trans (le_max_right _ _)
      linarith
    have hs0 : 0 ≤ Real.sqrt (12 / ε) := Real.sqrt_nonneg _
    have hsq : 12 / ε < L ^ 2 := by
      calc 12 / ε = (Real.sqrt (12 / ε)) ^ 2 := (Real.sq_sqrt (by positivity)).symm
        _ < L ^ 2 := sq_lt_sq' (by linarith) hs
    rw [div_lt_iff₀ (by positivity)]
    have : 12 < ε * L ^ 2 := by linarith [(div_lt_iff₀ hε).mp hsq]
    linarith
  obtain ⟨c, htrig_bd, htrig_Icc⟩ := trig_approx (a := a) (δ := δ) (M := M) (L := L) (η := η)
    hδ0 hL0 hL1 hL2 hη0
  have htend := tendsto_integral_trigRem L c
  rw [Metric.tendsto_atTop] at htend
  obtain ⟨N, hN⟩ := htend (ε / 6) (by positivity)
  have hrem_int : ∫ x : ℝ, trigRem L c N x ∂γ < ε / 6 := by
    have h := hN N le_rfl
    rw [Real.dist_eq, sub_zero] at h
    exact (le_abs_self _).trans_lt h
  let Q : Polynomial ℝ := trigUpperPoly L c N + Polynomial.C (1 / M ^ 2) * Polynomial.X ^ 2
  refine ⟨Q, ?_, ?_⟩
  · intro x
    have hQ_eval : Q.eval x = (trigUpperPoly L c N).eval x + (1 / M ^ 2) * x ^ 2 := by
      simp [Q]
    have h1 : (1 / M ^ 2) * x ^ 2 ≥ 0 := by positivity
    have h2 : trigEval L c x ≤ (trigUpperPoly L c N).eval x := trigEval_le_trigUpperPoly L c N x
    have h3 : 0 ≤ trigEval L c x := (htrig_bd x).1
    rw [hQ_eval]
    rcases le_or_gt M |x| with hxM | hxM
    · have hsq : 1 ≤ (1 / M ^ 2) * x ^ 2 := by
        rw [one_div_mul_eq_div, one_le_div (by positivity)]
        calc M ^ 2 ≤ |x| ^ 2 := sq_le_sq' (by linarith) hxM
          _ = x ^ 2 := sq_abs x
      have hind : OMA.S_mo_47656.halfLineInd a x ≤ 1 := by
        unfold OMA.S_mo_47656.halfLineInd
        by_cases hx : x ∈ Set.Ici a <;> simp [hx]
      linarith
    · have hxL : x ∈ Set.Icc (-L) L := by
        have hlt : |x| < L := hxM.trans_le hML
        exact ⟨by linarith [neg_le_abs x], by linarith [le_abs_self x]⟩
      have hT : bump a δ M x ≤ trigEval L c x := by
        have habs := abs_le.mp (htrig_Icc x hxL)
        linarith
      rcases lt_or_ge x a with hxa | hxa
      · have hind : OMA.S_mo_47656.halfLineInd a x = 0 := by
          unfold OMA.S_mo_47656.halfLineInd
          simp [Set.notMem_Ici.mpr hxa]
        linarith
      · have hxM' : x ≤ M := (le_abs_self x).trans hxM.le
        have hbump : bump a δ M x = 1 := bump_eq_one_of_mem hδ0 hxa hxM'
        have hind : OMA.S_mo_47656.halfLineInd a x = 1 := by
          unfold OMA.S_mo_47656.halfLineInd
          simp [hxa]
        linarith
  · have hQ_int : ∫ x : ℝ, Q.eval x ∂γ =
        ∫ x : ℝ, (trigUpperPoly L c N).eval x ∂γ + 1 / M ^ 2 := by
      have heq : (fun x : ℝ => Q.eval x) =
          fun x => (trigUpperPoly L c N).eval x + (1 / M ^ 2) * x ^ 2 := by
        ext x; simp [Q]
      rw [heq, integral_add (integrable_poly_γ _) ((integrable_pow_γ 2).const_mul _),
        integral_const_mul, integral_sq_γ, mul_one]
    have hint_trig : Integrable (trigEval L c) γ := by
      refine Integrable.of_bound ?_ 2 ?_
      · unfold trigEval
        exact (continuous_finsetSum _ fun n _ => by fun_prop).aestronglyMeasurable
      · refine ae_of_all _ fun x => ?_
        rw [Real.norm_of_nonneg (htrig_bd x).1]
        linarith [(htrig_bd x).2, hη_half]
    have hint_rem : Integrable (trigRem L c N) γ := by
      unfold trigRem
      refine integrable_finsetSum _ fun n _ => ?_
      set ω := 2 * Real.pi * (n : ℝ) / (2 * L)
      have ha : Integrable (fun x : ℝ => (ω * x) ^ (2 * N) / ((2 * N).factorial : ℝ)) γ := by
        simpa [eval_remEvenPoly] using integrable_poly_γ (remEvenPoly N ω)
      have hb : Integrable (fun x : ℝ => (ω * x) ^ (2 * N + 2) / ((2 * N + 2).factorial : ℝ)) γ := by
        simpa [eval_remEvenPoly, show 2 * (N + 1) = 2 * N + 2 by ring] using
          integrable_poly_γ (remEvenPoly (N + 1) ω)
      exact (ha.const_mul _).add ((ha.add hb).const_mul _)
    have hupper_int : ∫ x : ℝ, (trigUpperPoly L c N).eval x ∂γ ≤
        ∫ x : ℝ, trigEval L c x ∂γ + ε / 6 := by
      calc ∫ x : ℝ, (trigUpperPoly L c N).eval x ∂γ
          ≤ ∫ x : ℝ, (trigEval L c x + trigRem L c N x) ∂γ :=
            integral_mono (integrable_poly_γ _) (hint_trig.add hint_rem)
              (trigUpperPoly_le_trigEval_add_rem L c N)
        _ = ∫ x : ℝ, trigEval L c x ∂γ + ∫ x : ℝ, trigRem L c N x ∂γ :=
            integral_add hint_trig hint_rem
        _ ≤ ∫ x : ℝ, trigEval L c x ∂γ + ε / 6 := by linarith
    have htrig_pt : ∀ x : ℝ, trigEval L c x ≤
        OMA.S_mo_47656.halfLineInd a x +
          (Set.Ico (a - δ) a).indicator (fun _ => (1 : ℝ)) x +
          2 * η + (2 / L ^ 2) * x ^ 2 := by
      intro x
      have htail_nonneg : 0 ≤ (2 / L ^ 2) * x ^ 2 := by positivity
      by_cases hx : x ∈ Set.Icc (-L) L
      · have h1 : trigEval L c x ≤ bump a δ M x + 2 * η := by
          have habs := abs_le.mp (htrig_Icc x hx)
          linarith
        have h2 := bump_le_indicator (a := a) (M := M) hδ0 (x := x)
        linarith
      · have hLx : L ≤ |x| := by
          rw [Set.mem_Icc, not_and_or, not_le, not_le] at hx
          rcases hx with h | h
          · exact le_trans (by linarith) (neg_le_abs x)
          · exact le_trans h.le (le_abs_self x)
        have htail : 2 ≤ (2 / L ^ 2) * x ^ 2 := by
          rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
          have hsq : L ^ 2 ≤ x ^ 2 := by
            calc L ^ 2 ≤ |x| ^ 2 := sq_le_sq' (by linarith) hLx
              _ = x ^ 2 := sq_abs x
          linarith
        have h1 : 0 ≤ OMA.S_mo_47656.halfLineInd a x :=
          Set.indicator_nonneg (fun _ _ => zero_le_one) x
        have h2 : 0 ≤ (Set.Ico (a - δ) a).indicator (fun _ => (1 : ℝ)) x :=
          Set.indicator_nonneg (fun _ _ => zero_le_one) x
        linarith [(htrig_bd x).2, hη_half, hη0]
    have hint_ico : Integrable (fun x : ℝ => (Set.Ico (a - δ) a).indicator (fun _ => (1 : ℝ)) x) γ := by
      refine Integrable.of_bound ?_ 1 ?_
      · exact (measurable_const.indicator measurableSet_Ico).aestronglyMeasurable
      · refine ae_of_all _ fun x => ?_
        rw [Real.norm_eq_abs]
        by_cases hx : x ∈ Set.Ico (a - δ) a <;> simp [hx]
    have hint_rhs : Integrable (fun x : ℝ =>
        OMA.S_mo_47656.halfLineInd a x +
          (Set.Ico (a - δ) a).indicator (fun _ => (1 : ℝ)) x +
          2 * η + (2 / L ^ 2) * x ^ 2) γ :=
      (((integrable_halfLineInd_γ a).add hint_ico).add (integrable_const _)).add
        ((integrable_pow_γ 2).const_mul _)
    have htrig_int : ∫ x : ℝ, trigEval L c x ∂γ ≤
        ∫ x : ℝ, OMA.S_mo_47656.halfLineInd a x ∂γ + δ + 2 * η + 2 / L ^ 2 := by
      have hsplit : ∫ x : ℝ, (OMA.S_mo_47656.halfLineInd a x +
            (Set.Ico (a - δ) a).indicator (fun _ => (1 : ℝ)) x +
            2 * η + (2 / L ^ 2) * x ^ 2) ∂γ =
          ∫ x : ℝ, OMA.S_mo_47656.halfLineInd a x ∂γ +
            ∫ x : ℝ, (Set.Ico (a - δ) a).indicator (fun _ => (1 : ℝ)) x ∂γ +
            ∫ _ : ℝ, (2 * η : ℝ) ∂γ +
            ∫ x : ℝ, (2 / L ^ 2) * x ^ 2 ∂γ := by
        rw [integral_add (f := fun x => OMA.S_mo_47656.halfLineInd a x +
              (Set.Ico (a - δ) a).indicator (fun _ => (1 : ℝ)) x + 2 * η)
              (g := fun x => (2 / L ^ 2) * x ^ 2)
              (((integrable_halfLineInd_γ a).add hint_ico).add (integrable_const _))
              ((integrable_pow_γ 2).const_mul _),
            integral_add (f := fun x => OMA.S_mo_47656.halfLineInd a x +
              (Set.Ico (a - δ) a).indicator (fun _ => (1 : ℝ)) x)
              (g := fun _ => (2 * η : ℝ))
              ((integrable_halfLineInd_γ a).add hint_ico) (integrable_const _),
            integral_add (integrable_halfLineInd_γ a) hint_ico]
      calc ∫ x : ℝ, trigEval L c x ∂γ
          ≤ ∫ x : ℝ, (OMA.S_mo_47656.halfLineInd a x +
              (Set.Ico (a - δ) a).indicator (fun _ => (1 : ℝ)) x +
              2 * η + (2 / L ^ 2) * x ^ 2) ∂γ :=
            integral_mono hint_trig hint_rhs htrig_pt
        _ = ∫ x : ℝ, OMA.S_mo_47656.halfLineInd a x ∂γ +
              ∫ x : ℝ, (Set.Ico (a - δ) a).indicator (fun _ => (1 : ℝ)) x ∂γ +
              ∫ _ : ℝ, (2 * η : ℝ) ∂γ +
              ∫ x : ℝ, (2 / L ^ 2) * x ^ 2 ∂γ := hsplit
        _ ≤ ∫ x : ℝ, OMA.S_mo_47656.halfLineInd a x ∂γ + δ + 2 * η + 2 / L ^ 2 := by
            have hico := integral_indicator_Ico_le (a := a) hδ0.le
            have hconst : ∫ _ : ℝ, (2 * η : ℝ) ∂γ = 2 * η := by simp
            have htail : ∫ x : ℝ, (2 / L ^ 2) * x ^ 2 ∂γ = 2 / L ^ 2 := by
              rw [integral_const_mul, integral_sq_γ, mul_one]
            linarith
    linarith

theorem main : ∀ a : ℝ, ∃ P : ℕ → Polynomial ℝ,
    (∀ n x, OMA.S_mo_47656.halfLineInd a x ≤ (P n).eval x) ∧
    Tendsto (fun n => ∫ x, (P n).eval x ∂(gaussianReal 0 1)) atTop
      (𝓝 (∫ x, OMA.S_mo_47656.halfLineInd a x ∂(gaussianReal 0 1))) := by
  intro a
  have hex : ∀ n : ℕ, ∃ Q : Polynomial ℝ,
      (∀ x : ℝ, OMA.S_mo_47656.halfLineInd a x ≤ Q.eval x) ∧
      ∫ x : ℝ, Q.eval x ∂γ ≤ ∫ x : ℝ, OMA.S_mo_47656.halfLineInd a x ∂γ + 1 / ((n : ℝ) + 1) :=
    fun n => exists_poly_approx a (by positivity)
  choose P hPle hPint using hex
  refine ⟨P, hPle, ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ ?_ hPint
  · have h0 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    simpa using h0.const_add (∫ x : ℝ, OMA.S_mo_47656.halfLineInd a x ∂γ)
  · intro n
    exact integral_mono (integrable_halfLineInd_γ a) (integrable_poly_γ (P n)) (hPle n)

end Gemini3Mo47656

theorem OMA.solution : type_of% @OMA.S_mo_47656.main := Gemini3Mo47656.main
