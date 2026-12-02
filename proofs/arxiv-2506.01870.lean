import OMAStatements.S_arxiv_2506_01870
import Mathlib

section Sun2506Parts123

open UpperHalfPlane ModularGroup SlashInvariantForm ModularForm CuspForm
  Complex Real Filter Asymptotics Topology MatrixGroups
open EisensteinSeries Derivative
open scoped Manifold

namespace Sun2506

private noncomputable def D_op (f : ℍ → ℂ) (z : ℍ) : ℂ :=
  normalizedDerivOfComplex f z

private noncomputable def mul3 (z : ℍ) : ℍ :=
  ⟨3 * (z : ℂ), by simp [z.im_pos]⟩

private noncomputable def div3 (z : ℍ) : ℍ :=
  ⟨(z : ℂ) / 3, by simp [z.im_pos]⟩

@[simp] private lemma mul3_coe (z : ℍ) : (mul3 z : ℂ) = 3 * (z : ℂ) := rfl
@[simp] private lemma mul3_im (z : ℍ) : (mul3 z).im = 3 * z.im := by simp [mul3]
@[simp] private lemma div3_coe (z : ℍ) : (div3 z : ℂ) = (z : ℂ) / 3 := rfl
@[simp] private lemma div3_im (z : ℍ) : (div3 z).im = z.im / 3 := by simp [div3]

private noncomputable def E2star (z : ℍ) : ℂ :=
  (3 * E2 (mul3 z) - E2 z) / 2

private noncomputable def hMod (z : ℍ) : ℂ :=
  (ModularForm.eta z / ModularForm.eta (mul3 z)) ^ 12

private noncomputable def mkLevelOneModularForm (k : ℤ) (f : ℍ → ℂ)
    (hS : f ∣[k] ModularGroup.S = f)
    (hT : f ∣[k] ModularGroup.T = f)
    (hHolo : MDiff f)
    (hBdd : IsBoundedAtImInfty f) : ModularForm 𝒮ℒ k where
  toFun := f
  slash_action_eq' A hA := by
    obtain ⟨A, rfl⟩ := hA
    exact slash_action_generators_SL2Z hS hT A
  holo' := hHolo
  bdd_at_cusps' hc := by
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
    rw [OnePoint.isBoundedAt_iff_forall_SL2Z hc]
    intro γ _
    rw [slash_action_generators_SL2Z hS hT]
    exact hBdd

private lemma D_op_eq_qParam_mul_deriv_cuspFunction {f : ℍ → ℂ}
    (hf_holo : MDiff f) (hf_per : Function.Periodic (f ∘ ofComplex) (1 : ℝ))
    (hf_bdd : IsBoundedAtImInfty f) (z : ℍ) :
    D_op f z = Function.Periodic.qParam (1 : ℝ) z *
      deriv (cuspFunction 1 f) (Function.Periodic.qParam (1 : ℝ) z) := by
  have hdiff_cf : DifferentiableAt ℂ (cuspFunction 1 f) (Function.Periodic.qParam (1 : ℝ) z) := by
    have hq_norm : ‖Function.Periodic.qParam (1 : ℝ) z‖ < 1 := by
      rw [Function.Periodic.norm_qParam]
      have : 0 < 2 * π * z.im / 1 := by positivity [Real.pi_pos, z.im_pos]
      simpa using Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr this)
    exact (differentiableOn_cuspFunction_ball one_pos hf_per hf_holo hf_bdd).differentiableAt
      (Metric.isOpen_ball.mem_nhds (by simpa using hq_norm))
  have hdiff_q : HasDerivAt (fun w : ℂ => Function.Periodic.qParam (1 : ℝ) w)
      (2 * π * Complex.I * Function.Periodic.qParam (1 : ℝ) z) (z : ℂ) := by
    have h1 : (fun w : ℂ => Function.Periodic.qParam (1 : ℝ) w) =
        fun w : ℂ => Complex.exp (2 * π * Complex.I * w) := by
      ext w; simp [Function.Periodic.qParam]
    rw [h1]
    have h2 : HasDerivAt (fun w : ℂ => 2 * π * Complex.I * w) (2 * π * Complex.I) (z : ℂ) := by
      simpa using (hasDerivAt_id (z : ℂ)).const_mul (2 * π * Complex.I)
    simpa [Function.Periodic.qParam, mul_comm] using h2.cexp
  have hcomp : (f ∘ ofComplex) =ᶠ[𝓝 (z : ℂ)]
      (fun w : ℂ => cuspFunction 1 f (Function.Periodic.qParam (1 : ℝ) w)) := by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds z.im_pos] with w hw
    have hw' : ofComplex w = (⟨w, hw⟩ : ℍ) := ofComplex_apply_of_im_pos hw
    simp only [Function.comp_apply, hw']
    exact (eq_cuspFunction ⟨w, hw⟩ one_ne_zero hf_per).symm
  have hderiv : deriv (f ∘ ofComplex) z =
      deriv (cuspFunction 1 f) (Function.Periodic.qParam (1 : ℝ) z) *
        (2 * π * Complex.I * Function.Periodic.qParam (1 : ℝ) z) := by
    rw [hcomp.deriv_eq]
    exact (hdiff_cf.hasDerivAt.comp (z : ℂ) hdiff_q).deriv
  have h2piI : (2 * π * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  rw [D_op, normalizedDerivOfComplex, hderiv]
  field_simp [h2piI]

private lemma tendsto_D_op_zero_atImInfty {f : ℍ → ℂ}
    (hf_holo : MDiff f) (hf_per : Function.Periodic (f ∘ ofComplex) (1 : ℝ))
    (hf_bdd : IsBoundedAtImInfty f) :
    Tendsto (D_op f) atImInfty (𝓝 0) := by
  have hq0 : Tendsto (fun z : ℍ => Function.Periodic.qParam (1 : ℝ) z) atImInfty (𝓝 0) :=
    qParam_tendsto_atImInfty one_pos
  have hana : AnalyticAt ℂ (cuspFunction 1 f) 0 :=
    analyticAt_cuspFunction_zero one_pos hf_per hf_holo hf_bdd
  have hcont_d : ContinuousAt (deriv (cuspFunction 1 f)) 0 :=
    hana.deriv.continuousAt
  have hmul : Tendsto (fun z : ℍ => Function.Periodic.qParam (1 : ℝ) z *
      deriv (cuspFunction 1 f) (Function.Periodic.qParam (1 : ℝ) z)) atImInfty
      (𝓝 (0 * deriv (cuspFunction 1 f) 0)) :=
    hq0.mul (hcont_d.tendsto.comp hq0)
  rw [zero_mul] at hmul
  exact hmul.congr fun z => (D_op_eq_qParam_mul_deriv_cuspFunction hf_holo hf_per hf_bdd z).symm

private lemma E2_periodic : Function.Periodic (E2 ∘ ofComplex) (1 : ℝ) := by
  intro w
  by_cases hw : 0 < w.im
  · have hw1 : 0 < (w + (1 : ℝ)).im := by simpa using hw
    simp only [Function.comp_apply, ofComplex_apply_of_im_pos hw, ofComplex_apply_of_im_pos hw1]
    rw [E2_eq_tsum_cexp, E2_eq_tsum_cexp]
    congr 2
    apply tsum_congr
    intro n
    have hexp : Complex.exp (2 * π * Complex.I * (w + 1)) =
        Complex.exp (2 * π * Complex.I * w) := by
      rw [mul_add, Complex.exp_add, mul_one, Complex.exp_two_pi_mul_I, mul_one]
    simp only [ofReal_one, hexp]
  · have hw1 : (w + (1 : ℝ)).im ≤ 0 := by simpa using not_lt.mp hw
    have hw0 : w.im ≤ 0 := not_lt.mp hw
    simp only [Function.comp_apply]
    rw [ofComplex_apply_of_im_nonpos hw1, ofComplex_apply_of_im_nonpos hw0]

private lemma D_op_D2 (γ : SL(2, ℤ)) (z : ℍ) :
    D_op (D2 γ) z = -((γ 1 0 : ℂ) / denom γ z) ^ 2 := by
  have hden : denom γ z ≠ 0 := denom_ne_zero γ z
  have hden_eq : denom γ z = (γ 1 0 : ℂ) * (z : ℂ) + (γ 1 1 : ℂ) := by
    simp [denom]
  have hden' : (γ 1 0 : ℂ) * (z : ℂ) + (γ 1 1 : ℂ) ≠ 0 := hden_eq ▸ hden
  have hcomp : (D2 γ ∘ ofComplex) =ᶠ[𝓝 (z : ℂ)]
      fun w : ℂ => (2 * π * Complex.I * (γ 1 0 : ℂ)) / ((γ 1 0 : ℂ) * w + (γ 1 1 : ℂ)) := by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds z.im_pos] with w hw
    simp [Function.comp_apply, ofComplex_apply_of_im_pos hw, D2, denom]
  have hlin : HasDerivAt (fun w : ℂ => (γ 1 0 : ℂ) * w + (γ 1 1 : ℂ)) (γ 1 0 : ℂ) (z : ℂ) := by
    simpa using ((hasDerivAt_id (z : ℂ)).const_mul (γ 1 0 : ℂ)).add_const (γ 1 1 : ℂ)
  have hdiv : HasDerivAt
      (fun w : ℂ => (2 * π * Complex.I * (γ 1 0 : ℂ)) / ((γ 1 0 : ℂ) * w + (γ 1 1 : ℂ)))
      ((0 * ((γ 1 0 : ℂ) * (z : ℂ) + (γ 1 1 : ℂ)) -
        (2 * π * Complex.I * (γ 1 0 : ℂ)) * (γ 1 0 : ℂ)) /
        ((γ 1 0 : ℂ) * (z : ℂ) + (γ 1 1 : ℂ)) ^ 2) (z : ℂ) :=
    (hasDerivAt_const (z : ℂ) (2 * π * Complex.I * (γ 1 0 : ℂ))).div hlin hden'
  have h2piI : (2 * π * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  rw [D_op, normalizedDerivOfComplex, hcomp.deriv_eq, hdiv.deriv, hden_eq]
  field_simp [h2piI, hden']
  ring

private lemma MDiff_D2 (γ : SL(2, ℤ)) : MDiff (D2 γ) := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  intro w hw
  have hden : (γ 1 0 : ℂ) * w + (γ 1 1 : ℂ) ≠ 0 := by
    simpa [denom] using denom_ne_zero γ ⟨w, hw⟩
  have hcomp : (D2 γ ∘ ofComplex) =ᶠ[𝓝 w]
      fun u : ℂ => (2 * π * Complex.I * (γ 1 0 : ℂ)) / ((γ 1 0 : ℂ) * u + (γ 1 1 : ℂ)) := by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds hw] with u hu
    simp [Function.comp_apply, ofComplex_apply_of_im_pos hu, D2, denom]
  have hdiff : DifferentiableAt ℂ
      (fun u : ℂ => (2 * π * Complex.I * (γ 1 0 : ℂ)) / ((γ 1 0 : ℂ) * u + (γ 1 1 : ℂ))) w :=
    (differentiableAt_const _).div
      (((differentiableAt_id).const_mul _).add (differentiableAt_const _)) hden
  exact (hdiff.congr_of_eventuallyEq hcomp).differentiableWithinAt

private lemma tendsto_atImInfty_of_hasSum_qExpansion {f : ℍ → ℂ} {c : ℕ → ℂ}
    (hf_per : Function.Periodic (f ∘ ofComplex) (1 : ℝ))
    (hf_holo : MDiff f) (hf_bdd : IsBoundedAtImInfty f)
    (hsum : ∀ τ : ℍ, HasSum (fun m => c m • Function.Periodic.qParam (1 : ℝ) τ ^ m) (f τ)) :
    Tendsto f atImInfty (𝓝 (c 0)) := by
  have hq0 : Tendsto (fun z : ℍ => Function.Periodic.qParam (1 : ℝ) z) atImInfty (𝓝 0) :=
    qParam_tendsto_atImInfty one_pos
  have hana : AnalyticAt ℂ (cuspFunction 1 f) 0 :=
    analyticAt_cuspFunction_zero one_pos hf_per hf_holo hf_bdd
  have hfps := hasFPowerSeriesOnBall_cuspFunction one_pos hana hsum
  have hcoeff : cuspFunction 1 f 0 = c 0 := by
    have h0 := hfps.coeff_zero 1
    simpa [qExpansionFormalMultilinearSeries] using h0.symm
  have h1 := hana.continuousAt.tendsto.comp hq0
  rw [hcoeff] at h1
  exact h1.congr fun z => eq_cuspFunction z one_ne_zero hf_per

private lemma tendsto_E2_one_atImInfty : Tendsto E2 atImInfty (𝓝 1) := by
  have h := tendsto_atImInfty_of_hasSum_qExpansion E2_periodic E2_mdifferentiable
    isBoundedAtImInfty_E2 (fun τ => by
      simpa only [Function.Periodic.qParam, ofReal_one, div_one] using hasSum_qExpansion_E2 (z := τ))
  simpa using h

private lemma isBoundedAtImInfty_of_tendsto {f : ℍ → ℂ} {c : ℂ}
    (hf : Tendsto f atImInfty (𝓝 c)) : IsBoundedAtImInfty f := by
  rw [IsBoundedAtImInfty, BoundedAtFilter]
  exact hf.isBigO_one ℝ

private lemma denom_SL_eq (γ : SL(2, ℤ)) (z : ℍ) :
    denom γ z = (γ 1 0 : ℂ) * (z : ℂ) + (γ 1 1 : ℂ) := by
  simp [denom]

private lemma periodic_of_SL_T {k : ℤ} {f : ℍ → ℂ} (hT : f ∣[k] ModularGroup.T = f) :
    Function.Periodic (f ∘ ofComplex) (1 : ℝ) := by
  intro w
  by_cases hw : 0 < w.im
  · have hw1 : 0 < (w + (1 : ℝ)).im := by simpa using hw
    simp only [Function.comp_apply, ofComplex_apply_of_im_pos hw, ofComplex_apply_of_im_pos hw1]
    have hTw := congrFun hT ⟨w, hw⟩
    have hact : ModularGroup.T • (⟨w, hw⟩ : ℍ) = ⟨w + (1 : ℝ), hw1⟩ := by
      ext
      rw [UpperHalfPlane.modular_T_smul]
      simp [add_comm]
    have hden : denom ModularGroup.T (⟨w, hw⟩ : ℍ) = 1 := by
      rw [denom_SL_eq]
      simp [ModularGroup.T]
    simp only [ModularForm.SL_slash_apply, hact, hden, one_zpow, mul_one] at hTw
    exact hTw
  · have hw1 : (w + (1 : ℝ)).im ≤ 0 := by simpa using not_lt.mp hw
    have hw0 : w.im ≤ 0 := not_lt.mp hw
    simp only [Function.comp_apply]
    rw [ofComplex_apply_of_im_nonpos hw1, ofComplex_apply_of_im_nonpos hw0]

theorem ramanujan_D_E2 (z : ℍ) :
    D_op E2 z = (E2 z ^ 2 - (E₄ : ℍ → ℂ) z) / 12 := by
  let R : ℍ → ℂ := fun w => D_op E2 w - E2 w ^ 2 / 12 + (E₄ : ℍ → ℂ) w / 12
  have hR_slash : ∀ γ : SL(2, ℤ), R ∣[(4 : ℤ)] γ = R := by
    intro γ
    ext w
    have hD := congrFun (normalizedDerivOfComplex_SL_slash (k := 2) E2_mdifferentiable (γ := γ)) w
    have hE2_fun : E2 ∣[(2 : ℤ)] γ = E2 - (1 / (2 * riemannZeta 2)) • D2 γ := E2_slash_action γ
    have hE2 := congrFun hE2_fun w
    have hD_lhs : D_op (E2 ∣[(2 : ℤ)] γ) w =
        D_op E2 w - (1 / (2 * riemannZeta 2)) * D_op (D2 γ) w := by
      rw [hE2_fun]
      have h1 := congrFun (normalizedDerivOfComplex_sub E2 ((1 / (2 * riemannZeta 2)) • D2 γ)
        E2_mdifferentiable ((MDiff_D2 γ).const_smul _)) w
      have h2 := congrFun (normalizedDerivOfComplex_smul (1 / (2 * riemannZeta 2)) (D2 γ)
        (MDiff_D2 γ)) w
      simp only [D_op, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h1 h2 ⊢
      rw [h1, h2]
    have hE4 := congrFun (SlashInvariantFormClass.slash_action_eq E₄ _ ⟨γ, rfl⟩) w
    have hD2_d := D_op_D2 γ w
    have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
    have hden : denom γ w ≠ 0 := denom_ne_zero γ w
    simp only [R, ModularForm.SL_slash_apply, D_op, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      D2] at hD hE2 hD_lhs hE4 hD2_d ⊢
    rw [hD_lhs, hD2_d] at hD
    rw [riemannZeta_two] at hD hE2
    have hpow4 : denom γ w ^ (-4 : ℤ) = (denom γ w ^ (-2 : ℤ)) ^ 2 := by
      rw [← zpow_natCast, ← zpow_mul]; norm_num
    have hpow22 : denom γ w ^ (-(2 + 2 : ℤ)) = (denom γ w ^ (-2 : ℤ)) ^ 2 := by
      rw [show -(2 + 2 : ℤ) = -4 by norm_num]; exact hpow4
    have hE4' : (E₄ : ℍ → ℂ) (γ • w) * (denom γ w ^ (-2 : ℤ)) ^ 2 = (E₄ : ℍ → ℂ) w := by
      have hE4_sl : ((E₄ : ℍ → ℂ) ∣[(4 : ℤ)] γ) w = (E₄ : ℍ → ℂ) w := hE4
      simpa only [ModularForm.SL_slash_apply, hpow4] using hE4_sl
    have h1 : E2 (γ • w) * denom γ w ^ (-2 : ℤ) =
        E2 w - 1 / (2 * ((π : ℂ) ^ 2 / 6)) * (2 * ↑π * Complex.I * ↑(γ 1 0) / denom γ w) := hE2
    have h2 : normalizedDerivOfComplex E2 (γ • w) * (denom γ w ^ (-2 : ℤ)) ^ 2 =
        normalizedDerivOfComplex E2 w -
          1 / (2 * ((π : ℂ) ^ 2 / 6)) * -(↑(γ 1 0) / denom γ w) ^ 2 +
          2 * (2 * ↑π * Complex.I)⁻¹ * (↑(γ 1 0) / denom γ w) *
            (E2 w - 1 / (2 * ((π : ℂ) ^ 2 / 6)) * (2 * ↑π * Complex.I * ↑(γ 1 0) / denom γ w)) := by
      rw [← h1]
      rw [hpow22] at hD
      linear_combination -hD
    rw [hpow4]
    calc
      (normalizedDerivOfComplex E2 (γ • w) - E2 (γ • w) ^ 2 / 12 + (E₄ : ℍ → ℂ) (γ • w) / 12) *
          (denom γ w ^ (-2 : ℤ)) ^ 2
        = normalizedDerivOfComplex E2 (γ • w) * (denom γ w ^ (-2 : ℤ)) ^ 2 -
          (E2 (γ • w) * denom γ w ^ (-2 : ℤ)) ^ 2 / 12 +
          ((E₄ : ℍ → ℂ) (γ • w) * (denom γ w ^ (-2 : ℤ)) ^ 2) / 12 := by ring
      _ = normalizedDerivOfComplex E2 w - E2 w ^ 2 / 12 + (E₄ : ℍ → ℂ) w / 12 := by
          rw [h2, h1, hE4']
          field_simp [hpi, hI, hden]
          ring_nf
          simp [Complex.I_sq]
  have hR_holo : MDiff R := by
    have h1 : MDiff (D_op E2) := normalizedDerivOfComplex_mdifferentiable E2_mdifferentiable
    have h2 : MDiff (fun w : ℍ => (E2 w : ℂ) ^ 2 / (12 : ℂ)) := by
      rw [UpperHalfPlane.mdifferentiable_iff]
      have hE2 := UpperHalfPlane.mdifferentiable_iff.mp E2_mdifferentiable
      intro w hw
      exact ((hE2 w hw).pow 2).div_const 12
    have h3 : MDiff (fun w : ℍ => ((E₄ : ℍ → ℂ) w : ℂ) / (12 : ℂ)) := by
      rw [UpperHalfPlane.mdifferentiable_iff]
      have hE4 := UpperHalfPlane.mdifferentiable_iff.mp E₄.holo'
      intro w hw
      exact (hE4 w hw).div_const 12
    exact (h1.sub h2).add h3
  have hR_lim : Tendsto R atImInfty (𝓝 0) := by
    have hD0 := tendsto_D_op_zero_atImInfty E2_mdifferentiable E2_periodic isBoundedAtImInfty_E2
    have hE2_1 := tendsto_E2_one_atImInfty
    have hE4_1 : Tendsto (fun w : ℍ => (E₄ : ℍ → ℂ) w) atImInfty (𝓝 1) := by
      have hana := ModularFormClass.analyticAt_cuspFunction_zero (f := E₄) one_pos
        one_mem_strictPeriods_SL
      have hper : Function.Periodic ((E₄ : ℍ → ℂ) ∘ ofComplex) (1 : ℝ) :=
        periodic_of_SL_T (SlashInvariantFormClass.slash_action_eq E₄ _ ⟨ModularGroup.T, rfl⟩)
      have h0 : cuspFunction 1 (E₄ : ℍ → ℂ) 0 = 1 := by
        have hq0 := UpperHalfPlane.qExpansion_coeff_zero (f := (E₄ : ℍ → ℂ)) one_pos hana hper
        have hc0 := E_qExpansion_coeff_zero (by norm_num : 3 ≤ 4) ⟨2, rfl⟩
        have hval := cuspFunction_apply_zero one_pos hana hper
        rw [hval, ← hq0, hc0]
      have hq := qParam_tendsto_atImInfty one_pos
      have hlim := hana.continuousAt.tendsto.comp hq
      rw [h0] at hlim
      exact hlim.congr fun w => eq_cuspFunction w one_ne_zero hper
    have hlim := ((hD0.sub ((hE2_1.pow 2).div_const 12)).add (hE4_1.div_const 12))
    convert hlim using 1
    norm_num
  have hR_bdd : IsBoundedAtImInfty R := isBoundedAtImInfty_of_tendsto hR_lim
  let RF : ModularForm 𝒮ℒ 4 := mkLevelOneModularForm 4 R (hR_slash ModularGroup.S)
    (hR_slash ModularGroup.T) hR_holo hR_bdd
  have hRF0 : RF = 0 := by
    apply sturm_bound_levelOne_nat (k := 4)
    have hcoeff0 : (qExpansion 1 RF).coeff 0 = 0 := by
      have hana := ModularFormClass.analyticAt_cuspFunction_zero (f := RF) one_pos
        one_mem_strictPeriods_SL
      have hper : Function.Periodic ((RF : ℍ → ℂ) ∘ ofComplex) (1 : ℝ) :=
        periodic_of_SL_T (hR_slash ModularGroup.T)
      have h1 := UpperHalfPlane.qExpansion_coeff_zero (f := (RF : ℍ → ℂ)) one_pos hana hper
      have h2 : valueAtInfty (RF : ℍ → ℂ) = 0 := hR_lim.limUnder_eq
      exact h1.trans h2
    have hord : (1 : ℕ∞) ≤ (qExpansion 1 RF).order := by
      refine PowerSeries.le_order (qExpansion 1 RF) 1 ?_
      intro n hn
      have hn0 : n = 0 := by
        have : (n : ℕ∞) < (1 : ℕ) := by simpa using hn
        exact Nat.lt_one_iff.mp (Nat.cast_lt.mp this)
      subst hn0
      exact hcoeff0
    exact lt_of_lt_of_le (by norm_num) hord
  have hRz : R z = 0 := congrFun (congrArg DFunLike.coe hRF0) z
  linear_combination hRz

theorem D_hMod (z : ℍ) : D_op hMod z = -hMod z * E2star z := by
  have heta1 : ModularForm.eta z ≠ 0 := ModularForm.eta_ne_zero z.im_pos
  have heta3 : ModularForm.eta (mul3 z) ≠ 0 := ModularForm.eta_ne_zero (mul3 z).im_pos
  have hdiff1 : DifferentiableAt ℂ ModularForm.eta (z : ℂ) :=
    ModularForm.differentiableAt_eta_of_mem_upperHalfPlaneSet z.im_pos
  have hdiff3 : DifferentiableAt ℂ ModularForm.eta ((mul3 z) : ℂ) :=
    ModularForm.differentiableAt_eta_of_mem_upperHalfPlaneSet (mul3 z).im_pos
  have hdiff3_comp : HasDerivAt (fun w : ℂ => ModularForm.eta (3 * w))
      (deriv ModularForm.eta (3 * (z : ℂ)) * 3) (z : ℂ) := by
    have hlin : HasDerivAt (fun w : ℂ => (3 : ℂ) * w) 3 (z : ℂ) := by
      simpa using (hasDerivAt_id (z : ℂ)).const_mul (3 : ℂ)
    exact hdiff3.hasDerivAt.comp (z : ℂ) hlin
  have hdiv : HasDerivAt (fun w : ℂ => ModularForm.eta w / ModularForm.eta (3 * w))
      ((deriv ModularForm.eta z * ModularForm.eta (3 * (z : ℂ)) -
        ModularForm.eta z * (deriv ModularForm.eta (3 * (z : ℂ)) * 3)) /
        ModularForm.eta (3 * (z : ℂ)) ^ 2) (z : ℂ) :=
    hdiff1.hasDerivAt.div hdiff3_comp heta3
  have hpow : HasDerivAt (fun w : ℂ => (ModularForm.eta w / ModularForm.eta (3 * w)) ^ 12)
      ((12 : ℂ) * (ModularForm.eta z / ModularForm.eta (3 * (z : ℂ))) ^ 11 *
        ((deriv ModularForm.eta z * ModularForm.eta (3 * (z : ℂ)) -
          ModularForm.eta z * (deriv ModularForm.eta (3 * (z : ℂ)) * 3)) /
          ModularForm.eta (3 * (z : ℂ)) ^ 2)) (z : ℂ) := by
    simpa using hdiv.fun_pow 12
  have hcomp : (hMod ∘ ofComplex) =ᶠ[𝓝 (z : ℂ)]
      fun w : ℂ => (ModularForm.eta w / ModularForm.eta (3 * w)) ^ 12 := by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds z.im_pos] with w hw
    simp [Function.comp_apply, ofComplex_apply_of_im_pos hw, hMod, mul3]
  have hld1 := ModularForm.logDeriv_eta_eq_E2 z
  have hld3 := ModularForm.logDeriv_eta_eq_E2 (mul3 z)
  rw [logDeriv_apply] at hld1 hld3
  have hd1 : deriv ModularForm.eta z = (π * Complex.I / 12) * E2 z * ModularForm.eta z :=
    (div_eq_iff heta1).mp hld1
  have hd3 : deriv ModularForm.eta (3 * (z : ℂ)) =
      (π * Complex.I / 12) * E2 (mul3 z) * ModularForm.eta (3 * (z : ℂ)) := by
    simp only [mul3_coe] at hld3 heta3
    exact (div_eq_iff heta3).mp hld3
  have h2piI : (2 * π * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  rw [D_op, normalizedDerivOfComplex, hcomp.deriv_eq, hpow.deriv]
  simp only [hMod, E2star, mul3_coe] at heta3 ⊢
  rw [hd1, hd3]
  field_simp [h2piI, heta1, heta3]
  ring

/-! ### Section 1B: Γ₀(3) Sturm Bound via 4-Coset Product -/

-- Analytic product of two MDiff functions on ℍ is 0 implies one is 0
private lemma mdiff_mul_eq_zero {f g : ℍ → ℂ} (hf : MDiff f) (hg : MDiff g)
    (hfg : ∀ z : ℍ, f z * g z = 0) : (∀ z : ℍ, f z = 0) ∨ (∀ z : ℍ, g z = 0) := by
  by_contra h
  push Not at h
  obtain ⟨⟨z₁, hz₁⟩, ⟨z₂, hz₂⟩⟩ := h
  have hf_ana : AnalyticOnNhd ℂ (f ∘ ofComplex) upperHalfPlaneSet := by
    have hdiff := UpperHalfPlane.mdifferentiable_iff.mp hf
    intro w hw
    exact hdiff.analyticAt (isOpen_upperHalfPlaneSet.mem_nhds hw)
  have hg_ana : AnalyticOnNhd ℂ (g ∘ ofComplex) upperHalfPlaneSet := by
    have hdiff := UpperHalfPlane.mdifferentiable_iff.mp hg
    intro w hw
    exact hdiff.analyticAt (isOpen_upperHalfPlaneSet.mem_nhds hw)
  have hconn : IsPreconnected upperHalfPlaneSet :=
    (convex_halfSpace_im_gt 0).isPreconnected
  have hf_cont : ContinuousAt (f ∘ ofComplex) (z₁ : ℂ) :=
    (hf_ana (z₁ : ℂ) z₁.im_pos).continuousAt
  have hne_nhds : ∀ᶠ w in 𝓝 (z₁ : ℂ), (f ∘ ofComplex) w ≠ 0 := by
    have hval : (f ∘ ofComplex) (z₁ : ℂ) ≠ 0 := by
      simpa [Function.comp_apply, ofComplex_apply] using hz₁
    exact hf_cont.eventually_ne hval
  have hg_ev0 : (g ∘ ofComplex) =ᶠ[𝓝 (z₁ : ℂ)] 0 := by
    filter_upwards [hne_nhds, isOpen_upperHalfPlaneSet.mem_nhds z₁.im_pos] with w hwf hw
    have hw_eq : ofComplex w = (⟨w, hw⟩ : ℍ) := ofComplex_apply_of_im_pos hw
    simp only [Function.comp_apply, hw_eq] at hwf ⊢
    exact (mul_eq_zero.mp (hfg ⟨w, hw⟩)).resolve_left hwf
  have hg0 : Set.EqOn (g ∘ ofComplex) 0 upperHalfPlaneSet :=
    hg_ana.eqOn_zero_of_preconnected_of_eventuallyEq_zero hconn z₁.im_pos hg_ev0
  have : (g ∘ ofComplex) (z₂ : ℂ) = 0 := hg0 z₂.im_pos
  simp [Function.comp_apply, ofComplex_apply] at this
  exact hz₂ this

-- Slash action of SL(2, ℤ) preserves MDiff
private lemma mdiff_SL_slash {k : ℤ} {f : ℍ → ℂ} (hf : MDiff f) (γ : SL(2, ℤ)) :
    MDiff (f ∣[k] γ) := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  intro w hw
  have hden : (γ 1 0 : ℂ) * w + (γ 1 1 : ℂ) ≠ 0 := by
    simpa [denom] using denom_ne_zero γ ⟨w, hw⟩
  have hsmul : DifferentiableAt ℂ
      (fun u : ℂ => ((γ 0 0 : ℂ) * u + (γ 0 1 : ℂ)) / ((γ 1 0 : ℂ) * u + (γ 1 1 : ℂ))) w :=
    (((differentiableAt_id).const_mul _).add (differentiableAt_const _)).div
      (((differentiableAt_id).const_mul _).add (differentiableAt_const _)) hden
  have hgw_im : 0 < (((γ 0 0 : ℂ) * w + (γ 0 1 : ℂ)) / ((γ 1 0 : ℂ) * w + (γ 1 1 : ℂ))).im := by
    have hcoe : ((γ • (⟨w, hw⟩ : ℍ) : ℍ) : ℂ) =
        ((γ 0 0 : ℂ) * w + (γ 0 1 : ℂ)) / ((γ 1 0 : ℂ) * w + (γ 1 1 : ℂ)) := by
      simp [UpperHalfPlane.coe_smul_of_det_pos, num, denom]
    rw [← hcoe]
    exact (γ • (⟨w, hw⟩ : ℍ)).im_pos
  have hf_diff : DifferentiableAt ℂ (f ∘ ofComplex)
      (((γ 0 0 : ℂ) * w + (γ 0 1 : ℂ)) / ((γ 1 0 : ℂ) * w + (γ 1 1 : ℂ))) :=
    (UpperHalfPlane.mdifferentiable_iff.mp hf).differentiableAt
      (isOpen_upperHalfPlaneSet.mem_nhds hgw_im)
  have hzpow : DifferentiableAt ℂ (fun u : ℂ => ((γ 1 0 : ℂ) * u + (γ 1 1 : ℂ)) ^ (-k)) w :=
    ((((differentiableAt_id).const_mul _).add (differentiableAt_const _)).zpow (Or.inl hden))
  have hprod := (hf_diff.comp w hsmul).mul hzpow
  have heq : ((f ∣[k] γ) ∘ ofComplex) =ᶠ[𝓝 w]
      fun u : ℂ => (f ∘ ofComplex) (((γ 0 0 : ℂ) * u + (γ 0 1 : ℂ)) /
        ((γ 1 0 : ℂ) * u + (γ 1 1 : ℂ))) * ((γ 1 0 : ℂ) * u + (γ 1 1 : ℂ)) ^ (-k) := by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds hw] with u hu
    have hcoe : ((γ • (⟨u, hu⟩ : ℍ) : ℍ) : ℂ) =
        ((γ 0 0 : ℂ) * u + (γ 0 1 : ℂ)) / ((γ 1 0 : ℂ) * u + (γ 1 1 : ℂ)) := by
      simp [UpperHalfPlane.coe_smul_of_det_pos, num, denom]
    simp only [Function.comp_apply, ofComplex_apply_of_im_pos hu, ModularForm.SL_slash_apply,
      ← hcoe, ofComplex_apply]
    have hdu : denom γ (⟨u, hu⟩ : ℍ) = (γ 1 0 : ℂ) * u + (γ 1 1 : ℂ) := denom_SL_eq γ ⟨u, hu⟩
    rw [hdu]
  exact (hprod.congr_of_eventuallyEq heq).differentiableWithinAt

-- If F : ModularForm 𝒮ℒ k is O(exp(-2π m z.im)) at atImInfty, then coeff r = 0 for r < m
private lemma qExpansion_coeff_eq_zero_of_isBigO_exp {k : ℤ} (F : ModularForm 𝒮ℒ k) (m : ℕ)
    (hO : (fun z : ℍ => (F : ℍ → ℂ) z) =O[atImInfty]
      (fun z : ℍ => Real.exp (-2 * π * (m : ℝ) * z.im))) :
    ∀ r < m, (qExpansion 1 F).coeff r = 0 := by
  have hper : Function.Periodic ((F : ℍ → ℂ) ∘ ofComplex) (1 : ℝ) :=
    periodic_of_SL_T (SlashInvariantFormClass.slash_action_eq F _ ⟨ModularGroup.T, rfl⟩)
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    intro hr
    have hhasSum : ∀ z : ℍ, HasSum
        (fun n : ℕ => (qExpansion 1 F).coeff n * Function.Periodic.qParam (1 : ℝ) z ^ n) (F z) := by
      intro z
      simpa [smul_eq_mul] using hasSum_qExpansion one_pos hper F.holo'
        (ModularFormClass.bdd_at_infty F) z
    have hlim0 : Tendsto (fun y : ℝ => (F : ℍ → ℂ)
        (if hy : 0 < y then ⟨Complex.I * y, by simp [hy]⟩ else UpperHalfPlane.I) *
        Real.exp (2 * π * (r : ℝ) * y)) atTop (𝓝 0) := by
      obtain ⟨C, hC⟩ := hO.bound
      rw [Filter.Eventually, atImInfty_mem] at hC
      obtain ⟨A, hA⟩ := hC
      have hdom : Tendsto (fun y : ℝ => C * Real.exp (-2 * π * ((m : ℝ) - (r : ℝ)) * y))
          atTop (𝓝 0) := by
        have hpos : 0 < 2 * π * ((m : ℝ) - (r : ℝ)) := by
          have : (r : ℝ) < (m : ℝ) := Nat.cast_lt.mpr hr
          positivity [Real.pi_pos, sub_pos.mpr this]
        have hneg : Tendsto (fun y : ℝ => -(2 * π * ((m : ℝ) - (r : ℝ))) * y) atTop atBot :=
          Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hpos) tendsto_id
        have hexp : Tendsto (fun y : ℝ => Real.exp (-(2 * π * ((m : ℝ) - (r : ℝ))) * y))
            atTop (𝓝 0) := Real.tendsto_exp_atBot.comp hneg
        simpa [mul_zero, neg_mul] using hexp.const_mul C
      refine squeeze_zero_norm' ?_ hdom
      filter_upwards [Filter.eventually_ge_atTop (max A 1)] with y hy
      have hy0 : 0 < y := lt_of_lt_of_le zero_lt_one (le_trans (le_max_right A 1) hy)
      have hyA : A ≤ y := le_trans (le_max_left A 1) hy
      simp only [dif_pos hy0, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      have hbd := hA ⟨Complex.I * y, by simp [hy0]⟩ (by simpa using hyA)
      simp only [Real.norm_of_nonneg (Real.exp_pos _).le] at hbd
      calc
        ‖(F : ℍ → ℂ) ⟨Complex.I * y, by simp [hy0]⟩‖ * Real.exp (2 * π * (r : ℝ) * y)
          ≤ C * Real.exp (-2 * π * (m : ℝ) * y) * Real.exp (2 * π * (r : ℝ) * y) := by
            gcongr; simpa using hbd
        _ = C * Real.exp (-2 * π * ((m : ℝ) - (r : ℝ)) * y) := by
            rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    have hlim_coeff : Tendsto (fun y : ℝ => (F : ℍ → ℂ)
        (if hy : 0 < y then ⟨Complex.I * y, by simp [hy]⟩ else UpperHalfPlane.I) *
        Real.exp (2 * π * (r : ℝ) * y)) atTop (𝓝 ((qExpansion 1 F).coeff r)) := by
      have hshift : ∀ (y : ℝ) (hy : 0 < y),
          (F : ℍ → ℂ) ⟨Complex.I * y, by simp [hy]⟩ * (Real.exp (2 * π * (r : ℝ) * y) : ℂ) =
          (qExpansion 1 F).coeff r +
            ∑' k : ℕ, (qExpansion 1 F).coeff (r + 1 + k) *
              (Real.exp (-2 * π * y) : ℂ) ^ (k + 1) := by
        intro y hy
        set zy : ℍ := ⟨Complex.I * y, by simp [hy]⟩
        have hqy : Function.Periodic.qParam (1 : ℝ) zy = (Real.exp (-2 * π * y) : ℂ) := by
          simp only [Function.Periodic.qParam, ofReal_one, div_one, zy]
          rw [show 2 * π * Complex.I * (Complex.I * (y : ℂ)) = ((-2 * π * y : ℝ) : ℂ) by
            push_cast; linear_combination 2 * (π : ℂ) * (y : ℂ) * Complex.I_sq]
          exact (Complex.ofReal_exp _).symm
        have hsum_y := hhasSum zy
        rw [hqy] at hsum_y
        have hsum_shifted := (hasSum_nat_add_iff' r).mpr hsum_y
        have hfin0 : ∑ i ∈ Finset.range r, (qExpansion 1 F).coeff i *
            (Real.exp (-2 * π * y) : ℂ) ^ i = 0 := by
          apply Finset.sum_eq_zero
          intro i hi
          rw [ih i (Finset.mem_range.mp hi) (lt_trans (Finset.mem_range.mp hi) hr), zero_mul]
        rw [hfin0, sub_zero] at hsum_shifted
        have hsum_mul := hsum_shifted.mul_right ((Real.exp (2 * π * (r : ℝ) * y) : ℂ))
        have hterm : ∀ k : ℕ, (qExpansion 1 F).coeff (k + r) * (Real.exp (-2 * π * y) : ℂ) ^ (k + r) *
            (Real.exp (2 * π * (r : ℝ) * y) : ℂ) =
            (qExpansion 1 F).coeff (r + k) * (Real.exp (-2 * π * y) : ℂ) ^ k := by
          intro k
          rw [add_comm k r, pow_add, mul_assoc, mul_assoc]
          congr 2
          have hc : (Real.exp (-2 * π * y) : ℂ) ^ r * (Real.exp (2 * π * (r : ℝ) * y) : ℂ) = 1 := by
            rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Real.exp_nat_mul, ← Real.exp_add]
            have : (r : ℝ) * (-2 * π * y) + 2 * π * (r : ℝ) * y = 0 := by ring
            rw [this, Real.exp_zero, Complex.ofReal_one]
          rw [mul_left_comm, hc, mul_one]
        simp_rw [hterm] at hsum_mul
        have hsum1 := (hasSum_nat_add_iff' 1).mpr hsum_mul
        simp only [Finset.range_one, Finset.sum_singleton, add_zero, pow_zero, mul_one] at hsum1
        have heq := hsum1.tsum_eq
        have heq' : ∑' k : ℕ, (qExpansion 1 F).coeff (r + (k + 1)) * (Real.exp (-2 * π * y) : ℂ) ^ (k + 1) =
            ∑' k : ℕ, (qExpansion 1 F).coeff (r + 1 + k) * (Real.exp (-2 * π * y) : ℂ) ^ (k + 1) := by
          apply tsum_congr; intro k
          rw [show r + (k + 1) = r + 1 + k by omega]
        rw [heq'] at heq
        linear_combination -heq
      have hsumm1 : Summable (fun k : ℕ => ‖(qExpansion 1 F).coeff (r + 1 + k)‖ *
          Real.exp (-2 * π) ^ k) := by
        set zhalf : ℍ := ⟨Complex.I * (1 / 2 : ℝ), by norm_num⟩
        have hqhalf : Function.Periodic.qParam (1 : ℝ) zhalf = (Real.exp (-π) : ℂ) := by
          simp only [Function.Periodic.qParam, ofReal_one, div_one, zhalf]
          rw [show 2 * π * Complex.I * (Complex.I * ((1 / 2 : ℝ) : ℂ)) = ((-π : ℝ) : ℂ) by
            push_cast; linear_combination (π : ℂ) * Complex.I_sq]
          exact (Complex.ofReal_exp _).symm
        have hsum_half := (hhasSum zhalf).summable
        rw [hqhalf] at hsum_half
        have htend : Tendsto (fun n : ℕ => ‖(qExpansion 1 F).coeff n * (Real.exp (-π) : ℂ) ^ n‖)
            atTop (𝓝 0) := by
          simpa using (hsum_half.tendsto_atTop_zero).norm
        obtain ⟨B, hB⟩ := htend.isBoundedUnder_le
        have hB_all : ∃ M : ℝ, ∀ n : ℕ, ‖(qExpansion 1 F).coeff n‖ * Real.exp (-π) ^ n ≤ M := by
          rw [Filter.eventually_map, Filter.eventually_atTop] at hB
          obtain ⟨N, hN⟩ := hB
          refine ⟨max B (∑ i ∈ Finset.range N, ‖(qExpansion 1 F).coeff i‖ * Real.exp (-π) ^ i), fun n => ?_⟩
          by_cases hn : N ≤ n
          · have h1 := hN n hn
            simp only [norm_mul, norm_pow, Complex.norm_real,
              Real.norm_of_nonneg (Real.exp_pos _).le] at h1
            exact le_trans h1 (le_max_left _ _)
          · have hmem : n ∈ Finset.range N := Finset.mem_range.mpr (not_le.mp hn)
            have h1 : ‖(qExpansion 1 F).coeff n‖ * Real.exp (-π) ^ n ≤
                ∑ i ∈ Finset.range N, ‖(qExpansion 1 F).coeff i‖ * Real.exp (-π) ^ i :=
              Finset.single_le_sum (f := fun i => ‖(qExpansion 1 F).coeff i‖ * Real.exp (-π) ^ i)
                (fun i _ => by positivity) hmem
            exact le_trans h1 (le_max_right _ _)
        obtain ⟨M, hM⟩ := hB_all
        have hgeom : Summable (fun n : ℕ => M * Real.exp (-π) ^ n) :=
          (summable_geometric_of_lt_one (Real.exp_pos _).le
            (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr Real.pi_pos))).mul_left M
        have hs' : Summable (fun n : ℕ => ‖(qExpansion 1 F).coeff n‖ * Real.exp (-2 * π) ^ n) := by
          refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_) hgeom
          have hexp2 : Real.exp (-2 * π) = Real.exp (-π) * Real.exp (-π) := by
            rw [← Real.exp_add]; ring_nf
          rw [hexp2, mul_pow, ← mul_assoc]
          exact mul_le_mul_of_nonneg_right (hM n) (pow_nonneg (Real.exp_pos _).le n)
        have hs_shift := (summable_nat_add_iff (r + 1)).mpr hs'
        have hpos_r1 : 0 < Real.exp (-2 * π) ^ (r + 1) := pow_pos (Real.exp_pos _) _
        refine (hs_shift.mul_right (Real.exp (-2 * π) ^ (r + 1))⁻¹).congr fun k => ?_
        rw [add_comm k (r + 1), pow_add]
        field_simp [hpos_r1.ne']
      have htail0 : Tendsto (fun y : ℝ => ∑' k : ℕ, (qExpansion 1 F).coeff (r + 1 + k) *
          (Real.exp (-2 * π * y) : ℂ) ^ (k + 1)) atTop (𝓝 0) := by
        set M := ∑' k : ℕ, ‖(qExpansion 1 F).coeff (r + 1 + k)‖ * Real.exp (-2 * π) ^ k
        have hdom : Tendsto (fun y : ℝ => M * Real.exp (-2 * π * y)) atTop (𝓝 0) := by
          have hneg : Tendsto (fun y : ℝ => (-2 * π) * y) atTop atBot :=
            Tendsto.const_mul_atTop_of_neg (by linarith [Real.pi_pos]) tendsto_id
          simpa using (Real.tendsto_exp_atBot.comp hneg).const_mul M
        refine squeeze_zero_norm' ?_ hdom
        filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with y hy
        have hle : Real.exp (-2 * π * y) ≤ Real.exp (-2 * π) :=
          Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])
        have hterm_le : ∀ k : ℕ, ‖(qExpansion 1 F).coeff (r + 1 + k) *
            (Real.exp (-2 * π * y) : ℂ) ^ (k + 1)‖ ≤
            (‖(qExpansion 1 F).coeff (r + 1 + k)‖ * Real.exp (-2 * π) ^ k) *
              Real.exp (-2 * π * y) := by
          intro k
          rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
            pow_succ]
          have hpow_le : Real.exp (-2 * π * y) ^ k ≤ Real.exp (-2 * π) ^ k :=
            pow_le_pow_left₀ (Real.exp_pos _).le hle k
          have h1 : ‖(qExpansion 1 F).coeff (r + 1 + k)‖ *
              (Real.exp (-2 * π * y) ^ k * Real.exp (-2 * π * y)) ≤
              ‖(qExpansion 1 F).coeff (r + 1 + k)‖ *
              (Real.exp (-2 * π) ^ k * Real.exp (-2 * π * y)) := by gcongr
          linarith
        calc
          ‖∑' k : ℕ, (qExpansion 1 F).coeff (r + 1 + k) * (Real.exp (-2 * π * y) : ℂ) ^ (k + 1)‖
            ≤ ∑' k : ℕ, ‖(qExpansion 1 F).coeff (r + 1 + k) * (Real.exp (-2 * π * y) : ℂ) ^ (k + 1)‖ :=
              norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_le
                (hsumm1.mul_right _))
          _ ≤ ∑' k : ℕ, (‖(qExpansion 1 F).coeff (r + 1 + k)‖ * Real.exp (-2 * π) ^ k) *
                Real.exp (-2 * π * y) :=
              Summable.tsum_le_tsum hterm_le (Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
                hterm_le (hsumm1.mul_right _)) (hsumm1.mul_right _)
          _ = M * Real.exp (-2 * π * y) := tsum_mul_right
      have hadd := htail0.const_add ((qExpansion 1 F).coeff r)
      rw [add_zero] at hadd
      refine hadd.congr' ?_
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with y hy
      simp only [dif_pos hy]
      exact (hshift y hy).symm
    exact tendsto_nhds_unique hlim_coeff hlim0

-- General Γ₀(3) Sturm bound via the 4-coset product!
private theorem eq_zero_of_gamma0_3_sturm {k : ℕ} {m : ℕ} {f : ℍ → ℂ}
    (hΓ : ∀ M : SL(2, ℤ), (3 : ℤ) ∣ M 1 0 → f ∣[(k : ℤ)] M = f)
    (hHolo : MDiff f)
    (hBddS : IsBoundedAtImInfty (f ∣[(k : ℤ)] ModularGroup.S))
    (hDecay : f =O[atImInfty] (fun z : ℍ => Real.exp (-2 * π * (m : ℝ) * z.im)))
    (hm : 4 * k / 12 < m) : ∀ z : ℍ, f z = 0 := by
  let γ₀ : SL(2, ℤ) := 1
  let γ₁ : SL(2, ℤ) := ModularGroup.S
  let γ₂ : SL(2, ℤ) := ModularGroup.S * ModularGroup.T
  let γ₃ : SL(2, ℤ) := ModularGroup.S * ModularGroup.T * ModularGroup.T
  let F : ℍ → ℂ := fun z =>
    (f ∣[(k : ℤ)] γ₀) z * (f ∣[(k : ℤ)] γ₁) z * (f ∣[(k : ℤ)] γ₂) z * (f ∣[(k : ℤ)] γ₃) z
  have hM1 : ∃ M : SL(2, ℤ), (3 : ℤ) ∣ M 1 0 ∧ γ₃ * ModularGroup.T = M * γ₁ := by
    refine ⟨⟨!![1, 0; -3, 1], by decide⟩, by decide, ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;> decide
  have hM2 : ∃ M : SL(2, ℤ), (3 : ℤ) ∣ M 1 0 ∧ γ₂ * ModularGroup.S = M * γ₃ := by
    refine ⟨⟨!![-2, -1; 3, 1], by decide⟩, by decide, ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;> decide
  have hM3 : ∃ M : SL(2, ℤ), (3 : ℤ) ∣ M 1 0 ∧ γ₃ * ModularGroup.S = M * γ₂ := by
    refine ⟨⟨!![-1, -1; 3, 2], by decide⟩, by decide, ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;> decide
  have hneg1 : (3 : ℤ) ∣ (-1 : SL(2, ℤ)) 1 0 := by decide
  have hT_div : (3 : ℤ) ∣ ModularGroup.T 1 0 := by decide
  have hslash_mul : ∀ (g₁ g₂ : ℍ → ℂ) (k₁ k₂ : ℤ) (γ : SL(2, ℤ)),
      (fun z => g₁ z * g₂ z) ∣[k₁ + k₂] γ = fun z => (g₁ ∣[k₁] γ) z * (g₂ ∣[k₂] γ) z := by
    intro g₁ g₂ k₁ k₂ γ
    exact ModularForm.mul_slash_SL2 k₁ k₂ γ g₁ g₂
  have hF_slash_eq : ∀ γ : SL(2, ℤ),
      F ∣[(4 * (k : ℤ))] γ = fun z =>
        (f ∣[(k : ℤ)] (γ₀ * γ)) z * (f ∣[(k : ℤ)] (γ₁ * γ)) z *
        (f ∣[(k : ℤ)] (γ₂ * γ)) z * (f ∣[(k : ℤ)] (γ₃ * γ)) z := by
    intro γ
    have h4 : (4 * (k : ℤ)) = ((k : ℤ) + (k : ℤ) + (k : ℤ)) + (k : ℤ) := by ring
    rw [h4, hslash_mul, hslash_mul, hslash_mul]
    ext z
    simp [SlashAction.slash_mul]
  have hF_T : F ∣[(4 * (k : ℤ))] ModularGroup.T = F := by
    rw [hF_slash_eq]
    obtain ⟨M₁, hM₁_div, hM₁_eq⟩ := hM1
    ext z
    have h0 : (f ∣[(k : ℤ)] (γ₀ * ModularGroup.T)) z = (f ∣[(k : ℤ)] γ₀) z := by
      simp only [γ₀, one_mul, SlashAction.slash_one, hΓ ModularGroup.T hT_div]
    have h1 : (f ∣[(k : ℤ)] (γ₁ * ModularGroup.T)) z = (f ∣[(k : ℤ)] γ₂) z := rfl
    have h2 : (f ∣[(k : ℤ)] (γ₂ * ModularGroup.T)) z = (f ∣[(k : ℤ)] γ₃) z := rfl
    have h3 : (f ∣[(k : ℤ)] (γ₃ * ModularGroup.T)) z = (f ∣[(k : ℤ)] γ₁) z := by
      rw [hM₁_eq, SlashAction.slash_mul, hΓ M₁ hM₁_div]
    rw [h0, h1, h2, h3]
    simp only [F]; ring
  have hF_S : F ∣[(4 * (k : ℤ))] ModularGroup.S = F := by
    rw [hF_slash_eq]
    obtain ⟨M₂, hM₂_div, hM₂_eq⟩ := hM2
    obtain ⟨M₃, hM₃_div, hM₃_eq⟩ := hM3
    ext z
    have h0 : (f ∣[(k : ℤ)] (γ₀ * ModularGroup.S)) z = (f ∣[(k : ℤ)] γ₁) z := by
      simp only [γ₀, one_mul, γ₁]
    have h1 : (f ∣[(k : ℤ)] (γ₁ * ModularGroup.S)) z = (f ∣[(k : ℤ)] γ₀) z := by
      have hSS : γ₁ * ModularGroup.S = (-1 : SL(2, ℤ)) := by
        ext i j; fin_cases i <;> fin_cases j <;> decide
      rw [hSS, hΓ (-1) hneg1]
      simp [γ₀]
    have h2 : (f ∣[(k : ℤ)] (γ₂ * ModularGroup.S)) z = (f ∣[(k : ℤ)] γ₃) z := by
      rw [hM₂_eq, SlashAction.slash_mul, hΓ M₂ hM₂_div]
    have h3 : (f ∣[(k : ℤ)] (γ₃ * ModularGroup.S)) z = (f ∣[(k : ℤ)] γ₂) z := by
      rw [hM₃_eq, SlashAction.slash_mul, hΓ M₃ hM₃_div]
    rw [h0, h1, h2, h3]
    simp only [F]; ring
  have hF_holo : MDiff F :=
    (((mdiff_SL_slash hHolo γ₀).mul (mdiff_SL_slash hHolo γ₁)).mul
      (mdiff_SL_slash hHolo γ₂)).mul (mdiff_SL_slash hHolo γ₃)
  have hBdd_slash_T : ∀ {g : ℍ → ℂ}, IsBoundedAtImInfty g →
      IsBoundedAtImInfty (g ∣[(k : ℤ)] ModularGroup.T) := by
    intro g hg
    obtain ⟨C, hC⟩ := hg.bound
    rw [Filter.Eventually, atImInfty_mem] at hC
    obtain ⟨A, hA⟩ := hC
    refine Asymptotics.IsBigO.of_bound C ?_
    rw [Filter.Eventually, atImInfty_mem]
    refine ⟨A, fun z hz => ?_⟩
    simp only [Set.mem_ofPred_eq, ModularForm.SL_slash_apply]
    have hden : denom ModularGroup.T z = 1 := by rw [denom_SL_eq]; simp [ModularGroup.T]
    have him : (ModularGroup.T • z).im = z.im := by
      rw [UpperHalfPlane.modular_T_smul]; simp
    rw [hden, one_zpow, mul_one]
    exact hA (ModularGroup.T • z) (by rw [him]; exact hz)
  have hBdd2 : IsBoundedAtImInfty (f ∣[(k : ℤ)] γ₂) := by
    rw [show f ∣[(k : ℤ)] γ₂ = (f ∣[(k : ℤ)] ModularGroup.S) ∣[(k : ℤ)] ModularGroup.T from
      SlashAction.slash_mul (k : ℤ) ModularGroup.S ModularGroup.T f]
    exact hBdd_slash_T hBddS
  have hBdd3 : IsBoundedAtImInfty (f ∣[(k : ℤ)] γ₃) := by
    rw [show f ∣[(k : ℤ)] γ₃ = (f ∣[(k : ℤ)] γ₂) ∣[(k : ℤ)] ModularGroup.T from
      SlashAction.slash_mul (k : ℤ) γ₂ ModularGroup.T f]
    exact hBdd_slash_T hBdd2
  have hF_decay : F =O[atImInfty] (fun z : ℍ => Real.exp (-2 * π * (m : ℝ) * z.im)) := by
    have h0 : (f ∣[(k : ℤ)] γ₀) =O[atImInfty] (fun z : ℍ => Real.exp (-2 * π * (m : ℝ) * z.im)) := by
      simpa [γ₀] using hDecay
    have h1 : (f ∣[(k : ℤ)] γ₁) =O[atImInfty] (fun _ : ℍ => (1 : ℝ)) := hBddS
    have h2 : (f ∣[(k : ℤ)] γ₂) =O[atImInfty] (fun _ : ℍ => (1 : ℝ)) := hBdd2
    have h3 : (f ∣[(k : ℤ)] γ₃) =O[atImInfty] (fun _ : ℍ => (1 : ℝ)) := hBdd3
    simpa only [F, mul_one] using ((h0.mul h1).mul h2).mul h3
  have hF_bdd : IsBoundedAtImInfty F := by
    have hexp_bdd : (fun z : ℍ => Real.exp (-2 * π * (m : ℝ) * z.im)) =O[atImInfty]
        (fun _ : ℍ => (1 : ℝ)) := by
      refine Asymptotics.IsBigO.of_bound 1 ?_
      rw [Filter.Eventually, atImInfty_mem]
      refine ⟨0, fun z hz => ?_⟩
      simp only [Real.norm_of_nonneg (Real.exp_pos _).le, norm_one, mul_one]
      have hnonneg : 0 ≤ 2 * π * (m : ℝ) * z.im := by
        positivity [Real.pi_pos, z.im_pos]
      exact Real.exp_le_one_iff.mpr (by linarith)
    exact hF_decay.trans hexp_bdd
  let Fm : ModularForm 𝒮ℒ ((4 * k : ℕ) : ℤ) :=
    mkLevelOneModularForm ((4 * k : ℕ) : ℤ) F (by simpa using hF_S) (by simpa using hF_T)
      hF_holo hF_bdd
  have hFm0 : Fm = 0 := by
    apply sturm_bound_levelOne_nat (k := 4 * k)
    have hcoeff : ∀ r < m, (qExpansion 1 Fm).coeff r = 0 :=
      qExpansion_coeff_eq_zero_of_isBigO_exp Fm m hF_decay
    have hord : (m : ℕ∞) ≤ (qExpansion 1 Fm).order := by
      refine PowerSeries.le_order (qExpansion 1 Fm) m ?_
      intro n hn
      exact hcoeff n (Nat.cast_lt.mp hn)
    exact lt_of_lt_of_le (Nat.cast_lt.mpr hm) hord
  have hF0 : ∀ z : ℍ, F z = 0 := fun z => congrFun (congrArg DFunLike.coe hFm0) z
  have h0123 := mdiff_mul_eq_zero
    (((mdiff_SL_slash hHolo γ₀).mul (mdiff_SL_slash hHolo γ₁)).mul (mdiff_SL_slash hHolo γ₂))
    (mdiff_SL_slash hHolo γ₃) hF0
  have hvan : ∀ γ : SL(2, ℤ), (∀ z : ℍ, (f ∣[(k : ℤ)] γ) z = 0) → ∀ z : ℍ, f z = 0 := by
    intro γ hγ z
    have h1 := hγ (γ⁻¹ • z)
    simp only [ModularForm.SL_slash_apply, smul_inv_smul] at h1
    exact (mul_eq_zero.mp h1).resolve_right (zpow_ne_zero _ (denom_ne_zero γ _))
  rcases h0123 with h012 | h3
  · rcases mdiff_mul_eq_zero ((mdiff_SL_slash hHolo γ₀).mul (mdiff_SL_slash hHolo γ₁))
      (mdiff_SL_slash hHolo γ₂) h012 with h01 | h2
    · rcases mdiff_mul_eq_zero (mdiff_SL_slash hHolo γ₀) (mdiff_SL_slash hHolo γ₁) h01 with h0 | h1
      · exact hvan γ₀ h0
      · exact hvan γ₁ h1
    · exact hvan γ₂ h2
  · exact hvan γ₃ h3

/-! ### Section 1C: Γ₀(3) Invariance, W₃ Involution, and Two Identities -/

-- Helper: lift M ∈ Γ₀(3) to M' ∈ SL(2, ℤ) with mul3 (M • z) = M' • mul3 z and denom M' (mul3 z) = denom M z
private lemma gamma0_3_lift (M : SL(2, ℤ)) (h3 : (3 : ℤ) ∣ M 1 0) :
    ∃ M' : SL(2, ℤ), M' 0 0 = M 0 0 ∧ M' 0 1 = 3 * M 0 1 ∧ 3 * M' 1 0 = M 1 0 ∧ M' 1 1 = M 1 1 ∧
      (∀ z : ℍ, mul3 (M • z) = M' • (mul3 z)) ∧
      (∀ z : ℍ, denom M' (mul3 z) = denom M z) := by
  obtain ⟨c, hc⟩ := h3
  have hdet : (!![M 0 0, 3 * M 0 1; c, M 1 1]).det = 1 := by
    have hM := M.prop
    rw [Matrix.det_fin_two] at hM ⊢
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hc] at hM
    linarith
  let M' : SL(2, ℤ) := ⟨!![M 0 0, 3 * M 0 1; c, M 1 1], hdet⟩
  have hM'00 : M' 0 0 = M 0 0 := rfl
  have hM'01 : M' 0 1 = 3 * M 0 1 := rfl
  have hM'10 : M' 1 0 = c := rfl
  have hM'11 : M' 1 1 = M 1 1 := rfl
  refine ⟨M', hM'00, hM'01, by rw [hM'10, hc], hM'11, ?_, ?_⟩
  · intro z
    ext
    have hcoeM : ((M • z : ℍ) : ℂ) =
        ((M 0 0 : ℂ) * (z : ℂ) + (M 0 1 : ℂ)) / ((M 1 0 : ℂ) * (z : ℂ) + (M 1 1 : ℂ)) := by
      simp [UpperHalfPlane.coe_smul_of_det_pos, num, denom]
    have hcoeM' : ((M' • mul3 z : ℍ) : ℂ) =
        ((M' 0 0 : ℂ) * (3 * (z : ℂ)) + (M' 0 1 : ℂ)) /
        ((M' 1 0 : ℂ) * (3 * (z : ℂ)) + (M' 1 1 : ℂ)) := by
      simp [UpperHalfPlane.coe_smul_of_det_pos, num, denom, mul3_coe]
    rw [mul3_coe, hcoeM, hcoeM', hM'00, hM'01, hM'10, hM'11]
    have hc' : (M 1 0 : ℂ) = 3 * (c : ℂ) := by exact_mod_cast hc
    rw [hc']
    push_cast
    have hden : (c : ℂ) * (3 * (z : ℂ)) + (M 1 1 : ℂ) ≠ 0 := by
      have := denom_ne_zero M z
      rw [denom_SL_eq, hc'] at this
      convert this using 1; ring
    have hden' : 3 * (c : ℂ) * (z : ℂ) + (M 1 1 : ℂ) ≠ 0 := by
      convert hden using 1; ring
    field_simp [hden, hden']
  · intro z
    rw [denom_SL_eq, denom_SL_eq, hM'10, hM'11, mul3_coe]
    have hc' : (M 1 0 : ℂ) = 3 * (c : ℂ) := by exact_mod_cast hc
    rw [hc']
    ring

private lemma gamma0_3_comp_mul3 {k : ℤ} {f : ℍ → ℂ} (hf : ∀ γ : SL(2, ℤ), f ∣[k] γ = f)
    (M : SL(2, ℤ)) (h3 : (3 : ℤ) ∣ M 1 0) :
    (fun z : ℍ => f (mul3 z)) ∣[k] M = fun z : ℍ => f (mul3 z) := by
  obtain ⟨M', _, _, _, _, hact, hden⟩ := gamma0_3_lift M h3
  ext z
  have h1 := congrFun (hf M') (mul3 z)
  simp only [ModularForm.SL_slash_apply, hact z, ← hden z] at h1 ⊢
  exact h1

private lemma E2star_gamma0_3 (M : SL(2, ℤ)) (h3 : (3 : ℤ) ∣ M 1 0) :
    E2star ∣[(2 : ℤ)] M = E2star := by
  obtain ⟨M', _, _, hc, _, hact, hden⟩ := gamma0_3_lift M h3
  ext z
  have h1 := congrFun (E2_slash_action M) z
  have h3_eq := congrFun (E2_slash_action M') (mul3 z)
  simp only [E2star, ModularForm.SL_slash_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    D2, hact z, hden z] at h1 h3_eq ⊢
  have hc' : (M 1 0 : ℂ) = 3 * (M' 1 0 : ℂ) := by exact_mod_cast hc.symm
  rw [hc'] at h1
  calc
    (3 * E2 (M' • mul3 z) - E2 (M • z)) / 2 * denom M z ^ (-2 : ℤ)
      = (3 * (E2 (M' • mul3 z) * denom M z ^ (-2 : ℤ)) -
          E2 (M • z) * denom M z ^ (-2 : ℤ)) / 2 := by ring
    _ = (3 * E2 (mul3 z) - E2 z) / 2 := by
        rw [h3_eq, h1]; ring

private lemma mdiff_comp_mul3 {f : ℍ → ℂ} (hf : MDiff f) : MDiff (fun z : ℍ => f (mul3 z)) := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  intro w hw
  have hw_im : 0 < w.im := hw
  have h3w : 0 < ((3 : ℂ) * w).im := by simp [hw_im]
  have hf_diff : DifferentiableAt ℂ (f ∘ ofComplex) (3 * w) :=
    (UpperHalfPlane.mdifferentiable_iff.mp hf).differentiableAt
      (isOpen_upperHalfPlaneSet.mem_nhds h3w)
  have hlin : DifferentiableAt ℂ (fun u : ℂ => (3 : ℂ) * u) w :=
    (differentiableAt_id).const_mul 3
  have heq : ((fun z : ℍ => f (mul3 z)) ∘ ofComplex) =ᶠ[𝓝 w]
      fun u : ℂ => (f ∘ ofComplex) (3 * u) := by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds hw] with u hu
    have hu_im : 0 < u.im := hu
    have hu3 : 0 < ((3 : ℂ) * u).im := by simp [hu_im]
    simp [Function.comp_apply, ofComplex_apply_of_im_pos hu_im, ofComplex_apply_of_im_pos hu3, mul3]
  exact ((hf_diff.comp w hlin).congr_of_eventuallyEq heq).differentiableWithinAt

private lemma E2star_mdiff : MDiff E2star := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  have h1 := UpperHalfPlane.mdifferentiable_iff.mp E2_mdifferentiable
  have h3 := UpperHalfPlane.mdifferentiable_iff.mp (mdiff_comp_mul3 E2_mdifferentiable)
  intro w hw
  exact (((h3 w hw).const_mul 3).sub (h1 w hw)).div_const 2

-- W3 involution: W3 z = S • mul3 z = -1 / (3 * z)
private noncomputable def W3 (z : ℍ) : ℍ := ModularGroup.S • mul3 z

private lemma mul3_W3 (z : ℍ) : mul3 (W3 z) = ModularGroup.S • z := by
  ext
  simp only [W3, mul3_coe, UpperHalfPlane.modular_S_smul]
  have hz : (z : ℂ) ≠ 0 := z.ne_zero
  field_simp [hz]

private lemma S_smul_eq_W3_div3 (z : ℍ) : ModularGroup.S • z = W3 (div3 z) := by
  ext
  simp only [W3, UpperHalfPlane.modular_S_smul, mul3_coe, div3_coe]
  have hz : (z : ℂ) ≠ 0 := z.ne_zero
  field_simp [hz]

private lemma E2star_W3 (z : ℍ) : E2star (W3 z) = -3 * (z : ℂ) ^ 2 * E2star z := by
  have hS1 := congrFun (E2_slash_action ModularGroup.S) z
  have hS3 := congrFun (E2_slash_action ModularGroup.S) (mul3 z)
  have hden1 : denom ModularGroup.S z = (z : ℂ) := by rw [denom_SL_eq]; simp [ModularGroup.S]
  have hden3 : denom ModularGroup.S (mul3 z) = 3 * (z : ℂ) := by
    rw [denom_SL_eq]; simp [ModularGroup.S]
  have hz : (z : ℂ) ≠ 0 := z.ne_zero
  simp only [ModularForm.SL_slash_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    D2_S, hden1, hden3] at hS1 hS3
  have hE2_S1 : E2 (ModularGroup.S • z) =
      (z : ℂ) ^ 2 * (E2 z - 1 / (2 * riemannZeta 2) * (2 * π * Complex.I / (z : ℂ))) := by
    have : E2 (ModularGroup.S • z) * ((z : ℂ) ^ 2)⁻¹ =
        E2 z - 1 / (2 * riemannZeta 2) * (2 * π * Complex.I / (z : ℂ)) := by
      simpa [zpow_neg, zpow_two] using hS1
    rw [← this]; field_simp [hz]
  have hE2_S3 : E2 (ModularGroup.S • mul3 z) =
      (3 * (z : ℂ)) ^ 2 * (E2 (mul3 z) - 1 / (2 * riemannZeta 2) * (2 * π * Complex.I / (3 * (z : ℂ)))) := by
    have : E2 (ModularGroup.S • mul3 z) * ((3 * (z : ℂ)) ^ 2)⁻¹ =
        E2 (mul3 z) - 1 / (2 * riemannZeta 2) * (2 * π * Complex.I / (3 * (z : ℂ))) := by
      simpa [zpow_neg, zpow_two] using hS3
    rw [← this]; field_simp [hz]
  simp only [E2star]
  rw [mul3_W3, hE2_S1]
  simp only [W3]
  rw [hE2_S3]
  field_simp [hz]
  ring

private lemma E4_W3 (z : ℍ) : (E₄ : ℍ → ℂ) (W3 z) = (3 * (z : ℂ)) ^ 4 * (E₄ : ℍ → ℂ) (mul3 z) := by
  have hS := congrFun (SlashInvariantFormClass.slash_action_eq E₄ _ ⟨ModularGroup.S, rfl⟩) (mul3 z)
  have hden : denom ModularGroup.S (mul3 z) = 3 * (z : ℂ) := by
    rw [denom_SL_eq]; simp [ModularGroup.S]
  have hz : (z : ℂ) ≠ 0 := z.ne_zero
  have hS' : (E₄ : ℍ → ℂ) (W3 z) * ((3 * (z : ℂ)) ^ 4)⁻¹ = (E₄ : ℍ → ℂ) (mul3 z) := by
    have h1 : ((E₄ : ℍ → ℂ) ∣[(4 : ℤ)] ModularGroup.S) (mul3 z) = (E₄ : ℍ → ℂ) (mul3 z) := hS
    simpa only [ModularForm.SL_slash_apply, W3, hden, zpow_neg, show (4 : ℤ) = (4 : ℕ) from rfl,
      zpow_natCast] using h1
  rw [← hS']; field_simp [hz]

private lemma E4_mul3_W3 (z : ℍ) : (E₄ : ℍ → ℂ) (mul3 (W3 z)) = (z : ℂ) ^ 4 * (E₄ : ℍ → ℂ) z := by
  rw [mul3_W3]
  have hS := congrFun (SlashInvariantFormClass.slash_action_eq E₄ _ ⟨ModularGroup.S, rfl⟩) z
  have hden : denom ModularGroup.S z = (z : ℂ) := by rw [denom_SL_eq]; simp [ModularGroup.S]
  have hz : (z : ℂ) ≠ 0 := z.ne_zero
  have hS' : (E₄ : ℍ → ℂ) (ModularGroup.S • z) * ((z : ℂ) ^ 4)⁻¹ = (E₄ : ℍ → ℂ) z := by
    have h1 : ((E₄ : ℍ → ℂ) ∣[(4 : ℤ)] ModularGroup.S) z = (E₄ : ℍ → ℂ) z := hS
    simpa only [ModularForm.SL_slash_apply, hden, zpow_neg, show (4 : ℤ) = (4 : ℕ) from rfl,
      zpow_natCast] using h1
  rw [← hS']; field_simp [hz]

private lemma delta_mul3_W3 (z : ℍ) :
    (CuspForm.discriminant : ℍ → ℂ) (mul3 (W3 z)) = (z : ℂ) ^ 12 * (CuspForm.discriminant : ℍ → ℂ) z := by
  rw [mul3_W3]
  have hS := congrFun (SlashInvariantFormClass.slash_action_eq CuspForm.discriminant _
    ⟨ModularGroup.S, rfl⟩) z
  have hden : denom ModularGroup.S z = (z : ℂ) := by rw [denom_SL_eq]; simp [ModularGroup.S]
  have hz : (z : ℂ) ≠ 0 := z.ne_zero
  have hS' : (CuspForm.discriminant : ℍ → ℂ) (ModularGroup.S • z) * ((z : ℂ) ^ 12)⁻¹ =
      (CuspForm.discriminant : ℍ → ℂ) z := by
    have h1 : ((CuspForm.discriminant : ℍ → ℂ) ∣[(12 : ℤ)] ModularGroup.S) z =
        (CuspForm.discriminant : ℍ → ℂ) z := hS
    simpa only [ModularForm.SL_slash_apply, hden, zpow_neg, show (12 : ℤ) = (12 : ℕ) from rfl,
      zpow_natCast] using h1
  rw [← hS']; field_simp [hz]

private lemma isBoundedAtImInfty_comp_div3 {f : ℍ → ℂ} (hf : IsBoundedAtImInfty f) :
    IsBoundedAtImInfty (fun z : ℍ => f (div3 z)) := by
  obtain ⟨C, hC⟩ := hf.bound
  rw [Filter.Eventually, atImInfty_mem] at hC
  obtain ⟨A, hA⟩ := hC
  refine Asymptotics.IsBigO.of_bound C ?_
  rw [Filter.Eventually, atImInfty_mem]
  refine ⟨3 * A, fun z hz => ?_⟩
  exact hA (div3 z) (by simp only [div3_im]; linarith)

private lemma isBoundedAtImInfty_comp_mul3 {f : ℍ → ℂ} (hf : IsBoundedAtImInfty f) :
    IsBoundedAtImInfty (fun z : ℍ => f (mul3 z)) := by
  obtain ⟨C, hC⟩ := hf.bound
  rw [Filter.Eventually, atImInfty_mem] at hC
  obtain ⟨A, hA⟩ := hC
  refine Asymptotics.IsBigO.of_bound C ?_
  rw [Filter.Eventually, atImInfty_mem]
  refine ⟨A / 3, fun z hz => ?_⟩
  exact hA (mul3 z) (by simp only [mul3_im]; linarith)

private lemma isBoundedAtImInfty_E2star : IsBoundedAtImInfty E2star := by
  have h1 : IsBoundedAtImInfty E2 := isBoundedAtImInfty_E2
  have h3 : IsBoundedAtImInfty (fun z : ℍ => E2 (mul3 z)) := isBoundedAtImInfty_comp_mul3 h1
  have hsub : (fun z : ℍ => 3 * E2 (mul3 z) - E2 z) =O[atImInfty] (fun _ : ℍ => (1 : ℝ)) :=
    (h3.const_mul_left 3).sub h1
  exact (hsub.const_mul_left (2 : ℂ)⁻¹).congr'
    (Eventually.of_forall fun z => by simp only [E2star]; ring) EventuallyEq.rfl

private lemma sub_finset_sum_isBigO_exp {f : ℍ → ℂ} {c : ℕ → ℂ} (m : ℕ)
    (hsum : ∀ z : ℍ, HasSum (fun n : ℕ => c n * Function.Periodic.qParam (1 : ℝ) z ^ n) (f z)) :
    (fun z : ℍ => f z - ∑ n ∈ Finset.range m, c n * Function.Periodic.qParam (1 : ℝ) z ^ n)
      =O[atImInfty] (fun z : ℍ => Real.exp (-2 * π * (m : ℝ) * z.im)) := by
  set zhalf : ℍ := ⟨Complex.I * (1 / 2 : ℝ), by norm_num⟩
  have hqhalf : Function.Periodic.qParam (1 : ℝ) zhalf = (Real.exp (-π) : ℂ) := by
    simp only [Function.Periodic.qParam, ofReal_one, div_one, zhalf]
    rw [show 2 * π * Complex.I * (Complex.I * ((1 / 2 : ℝ) : ℂ)) = ((-π : ℝ) : ℂ) by
      push_cast; linear_combination (π : ℂ) * Complex.I_sq]
    exact (Complex.ofReal_exp _).symm
  have hsum_half := (hsum zhalf).summable
  rw [hqhalf] at hsum_half
  have htend : Tendsto (fun n : ℕ => ‖c n * (Real.exp (-π) : ℂ) ^ n‖) atTop (𝓝 0) := by
    simpa using (hsum_half.tendsto_atTop_zero).norm
  obtain ⟨B, hB⟩ := htend.isBoundedUnder_le
  have hB_all : ∃ M : ℝ, ∀ n : ℕ, ‖c n‖ * Real.exp (-π) ^ n ≤ M := by
    rw [Filter.eventually_map, Filter.eventually_atTop] at hB
    obtain ⟨N, hN⟩ := hB
    refine ⟨max B (∑ i ∈ Finset.range N, ‖c i‖ * Real.exp (-π) ^ i), fun n => ?_⟩
    by_cases hn : N ≤ n
    · have h1 := hN n hn
      simp only [norm_mul, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_pos _).le] at h1
      exact le_trans h1 (le_max_left _ _)
    · have hmem : n ∈ Finset.range N := Finset.mem_range.mpr (not_le.mp hn)
      have h1 : ‖c n‖ * Real.exp (-π) ^ n ≤ ∑ i ∈ Finset.range N, ‖c i‖ * Real.exp (-π) ^ i :=
        Finset.single_le_sum (f := fun i => ‖c i‖ * Real.exp (-π) ^ i)
          (fun i _ => by positivity) hmem
      exact le_trans h1 (le_max_right _ _)
  obtain ⟨M, hM⟩ := hB_all
  have hgeom : Summable (fun n : ℕ => M * Real.exp (-π) ^ n) :=
    (summable_geometric_of_lt_one (Real.exp_pos _).le
      (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr Real.pi_pos))).mul_left M
  have hs_all : Summable (fun n : ℕ => ‖c n‖ * Real.exp (-2 * π) ^ n) := by
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_) hgeom
    have hexp2 : Real.exp (-2 * π) = Real.exp (-π) * Real.exp (-π) := by
      rw [← Real.exp_add]; ring_nf
    rw [hexp2, mul_pow, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hM n) (pow_nonneg (Real.exp_pos _).le n)
  have hs_shift : Summable (fun k : ℕ => ‖c (k + m)‖ * Real.exp (-2 * π) ^ k) := by
    have h1 := (summable_nat_add_iff m).mpr hs_all
    have hpos : 0 < Real.exp (-2 * π) ^ m := pow_pos (Real.exp_pos _) m
    refine (h1.mul_right (Real.exp (-2 * π) ^ m)⁻¹).congr fun k => ?_
    rw [pow_add]; field_simp [hpos.ne']
  set K := ∑' k : ℕ, ‖c (k + m)‖ * Real.exp (-2 * π) ^ k
  refine Asymptotics.IsBigO.of_bound K ?_
  rw [Filter.Eventually, atImInfty_mem]
  refine ⟨1, fun z hz => ?_⟩
  simp only [Set.mem_ofPred_eq]
  have htail := (hasSum_nat_add_iff' m).mpr (hsum z)
  rw [← htail.tsum_eq]
  have hq_norm : ‖Function.Periodic.qParam (1 : ℝ) z‖ = Real.exp (-2 * π * z.im) := by
    rw [Function.Periodic.norm_qParam]; simp [neg_mul]
  have hle : Real.exp (-2 * π * z.im) ≤ Real.exp (-2 * π) :=
    Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])
  have hterm : ∀ k : ℕ, ‖c (k + m) * Function.Periodic.qParam (1 : ℝ) z ^ (k + m)‖ ≤
      (‖c (k + m)‖ * Real.exp (-2 * π) ^ k) * Real.exp (-2 * π * (m : ℝ) * z.im) := by
    intro k
    rw [norm_mul, norm_pow, hq_norm, pow_add]
    have hexpm : Real.exp (-2 * π * z.im) ^ m = Real.exp (-2 * π * (m : ℝ) * z.im) := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    rw [hexpm]
    have hpow_le : Real.exp (-2 * π * z.im) ^ k ≤ Real.exp (-2 * π) ^ k :=
      pow_le_pow_left₀ (Real.exp_pos _).le hle k
    have h1 : ‖c (k + m)‖ * (Real.exp (-2 * π * z.im) ^ k * Real.exp (-2 * π * (m : ℝ) * z.im)) ≤
        ‖c (k + m)‖ * (Real.exp (-2 * π) ^ k * Real.exp (-2 * π * (m : ℝ) * z.im)) := by gcongr
    linarith
  have hsumm_z : Summable (fun k : ℕ => ‖c (k + m) * Function.Periodic.qParam (1 : ℝ) z ^ (k + m)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm (hs_shift.mul_right _)
  simp only [Real.norm_of_nonneg (Real.exp_pos _).le]
  calc
    ‖∑' k : ℕ, c (k + m) * Function.Periodic.qParam (1 : ℝ) z ^ (k + m)‖
      ≤ ∑' k : ℕ, ‖c (k + m) * Function.Periodic.qParam (1 : ℝ) z ^ (k + m)‖ :=
        norm_tsum_le_tsum_norm hsumm_z
    _ ≤ ∑' k : ℕ, (‖c (k + m)‖ * Real.exp (-2 * π) ^ k) * Real.exp (-2 * π * (m : ℝ) * z.im) :=
        Summable.tsum_le_tsum hterm hsumm_z (hs_shift.mul_right _)
    _ = K * Real.exp (-2 * π * (m : ℝ) * z.im) := tsum_mul_right

private lemma qParam_pow_isBigO (r : ℕ) :
    (fun z : ℍ => Function.Periodic.qParam (1 : ℝ) z ^ r) =O[atImInfty]
      (fun z : ℍ => Real.exp (-2 * π * (r : ℝ) * z.im)) := by
  refine Asymptotics.IsBigO.of_bound 1 ?_
  rw [Filter.Eventually, atImInfty_mem]
  refine ⟨0, fun z _ => ?_⟩
  simp only [Set.mem_ofPred_eq, norm_pow, Function.Periodic.norm_qParam, UpperHalfPlane.coe_im,
    Real.norm_of_nonneg (Real.exp_pos _).le, one_mul, div_one, ← Real.exp_nat_mul]
  apply le_of_eq; congr 1; ring

private lemma E4_trunc4 :
    (fun z : ℍ => (E₄ : ℍ → ℂ) z - (1 + 240 * Function.Periodic.qParam (1 : ℝ) z +
      2160 * Function.Periodic.qParam (1 : ℝ) z ^ 2 +
      6720 * Function.Periodic.qParam (1 : ℝ) z ^ 3))
      =O[atImInfty] (fun z : ℍ => Real.exp (-2 * π * ((4 : ℕ) : ℝ) * z.im)) := by
  have hper : Function.Periodic ((E₄ : ℍ → ℂ) ∘ ofComplex) (1 : ℝ) :=
    periodic_of_SL_T (SlashInvariantFormClass.slash_action_eq E₄ _ ⟨ModularGroup.T, rfl⟩)
  have hsum : ∀ z : ℍ, HasSum (fun n : ℕ => (qExpansion 1 E₄).coeff n *
      Function.Periodic.qParam (1 : ℝ) z ^ n) ((E₄ : ℍ → ℂ) z) := fun z => by
    simpa [smul_eq_mul] using hasSum_qExpansion one_pos hper E₄.holo'
      (ModularFormClass.bdd_at_infty E₄) z
  have h := sub_finset_sum_isBigO_exp 4 hsum
  have hb4 : bernoulli 4 = -1 / 30 := by decide +kernel
  have hc0 : (qExpansion 1 E₄).coeff 0 = 1 := E_qExpansion_coeff_zero (by norm_num : 3 ≤ 4) ⟨2, rfl⟩
  have hc1 : (qExpansion 1 E₄).coeff 1 = 240 := E₄_qExpansion_coeff_one
  have hc2 : (qExpansion 1 E₄).coeff 2 = 2160 := by
    rw [E_qExpansion_coeff (by norm_num : 3 ≤ 4) ⟨2, rfl⟩ 2]
    have hs2 : ArithmeticFunction.sigma 3 2 = 9 := by decide
    norm_num [hb4, hs2]
  have hc3 : (qExpansion 1 E₄).coeff 3 = 6720 := by
    rw [E_qExpansion_coeff (by norm_num : 3 ≤ 4) ⟨2, rfl⟩ 3]
    have hs3 : ArithmeticFunction.sigma 3 3 = 28 := by decide
    norm_num [hb4, hs3]
  refine h.congr' (Eventually.of_forall fun z => ?_) EventuallyEq.rfl
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    hc0, hc1, hc2, hc3, pow_zero, pow_one, mul_one]

private lemma E4_mul3_trunc3 :
    (fun z : ℍ => (E₄ : ℍ → ℂ) (mul3 z) - 1)
      =O[atImInfty] (fun z : ℍ => Real.exp (-2 * π * ((3 : ℕ) : ℝ) * z.im)) := by
  have hper : Function.Periodic ((E₄ : ℍ → ℂ) ∘ ofComplex) (1 : ℝ) :=
    periodic_of_SL_T (SlashInvariantFormClass.slash_action_eq E₄ _ ⟨ModularGroup.T, rfl⟩)
  have hsum : ∀ z : ℍ, HasSum (fun n : ℕ => (qExpansion 1 E₄).coeff n *
      Function.Periodic.qParam (1 : ℝ) z ^ n) ((E₄ : ℍ → ℂ) z) := fun z => by
    simpa [smul_eq_mul] using hasSum_qExpansion one_pos hper E₄.holo'
      (ModularFormClass.bdd_at_infty E₄) z
  have h1 := sub_finset_sum_isBigO_exp 1 hsum
  have hc0 : (qExpansion 1 E₄).coeff 0 = 1 := E_qExpansion_coeff_zero (by norm_num : 3 ≤ 4) ⟨2, rfl⟩
  obtain ⟨C, hC⟩ := h1.bound
  rw [Filter.Eventually, atImInfty_mem] at hC
  obtain ⟨A, hA⟩ := hC
  refine Asymptotics.IsBigO.of_bound C ?_
  rw [Filter.Eventually, atImInfty_mem]
  refine ⟨A / 3, fun z hz => ?_⟩
  simp only [Set.mem_ofPred_eq]
  have hbd := hA (mul3 z) (by simp only [mul3_im]; linarith)
  simp only [Set.mem_ofPred_eq, Finset.range_one, Finset.sum_singleton, pow_zero, mul_one, hc0,
    mul3_im] at hbd
  have hexp : Real.exp (-2 * π * ((1 : ℕ) : ℝ) * (3 * z.im)) =
      Real.exp (-2 * π * ((3 : ℕ) : ℝ) * z.im) := by congr 1; push_cast; ring
  rw [← hexp]
  exact hbd

private lemma E2star_trunc4 :
    (fun z : ℍ => E2star z - (1 + 12 * Function.Periodic.qParam (1 : ℝ) z +
      36 * Function.Periodic.qParam (1 : ℝ) z ^ 2 +
      12 * Function.Periodic.qParam (1 : ℝ) z ^ 3))
      =O[atImInfty] (fun z : ℍ => Real.exp (-2 * π * ((4 : ℕ) : ℝ) * z.im)) := by
  have hsumE2 : ∀ z : ℍ, HasSum
      (fun n : ℕ => (if n = 0 then (1 : ℂ) else -24 * (ArithmeticFunction.sigma 1 n : ℂ)) *
        Function.Periodic.qParam (1 : ℝ) z ^ n) (E2 z) := fun z => by
    simpa only [Function.Periodic.qParam, ofReal_one, div_one, smul_eq_mul] using
      hasSum_qExpansion_E2 (z := z)
  have h1 := sub_finset_sum_isBigO_exp 4 hsumE2
  have h2 := sub_finset_sum_isBigO_exp 2 hsumE2
  have h3_O : (fun z : ℍ => E2 (mul3 z) - (1 - 24 * Function.Periodic.qParam (1 : ℝ) z ^ 3))
      =O[atImInfty] (fun z : ℍ => Real.exp (-2 * π * ((4 : ℕ) : ℝ) * z.im)) := by
    obtain ⟨C, hC⟩ := h2.bound
    rw [Filter.Eventually, atImInfty_mem] at hC
    obtain ⟨A, hA⟩ := hC
    refine Asymptotics.IsBigO.of_bound C ?_
    rw [Filter.Eventually, atImInfty_mem]
    refine ⟨max (A / 3) 0, fun z hz => ?_⟩
    simp only [Set.mem_ofPred_eq]
    have hzA : A ≤ (mul3 z).im := by simp only [mul3_im]; linarith [le_max_left (A / 3) 0]
    have hz0 : 0 ≤ z.im := le_trans (le_max_right (A / 3) 0) hz
    have hbd := hA (mul3 z) hzA
    have hs1 : ArithmeticFunction.sigma 1 1 = 1 := by decide
    have hq3 : Function.Periodic.qParam (1 : ℝ) (mul3 z) = Function.Periodic.qParam (1 : ℝ) z ^ 3 := by
      simp only [Function.Periodic.qParam, ofReal_one, div_one, mul3_coe, ← Complex.exp_nat_mul]
      congr 1; ring
    simp only [Set.mem_ofPred_eq, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      zero_add, ite_true, show (1 : ℕ) ≠ 0 by omega, ite_false, hs1, Nat.cast_one, mul_one,
      pow_zero, pow_one, hq3, mul3_im, Real.norm_of_nonneg (Real.exp_pos _).le] at hbd ⊢
    have hnorm : ‖E2 (mul3 z) - (1 - 24 * Function.Periodic.qParam (1 : ℝ) z ^ 3)‖ ≤
        C * Real.exp (-2 * π * ((2 : ℕ) : ℝ) * (3 * z.im)) := by
      have : E2 (mul3 z) - (1 - 24 * Function.Periodic.qParam (1 : ℝ) z ^ 3) =
          E2 (mul3 z) - (1 + -24 * Function.Periodic.qParam (1 : ℝ) z ^ 3) := by ring
      rw [this]; exact hbd
    have hexp : Real.exp (-2 * π * ((2 : ℕ) : ℝ) * (3 * z.im)) ≤
        Real.exp (-2 * π * ((4 : ℕ) : ℝ) * z.im) := by
      apply Real.exp_le_exp.mpr
      push_cast
      nlinarith [Real.pi_pos]
    have hC0 : 0 ≤ C := by
      have := norm_nonneg (E2 (mul3 z) - (1 - 24 * Function.Periodic.qParam (1 : ℝ) z ^ 3))
      nlinarith [Real.exp_pos (-2 * π * ((2 : ℕ) : ℝ) * (3 * z.im))]
    exact le_trans hnorm (mul_le_mul_of_nonneg_left hexp hC0)
  have hs1 : ArithmeticFunction.sigma 1 1 = 1 := by decide
  have hs2 : ArithmeticFunction.sigma 1 2 = 3 := by decide
  have hs3 : ArithmeticFunction.sigma 1 3 = 4 := by decide
  have h1' : (fun z : ℍ => E2 z - (1 - 24 * Function.Periodic.qParam (1 : ℝ) z -
      72 * Function.Periodic.qParam (1 : ℝ) z ^ 2 -
      96 * Function.Periodic.qParam (1 : ℝ) z ^ 3))
      =O[atImInfty] (fun z : ℍ => Real.exp (-2 * π * ((4 : ℕ) : ℝ) * z.im)) := by
    refine h1.congr' (Eventually.of_forall fun z => ?_) EventuallyEq.rfl
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      ite_true, show (1 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 0 by omega, show (3 : ℕ) ≠ 0 by omega,
      ite_false, hs1, hs2, hs3, pow_zero, pow_one, mul_one]
    norm_num; ring
  have hcomb := ((h3_O.const_mul_left 3).sub h1').const_mul_left (2 : ℂ)⁻¹
  refine hcomb.congr' (Eventually.of_forall fun z => ?_) EventuallyEq.rfl
  simp only [E2star]; ring

private lemma delta_mul3_trunc6 :
    (fun z : ℍ => (CuspForm.discriminant : ℍ → ℂ) (mul3 z) -
      Function.Periodic.qParam (1 : ℝ) z ^ 3)
      =O[atImInfty] (fun z : ℍ => Real.exp (-2 * π * ((6 : ℕ) : ℝ) * z.im)) := by
  have hper : Function.Periodic ((CuspForm.discriminant : ℍ → ℂ) ∘ ofComplex) (1 : ℝ) :=
    periodic_of_SL_T (SlashInvariantFormClass.slash_action_eq CuspForm.discriminant _
      ⟨ModularGroup.T, rfl⟩)
  have hsum : ∀ z : ℍ, HasSum (fun n : ℕ => (qExpansion 1 CuspForm.discriminant).coeff n *
      Function.Periodic.qParam (1 : ℝ) z ^ n) ((CuspForm.discriminant : ℍ → ℂ) z) := fun z => by
    simpa [smul_eq_mul] using hasSum_qExpansion one_pos hper CuspForm.discriminant.holo'
      (ModularFormClass.bdd_at_infty CuspForm.discriminant) z
  have h2 := sub_finset_sum_isBigO_exp 2 hsum
  have hc0 : (qExpansion 1 CuspForm.discriminant).coeff 0 = 0 := by
    have hana := ModularFormClass.analyticAt_cuspFunction_zero (f := CuspForm.discriminant)
      one_pos one_mem_strictPeriods_SL
    have h1 := UpperHalfPlane.qExpansion_coeff_zero (f := (CuspForm.discriminant : ℍ → ℂ))
      one_pos hana hper
    rw [h1]
    exact IsZeroAtImInfty.valueAtInfty_eq_zero discriminant_isZeroAtImInfty
  have hc1 : (qExpansion 1 CuspForm.discriminant).coeff 1 = 1 := discriminant_qExpansion_coeff_one
  obtain ⟨C, hC⟩ := h2.bound
  rw [Filter.Eventually, atImInfty_mem] at hC
  obtain ⟨A, hA⟩ := hC
  refine Asymptotics.IsBigO.of_bound C ?_
  rw [Filter.Eventually, atImInfty_mem]
  refine ⟨A / 3, fun z hz => ?_⟩
  simp only [Set.mem_ofPred_eq]
  have hbd := hA (mul3 z) (by simp only [mul3_im]; linarith)
  have hq3 : Function.Periodic.qParam (1 : ℝ) (mul3 z) = Function.Periodic.qParam (1 : ℝ) z ^ 3 := by
    simp only [Function.Periodic.qParam, ofReal_one, div_one, mul3_coe, ← Complex.exp_nat_mul]
    congr 1; ring
  simp only [Set.mem_ofPred_eq, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    zero_add, hc0, hc1, zero_mul, one_mul, pow_one, hq3, mul3_im] at hbd
  have hexp : Real.exp (-2 * π * ((2 : ℕ) : ℝ) * (3 * z.im)) =
      Real.exp (-2 * π * ((6 : ℕ) : ℝ) * z.im) := by congr 1; push_cast; ring
  rw [← hexp]
  exact hbd

private lemma isBigO_exp_of_le {f : ℍ → ℂ} {a b : ℕ} (hab : b ≤ a)
    (hf : f =O[atImInfty] (fun z : ℍ => Real.exp (-2 * π * (a : ℝ) * z.im))) :
    f =O[atImInfty] (fun z : ℍ => Real.exp (-2 * π * (b : ℝ) * z.im)) := by
  refine hf.trans (Asymptotics.IsBigO.of_bound 1 ?_)
  rw [Filter.Eventually, atImInfty_mem]
  refine ⟨0, fun z hz => ?_⟩
  simp only [Set.mem_ofPred_eq, Real.norm_of_nonneg (Real.exp_pos _).le, one_mul]
  have hab' : (b : ℝ) ≤ (a : ℝ) := Nat.cast_le.mpr hab
  have hpos : 0 ≤ 2 * π * z.im := by positivity [Real.pi_pos, z.im_pos]
  exact Real.exp_le_exp.mpr (by nlinarith)

private lemma isBigO_exp_mul {f g : ℍ → ℂ} {a b : ℕ}
    (hf : f =O[atImInfty] (fun z : ℍ => Real.exp (-2 * π * (a : ℝ) * z.im)))
    (hg : g =O[atImInfty] (fun z : ℍ => Real.exp (-2 * π * (b : ℝ) * z.im))) :
    (fun z : ℍ => f z * g z) =O[atImInfty]
      (fun z : ℍ => Real.exp (-2 * π * ((a + b : ℕ) : ℝ) * z.im)) := by
  have hm := hf.mul hg
  refine hm.trans (Asymptotics.IsBigO.of_bound 1 ?_)
  rw [Filter.Eventually, atImInfty_mem]
  refine ⟨0, fun z _ => ?_⟩
  simp only [Set.mem_ofPred_eq, Real.norm_of_nonneg (Real.exp_pos _).le,
    one_mul, ← Real.exp_add]
  apply le_of_eq; congr 1; push_cast; ring

private lemma isBigO_exp_zero_of_bdd {f : ℍ → ℂ} (hf : IsBoundedAtImInfty f) :
    f =O[atImInfty] (fun z : ℍ => Real.exp (-2 * π * ((0 : ℕ) : ℝ) * z.im)) := by
  refine hf.congr' EventuallyEq.rfl (Eventually.of_forall fun z => ?_)
  simp

-- IDENTITY 1: E₄ z + 9 * E₄ (mul3 z) = 10 * E2star z ^ 2
theorem E4_add_nine_E4_mul3 (z : ℍ) :
    (E₄ : ℍ → ℂ) z + 9 * (E₄ : ℍ → ℂ) (mul3 z) = 10 * E2star z ^ 2 := by
  let g₁ : ℍ → ℂ := fun w => (E₄ : ℍ → ℂ) w + 9 * (E₄ : ℍ → ℂ) (mul3 w) - 10 * E2star w ^ 2
  have hg₁_Γ : ∀ M : SL(2, ℤ), (3 : ℤ) ∣ M 1 0 → g₁ ∣[(4 : ℤ)] M = g₁ := by
    intro M h3
    ext w
    have hE4_sl : ((E₄ : ℍ → ℂ) ∣[(4 : ℤ)] M) w = (E₄ : ℍ → ℂ) w :=
      congrFun (SlashInvariantFormClass.slash_action_eq E₄ _ ⟨M, rfl⟩) w
    have hE4_3_sl : ((fun u : ℍ => (E₄ : ℍ → ℂ) (mul3 u)) ∣[(4 : ℤ)] M) w = (E₄ : ℍ → ℂ) (mul3 w) :=
      congrFun (gamma0_3_comp_mul3 (fun γ =>
        SlashInvariantFormClass.slash_action_eq E₄ _ ⟨γ, rfl⟩) M h3) w
    have hE2s_sl : (E2star ∣[(2 : ℤ)] M) w = E2star w := congrFun (E2star_gamma0_3 M h3) w
    have hpow4 : denom M w ^ (-4 : ℤ) = (denom M w ^ (-2 : ℤ)) ^ 2 := by
      rw [← zpow_natCast, ← zpow_mul]; norm_num
    simp only [ModularForm.SL_slash_apply] at hE4_sl hE4_3_sl hE2s_sl
    simp only [g₁, ModularForm.SL_slash_apply]
    calc
      ((E₄ : ℍ → ℂ) (M • w) + 9 * (E₄ : ℍ → ℂ) (mul3 (M • w)) - 10 * E2star (M • w) ^ 2) *
          denom M w ^ (-4 : ℤ)
        = (E₄ : ℍ → ℂ) (M • w) * denom M w ^ (-4 : ℤ) +
          9 * ((E₄ : ℍ → ℂ) (mul3 (M • w)) * denom M w ^ (-4 : ℤ)) -
          10 * (E2star (M • w) * denom M w ^ (-2 : ℤ)) ^ 2 := by rw [hpow4]; ring
      _ = (E₄ : ℍ → ℂ) w + 9 * (E₄ : ℍ → ℂ) (mul3 w) - 10 * E2star w ^ 2 := by
          rw [hE4_sl, hE4_3_sl, hE2s_sl]
  have hg₁_holo : MDiff g₁ :=
    (E₄.holo'.add ((mdiff_comp_mul3 E₄.holo').const_smul (9 : ℂ))).sub
      ((E2star_mdiff.pow 2).const_smul (10 : ℂ))
  have hg₁_bddS : IsBoundedAtImInfty (g₁ ∣[(4 : ℤ)] ModularGroup.S) := by
    have hS_eq : g₁ ∣[(4 : ℤ)] ModularGroup.S = fun w =>
        (E₄ : ℍ → ℂ) (mul3 (div3 w)) + (1 / 9 : ℂ) * (E₄ : ℍ → ℂ) (div3 w) -
          (10 / 9 : ℂ) * E2star (div3 w) ^ 2 := by
      ext w
      have hden : denom ModularGroup.S w = (w : ℂ) := by rw [denom_SL_eq]; simp [ModularGroup.S]
      have hw : (w : ℂ) ≠ 0 := w.ne_zero
      have hzm4 : (w : ℂ) ^ (-4 : ℤ) = ((w : ℂ) ^ (4 : ℕ))⁻¹ := by rw [zpow_neg]; rfl
      simp only [ModularForm.SL_slash_apply, g₁, S_smul_eq_W3_div3, E4_W3, E4_mul3_W3, E2star_W3,
        hden, hzm4, div3_coe]
      field_simp [hw]; ring
    rw [hS_eq]
    have h1 : IsBoundedAtImInfty (fun w : ℍ => (E₄ : ℍ → ℂ) (mul3 (div3 w))) :=
      isBoundedAtImInfty_comp_div3 (isBoundedAtImInfty_comp_mul3 (ModularFormClass.bdd_at_infty E₄))
    have h2 : IsBoundedAtImInfty (fun w : ℍ => (E₄ : ℍ → ℂ) (div3 w)) :=
      isBoundedAtImInfty_comp_div3 (ModularFormClass.bdd_at_infty E₄)
    have h3 : IsBoundedAtImInfty (fun w : ℍ => E2star (div3 w) ^ 2) := by
      have hb := isBoundedAtImInfty_comp_div3 isBoundedAtImInfty_E2star
      exact (hb.mul hb).congr' (Eventually.of_forall fun w => by simp [sq])
        (Eventually.of_forall fun _ => by norm_num)
    exact (h1.add (h2.const_mul_left _)).sub (h3.const_mul_left _)
  have hg₁_decay : g₁ =O[atImInfty] (fun w : ℍ => Real.exp (-2 * π * ((2 : ℕ) : ℝ) * w.im)) := by
    have hq0 : (fun _ : ℍ => (1 : ℂ)) =O[atImInfty]
        (fun w : ℍ => Real.exp (-2 * π * ((0 : ℕ) : ℝ) * w.im)) := by
      simpa using qParam_pow_isBigO 0
    have hq1 : (fun w : ℍ => Function.Periodic.qParam (1 : ℝ) w) =O[atImInfty]
        (fun w : ℍ => Real.exp (-2 * π * ((1 : ℕ) : ℝ) * w.im)) := by
      simpa using qParam_pow_isBigO 1
    have hq2 := qParam_pow_isBigO 2
    have hq3 := qParam_pow_isBigO 3
    have hE4_2 : (fun w : ℍ => (E₄ : ℍ → ℂ) w - (1 + 240 * Function.Periodic.qParam (1 : ℝ) w))
        =O[atImInfty] (fun w : ℍ => Real.exp (-2 * π * ((2 : ℕ) : ℝ) * w.im)) := by
      have hsub := ((isBigO_exp_of_le (by norm_num : 2 ≤ 4) E4_trunc4).add
        (hq2.const_mul_left 2160)).add
        ((isBigO_exp_of_le (by norm_num : 2 ≤ 3) hq3).const_mul_left 6720)
      exact hsub.congr' (Eventually.of_forall fun w => by ring) EventuallyEq.rfl
    have hE4_3_2 : (fun w : ℍ => (E₄ : ℍ → ℂ) (mul3 w) - 1)
        =O[atImInfty] (fun w : ℍ => Real.exp (-2 * π * ((2 : ℕ) : ℝ) * w.im)) :=
      isBigO_exp_of_le (by norm_num : 2 ≤ 3) E4_mul3_trunc3
    have hE2s_2 : (fun w : ℍ => E2star w - (1 + 12 * Function.Periodic.qParam (1 : ℝ) w))
        =O[atImInfty] (fun w : ℍ => Real.exp (-2 * π * ((2 : ℕ) : ℝ) * w.im)) := by
      have hsub := ((isBigO_exp_of_le (by norm_num : 2 ≤ 4) E2star_trunc4).add
        (hq2.const_mul_left 36)).add
        ((isBigO_exp_of_le (by norm_num : 2 ≤ 3) hq3).const_mul_left 12)
      exact hsub.congr' (Eventually.of_forall fun w => by ring) EventuallyEq.rfl
    have hE2s_0 : E2star =O[atImInfty] (fun w : ℍ => Real.exp (-2 * π * ((0 : ℕ) : ℝ) * w.im)) :=
      isBigO_exp_zero_of_bdd isBoundedAtImInfty_E2star
    have hpoly_0 : (fun w : ℍ => (1 : ℂ) + 12 * Function.Periodic.qParam (1 : ℝ) w) =O[atImInfty]
        (fun w : ℍ => Real.exp (-2 * π * ((0 : ℕ) : ℝ) * w.im)) :=
      hq0.add ((isBigO_exp_of_le (by norm_num : 0 ≤ 1) hq1).const_mul_left 12)
    have hE2s_sq_2 : (fun w : ℍ => E2star w ^ 2 - (1 + 24 * Function.Periodic.qParam (1 : ℝ) w))
        =O[atImInfty] (fun w : ℍ => Real.exp (-2 * π * ((2 : ℕ) : ℝ) * w.im)) := by
      have hprod := isBigO_exp_mul hE2s_2 (hE2s_0.add hpoly_0)
      have hrem : (fun w : ℍ => (144 : ℂ) * Function.Periodic.qParam (1 : ℝ) w ^ 2) =O[atImInfty]
          (fun w : ℍ => Real.exp (-2 * π * ((2 : ℕ) : ℝ) * w.im)) := hq2.const_mul_left 144
      have htot := hprod.add hrem
      exact htot.congr' (Eventually.of_forall fun w => by ring) EventuallyEq.rfl
    have htot := (hE4_2.add (hE4_3_2.const_mul_left 9)).sub (hE2s_sq_2.const_mul_left 10)
    exact htot.congr' (Eventually.of_forall fun w => by simp only [g₁]; ring) EventuallyEq.rfl
  have hg₁_0 := eq_zero_of_gamma0_3_sturm (k := 4) (m := 2) hg₁_Γ hg₁_holo hg₁_bddS hg₁_decay
    (by norm_num) z
  linear_combination hg₁_0

-- IDENTITY 2: (9 * E2star z ^ 2 - E₄ z) * (E₄ z - E2star z ^ 2) ^ 3 = 80621568 * Δ (mul3 z) * E2star z ^ 2
theorem delta_mul3_identity (z : ℍ) :
    (9 * E2star z ^ 2 - (E₄ : ℍ → ℂ) z) * ((E₄ : ℍ → ℂ) z - E2star z ^ 2) ^ 3 =
      80621568 * (CuspForm.discriminant : ℍ → ℂ) (mul3 z) * E2star z ^ 2 := by
  let g₂ : ℍ → ℂ := fun w =>
    (9 * E2star w ^ 2 - (E₄ : ℍ → ℂ) w) * ((E₄ : ℍ → ℂ) w - E2star w ^ 2) ^ 3 -
      80621568 * (CuspForm.discriminant : ℍ → ℂ) (mul3 w) * E2star w ^ 2
  have hg₂_Γ : ∀ M : SL(2, ℤ), (3 : ℤ) ∣ M 1 0 → g₂ ∣[(16 : ℤ)] M = g₂ := by
    intro M h3
    ext w
    have hE4_sl : ((E₄ : ℍ → ℂ) ∣[(4 : ℤ)] M) w = (E₄ : ℍ → ℂ) w :=
      congrFun (SlashInvariantFormClass.slash_action_eq E₄ _ ⟨M, rfl⟩) w
    have hD3_sl : ((fun u : ℍ => (CuspForm.discriminant : ℍ → ℂ) (mul3 u)) ∣[(12 : ℤ)] M) w =
        (CuspForm.discriminant : ℍ → ℂ) (mul3 w) :=
      congrFun (gamma0_3_comp_mul3 (fun γ =>
        SlashInvariantFormClass.slash_action_eq CuspForm.discriminant _ ⟨γ, rfl⟩) M h3) w
    have hE2s_sl : (E2star ∣[(2 : ℤ)] M) w = E2star w := congrFun (E2star_gamma0_3 M h3) w
    simp only [ModularForm.SL_slash_apply] at hE4_sl hD3_sl hE2s_sl
    have hpow4 : denom M w ^ (-4 : ℤ) = (denom M w ^ (-2 : ℤ)) ^ 2 := by
      rw [← zpow_natCast, ← zpow_mul]; norm_num
    have hpow12 : denom M w ^ (-12 : ℤ) = (denom M w ^ (-2 : ℤ)) ^ 6 := by
      rw [← zpow_natCast, ← zpow_mul]; norm_num
    have hpow16 : denom M w ^ (-16 : ℤ) = (denom M w ^ (-2 : ℤ)) ^ 8 := by
      rw [← zpow_natCast, ← zpow_mul]; norm_num
    rw [hpow4] at hE4_sl
    rw [hpow12] at hD3_sl
    simp only [g₂, ModularForm.SL_slash_apply, hpow16]
    calc
      ((9 * E2star (M • w) ^ 2 - (E₄ : ℍ → ℂ) (M • w)) *
          ((E₄ : ℍ → ℂ) (M • w) - E2star (M • w) ^ 2) ^ 3 -
          80621568 * (CuspForm.discriminant : ℍ → ℂ) (mul3 (M • w)) * E2star (M • w) ^ 2) *
          (denom M w ^ (-2 : ℤ)) ^ 8
        = (9 * (E2star (M • w) * denom M w ^ (-2 : ℤ)) ^ 2 -
            (E₄ : ℍ → ℂ) (M • w) * (denom M w ^ (-2 : ℤ)) ^ 2) *
          ((E₄ : ℍ → ℂ) (M • w) * (denom M w ^ (-2 : ℤ)) ^ 2 -
            (E2star (M • w) * denom M w ^ (-2 : ℤ)) ^ 2) ^ 3 -
          80621568 * ((CuspForm.discriminant : ℍ → ℂ) (mul3 (M • w)) *
            (denom M w ^ (-2 : ℤ)) ^ 6) *
            (E2star (M • w) * denom M w ^ (-2 : ℤ)) ^ 2 := by ring
      _ = (9 * E2star w ^ 2 - (E₄ : ℍ → ℂ) w) * ((E₄ : ℍ → ℂ) w - E2star w ^ 2) ^ 3 -
            80621568 * (CuspForm.discriminant : ℍ → ℂ) (mul3 w) * E2star w ^ 2 := by
          rw [hE4_sl, hD3_sl, hE2s_sl]
  have hg₂_holo : MDiff g₂ := by
    have h1 : MDiff (fun w : ℍ => (9 : ℂ) * E2star w ^ 2 - (E₄ : ℍ → ℂ) w) :=
      ((E2star_mdiff.pow 2).const_smul (9 : ℂ)).sub E₄.holo'
    have h2 : MDiff (fun w : ℍ => ((E₄ : ℍ → ℂ) w - E2star w ^ 2) ^ 3) :=
      (E₄.holo'.sub (E2star_mdiff.pow 2)).pow 3
    have h3 : MDiff (fun w : ℍ =>
        (80621568 : ℂ) * (CuspForm.discriminant : ℍ → ℂ) (mul3 w) * E2star w ^ 2) :=
      (((mdiff_comp_mul3 CuspForm.discriminant.holo').const_smul (80621568 : ℂ)).mul
        (E2star_mdiff.pow 2))
    exact (h1.mul h2).sub h3
  have hg₂_bddS : IsBoundedAtImInfty (g₂ ∣[(16 : ℤ)] ModularGroup.S) := by
    have hS_eq : g₂ ∣[(16 : ℤ)] ModularGroup.S = fun w =>
        (1 / 729 : ℂ) * (E2star (div3 w) ^ 2 - (E₄ : ℍ → ℂ) (mul3 (div3 w))) *
          (9 * (E₄ : ℍ → ℂ) (mul3 (div3 w)) - E2star (div3 w) ^ 2) ^ 3 -
        (12288 / 729 : ℂ) * (CuspForm.discriminant : ℍ → ℂ) (div3 w) * E2star (div3 w) ^ 2 := by
      ext w
      have hden : denom ModularGroup.S w = (w : ℂ) := by rw [denom_SL_eq]; simp [ModularGroup.S]
      have hw : (w : ℂ) ≠ 0 := w.ne_zero
      have hzm16 : (w : ℂ) ^ (-16 : ℤ) = ((w : ℂ) ^ (16 : ℕ))⁻¹ := by rw [zpow_neg]; rfl
      simp only [ModularForm.SL_slash_apply, g₂, S_smul_eq_W3_div3, E4_W3, delta_mul3_W3,
        E2star_W3, hden, hzm16, div3_coe]
      field_simp [hw]; ring
    rw [hS_eq]
    have hE2s_sq : IsBoundedAtImInfty (fun w : ℍ => E2star (div3 w) ^ 2) := by
      have hb := isBoundedAtImInfty_comp_div3 isBoundedAtImInfty_E2star
      exact (hb.mul hb).congr' (Eventually.of_forall fun w => by simp [sq])
        (Eventually.of_forall fun _ => by norm_num)
    have hE4_3 : IsBoundedAtImInfty (fun w : ℍ => (E₄ : ℍ → ℂ) (mul3 (div3 w))) :=
      isBoundedAtImInfty_comp_div3 (isBoundedAtImInfty_comp_mul3 (ModularFormClass.bdd_at_infty E₄))
    have hD1 : IsBoundedAtImInfty (fun w : ℍ => (CuspForm.discriminant : ℍ → ℂ) (div3 w)) :=
      isBoundedAtImInfty_comp_div3 (ModularFormClass.bdd_at_infty CuspForm.discriminant)
    have ha : IsBoundedAtImInfty (fun w : ℍ =>
        (1 / 729 : ℂ) * (E2star (div3 w) ^ 2 - (E₄ : ℍ → ℂ) (mul3 (div3 w)))) :=
      (hE2s_sq.sub hE4_3).const_mul_left _
    have hb1 : IsBoundedAtImInfty (fun w : ℍ =>
        9 * (E₄ : ℍ → ℂ) (mul3 (div3 w)) - E2star (div3 w) ^ 2) :=
      (hE4_3.const_mul_left 9).sub hE2s_sq
    have hb3 : IsBoundedAtImInfty (fun w : ℍ =>
        (9 * (E₄ : ℍ → ℂ) (mul3 (div3 w)) - E2star (div3 w) ^ 2) ^ 3) :=
      ((hb1.mul hb1).mul hb1).congr'
        (Eventually.of_forall fun w => by simp only [Pi.mul_apply]; ring)
        (Eventually.of_forall fun _ => by norm_num)
    have hL : IsBoundedAtImInfty (fun w : ℍ =>
        (1 / 729 : ℂ) * (E2star (div3 w) ^ 2 - (E₄ : ℍ → ℂ) (mul3 (div3 w))) *
          (9 * (E₄ : ℍ → ℂ) (mul3 (div3 w)) - E2star (div3 w) ^ 2) ^ 3) :=
      (ha.mul hb3).congr' EventuallyEq.rfl (Eventually.of_forall fun _ => by norm_num)
    have hR : IsBoundedAtImInfty (fun w : ℍ =>
        (12288 / 729 : ℂ) * (CuspForm.discriminant : ℍ → ℂ) (div3 w) * E2star (div3 w) ^ 2) :=
      ((hD1.const_mul_left _).mul hE2s_sq).congr' EventuallyEq.rfl
        (Eventually.of_forall fun _ => by norm_num)
    exact hL.sub hR
  have hg₂_decay : g₂ =O[atImInfty] (fun w : ℍ => Real.exp (-2 * π * ((6 : ℕ) : ℝ) * w.im)) := by
    let q : ℍ → ℂ := fun w => Function.Periodic.qParam (1 : ℝ) w
    have hq : ∀ r : ℕ, (fun w : ℍ => q w ^ r) =O[atImInfty]
        (fun w : ℍ => Real.exp (-2 * π * (r : ℝ) * w.im)) := qParam_pow_isBigO
    have hq0 : (fun _ : ℍ => (1 : ℂ)) =O[atImInfty]
        (fun w : ℍ => Real.exp (-2 * π * ((0 : ℕ) : ℝ) * w.im)) := by simpa using hq 0
    have hq1 : q =O[atImInfty] (fun w : ℍ => Real.exp (-2 * π * ((1 : ℕ) : ℝ) * w.im)) := by
      simpa [q] using hq 1
    have hq_le : ∀ {r s : ℕ}, s ≤ r → (fun w : ℍ => q w ^ r) =O[atImInfty]
        (fun w : ℍ => Real.exp (-2 * π * (s : ℝ) * w.im)) := fun hsr => isBigO_exp_of_le hsr (hq _)
    -- E2star^2 = 1 + 24 q + 216 q^2 + 888 q^3 + O(q^4)
    have hE2s_0 : E2star =O[atImInfty] (fun w : ℍ => Real.exp (-2 * π * ((0 : ℕ) : ℝ) * w.im)) :=
      isBigO_exp_zero_of_bdd isBoundedAtImInfty_E2star
    have hP2_0 : (fun w : ℍ => (1 : ℂ) + 12 * q w + 36 * q w ^ 2 + 12 * q w ^ 3) =O[atImInfty]
        (fun w : ℍ => Real.exp (-2 * π * ((0 : ℕ) : ℝ) * w.im)) :=
      ((hq0.add ((isBigO_exp_of_le (by norm_num : 0 ≤ 1) hq1).const_mul_left 12)).add
        ((hq_le (by norm_num : 0 ≤ 2)).const_mul_left 36)).add
        ((hq_le (by norm_num : 0 ≤ 3)).const_mul_left 12)
    have hE2s_sq_4 : (fun w : ℍ => E2star w ^ 2 - (1 + 24 * q w + 216 * q w ^ 2 + 888 * q w ^ 3))
        =O[atImInfty] (fun w : ℍ => Real.exp (-2 * π * ((4 : ℕ) : ℝ) * w.im)) := by
      have hprod := isBigO_exp_mul E2star_trunc4 (hE2s_0.add hP2_0)
      have hrem : (fun w : ℍ => (1584 : ℂ) * q w ^ 4 + 864 * q w ^ 5 + 144 * q w ^ 6) =O[atImInfty]
          (fun w : ℍ => Real.exp (-2 * π * ((4 : ℕ) : ℝ) * w.im)) :=
        (((hq 4).const_mul_left 1584).add ((hq_le (by norm_num : 4 ≤ 5)).const_mul_left 864)).add
          ((hq_le (by norm_num : 4 ≤ 6)).const_mul_left 144)
      exact (hprod.add hrem).congr' (Eventually.of_forall fun w => by ring) EventuallyEq.rfl
    have hE2s_sq_3 : (fun w : ℍ => E2star w ^ 2 - (1 + 24 * q w + 216 * q w ^ 2))
        =O[atImInfty] (fun w : ℍ => Real.exp (-2 * π * ((3 : ℕ) : ℝ) * w.im)) := by
      have h1 := (isBigO_exp_of_le (by norm_num : 3 ≤ 4) hE2s_sq_4).add ((hq 3).const_mul_left 888)
      exact h1.congr' (Eventually.of_forall fun w => by ring) EventuallyEq.rfl
    -- A(w) := E4 w - E2star w ^ 2 = 216 q + 1944 q^2 + 5832 q^3 + O(q^4)
    let A : ℍ → ℂ := fun w => (E₄ : ℍ → ℂ) w - E2star w ^ 2
    let PA : ℍ → ℂ := fun w => 216 * q w + 1944 * q w ^ 2 + 5832 * q w ^ 3
    have hA_4 : (fun w : ℍ => A w - PA w) =O[atImInfty]
        (fun w : ℍ => Real.exp (-2 * π * ((4 : ℕ) : ℝ) * w.im)) :=
      (E4_trunc4.sub hE2s_sq_4).congr' (Eventually.of_forall fun w => by simp only [A, PA]; ring)
        EventuallyEq.rfl
    have hPA_1 : PA =O[atImInfty] (fun w : ℍ => Real.exp (-2 * π * ((1 : ℕ) : ℝ) * w.im)) :=
      ((hq1.const_mul_left 216).add ((hq_le (by norm_num : 1 ≤ 2)).const_mul_left 1944)).add
        ((hq_le (by norm_num : 1 ≤ 3)).const_mul_left 5832)
    have hA_1 : A =O[atImInfty] (fun w : ℍ => Real.exp (-2 * π * ((1 : ℕ) : ℝ) * w.im)) :=
      ((isBigO_exp_of_le (by norm_num : 1 ≤ 4) hA_4).add hPA_1).congr'
        (Eventually.of_forall fun w => by ring) EventuallyEq.rfl
    have hA_sq_2 : (fun w : ℍ => A w ^ 2 + A w * PA w + PA w ^ 2) =O[atImInfty]
        (fun w : ℍ => Real.exp (-2 * π * ((2 : ℕ) : ℝ) * w.im)) := by
      have h1 := isBigO_exp_mul hA_1 hA_1
      have h2 := isBigO_exp_mul hA_1 hPA_1
      have h3 := isBigO_exp_mul hPA_1 hPA_1
      exact ((h1.add h2).add h3).congr' (Eventually.of_forall fun w => by ring) EventuallyEq.rfl
    have hA3_6 : (fun w : ℍ => A w ^ 3 - (10077696 * q w ^ 3 + 272097792 * q w ^ 4 +
        3265173504 * q w ^ 5)) =O[atImInfty]
        (fun w : ℍ => Real.exp (-2 * π * ((6 : ℕ) : ℝ) * w.im)) := by
      have hcube := isBigO_exp_mul hA_4 hA_sq_2
      have hrem : (fun w : ℍ => PA w ^ 3 - (10077696 * q w ^ 3 + 272097792 * q w ^ 4 +
          3265173504 * q w ^ 5)) =O[atImInfty]
          (fun w : ℍ => Real.exp (-2 * π * ((6 : ℕ) : ℝ) * w.im)) := by
        have h6 := (((hq 6).const_mul_left 22039921152).add
          ((hq_le (by norm_num : 6 ≤ 7)).const_mul_left 88159684608)).add
          (((hq_le (by norm_num : 6 ≤ 8)).const_mul_left 198359290368).add
          ((hq_le (by norm_num : 6 ≤ 9)).const_mul_left 198359290368))
        exact h6.congr' (Eventually.of_forall fun w => by simp only [PA]; ring) EventuallyEq.rfl
      exact (hcube.add hrem).congr' (Eventually.of_forall fun w => by ring) EventuallyEq.rfl
    -- B(w) := 9 * E2star w ^ 2 - E4 w = 8 - 24 q - 216 q^2 + O(q^3)
    let B : ℍ → ℂ := fun w => 9 * E2star w ^ 2 - (E₄ : ℍ → ℂ) w
    let PB : ℍ → ℂ := fun w => 8 - 24 * q w - 216 * q w ^ 2
    have hB_3 : (fun w : ℍ => B w - PB w) =O[atImInfty]
        (fun w : ℍ => Real.exp (-2 * π * ((3 : ℕ) : ℝ) * w.im)) := by
      have hE4_3 : (fun w : ℍ => (E₄ : ℍ → ℂ) w - (1 + 240 * q w + 2160 * q w ^ 2)) =O[atImInfty]
          (fun w : ℍ => Real.exp (-2 * π * ((3 : ℕ) : ℝ) * w.im)) :=
        ((isBigO_exp_of_le (by norm_num : 3 ≤ 4) E4_trunc4).add ((hq 3).const_mul_left 6720)).congr'
          (Eventually.of_forall fun w => by ring) EventuallyEq.rfl
      exact ((hE2s_sq_3.const_mul_left 9).sub hE4_3).congr'
        (Eventually.of_forall fun w => by simp only [B, PB]; ring) EventuallyEq.rfl
    have hPB_0 : PB =O[atImInfty] (fun w : ℍ => Real.exp (-2 * π * ((0 : ℕ) : ℝ) * w.im)) :=
      (((hq0.const_mul_left 8).sub ((isBigO_exp_of_le (by norm_num : 0 ≤ 1) hq1).const_mul_left 24)).sub
        ((hq_le (by norm_num : 0 ≤ 2)).const_mul_left 216)).congr'
        (Eventually.of_forall fun w => by simp only [PB]; ring) EventuallyEq.rfl
    have hA3_3 : (fun w : ℍ => A w ^ 3) =O[atImInfty]
        (fun w : ℍ => Real.exp (-2 * π * ((3 : ℕ) : ℝ) * w.im)) :=
      (isBigO_exp_mul (isBigO_exp_mul hA_1 hA_1) hA_1).congr'
        (Eventually.of_forall fun w => by ring) EventuallyEq.rfl
    -- B * A^3 = 80621568 * (q^3 + 24 q^4 + 216 q^5) + O(q^6)
    have hBA3_6 : (fun w : ℍ => B w * A w ^ 3 - 80621568 * (q w ^ 3 + 24 * q w ^ 4 + 216 * q w ^ 5))
        =O[atImInfty] (fun w : ℍ => Real.exp (-2 * π * ((6 : ℕ) : ℝ) * w.im)) := by
      have h1 := isBigO_exp_mul hB_3 hA3_3
      have h2 := isBigO_exp_mul hPB_0 hA3_6
      have hrem : (fun w : ℍ => PB w * (10077696 * q w ^ 3 + 272097792 * q w ^ 4 +
          3265173504 * q w ^ 5) - 80621568 * (q w ^ 3 + 24 * q w ^ 4 + 216 * q w ^ 5))
          =O[atImInfty] (fun w : ℍ => Real.exp (-2 * π * ((6 : ℕ) : ℝ) * w.im)) := by
        have h6 := ((hq 6).const_mul_left (-137137287168 : ℂ)).add
          ((hq_le (by norm_num : 6 ≤ 7)).const_mul_left (-705277476864 : ℂ))
        exact h6.congr' (Eventually.of_forall fun w => by simp only [PB]; ring) EventuallyEq.rfl
      exact ((h1.add h2).add hrem).congr' (Eventually.of_forall fun w => by ring) EventuallyEq.rfl
    -- Δ(3w) * E2star^2 = q^3 + 24 q^4 + 216 q^5 + O(q^6)
    have hD3_E2s_6 : (fun w : ℍ => (CuspForm.discriminant : ℍ → ℂ) (mul3 w) * E2star w ^ 2 -
        (q w ^ 3 + 24 * q w ^ 4 + 216 * q w ^ 5)) =O[atImInfty]
        (fun w : ℍ => Real.exp (-2 * π * ((6 : ℕ) : ℝ) * w.im)) := by
      have hE2s_sq_0 : (fun w : ℍ => E2star w ^ 2) =O[atImInfty]
          (fun w : ℍ => Real.exp (-2 * π * ((0 : ℕ) : ℝ) * w.im)) :=
        (isBigO_exp_mul hE2s_0 hE2s_0).congr' (Eventually.of_forall fun w => by ring) EventuallyEq.rfl
      have h1 := isBigO_exp_mul delta_mul3_trunc6 hE2s_sq_0
      have h2 := isBigO_exp_mul (hq 3) hE2s_sq_3
      exact (h1.add h2).congr' (Eventually.of_forall fun w => by ring) EventuallyEq.rfl
    exact (hBA3_6.sub (hD3_E2s_6.const_mul_left 80621568)).congr'
      (Eventually.of_forall fun w => by simp only [g₂, A, B]; ring) EventuallyEq.rfl
  have hg₂_0 := eq_zero_of_gamma0_3_sturm (k := 16) (m := 6) hg₂_Γ hg₂_holo hg₂_bddS hg₂_decay
    (by norm_num) z
  linear_combination hg₂_0

/-! ### Section 1D: Algebraic Consequences for hMod, E₄, E₄(3z), j(z), j(3z) -/

private lemma hMod_sq_eq_delta_div (z : ℍ) :
    hMod z ^ 2 = (CuspForm.discriminant : ℍ → ℂ) z / (CuspForm.discriminant : ℍ → ℂ) (mul3 z) := by
  have he3 : ModularForm.eta (mul3 z) ≠ 0 := ModularForm.eta_ne_zero (mul3 z).im_pos
  simp only [hMod, CuspForm.coe_discriminant, ModularForm.discriminant]
  field_simp [he3]

private lemma hMod_ne_zero (z : ℍ) : hMod z ≠ 0 := by
  simp only [hMod]
  exact pow_ne_zero 12 (div_ne_zero (ModularForm.eta_ne_zero z.im_pos)
    (ModularForm.eta_ne_zero (mul3 z).im_pos))

private lemma hMod_mdiff : MDiff hMod := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  intro w hw
  have hw_im : 0 < w.im := hw
  have h3w : 0 < ((3 : ℂ) * w).im := by simp [hw_im]
  have h1 : DifferentiableAt ℂ ModularForm.eta w :=
    ModularForm.differentiableAt_eta_of_mem_upperHalfPlaneSet hw_im
  have h3 : DifferentiableAt ℂ (fun u : ℂ => ModularForm.eta (3 * u)) w :=
    (ModularForm.differentiableAt_eta_of_mem_upperHalfPlaneSet h3w).comp w
      ((differentiableAt_id).const_mul 3)
  have hne : ModularForm.eta (3 * w) ≠ 0 := ModularForm.eta_ne_zero h3w
  have heq : (hMod ∘ ofComplex) =ᶠ[𝓝 w]
      fun u : ℂ => (ModularForm.eta u / ModularForm.eta (3 * u)) ^ 12 := by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds hw] with u hu
    simp [Function.comp_apply, ofComplex_apply_of_im_pos hu, hMod, mul3]
  exact (((h1.div h3 hne).pow 12).congr_of_eventuallyEq heq).differentiableWithinAt

-- Core algebraic link: hMod z * (E₄ z - E2star z ^ 2) = 243 * E2star z ^ 2 - 27 * E₄ z
theorem hMod_mul_E4_sub_E2star_sq (z : ℍ) :
    hMod z * ((E₄ : ℍ → ℂ) z - E2star z ^ 2) = 243 * E2star z ^ 2 - 27 * (E₄ : ℍ → ℂ) z := by
  have hsq : ∀ w : ℍ,
      (hMod w * ((E₄ : ℍ → ℂ) w - E2star w ^ 2) - (243 * E2star w ^ 2 - 27 * (E₄ : ℍ → ℂ) w)) *
      (hMod w * ((E₄ : ℍ → ℂ) w - E2star w ^ 2) + (243 * E2star w ^ 2 - 27 * (E₄ : ℍ → ℂ) w)) = 0 := by
    intro w
    have hD3_ne : (CuspForm.discriminant : ℍ → ℂ) (mul3 w) ≠ 0 := by
      simpa using ModularForm.discriminant_ne_zero (mul3 w)
    have hId := delta_mul3_identity w
    have hIdW := delta_mul3_identity (W3 w)
    have hw_ne : (w : ℂ) ≠ 0 := w.ne_zero
    rw [E4_W3, E2star_W3, delta_mul3_W3] at hIdW
    have hE4_3 : 9 * (E₄ : ℍ → ℂ) (mul3 w) = 10 * E2star w ^ 2 - (E₄ : ℍ → ℂ) w := by
      linear_combination E4_add_nine_E4_mul3 w
    -- From hIdW, cancel w^16 and simplify using hE4_3:
    have hD1_id : ((E₄ : ℍ → ℂ) w - E2star w ^ 2) * (9 * E2star w ^ 2 - (E₄ : ℍ → ℂ) w) ^ 3 =
        110592 * (CuspForm.discriminant : ℍ → ℂ) w * E2star w ^ 2 := by
      have hw16 : (w : ℂ) ^ 16 ≠ 0 := pow_ne_zero 16 hw_ne
      apply mul_left_cancel₀ hw16
      have h1 : (w : ℂ) ^ 16 * (9 * E2star w ^ 2 - 9 * (E₄ : ℍ → ℂ) (mul3 w)) *
          (9 * (E₄ : ℍ → ℂ) (mul3 w) - E2star w ^ 2) ^ 3 =
          (w : ℂ) ^ 16 * (110592 * (CuspForm.discriminant : ℍ → ℂ) w * E2star w ^ 2) := by
        linear_combination (1 / 6561 : ℂ) * hIdW
      rw [hE4_3] at h1
      linear_combination h1
    -- Check E2star w = 0 or E2star w ≠ 0:
    by_cases hE2s0 : E2star w = 0
    · have hE40 : (E₄ : ℍ → ℂ) w = 0 := by
        rw [hE2s0] at hId
        have : (E₄ : ℍ → ℂ) w ^ 4 = 0 := by linear_combination -hId
        exact eq_zero_of_pow_eq_zero this
      simp [hE2s0, hE40]
    · have hrel : (CuspForm.discriminant : ℍ → ℂ) w * ((E₄ : ℍ → ℂ) w - E2star w ^ 2) ^ 2 =
          (CuspForm.discriminant : ℍ → ℂ) (mul3 w) * (243 * E2star w ^ 2 - 27 * (E₄ : ℍ → ℂ) w) ^ 2 := by
        have hcross : (9 * E2star w ^ 2 - (E₄ : ℍ → ℂ) w) * ((E₄ : ℍ → ℂ) w - E2star w ^ 2) *
            ((CuspForm.discriminant : ℍ → ℂ) w * ((E₄ : ℍ → ℂ) w - E2star w ^ 2) ^ 2 -
              (CuspForm.discriminant : ℍ → ℂ) (mul3 w) * (243 * E2star w ^ 2 - 27 * (E₄ : ℍ → ℂ) w) ^ 2) = 0 := by
          have hE2s2 : E2star w ^ 2 ≠ 0 := pow_ne_zero 2 hE2s0
          apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (80621568 : ℂ) ≠ 0) hE2s2)
          linear_combination
            (80621568 : ℂ) * (CuspForm.discriminant : ℍ → ℂ) w * E2star w ^ 2 * hId -
            (729 : ℂ) * (80621568 : ℂ) * (CuspForm.discriminant : ℍ → ℂ) (mul3 w) * E2star w ^ 2 * hD1_id
        have hfac_ne : (9 * E2star w ^ 2 - (E₄ : ℍ → ℂ) w) * ((E₄ : ℍ → ℂ) w - E2star w ^ 2) ≠ 0 := by
          intro h0
          have hprod0 : (9 * E2star w ^ 2 - (E₄ : ℍ → ℂ) w) * ((E₄ : ℍ → ℂ) w - E2star w ^ 2) ^ 3 = 0 := by
            calc
              _ = ((9 * E2star w ^ 2 - (E₄ : ℍ → ℂ) w) * ((E₄ : ℍ → ℂ) w - E2star w ^ 2)) *
                    ((E₄ : ℍ → ℂ) w - E2star w ^ 2) ^ 2 := by ring
              _ = 0 := by rw [h0, zero_mul]
          rw [hprod0] at hId
          have hne : (80621568 : ℂ) * (CuspForm.discriminant : ℍ → ℂ) (mul3 w) * E2star w ^ 2 ≠ 0 :=
            mul_ne_zero (mul_ne_zero (by norm_num) hD3_ne) (pow_ne_zero 2 hE2s0)
          exact hne hId.symm
        linear_combination (mul_eq_zero.mp hcross).resolve_left hfac_ne
      have hhm2 : hMod w ^ 2 * (CuspForm.discriminant : ℍ → ℂ) (mul3 w) =
          (CuspForm.discriminant : ℍ → ℂ) w := by
        rw [hMod_sq_eq_delta_div]; field_simp [hD3_ne]
      have hdiff : (CuspForm.discriminant : ℍ → ℂ) (mul3 w) *
          (hMod w ^ 2 * ((E₄ : ℍ → ℂ) w - E2star w ^ 2) ^ 2 -
            (243 * E2star w ^ 2 - 27 * (E₄ : ℍ → ℂ) w) ^ 2) = 0 := by
        linear_combination ((E₄ : ℍ → ℂ) w - E2star w ^ 2) ^ 2 * hhm2 + hrel
      have hdiff0 := (mul_eq_zero.mp hdiff).resolve_left hD3_ne
      linear_combination hdiff0
  have hf1 : MDiff (fun w : ℍ => hMod w * ((E₄ : ℍ → ℂ) w - E2star w ^ 2) -
      ((243 : ℂ) * E2star w ^ 2 - (27 : ℂ) * (E₄ : ℍ → ℂ) w)) :=
    (hMod_mdiff.mul (E₄.holo'.sub (E2star_mdiff.pow 2))).sub
      (((E2star_mdiff.pow 2).const_smul (243 : ℂ)).sub (E₄.holo'.const_smul (27 : ℂ)))
  have hf2 : MDiff (fun w : ℍ => hMod w * ((E₄ : ℍ → ℂ) w - E2star w ^ 2) +
      ((243 : ℂ) * E2star w ^ 2 - (27 : ℂ) * (E₄ : ℍ → ℂ) w)) :=
    (hMod_mdiff.mul (E₄.holo'.sub (E2star_mdiff.pow 2))).add
      (((E2star_mdiff.pow 2).const_smul (243 : ℂ)).sub (E₄.holo'.const_smul (27 : ℂ)))
  rcases mdiff_mul_eq_zero hf1 hf2 hsq with hpos | hneg
  · linear_combination hpos z
  · exfalso
    have hlim_rhs : Tendsto (fun w : ℍ => 243 * E2star w ^ 2 - 27 * (E₄ : ℍ → ℂ) w)
        atImInfty (𝓝 216) := by
      have hE2s_1 : Tendsto E2star atImInfty (𝓝 1) := by
        have h1 := tendsto_E2_one_atImInfty
        have h3 : Tendsto (fun w : ℍ => E2 (mul3 w)) atImInfty (𝓝 1) := by
          refine h1.comp ?_
          rw [Filter.tendsto_def]
          intro s hs
          rw [atImInfty_mem] at hs ⊢
          obtain ⟨A, hA⟩ := hs
          exact ⟨A / 3, fun w hw => hA (mul3 w) (by simp only [mul3_im]; linarith)⟩
        have hcomb := ((h3.const_mul 3).sub h1).div_const 2
        change Tendsto (fun w : ℍ => (3 * E2 (mul3 w) - E2 w) / 2) atImInfty (𝓝 1)
        rw [show (1 : ℂ) = (3 * 1 - 1) / 2 by norm_num]
        exact hcomb
      have hE4_1 : Tendsto (fun w : ℍ => (E₄ : ℍ → ℂ) w) atImInfty (𝓝 1) := by
        have hana := ModularFormClass.analyticAt_cuspFunction_zero (f := E₄) one_pos
          one_mem_strictPeriods_SL
        have hper := periodic_of_SL_T (SlashInvariantFormClass.slash_action_eq E₄ _ ⟨ModularGroup.T, rfl⟩)
        have h0 : cuspFunction 1 (E₄ : ℍ → ℂ) 0 = 1 := by
          rw [cuspFunction_apply_zero one_pos hana hper,
            ← UpperHalfPlane.qExpansion_coeff_zero one_pos hana hper,
            E_qExpansion_coeff_zero (by norm_num : 3 ≤ 4) ⟨2, rfl⟩]
        have hlim := hana.continuousAt.tendsto.comp (qParam_tendsto_atImInfty one_pos)
        rw [h0] at hlim
        exact hlim.congr fun w => eq_cuspFunction w one_ne_zero hper
      have h := ((hE2s_1.pow 2).const_mul 243).sub (hE4_1.const_mul 27)
      rw [show (216 : ℂ) = 243 * 1 ^ 2 - 27 * 1 by norm_num]
      exact h
    have heta_real : ∀ (y : ℝ), 0 < y →
        ∃ r : ℝ, r ≠ 0 ∧ ModularForm.eta (Complex.I * (y : ℂ)) = (r : ℂ) := by
      intro y hy
      set zy : ℍ := ⟨Complex.I * y, by simp [hy]⟩
      have hzy : (zy : ℂ) = Complex.I * (y : ℂ) := rfl
      have hconj_q : ∀ n : ℕ, starRingEnd ℂ (1 - ModularForm.eta_q n (zy : ℂ)) =
          1 - ModularForm.eta_q n (zy : ℂ) := by
        intro n
        rw [ModularForm.eta_q_eq_cexp]
        have heq : 2 * π * Complex.I * ((n : ℂ) + 1) * (zy : ℂ) =
            ((-2 * π * ((n : ℝ) + 1) * y : ℝ) : ℂ) := by
          rw [hzy]; push_cast
          linear_combination 2 * (π : ℂ) * ((n : ℂ) + 1) * (y : ℂ) * Complex.I_sq
        rw [heq, ← Complex.ofReal_exp, map_sub, map_one, Complex.conj_ofReal]
      have hconj_pref : starRingEnd ℂ (Function.Periodic.qParam (24 : ℝ) (zy : ℂ)) =
          Function.Periodic.qParam (24 : ℝ) (zy : ℂ) := by
        simp only [Function.Periodic.qParam]
        have heq : 2 * π * Complex.I * (zy : ℂ) / (24 : ℝ) = ((-π * y / 12 : ℝ) : ℂ) := by
          rw [hzy]; push_cast
          linear_combination (π : ℂ) * (y : ℂ) / 12 * Complex.I_sq
        rw [heq, ← Complex.ofReal_exp, Complex.conj_ofReal]
      have hmp : Multipliable (fun n : ℕ => 1 - ModularForm.eta_q n (zy : ℂ)) := by
        have h1 := (ModularForm.summable_eta_q zy).of_norm
        simpa [sub_eq_add_neg] using Complex.multipliable_one_add_of_summable h1
      have hconj_prod : starRingEnd ℂ (∏' n : ℕ, (1 - ModularForm.eta_q n (zy : ℂ))) =
          ∏' n : ℕ, (1 - ModularForm.eta_q n (zy : ℂ)) := by
        have hp := hmp.hasProd.map (starRingEnd ℂ) Complex.continuous_conj
        have h1 : (⇑(starRingEnd ℂ) ∘ fun n : ℕ => 1 - ModularForm.eta_q n (zy : ℂ)) =
            fun n : ℕ => 1 - ModularForm.eta_q n (zy : ℂ) := funext hconj_q
        rw [h1] at hp
        exact hp.tprod_eq.symm
      have hconj_eta : starRingEnd ℂ (ModularForm.eta (zy : ℂ)) = ModularForm.eta (zy : ℂ) := by
        simp only [ModularForm.eta, map_mul, hconj_pref, hconj_prod]
      have hre := Complex.conj_eq_iff_re.mp hconj_eta
      refine ⟨(ModularForm.eta (zy : ℂ)).re, ?_, by rw [← hzy]; exact hre.symm⟩
      intro hr0
      have heta0 : ModularForm.eta (zy : ℂ) = 0 := by rw [← hre, hr0, Complex.ofReal_zero]
      exact ModularForm.eta_ne_zero zy.im_pos heta0
    have hhMod_pos : ∀ (y : ℝ) (hy : 0 < y),
        ∃ r : ℝ, 0 < r ∧ hMod (⟨Complex.I * y, by simp [hy]⟩ : ℍ) = (r : ℂ) := by
      intro y hy
      obtain ⟨r₁, hr₁, h₁⟩ := heta_real y hy
      obtain ⟨r₃, hr₃, h₃⟩ := heta_real (3 * y) (by linarith)
      have h3coe : (3 : ℂ) * (Complex.I * (y : ℂ)) = Complex.I * ((3 * y : ℝ) : ℂ) := by
        push_cast; ring
      have hdiv_ne : r₁ / r₃ ≠ 0 := div_ne_zero hr₁ hr₃
      have hpow_pos : 0 < (r₁ / r₃) ^ 12 := by
        rw [show (12 : ℕ) = 2 * 6 by norm_num, pow_mul]
        exact pow_pos (sq_pos_of_ne_zero hdiv_ne) 6
      refine ⟨(r₁ / r₃) ^ 12, hpow_pos, ?_⟩
      simp only [hMod, mul3_coe]
      rw [h3coe, h₁, h₃]
      push_cast; rfl
    have hdiff_2 : (fun w : ℍ => ((E₄ : ℍ → ℂ) w - E2star w ^ 2) -
        216 * Function.Periodic.qParam (1 : ℝ) w) =O[atImInfty]
        (fun w : ℍ => Real.exp (-2 * π * ((2 : ℕ) : ℝ) * w.im)) := by
      have hq0 : (fun _ : ℍ => (1 : ℂ)) =O[atImInfty]
          (fun w : ℍ => Real.exp (-2 * π * ((0 : ℕ) : ℝ) * w.im)) := by simpa using qParam_pow_isBigO 0
      have hq1 : (fun w : ℍ => Function.Periodic.qParam (1 : ℝ) w) =O[atImInfty]
          (fun w : ℍ => Real.exp (-2 * π * ((1 : ℕ) : ℝ) * w.im)) := by simpa using qParam_pow_isBigO 1
      have hq2 := qParam_pow_isBigO 2
      have hq3 := qParam_pow_isBigO 3
      have hE4_2 : (fun w : ℍ => (E₄ : ℍ → ℂ) w - (1 + 240 * Function.Periodic.qParam (1 : ℝ) w))
          =O[atImInfty] (fun w : ℍ => Real.exp (-2 * π * ((2 : ℕ) : ℝ) * w.im)) :=
        (((isBigO_exp_of_le (by norm_num : 2 ≤ 4) E4_trunc4).add (hq2.const_mul_left 2160)).add
          ((isBigO_exp_of_le (by norm_num : 2 ≤ 3) hq3).const_mul_left 6720)).congr'
          (Eventually.of_forall fun w => by ring) EventuallyEq.rfl
      have hE2s_2 : (fun w : ℍ => E2star w - (1 + 12 * Function.Periodic.qParam (1 : ℝ) w))
          =O[atImInfty] (fun w : ℍ => Real.exp (-2 * π * ((2 : ℕ) : ℝ) * w.im)) :=
        (((isBigO_exp_of_le (by norm_num : 2 ≤ 4) E2star_trunc4).add (hq2.const_mul_left 36)).add
          ((isBigO_exp_of_le (by norm_num : 2 ≤ 3) hq3).const_mul_left 12)).congr'
          (Eventually.of_forall fun w => by ring) EventuallyEq.rfl
      have hE2s_0 := isBigO_exp_zero_of_bdd isBoundedAtImInfty_E2star
      have hpoly_0 := hq0.add ((isBigO_exp_of_le (by norm_num : 0 ≤ 1) hq1).const_mul_left 12)
      have hE2s_sq_2 : (fun w : ℍ => E2star w ^ 2 - (1 + 24 * Function.Periodic.qParam (1 : ℝ) w))
          =O[atImInfty] (fun w : ℍ => Real.exp (-2 * π * ((2 : ℕ) : ℝ) * w.im)) :=
        ((isBigO_exp_mul hE2s_2 (hE2s_0.add hpoly_0)).add (hq2.const_mul_left 144)).congr'
          (Eventually.of_forall fun w => by ring) EventuallyEq.rfl
      exact (hE4_2.sub hE2s_sq_2).congr' (Eventually.of_forall fun w => by ring) EventuallyEq.rfl
    obtain ⟨C, hC⟩ := hdiff_2.bound
    rw [Filter.Eventually, atImInfty_mem] at hC
    obtain ⟨A₁, hA₁⟩ := hC
    have hre_pos : ∀ᶠ w in atImInfty, (0 : ℝ) < (243 * E2star w ^ 2 - 27 * (E₄ : ℍ → ℂ) w).re := by
      have hre := (Complex.continuous_re.tendsto 216).comp hlim_rhs
      exact hre.eventually (Ioi_mem_nhds (by norm_num : (0 : ℝ) < (216 : ℂ).re))
    rw [Filter.Eventually, atImInfty_mem] at hre_pos
    obtain ⟨A₂, hA₂⟩ := hre_pos
    set y : ℝ := max (max A₁ A₂) (max 1 (|C| + 1))
    have hy0 : 0 < y := lt_of_lt_of_le zero_lt_one (le_trans (le_max_left _ _) (le_max_right _ _))
    have hyA₁ : A₁ ≤ y := le_trans (le_max_left _ _) (le_max_left _ _)
    have hyA₂ : A₂ ≤ y := le_trans (le_max_right _ _) (le_max_left _ _)
    have hyC : |C| + 1 ≤ y := le_trans (le_max_right _ _) (le_max_right _ _)
    set zy : ℍ := ⟨Complex.I * y, by simp [hy0]⟩
    have hbd := hA₁ zy (by simpa [zy] using hyA₁)
    have hre2 := hA₂ zy (by simpa [zy] using hyA₂)
    simp only [Set.mem_ofPred_eq, zy, Real.norm_of_nonneg (Real.exp_pos _).le] at hbd hre2
    have hqy : Function.Periodic.qParam (1 : ℝ) zy = (Real.exp (-2 * π * y) : ℂ) := by
      simp only [Function.Periodic.qParam, ofReal_one, div_one, zy]
      rw [show 2 * π * Complex.I * (Complex.I * (y : ℂ)) = ((-2 * π * y : ℝ) : ℂ) by
        push_cast; linear_combination 2 * (π : ℂ) * (y : ℂ) * Complex.I_sq]
      exact (Complex.ofReal_exp _).symm
    have hre_diff : 0 < ((E₄ : ℍ → ℂ) zy - E2star zy ^ 2).re := by
      have h1 : ‖((E₄ : ℍ → ℂ) zy - E2star zy ^ 2) - 216 * (Real.exp (-2 * π * y) : ℂ)‖ ≤
          |C| * Real.exp (-2 * π * y) * Real.exp (-2 * π * y) := by
        rw [← hqy]
        have he2 : Real.exp (-2 * π * ((2 : ℕ) : ℝ) * zy.im) =
            Real.exp (-2 * π * y) * Real.exp (-2 * π * y) := by
          rw [← Real.exp_add]; congr 1; simp [zy]; ring
        rw [he2] at hbd
        have hpos_ee : 0 ≤ Real.exp (-2 * π * y) * Real.exp (-2 * π * y) :=
          mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
        have h2 := le_trans hbd (mul_le_mul_of_nonneg_right (le_abs_self C) hpos_ee)
        simpa [mul_assoc] using h2
      have hre_le : 216 * Real.exp (-2 * π * y) - ((E₄ : ℍ → ℂ) zy - E2star zy ^ 2).re ≤
          |C| * Real.exp (-2 * π * y) * Real.exp (-2 * π * y) := by
        have hsub : (216 * (Real.exp (-2 * π * y) : ℂ) - ((E₄ : ℍ → ℂ) zy - E2star zy ^ 2)).re ≤
            ‖((E₄ : ℍ → ℂ) zy - E2star zy ^ 2) - 216 * (Real.exp (-2 * π * y) : ℂ)‖ := by
          rw [← norm_neg, neg_sub]
          exact Complex.re_le_norm _
        have hre_eq : (216 * (Real.exp (-2 * π * y) : ℂ) - ((E₄ : ℍ → ℂ) zy - E2star zy ^ 2)).re =
            216 * Real.exp (-2 * π * y) - ((E₄ : ℍ → ℂ) zy - E2star zy ^ 2).re := by
          rw [Complex.sub_re, show (216 : ℂ) * (Real.exp (-2 * π * y) : ℂ) =
            ((216 * Real.exp (-2 * π * y) : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_re]
        linarith
      have hexp_lt : |C| * Real.exp (-2 * π * y) < 216 := by
        have hexp_inv : Real.exp (-2 * π * y) ≤ 1 / (2 * π * y) := by
          have hpos : 0 < 2 * π * y := by positivity [Real.pi_pos]
          rw [show -2 * π * y = -(2 * π * y) by ring, Real.exp_neg, le_div_iff₀ hpos,
            inv_mul_le_iff₀ (Real.exp_pos _)]
          linarith [Real.add_one_le_exp (2 * π * y)]
        have hpi3 : (3 : ℝ) < π := Real.pi_gt_three
        have h1 : |C| * Real.exp (-2 * π * y) ≤ |C| / (2 * π * y) := by
          rw [div_eq_mul_inv]
          have := mul_le_mul_of_nonneg_left hexp_inv (abs_nonneg C)
          simpa [div_eq_mul_inv] using this
        have h2 : |C| / (2 * π * y) < 1 := by
          rw [div_lt_one (by positivity [Real.pi_pos])]
          nlinarith [abs_nonneg C]
        linarith
      nlinarith [Real.exp_pos (-2 * π * y)]
    obtain ⟨r, hr_pos, hr_eq⟩ := hhMod_pos y hy0
    have hneg_zy := congrArg Complex.re (hneg zy)
    simp only [Complex.add_re, Complex.zero_re] at hneg_zy
    rw [hr_eq] at hneg_zy
    have hmul_re : ((r : ℂ) * ((E₄ : ℍ → ℂ) zy - E2star zy ^ 2)).re =
        r * ((E₄ : ℍ → ℂ) zy - E2star zy ^ 2).re := by simp
    rw [hmul_re] at hneg_zy
    have hpos1 : 0 < r * ((E₄ : ℍ → ℂ) zy - E2star zy ^ 2).re := mul_pos hr_pos hre_diff
    linarith

theorem E4_eq_E2star_sq_mul (z : ℍ) (h : hMod z + 27 ≠ 0) :
    (E₄ : ℍ → ℂ) z = E2star z ^ 2 * (hMod z + 243) / (hMod z + 27) := by
  have h1 := hMod_mul_E4_sub_E2star_sq z
  field_simp [h]
  linear_combination h1

theorem E4_mul3_eq_E2star_sq_mul (z : ℍ) (h : hMod z + 27 ≠ 0) :
    (E₄ : ℍ → ℂ) (mul3 z) = E2star z ^ 2 * (hMod z + 3) / (hMod z + 27) := by
  have h1 := E4_eq_E2star_sq_mul z h
  have h2 := E4_add_nine_E4_mul3 z
  field_simp [h] at h1 ⊢
  linear_combination ((hMod z + 27) * h2 - h1) / 9

theorem E4_comb_eq_E2star_sq_mul (z : ℍ) (h : hMod z + 27 ≠ 0) :
    (9 * (E₄ : ℍ → ℂ) (mul3 z) - (E₄ : ℍ → ℂ) z) / 8 =
      E2star z ^ 2 * (hMod z - 27) / (hMod z + 27) := by
  rw [E4_eq_E2star_sq_mul z h, E4_mul3_eq_E2star_sq_mul z h]
  field_simp [h]; ring

private lemma delta_mul3_eq_E2star_pow6 (z : ℍ) (h27 : hMod z + 27 ≠ 0) (hE2s : E2star z ≠ 0) :
    (CuspForm.discriminant : ℍ → ℂ) (mul3 z) * (hMod z + 27) ^ 4 = E2star z ^ 6 * hMod z := by
  have hId := delta_mul3_identity z
  rw [E4_eq_E2star_sq_mul z h27] at hId
  have hE2s2 : E2star z ^ 2 ≠ 0 := pow_ne_zero 2 hE2s
  field_simp [h27] at hId
  apply mul_left_cancel₀ (by norm_num : (80621568 : ℂ) ≠ 0)
  linear_combination -hId

theorem j_mul3_eq_hMod (z : ℍ) (h27 : hMod z + 27 ≠ 0) (hE2s : E2star z ≠ 0) :
    (E₄ : ℍ → ℂ) (mul3 z) ^ 3 / (CuspForm.discriminant : ℍ → ℂ) (mul3 z) =
      (hMod z + 27) * (hMod z + 3) ^ 3 / hMod z := by
  have hE4_3 := E4_mul3_eq_E2star_sq_mul z h27
  have hD3_ne : (CuspForm.discriminant : ℍ → ℂ) (mul3 z) ≠ 0 := by
    simpa using ModularForm.discriminant_ne_zero (mul3 z)
  have hh_ne : hMod z ≠ 0 := hMod_ne_zero z
  have hD3 := delta_mul3_eq_E2star_pow6 z h27 hE2s
  rw [hE4_3]
  field_simp [h27, hD3_ne, hh_ne]
  linear_combination -(hMod z + 3) ^ 3 * hD3

theorem j_eq_hMod (z : ℍ) (h27 : hMod z + 27 ≠ 0) (hE2s : E2star z ≠ 0) :
    (E₄ : ℍ → ℂ) z ^ 3 / (CuspForm.discriminant : ℍ → ℂ) z =
      (hMod z + 27) * (hMod z + 243) ^ 3 / hMod z ^ 3 := by
  have hD3_ne : (CuspForm.discriminant : ℍ → ℂ) (mul3 z) ≠ 0 := by
    simpa using ModularForm.discriminant_ne_zero (mul3 z)
  have hh_ne : hMod z ≠ 0 := hMod_ne_zero z
  have hE4 := E4_eq_E2star_sq_mul z h27
  have hD_rel : (CuspForm.discriminant : ℍ → ℂ) z =
      hMod z ^ 2 * (CuspForm.discriminant : ℍ → ℂ) (mul3 z) := by
    rw [hMod_sq_eq_delta_div]; field_simp [hD3_ne]
  have hD3 := delta_mul3_eq_E2star_pow6 z h27 hE2s
  rw [hE4, hD_rel]
  field_simp [h27, hD3_ne, hh_ne]
  linear_combination -(hMod z + 243) ^ 3 * hD3

/-! ### Section 2: CM Evaluations at τ₁ = (3+i√3)/6, τ_* = (1+i√11)/6, ω = (1+i√11)/2, τ₀ = (3+i√11)/6 -/

private noncomputable def negConj (z : ℍ) : ℍ :=
  ⟨-(starRingEnd ℂ (z : ℂ)), by simp [z.im_pos]⟩

@[simp] private lemma negConj_coe (z : ℍ) : (negConj z : ℂ) = -(starRingEnd ℂ (z : ℂ)) := rfl
@[simp] private lemma negConj_im (z : ℍ) : (negConj z).im = z.im := by simp [negConj]

private lemma qParam_negConj (z : ℍ) :
    Function.Periodic.qParam (1 : ℝ) (negConj z) =
      starRingEnd ℂ (Function.Periodic.qParam (1 : ℝ) z) := by
  simp only [Function.Periodic.qParam, ofReal_one, div_one, negConj_coe]
  rw [← Complex.exp_conj]
  congr 1
  simp [map_ofNat, mul_assoc]

private lemma E2_negConj (z : ℍ) : E2 (negConj z) = starRingEnd ℂ (E2 z) := by
  rw [E2_eq_tsum_cexp, E2_eq_tsum_cexp]
  have hsumm : Summable (fun n : ℕ+ => (ArithmeticFunction.sigma 1 n : ℂ) *
      Complex.exp (2 * π * Complex.I * (z : ℂ)) ^ (n : ℕ)) := by
    have h := (hasSum_qExpansion_E2 (z := z)).summable
    have h1 := (summable_nat_add_iff 1).mpr h
    have h2 : Summable (fun k : ℕ => (ArithmeticFunction.sigma 1 (k + 1) : ℂ) *
        Complex.exp (2 * π * Complex.I * (z : ℂ)) ^ (k + 1)) := by
      refine (h1.mul_left (-24 : ℂ)⁻¹).congr fun k => ?_
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, smul_eq_mul]
      ring
    exact (Equiv.pnatEquivNat.symm.summable_iff).mp (by
      refine h2.congr fun k => ?_
      simp [Equiv.pnatEquivNat])
  have hmap := hsumm.hasSum.map (starRingEnd ℂ) Complex.continuous_conj
  have hterm : ∀ n : ℕ+, starRingEnd ℂ ((ArithmeticFunction.sigma 1 n : ℂ) *
      Complex.exp (2 * π * Complex.I * (z : ℂ)) ^ (n : ℕ)) =
      (ArithmeticFunction.sigma 1 n : ℂ) *
        Complex.exp (2 * π * Complex.I * (negConj z : ℂ)) ^ (n : ℕ) := by
    intro n
    have hq := qParam_negConj z
    simp only [Function.Periodic.qParam, ofReal_one, div_one] at hq
    rw [map_mul, map_pow, ← hq, Complex.conj_natCast]
  have htsum : ∑' n : ℕ+, (ArithmeticFunction.sigma 1 n : ℂ) *
      Complex.exp (2 * π * Complex.I * (negConj z : ℂ)) ^ (n : ℕ) =
      starRingEnd ℂ (∑' n : ℕ+, (ArithmeticFunction.sigma 1 n : ℂ) *
        Complex.exp (2 * π * Complex.I * (z : ℂ)) ^ (n : ℕ)) := by
    have h1 : (⇑(starRingEnd ℂ) ∘ fun n : ℕ+ => (ArithmeticFunction.sigma 1 n : ℂ) *
        Complex.exp (2 * π * Complex.I * (z : ℂ)) ^ (n : ℕ)) =
        fun n : ℕ+ => (ArithmeticFunction.sigma 1 n : ℂ) *
          Complex.exp (2 * π * Complex.I * (negConj z : ℂ)) ^ (n : ℕ) := funext hterm
    rw [h1] at hmap
    exact hmap.tsum_eq
  rw [htsum]
  simp [map_ofNat]

private lemma E4_negConj (z : ℍ) :
    (E₄ : ℍ → ℂ) (negConj z) = starRingEnd ℂ ((E₄ : ℍ → ℂ) z) := by
  have hper : Function.Periodic ((E₄ : ℍ → ℂ) ∘ ofComplex) (1 : ℝ) :=
    periodic_of_SL_T (SlashInvariantFormClass.slash_action_eq E₄ _ ⟨ModularGroup.T, rfl⟩)
  have hsum : ∀ w : ℍ, HasSum (fun n : ℕ => (qExpansion 1 E₄).coeff n *
      Function.Periodic.qParam (1 : ℝ) w ^ n) ((E₄ : ℍ → ℂ) w) := fun w => by
    simpa [smul_eq_mul] using hasSum_qExpansion one_pos hper E₄.holo'
      (ModularFormClass.bdd_at_infty E₄) w
  have hcoeff_real : ∀ n : ℕ, starRingEnd ℂ ((qExpansion 1 E₄).coeff n) = (qExpansion 1 E₄).coeff n := by
    intro n
    rw [E_qExpansion_coeff (by norm_num : 3 ≤ 4) ⟨2, rfl⟩ n]
    split_ifs
    · simp
    · have hb4 : bernoulli 4 = -1 / 30 := by decide +kernel
      rw [hb4]; simp [map_ofNat]
  have hmap := (hsum z).map (starRingEnd ℂ) Complex.continuous_conj
  have hterm : (⇑(starRingEnd ℂ) ∘ fun n : ℕ => (qExpansion 1 E₄).coeff n *
      Function.Periodic.qParam (1 : ℝ) z ^ n) =
      fun n : ℕ => (qExpansion 1 E₄).coeff n * Function.Periodic.qParam (1 : ℝ) (negConj z) ^ n := by
    funext n
    simp only [Function.comp_apply, map_mul, map_pow, hcoeff_real n, qParam_negConj]
  rw [hterm] at hmap
  exact (hsum (negConj z)).unique hmap

private lemma eta_negConj (z : ℍ) :
    ModularForm.eta (negConj z : ℂ) = starRingEnd ℂ (ModularForm.eta (z : ℂ)) := by
  have hpref : Function.Periodic.qParam (24 : ℝ) (negConj z : ℂ) =
      starRingEnd ℂ (Function.Periodic.qParam (24 : ℝ) (z : ℂ)) := by
    simp only [Function.Periodic.qParam, negConj_coe]
    rw [← Complex.exp_conj]
    congr 1; simp [map_ofNat, mul_assoc]
  have hq : ∀ n : ℕ, 1 - ModularForm.eta_q n (negConj z : ℂ) =
      starRingEnd ℂ (1 - ModularForm.eta_q n (z : ℂ)) := by
    intro n
    rw [ModularForm.eta_q_eq_cexp, ModularForm.eta_q_eq_cexp, map_sub, map_one, ← Complex.exp_conj]
    congr 2; simp [negConj_coe, map_ofNat, mul_assoc]
  have hmp : Multipliable (fun n : ℕ => 1 - ModularForm.eta_q n (z : ℂ)) := by
    simpa [sub_eq_add_neg] using Complex.multipliable_one_add_of_summable
      (ModularForm.summable_eta_q z).of_norm
  have hmap := hmp.hasProd.map (starRingEnd ℂ) Complex.continuous_conj
  have hterm : (⇑(starRingEnd ℂ) ∘ fun n : ℕ => 1 - ModularForm.eta_q n (z : ℂ)) =
      fun n : ℕ => 1 - ModularForm.eta_q n (negConj z : ℂ) := by
    funext n; exact (hq n).symm
  rw [hterm] at hmap
  simp only [ModularForm.eta, map_mul, hpref, hmap.tprod_eq]

private lemma hMod_negConj (z : ℍ) : hMod (negConj z) = starRingEnd ℂ (hMod z) := by
  have hmul : mul3 (negConj z) = negConj (mul3 z) := by
    ext; simp [mul3, negConj, map_ofNat]
  simp only [hMod, hmul, eta_negConj, map_pow, map_div₀]

private lemma delta_negConj (z : ℍ) :
    (CuspForm.discriminant : ℍ → ℂ) (negConj z) =
      starRingEnd ℂ ((CuspForm.discriminant : ℍ → ℂ) z) := by
  simp only [CuspForm.coe_discriminant, ModularForm.discriminant, eta_negConj, map_pow]

private lemma hMod_T_smul (z : ℍ) : hMod (ModularGroup.T • z) = hMod z := by
  have hTz : ((ModularGroup.T • z : ℍ) : ℂ) = 1 + (z : ℂ) := by
    rw [UpperHalfPlane.modular_T_smul]; simp
  have h3Tz : ((mul3 (ModularGroup.T • z) : ℍ) : ℂ) = 3 + (mul3 z : ℂ) := by
    rw [mul3_coe, hTz, mul3_coe]; ring
  have hq1 : ∀ n : ℕ, ModularForm.eta_q n (1 + (z : ℂ)) = ModularForm.eta_q n (z : ℂ) := by
    intro n
    rw [ModularForm.eta_q_eq_cexp, ModularForm.eta_q_eq_cexp, mul_add, Complex.exp_add, mul_one]
    have h1 : Complex.exp (2 * π * Complex.I * ((n : ℂ) + 1)) = 1 := by
      have : 2 * π * Complex.I * ((n : ℂ) + 1) = (((n + 1 : ℕ) : ℂ) * (2 * π * Complex.I)) := by
        push_cast; ring
      rw [this, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]
    rw [h1, one_mul]
  have hq3 : ∀ n : ℕ, ModularForm.eta_q n (3 + (mul3 z : ℂ)) = ModularForm.eta_q n (mul3 z : ℂ) := by
    intro n
    rw [ModularForm.eta_q_eq_cexp, ModularForm.eta_q_eq_cexp, mul_add, Complex.exp_add]
    have h1 : Complex.exp (2 * π * Complex.I * ((n : ℂ) + 1) * 3) = 1 := by
      have : 2 * π * Complex.I * ((n : ℂ) + 1) * 3 = (((3 * (n + 1) : ℕ) : ℂ) * (2 * π * Complex.I)) := by
        push_cast; ring
      rw [this, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]
    rw [h1, one_mul]
  have heta1 : ModularForm.eta (1 + (z : ℂ)) =
      Complex.exp (π * Complex.I / 12) * ModularForm.eta (z : ℂ) := by
    simp only [ModularForm.eta, Function.Periodic.qParam, hq1]
    rw [show 2 * π * Complex.I * (1 + (z : ℂ)) / (24 : ℝ) =
      π * Complex.I / 12 + 2 * π * Complex.I * (z : ℂ) / (24 : ℝ) by push_cast; ring,
      Complex.exp_add, mul_assoc]
  have heta3 : ModularForm.eta (3 + (mul3 z : ℂ)) =
      Complex.exp (3 * π * Complex.I / 12) * ModularForm.eta (mul3 z : ℂ) := by
    simp only [ModularForm.eta, Function.Periodic.qParam, hq3]
    rw [show 2 * π * Complex.I * (3 + (mul3 z : ℂ)) / (24 : ℝ) =
      3 * π * Complex.I / 12 + 2 * π * Complex.I * (mul3 z : ℂ) / (24 : ℝ) by push_cast; ring,
      Complex.exp_add, mul_assoc]
  simp only [hMod, hTz, h3Tz, heta1, heta3]
  have hratio : (Complex.exp (π * Complex.I / 12) / Complex.exp (3 * π * Complex.I / 12)) ^ 12 = 1 := by
    rw [← Complex.exp_sub, ← Complex.exp_nat_mul]
    rw [show ((12 : ℕ) : ℂ) * (π * Complex.I / 12 - 3 * π * Complex.I / 12) = -(2 * π * Complex.I) by
      push_cast; ring, Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one]
  rw [mul_div_mul_comm, mul_pow, hratio, one_mul]

private lemma E2star_T_inv_smul (z : ℍ) : E2star (ModularGroup.T⁻¹ • z) = E2star z := by
  set w : ℍ := ModularGroup.T⁻¹ • z
  have h := congrFun (E2star_gamma0_3 ModularGroup.T (by decide)) w
  have hden : denom ModularGroup.T w = 1 := by rw [denom_SL_eq]; simp [ModularGroup.T]
  simp only [ModularForm.SL_slash_apply, w, smul_inv_smul, hden, one_zpow, mul_one] at h
  exact h.symm

private lemma hMod_W3 (z : ℍ) : hMod (W3 z) = 729 / hMod z := by
  have hsq : ∀ w : ℍ, (hMod (W3 w) * hMod w - 729) * (hMod (W3 w) * hMod w + 729) = 0 := by
    intro w
    have h1 := hMod_sq_eq_delta_div w
    have h2 := hMod_sq_eq_delta_div (W3 w)
    have hD1_ne : (CuspForm.discriminant : ℍ → ℂ) w ≠ 0 := by
      simpa using ModularForm.discriminant_ne_zero w
    have hD3_ne : (CuspForm.discriminant : ℍ → ℂ) (mul3 w) ≠ 0 := by
      simpa using ModularForm.discriminant_ne_zero (mul3 w)
    have hw_ne : (w : ℂ) ≠ 0 := w.ne_zero
    have hDW : (CuspForm.discriminant : ℍ → ℂ) (W3 w) =
        (3 * (w : ℂ)) ^ 12 * (CuspForm.discriminant : ℍ → ℂ) (mul3 w) := by
      have hS := congrFun (SlashInvariantFormClass.slash_action_eq CuspForm.discriminant _
        ⟨ModularGroup.S, rfl⟩) (mul3 w)
      have hden : denom ModularGroup.S (mul3 w) = 3 * (w : ℂ) := by
        rw [denom_SL_eq]; simp [ModularGroup.S]
      have hS' : (CuspForm.discriminant : ℍ → ℂ) (W3 w) * ((3 * (w : ℂ)) ^ 12)⁻¹ =
          (CuspForm.discriminant : ℍ → ℂ) (mul3 w) := by
        have h' : ((CuspForm.discriminant : ℍ → ℂ) ∣[(12 : ℤ)] ModularGroup.S) (mul3 w) =
            (CuspForm.discriminant : ℍ → ℂ) (mul3 w) := hS
        simpa only [ModularForm.SL_slash_apply, W3, hden, zpow_neg,
          show (12 : ℤ) = (12 : ℕ) from rfl, zpow_natCast] using h'
      rw [← hS']; field_simp [hw_ne]
    rw [hDW, delta_mul3_W3] at h2
    have hmul : (hMod (W3 w) * hMod w) ^ 2 = 729 ^ 2 := by
      rw [mul_pow, h1, h2]
      field_simp [hD1_ne, hD3_ne, hw_ne]; ring
    linear_combination hmul
  have hW3_mdiff : MDiff (fun w : ℍ => hMod (W3 w)) := by
    have h := mdiff_comp_mul3 (mdiff_SL_slash (k := 0) hMod_mdiff ModularGroup.S)
    have heq : (fun w : ℍ => hMod (W3 w)) = fun w : ℍ => (hMod ∣[(0 : ℤ)] ModularGroup.S) (mul3 w) := by
      ext w; simp [W3, ModularForm.SL_slash_apply]
    rw [heq]; exact h
  have hf1 : MDiff (fun w : ℍ => hMod (W3 w) * hMod w - (729 : ℂ)) :=
    (hW3_mdiff.mul hMod_mdiff).sub (mdifferentiable_const)
  have hf2 : MDiff (fun w : ℍ => hMod (W3 w) * hMod w + (729 : ℂ)) :=
    (hW3_mdiff.mul hMod_mdiff).add (mdifferentiable_const)
  rcases mdiff_mul_eq_zero hf1 hf2 hsq with hpos | hneg
  · have hposz : hMod (W3 z) * hMod z - 729 = 0 := hpos z
    have hne := hMod_ne_zero z
    field_simp [hne]; linear_combination hposz
  · exfalso
    have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    set z₀ : ℍ := ⟨Complex.I * (1 / Real.sqrt 3 : ℝ), by simp [hs3]⟩
    have hW3_fix : W3 z₀ = z₀ := by
      ext
      simp only [W3, UpperHalfPlane.modular_S_smul, mul3_coe, z₀]
      have hsq3 : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
        rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
      have hs3c : (Real.sqrt 3 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs3.ne'
      push_cast
      field_simp [hs3c]
      rw [Complex.I_sq, hsq3]; ring
    have hneg0 : hMod (W3 z₀) * hMod z₀ + 729 = 0 := hneg z₀
    rw [hW3_fix] at hneg0
    have hnc : negConj z₀ = z₀ := by ext; simp [negConj, z₀]
    have hreal : starRingEnd ℂ (hMod z₀) = hMod z₀ := by rw [← hMod_negConj, hnc]
    have hr := Complex.conj_eq_iff_re.mp hreal
    have hre_eq := congrArg Complex.re hneg0
    rw [← hr] at hre_eq
    simp only [← Complex.ofReal_mul, ← Complex.ofReal_ofNat, ← Complex.ofReal_add,
      Complex.ofReal_re, Complex.zero_re] at hre_eq
    nlinarith [sq_nonneg (hMod z₀).re]

private lemma hMod_half_real_neg (z : ℍ) (t : ℝ) (_ht : 0 < t)
    (hz : (z : ℂ) = 1 / 2 + Complex.I * (t : ℂ)) :
    ∃ r : ℝ, r < 0 ∧ hMod z = (r : ℂ) := by
  have hq_real : ∀ n : ℕ, starRingEnd ℂ (1 - ModularForm.eta_q n (z : ℂ)) =
      1 - ModularForm.eta_q n (z : ℂ) := by
    intro n
    have h1 : Complex.exp (2 * π * Complex.I * ((n : ℂ) + 1) * (z : ℂ)) =
        (((-1 : ℝ) ^ (n + 1) * Real.exp (-2 * π * ((n : ℝ) + 1) * t) : ℝ) : ℂ) := by
      have hexp : 2 * π * Complex.I * ((n : ℂ) + 1) * (z : ℂ) =
          (((n + 1 : ℕ) : ℂ) * (π * Complex.I)) + ((-2 * π * ((n : ℝ) + 1) * t : ℝ) : ℂ) := by
        rw [hz]; push_cast
        linear_combination 2 * (π : ℂ) * ((n : ℂ) + 1) * (t : ℂ) * Complex.I_sq
      rw [hexp, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_pi_mul_I, ← Complex.ofReal_exp]
      push_cast; rfl
    rw [ModularForm.eta_q_eq_cexp, map_sub, map_one, h1, Complex.conj_ofReal]
  have hq3_real : ∀ n : ℕ, starRingEnd ℂ (1 - ModularForm.eta_q n (mul3 z : ℂ)) =
      1 - ModularForm.eta_q n (mul3 z : ℂ) := by
    intro n
    have h1 : Complex.exp (2 * π * Complex.I * ((n : ℂ) + 1) * (mul3 z : ℂ)) =
        (((-1 : ℝ) ^ (3 * (n + 1)) * Real.exp (-6 * π * ((n : ℝ) + 1) * t) : ℝ) : ℂ) := by
      have hexp : 2 * π * Complex.I * ((n : ℂ) + 1) * (mul3 z : ℂ) =
          (((3 * (n + 1) : ℕ) : ℂ) * (π * Complex.I)) + ((-6 * π * ((n : ℝ) + 1) * t : ℝ) : ℂ) := by
        rw [mul3_coe, hz]; push_cast
        linear_combination 6 * (π : ℂ) * ((n : ℂ) + 1) * (t : ℂ) * Complex.I_sq
      rw [hexp, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_pi_mul_I, ← Complex.ofReal_exp]
      push_cast; rfl
    rw [ModularForm.eta_q_eq_cexp, map_sub, map_one, h1, Complex.conj_ofReal]
  have hmp1 : Multipliable (fun n : ℕ => 1 - ModularForm.eta_q n (z : ℂ)) := by
    simpa [sub_eq_add_neg] using Complex.multipliable_one_add_of_summable
      (ModularForm.summable_eta_q z).of_norm
  have hmp3 : Multipliable (fun n : ℕ => 1 - ModularForm.eta_q n (mul3 z : ℂ)) := by
    simpa [sub_eq_add_neg] using Complex.multipliable_one_add_of_summable
      (ModularForm.summable_eta_q (mul3 z)).of_norm
  have hP1_real : starRingEnd ℂ (∏' n : ℕ, (1 - ModularForm.eta_q n (z : ℂ))) =
      ∏' n : ℕ, (1 - ModularForm.eta_q n (z : ℂ)) := by
    have hp := hmp1.hasProd.map (starRingEnd ℂ) Complex.continuous_conj
    rw [show (⇑(starRingEnd ℂ) ∘ fun n : ℕ => 1 - ModularForm.eta_q n (z : ℂ)) =
      fun n : ℕ => 1 - ModularForm.eta_q n (z : ℂ) from funext hq_real] at hp
    exact hp.tprod_eq.symm
  have hP3_real : starRingEnd ℂ (∏' n : ℕ, (1 - ModularForm.eta_q n (mul3 z : ℂ))) =
      ∏' n : ℕ, (1 - ModularForm.eta_q n (mul3 z : ℂ)) := by
    have hp := hmp3.hasProd.map (starRingEnd ℂ) Complex.continuous_conj
    rw [show (⇑(starRingEnd ℂ) ∘ fun n : ℕ => 1 - ModularForm.eta_q n (mul3 z : ℂ)) =
      fun n : ℕ => 1 - ModularForm.eta_q n (mul3 z : ℂ) from funext hq3_real] at hp
    exact hp.tprod_eq.symm
  set P₁ := ∏' n : ℕ, (1 - ModularForm.eta_q n (z : ℂ))
  set P₃ := ∏' n : ℕ, (1 - ModularForm.eta_q n (mul3 z : ℂ))
  have hP1_r : (P₁.re : ℂ) = P₁ := Complex.conj_eq_iff_re.mp hP1_real
  have hP3_r : (P₃.re : ℂ) = P₃ := Complex.conj_eq_iff_re.mp hP3_real
  have hP1_ne : P₁.re ≠ 0 := by
    intro h0; have : P₁ = 0 := by rw [← hP1_r, h0, Complex.ofReal_zero]
    exact ModularForm.eta_tprod_ne_zero z.im_pos this
  have hP3_ne : P₃.re ≠ 0 := by
    intro h0; have : P₃ = 0 := by rw [← hP3_r, h0, Complex.ofReal_zero]
    exact ModularForm.eta_tprod_ne_zero (mul3 z).im_pos this
  have hpref_pow : (Function.Periodic.qParam (24 : ℝ) (z : ℂ) /
      Function.Periodic.qParam (24 : ℝ) (mul3 z : ℂ)) ^ 12 =
      ((-Real.exp (2 * π * t) : ℝ) : ℂ) := by
    simp only [Function.Periodic.qParam, ← Complex.exp_sub, ← Complex.exp_nat_mul]
    have hexp : ((12 : ℕ) : ℂ) * (2 * π * Complex.I * (z : ℂ) / (24 : ℝ) -
        2 * π * Complex.I * (mul3 z : ℂ) / (24 : ℝ)) =
        -(π * Complex.I) + ((2 * π * t : ℝ) : ℂ) := by
      rw [mul3_coe, hz]; push_cast
      linear_combination -2 * (π : ℂ) * (t : ℂ) * Complex.I_sq
    rw [hexp, Complex.exp_add, Complex.exp_neg, Complex.exp_pi_mul_I, ← Complex.ofReal_exp]
    push_cast; ring
  have hh_eq : hMod z = ((-Real.exp (2 * π * t) * (P₁.re / P₃.re) ^ 12 : ℝ) : ℂ) := by
    have hh_split : hMod z = (Function.Periodic.qParam (24 : ℝ) (z : ℂ) /
        Function.Periodic.qParam (24 : ℝ) (mul3 z : ℂ)) ^ 12 * (P₁ / P₃) ^ 12 := by
      change ((Function.Periodic.qParam (24 : ℝ) (z : ℂ) * P₁) /
        (Function.Periodic.qParam (24 : ℝ) (mul3 z : ℂ) * P₃)) ^ 12 = _
      rw [mul_div_mul_comm, mul_pow]
    rw [hh_split, hpref_pow, ← hP1_r, ← hP3_r]
    push_cast; rfl
  refine ⟨-Real.exp (2 * π * t) * (P₁.re / P₃.re) ^ 12, ?_, hh_eq⟩
  have hpos : 0 < (P₁.re / P₃.re) ^ 12 := by
    rw [show (12 : ℕ) = 2 * 6 by norm_num, pow_mul]
    exact pow_pos (sq_pos_of_ne_zero (div_ne_zero hP1_ne hP3_ne)) 6
  nlinarith [Real.exp_pos (2 * π * t)]

-- CM points
private noncomputable def tau1 : ℍ :=
  ⟨1 / 2 + Complex.I * ((Real.sqrt 3 / 6 : ℝ) : ℂ), by
    have : 0 < Real.sqrt 3 / 6 := by positivity [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)]
    simp [this]⟩

private noncomputable def tau0 : ℍ :=
  ⟨1 / 2 + Complex.I * ((Real.sqrt 11 / 6 : ℝ) : ℂ), by
    have : 0 < Real.sqrt 11 / 6 := by positivity [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 11)]
    simp [this]⟩

private noncomputable def tauStar : ℍ :=
  ⟨1 / 6 + Complex.I * ((Real.sqrt 11 / 6 : ℝ) : ℂ), by
    have : 0 < Real.sqrt 11 / 6 := by positivity [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 11)]
    simp [this]⟩

private noncomputable def omega : ℍ := mul3 tauStar

private lemma tau1_im : tau1.im = Real.sqrt 3 / 6 := by
  change (1 / 2 + Complex.I * ((Real.sqrt 3 / 6 : ℝ) : ℂ)).im = _; simp

private lemma tau0_im : tau0.im = Real.sqrt 11 / 6 := by
  change (1 / 2 + Complex.I * ((Real.sqrt 11 / 6 : ℝ) : ℂ)).im = _; simp

private lemma tauStar_im : tauStar.im = Real.sqrt 11 / 6 := by
  change (1 / 6 + Complex.I * ((Real.sqrt 11 / 6 : ℝ) : ℂ)).im = _; simp

private lemma qParam_tau0_norm :
    ‖Function.Periodic.qParam (1 : ℝ) tau0‖ = Real.exp (-π * Real.sqrt 11 / 3) := by
  rw [Function.Periodic.norm_qParam, UpperHalfPlane.coe_im, tau0_im, div_one]
  congr 1; ring

private lemma qParam_tauStar_norm :
    ‖Function.Periodic.qParam (1 : ℝ) tauStar‖ = Real.exp (-π * Real.sqrt 11 / 3) := by
  rw [Function.Periodic.norm_qParam, UpperHalfPlane.coe_im, tauStar_im, div_one]
  congr 1; ring

-- Values at τ₁ = (3 + i√3)/6: E2star tau1 = 0 and hMod tau1 = -27
private lemma W3_tau1 : W3 tau1 = ModularGroup.T⁻¹ • tau1 := by
  ext
  have hTinv : ((ModularGroup.T⁻¹ • tau1 : ℍ) : ℂ) = (tau1 : ℂ) - 1 := by
    have h := congrArg (fun w : ℍ => (w : ℂ)) (UpperHalfPlane.modular_T_smul (ModularGroup.T⁻¹ • tau1))
    rw [smul_inv_smul] at h
    simp only [UpperHalfPlane.coe_vadd, Complex.ofReal_one] at h
    linear_combination -h
  rw [hTinv]
  simp only [W3, UpperHalfPlane.modular_S_smul, mul3_coe, tau1]
  have hsq3 : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hne : (3 : ℂ) * (1 / 2 + Complex.I * ((Real.sqrt 3 / 6 : ℝ) : ℂ)) ≠ 0 := by
    intro h0
    have him := congrArg Complex.im h0
    have hval : ((3 : ℂ) * (1 / 2 + Complex.I * ((Real.sqrt 3 / 6 : ℝ) : ℂ))).im = Real.sqrt 3 / 2 := by
      simp; ring
    rw [hval, Complex.zero_im] at him
    linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)]
  rw [← mul_right_inj' hne, inv_neg, mul_neg, mul_inv_cancel₀ hne]
  push_cast
  ring_nf
  rw [Complex.I_sq, hsq3]; ring

theorem E2star_tau1 : E2star tau1 = 0 := by
  have h1 := E2star_W3 tau1
  rw [W3_tau1, E2star_T_inv_smul] at h1
  have hfac : (1 : ℂ) + 3 * (tau1 : ℂ) ^ 2 ≠ 0 := by
    intro h0
    have him := congrArg Complex.im h0
    have hval : ((1 : ℂ) + 3 * (tau1 : ℂ) ^ 2).im = Real.sqrt 3 / 2 := by
      simp only [tau1, sq]; simp; ring
    rw [hval, Complex.zero_im] at him
    linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)]
  have hmul : (1 + 3 * (tau1 : ℂ) ^ 2) * E2star tau1 = 0 := by linear_combination h1
  exact (mul_eq_zero.mp hmul).resolve_left hfac

theorem hMod_tau1 : hMod tau1 = -27 := by
  have h1 := hMod_W3 tau1
  rw [W3_tau1] at h1
  have hT : hMod (ModularGroup.T⁻¹ • tau1) = hMod tau1 := by
    have h := hMod_T_smul (ModularGroup.T⁻¹ • tau1)
    rw [smul_inv_smul] at h; exact h.symm
  rw [hT] at h1
  have hne := hMod_ne_zero tau1
  have hsq : hMod tau1 ^ 2 = 27 ^ 2 := by
    have h2 := (eq_div_iff hne).mp h1; linear_combination h2
  obtain ⟨r, hr_neg, hr_eq⟩ := hMod_half_real_neg tau1 (Real.sqrt 3 / 6)
    (by positivity [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)]) rfl
  rw [hr_eq] at hsq ⊢
  have hr_sq : r ^ 2 = 27 ^ 2 := by exact_mod_cast hsq
  have hr_val : r = -27 := by nlinarith
  rw [hr_val]; norm_num

-- Elementary bound: exp(-π√11/3) < 315 / 10000
private lemma exp_neg_pi_sqrt11_div_3_lt :
    Real.exp (-π * Real.sqrt 11 / 3) < 315 / 10000 := by
  have hpi : (31415 : ℝ) / 10000 < π := by linarith [Real.pi_gt_d4]
  have hs11 : (3316 : ℝ) / 1000 < Real.sqrt 11 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hprod : (347 : ℝ) / 100 < π * Real.sqrt 11 / 3 := by nlinarith
  have hexp_ge : (10000 : ℝ) / 315 < Real.exp (347 / 100) := by
    have h4 : Real.exp (347 / 100) = Real.exp (347 / 400) ^ 4 := by
      rw [← Real.exp_nat_mul]; congr 1; norm_num
    rw [h4]
    have hsum := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 347 / 400 by norm_num) 5
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.factorial] at hsum
    have hbase : (2376 : ℝ) / 1000 < Real.exp (347 / 400) := by norm_num at hsum; linarith
    have hpow : ((2376 : ℝ) / 1000) ^ 4 < Real.exp (347 / 400) ^ 4 :=
      pow_lt_pow_left₀ hbase (by norm_num) (by norm_num)
    linarith [show (10000 : ℝ) / 315 < ((2376 : ℝ) / 1000) ^ 4 by norm_num]
  have hlt : Real.exp (-π * Real.sqrt 11 / 3) < Real.exp (-(347 / 100)) :=
    Real.exp_lt_exp.mpr (by linarith)
  rw [Real.exp_neg] at hlt
  have hinv : (Real.exp (347 / 100))⁻¹ < 315 / 10000 := by
    rw [inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
    linarith
  exact lt_trans hlt hinv

private lemma finset_prod_sub_one_le (N : ℕ) (a : ℕ → ℂ) (b : ℕ → ℝ)
    (hb : ∀ n, 0 ≤ b n) (hab : ∀ n, ‖a n - 1‖ ≤ b n) :
    ‖(∏ n ∈ Finset.range N, a n) - 1‖ ≤ (∏ n ∈ Finset.range N, (1 + b n)) - 1 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.prod_range_succ, Finset.prod_range_succ]
    set P := ∏ n ∈ Finset.range N, a n
    set Q := ∏ n ∈ Finset.range N, (1 + b n)
    have hQ : 1 ≤ Q := Finset.one_le_prod fun n _ => by linarith [hb n]
    have hsplit : P * a N - 1 = (P - 1) * (a N - 1) + (P - 1) + (a N - 1) := by ring
    rw [hsplit]
    have htri : ‖(P - 1) * (a N - 1) + (P - 1) + (a N - 1)‖ ≤
        ‖P - 1‖ * ‖a N - 1‖ + ‖P - 1‖ + ‖a N - 1‖ := by
      have h1 := norm_add_le ((P - 1) * (a N - 1) + (P - 1)) (a N - 1)
      have h2 := norm_add_le ((P - 1) * (a N - 1)) (P - 1)
      rw [norm_mul] at h2
      linarith
    have hmul : ‖P - 1‖ * ‖a N - 1‖ ≤ (Q - 1) * b N :=
      mul_le_mul ih (hab N) (norm_nonneg _) (by linarith)
    nlinarith [hab N]

private lemma hMod_prod_sub_one_lt_half (z : ℍ)
    (hq : ‖Function.Periodic.qParam (1 : ℝ) z‖ < 315 / 10000) :
    ‖hMod z * Function.Periodic.qParam (1 : ℝ) z - 1‖ < 1 / 2 := by
  set q := Function.Periodic.qParam (1 : ℝ) z
  set r : ℝ := 315 / 10000
  have hr_pos : 0 < r := by norm_num
  have hq_le : ‖q‖ ≤ r := hq.le
  have hpref : (Function.Periodic.qParam (24 : ℝ) (z : ℂ) /
      Function.Periodic.qParam (24 : ℝ) (mul3 z : ℂ)) ^ 12 * q = 1 := by
    simp only [q, Function.Periodic.qParam, ofReal_one, div_one, ← Complex.exp_sub,
      ← Complex.exp_nat_mul, ← Complex.exp_add]
    have hexp : ((12 : ℕ) : ℂ) * (2 * π * Complex.I * (z : ℂ) / (24 : ℝ) -
        2 * π * Complex.I * (mul3 z : ℂ) / (24 : ℝ)) + 2 * π * Complex.I * (z : ℂ) = 0 := by
      simp only [mul3_coe]; push_cast; ring
    rw [hexp, Complex.exp_zero]
  have hmp1 : Multipliable (fun n : ℕ => 1 - ModularForm.eta_q n (z : ℂ)) := by
    simpa [sub_eq_add_neg] using Complex.multipliable_one_add_of_summable
      (ModularForm.summable_eta_q z).of_norm
  have hmp3 : Multipliable (fun n : ℕ => 1 - ModularForm.eta_q n (mul3 z : ℂ)) := by
    simpa [sub_eq_add_neg] using Complex.multipliable_one_add_of_summable
      (ModularForm.summable_eta_q (mul3 z)).of_norm
  have hu_eq : ∀ n : ℕ, (1 - ModularForm.eta_q n (z : ℂ)) / (1 - ModularForm.eta_q n (mul3 z : ℂ)) =
      (1 - q ^ (n + 1)) / (1 - q ^ (3 * (n + 1))) := by
    intro n
    have h1 : ModularForm.eta_q n (z : ℂ) = q ^ (n + 1) := by
      simpa [q, Function.Periodic.qParam] using ModularForm.eta_q_eq_pow n (z : ℂ)
    have h3 : ModularForm.eta_q n (mul3 z : ℂ) = q ^ (3 * (n + 1)) := by
      rw [ModularForm.eta_q_eq_pow]
      have hq3 : Complex.exp (2 * π * Complex.I * (mul3 z : ℂ)) = q ^ 3 := by
        simp only [q, Function.Periodic.qParam, ofReal_one, div_one, mul3_coe, ← Complex.exp_nat_mul]
        congr 1; ring
      rw [hq3, ← pow_mul]
    rw [h1, h3]
  set u : ℕ → ℂ := fun n => (1 - q ^ (n + 1)) / (1 - q ^ (3 * (n + 1)))
  set P₁ := ∏' n : ℕ, (1 - ModularForm.eta_q n (z : ℂ))
  set P₃ := ∏' n : ℕ, (1 - ModularForm.eta_q n (mul3 z : ℂ))
  set W := P₁ / P₃
  have hmp_u : HasProd u W := by
    have hne3 : P₃ ≠ 0 := ModularForm.eta_tprod_ne_zero (mul3 z).im_pos
    have hdiv := hmp1.hasProd.div₀ hmp3.hasProd hne3
    have hfun : (fun n : ℕ => (1 - ModularForm.eta_q n (z : ℂ)) /
        (1 - ModularForm.eta_q n (mul3 z : ℂ))) = u := funext hu_eq
    rwa [← hfun]
  have hhMod_eq : hMod z * q = W ^ 12 := by
    have h1 : ModularForm.eta (z : ℂ) = Function.Periodic.qParam (24 : ℝ) (z : ℂ) * P₁ := rfl
    have h3 : ModularForm.eta (mul3 z : ℂ) = Function.Periodic.qParam (24 : ℝ) (mul3 z : ℂ) * P₃ := rfl
    have hh_split : hMod z = (Function.Periodic.qParam (24 : ℝ) (z : ℂ) /
        Function.Periodic.qParam (24 : ℝ) (mul3 z : ℂ)) ^ 12 * W ^ 12 := by
      rw [hMod, h1, h3, mul_div_mul_comm, mul_pow]
    rw [hh_split, mul_right_comm, hpref, one_mul]
  have hu_bd : ∀ n : ℕ, ‖u n - 1‖ ≤ (1002 / 1000 : ℝ) * r ^ (n + 1) := by
    intro n
    have hq3_lt : ‖q ^ (3 * (n + 1))‖ ≤ r ^ 3 := by
      rw [norm_pow]
      calc ‖q‖ ^ (3 * (n + 1)) ≤ r ^ (3 * (n + 1)) := pow_le_pow_left₀ (norm_nonneg _) hq_le _
        _ ≤ r ^ 3 := pow_le_pow_of_le_one hr_pos.le (by norm_num [r]) (by omega)
    have hden_ge : (1 : ℝ) - r ^ 3 ≤ ‖1 - q ^ (3 * (n + 1))‖ := by
      have h1 := norm_sub_norm_le (1 : ℂ) (q ^ (3 * (n + 1)))
      simp only [norm_one] at h1; linarith
    have hden_ne : (1 : ℂ) - q ^ (3 * (n + 1)) ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hden_ge; norm_num [r] at hden_ge
    have hsub : u n - 1 = q ^ (n + 1) * (q ^ (2 * (n + 1)) - 1) / (1 - q ^ (3 * (n + 1))) := by
      simp only [u]; field_simp [hden_ne]
      rw [show 3 * (n + 1) = (n + 1) + 2 * (n + 1) by omega, pow_add]; ring
    rw [hsub, norm_div, norm_mul, norm_pow]
    have hnum1 : ‖q‖ ^ (n + 1) ≤ r ^ (n + 1) := pow_le_pow_left₀ (norm_nonneg _) hq_le _
    have hnum2 : ‖q ^ (2 * (n + 1)) - 1‖ ≤ 1 + r ^ 2 := by
      have h1 := norm_sub_le (q ^ (2 * (n + 1))) (1 : ℂ)
      rw [norm_one, norm_pow] at h1
      have h2 : ‖q‖ ^ (2 * (n + 1)) ≤ r ^ 2 :=
        le_trans (pow_le_pow_left₀ (norm_nonneg _) hq_le _)
          (pow_le_pow_of_le_one hr_pos.le (by norm_num [r]) (by omega))
      linarith
    have hdiv_le : ‖q‖ ^ (n + 1) * ‖q ^ (2 * (n + 1)) - 1‖ / ‖1 - q ^ (3 * (n + 1))‖ ≤
        r ^ (n + 1) * (1 + r ^ 2) / (1 - r ^ 3) :=
      div_le_div₀ (by positivity) (mul_le_mul hnum1 hnum2 (norm_nonneg _) (by positivity))
        (by norm_num [r]) hden_ge
    have hconst : (1 + r ^ 2) / (1 - r ^ 3) ≤ 1002 / 1000 := by norm_num [r]
    calc
      ‖q‖ ^ (n + 1) * ‖q ^ (2 * (n + 1)) - 1‖ / ‖1 - q ^ (3 * (n + 1))‖
        ≤ r ^ (n + 1) * ((1 + r ^ 2) / (1 - r ^ 3)) := by rw [← mul_div_assoc]; exact hdiv_le
      _ ≤ r ^ (n + 1) * (1002 / 1000) := mul_le_mul_of_nonneg_left hconst (by positivity)
      _ = (1002 / 1000) * r ^ (n + 1) := mul_comm _ _
  have hW_bd : ‖W - 1‖ ≤ 337 / 10000 := by
    have hlim : Tendsto (fun N : ℕ => ‖(∏ n ∈ Finset.range N, u n) - 1‖) atTop (𝓝 ‖W - 1‖) :=
      (hmp_u.tendsto_prod_nat.sub tendsto_const_nhds).norm
    refine le_of_tendsto hlim (Eventually.of_forall fun N => ?_)
    have h1 := finset_prod_sub_one_le N u (fun n => (1002 / 1000 : ℝ) * r ^ (n + 1))
      (fun n => by positivity) hu_bd
    have h2 : ∏ n ∈ Finset.range N, (1 + (1002 / 1000 : ℝ) * r ^ (n + 1)) ≤
        Real.exp (∑ n ∈ Finset.range N, (1002 / 1000 : ℝ) * r ^ (n + 1)) := by
      rw [Real.exp_sum]
      exact Finset.prod_le_prod (fun n _ => by positivity) (fun n _ => by
        linarith [Real.add_one_le_exp ((1002 / 1000 : ℝ) * r ^ (n + 1))])
    have hsum_le : ∑ n ∈ Finset.range N, (1002 / 1000 : ℝ) * r ^ (n + 1) ≤ 326 / 10000 := by
      have hgeom : Summable (fun n : ℕ => (1002 / 1000 : ℝ) * r ^ (n + 1)) := by
        have := (summable_geometric_of_lt_one hr_pos.le (by norm_num [r])).mul_left ((1002 / 1000 : ℝ) * r)
        refine this.congr fun n => ?_; rw [pow_succ']; ring
      have htsum : ∑' n : ℕ, (1002 / 1000 : ℝ) * r ^ (n + 1) = (1002 / 1000 : ℝ) * r * (1 - r)⁻¹ := by
        have h := tsum_geometric_of_lt_one hr_pos.le (show r < 1 by norm_num [r])
        calc
          ∑' n : ℕ, (1002 / 1000 : ℝ) * r ^ (n + 1)
            = ∑' n : ℕ, ((1002 / 1000 : ℝ) * r) * r ^ n := by
              apply tsum_congr; intro n; rw [pow_succ']; ring
          _ = (1002 / 1000 : ℝ) * r * ∑' n : ℕ, r ^ n := tsum_mul_left
          _ = (1002 / 1000 : ℝ) * r * (1 - r)⁻¹ := by rw [h]
      have hle := Summable.sum_le_tsum (Finset.range N) (fun n _ => by positivity) hgeom
      rw [htsum] at hle
      have hnum : (1002 / 1000 : ℝ) * r * (1 - r)⁻¹ ≤ 326 / 10000 := by norm_num [r]
      linarith
    have hexp_le : Real.exp (326 / 10000) - 1 ≤ 337 / 10000 := by
      have hinv : (1 - (326 / 10000 : ℝ)) ≤ Real.exp (-(326 / 10000)) := by
        linarith [Real.add_one_le_exp (-(326 / 10000 : ℝ))]
      rw [Real.exp_neg] at hinv
      have hle : Real.exp (326 / 10000) ≤ (1 - (326 / 10000 : ℝ))⁻¹ := by
        rw [← inv_inv (Real.exp (326 / 10000))]
        exact inv_anti₀ (by norm_num) hinv
      have hnum : (1 - (326 / 10000 : ℝ))⁻¹ - 1 ≤ 337 / 10000 := by norm_num
      linarith
    linarith [Real.exp_le_exp.mpr hsum_le]
  rw [hhMod_eq]
  have hpow_le : ∀ k : ℕ, ‖W ^ k - 1‖ ≤ (1 + ‖W - 1‖) ^ k - 1 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hsplit : W ^ (k + 1) - 1 = (W ^ k - 1) * (W - 1) + (W ^ k - 1) + (W - 1) := by
        rw [pow_succ]; ring
      rw [hsplit, pow_succ]
      have h1 : 1 ≤ (1 + ‖W - 1‖) ^ k := one_le_pow₀ (by linarith [norm_nonneg (W - 1)])
      have h2 : ‖(W ^ k - 1) * (W - 1)‖ ≤ ((1 + ‖W - 1‖) ^ k - 1) * ‖W - 1‖ := by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right ih (norm_nonneg _)
      have htri : ‖(W ^ k - 1) * (W - 1) + (W ^ k - 1) + (W - 1)‖ ≤
          ‖(W ^ k - 1) * (W - 1)‖ + ‖W ^ k - 1‖ + ‖W - 1‖ := by
        linarith [norm_add_le ((W ^ k - 1) * (W - 1) + (W ^ k - 1)) (W - 1),
          norm_add_le ((W ^ k - 1) * (W - 1)) (W ^ k - 1)]
      nlinarith
  have h12 := hpow_le 12
  have hmono : (1 + ‖W - 1‖) ^ 12 ≤ (1 + 337 / 10000 : ℝ) ^ 12 :=
    pow_le_pow_left₀ (by linarith [norm_nonneg (W - 1)]) (by linarith) 12
  have hnum : (1 + 337 / 10000 : ℝ) ^ 12 - 1 < 1 / 2 := by norm_num
  linarith

private lemma hMod_tauStar_re_pos_im_neg :
    0 < (hMod tauStar).re ∧ (hMod tauStar).im < 0 := by
  have hq_norm := qParam_tauStar_norm
  have hP := hMod_prod_sub_one_lt_half tauStar (by rw [hq_norm]; exact exp_neg_pi_sqrt11_div_3_lt)
  set P := hMod tauStar * Function.Periodic.qParam (1 : ℝ) tauStar
  set r := Real.exp (-π * Real.sqrt 11 / 3)
  have hr_pos : 0 < r := Real.exp_pos _
  have hq_val : Function.Periodic.qParam (1 : ℝ) tauStar =
      (r : ℂ) * (1 / 2 + Complex.I * (Real.sqrt 3 / 2)) := by
    simp only [Function.Periodic.qParam, ofReal_one, div_one, tauStar, r]
    have hexp : 2 * π * Complex.I * (1 / 6 + Complex.I * ((Real.sqrt 11 / 6 : ℝ) : ℂ)) =
        ((-π * Real.sqrt 11 / 3 : ℝ) : ℂ) + (π / 3 : ℝ) * Complex.I := by
      push_cast
      linear_combination (π : ℂ) * (Real.sqrt 11 : ℂ) / 3 * Complex.I_sq
    rw [hexp, Complex.exp_add, ← Complex.ofReal_exp, Complex.exp_mul_I]
    rw [show ((π / 3 : ℝ) : ℂ) = ↑(π / 3) from rfl, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi_div_three, Real.sin_pi_div_three]
    push_cast; ring
  have hq_inv : (Function.Periodic.qParam (1 : ℝ) tauStar)⁻¹ =
      (r⁻¹ : ℂ) * (1 / 2 - Complex.I * (Real.sqrt 3 / 2)) := by
    apply inv_eq_of_mul_eq_one_right
    rw [hq_val]
    have hsq3 : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
    calc
      (r : ℂ) * (1 / 2 + Complex.I * (Real.sqrt 3 / 2)) *
          ((r⁻¹ : ℂ) * (1 / 2 - Complex.I * (Real.sqrt 3 / 2)))
        = ((r : ℂ) * (r : ℂ)⁻¹) * (1 / 4 - Complex.I ^ 2 * (Real.sqrt 3 : ℂ) ^ 2 / 4) := by
          ring
      _ = 1 := by rw [mul_inv_cancel₀ hr_ne, Complex.I_sq, hsq3]; norm_num
  have hh_eq : hMod tauStar = (r⁻¹ : ℂ) * (1 / 2 - Complex.I * (Real.sqrt 3 / 2)) * P := by
    have hq_ne : Function.Periodic.qParam (1 : ℝ) tauStar ≠ 0 := by
      rw [← norm_ne_zero_iff, hq_norm]; exact hr_pos.ne'
    calc
      hMod tauStar = (Function.Periodic.qParam (1 : ℝ) tauStar)⁻¹ * P := by
        simp only [P]; field_simp [hq_ne]
      _ = _ := by rw [hq_inv]
  have hre_eq : (hMod tauStar).re = r⁻¹ * (1 / 2 + ((1 / 2) * (P - 1).re + (Real.sqrt 3 / 2) * (P - 1).im)) := by
    rw [hh_eq]
    simp [Complex.mul_re, Complex.sub_re, Complex.sub_im]
    ring
  have him_eq : (hMod tauStar).im = r⁻¹ * (-Real.sqrt 3 / 2 + (-(Real.sqrt 3 / 2) * (P - 1).re + (1 / 2) * (P - 1).im)) := by
    rw [hh_eq]
    simp [Complex.mul_im, Complex.mul_re, Complex.sub_re, Complex.sub_im]
    ring
  have hCS1 : |((1 / 2 : ℝ) * (P - 1).re + (Real.sqrt 3 / 2) * (P - 1).im)| ≤ ‖P - 1‖ := by
    have h1 : (((1 / 2 : ℝ) * (P - 1).re + (Real.sqrt 3 / 2) * (P - 1).im)) ^ 2 ≤
        ((P - 1).re ^ 2 + (P - 1).im ^ 2) := by
      nlinarith [sq_nonneg ((Real.sqrt 3 / 2) * (P - 1).re - (1 / 2) * (P - 1).im),
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    have h2 : ‖P - 1‖ ^ 2 = (P - 1).re ^ 2 + (P - 1).im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    rw [← sq_abs] at h1
    nlinarith [abs_nonneg ((1 / 2 : ℝ) * (P - 1).re + (Real.sqrt 3 / 2) * (P - 1).im),
      norm_nonneg (P - 1)]
  have hCS2 : |(-(Real.sqrt 3 / 2) * (P - 1).re + (1 / 2 : ℝ) * (P - 1).im)| ≤ ‖P - 1‖ := by
    have h1 : ((-(Real.sqrt 3 / 2) * (P - 1).re + (1 / 2 : ℝ) * (P - 1).im)) ^ 2 ≤
        ((P - 1).re ^ 2 + (P - 1).im ^ 2) := by
      nlinarith [sq_nonneg ((1 / 2) * (P - 1).re + (Real.sqrt 3 / 2) * (P - 1).im),
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    have h2 : ‖P - 1‖ ^ 2 = (P - 1).re ^ 2 + (P - 1).im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    rw [← sq_abs] at h1
    nlinarith [abs_nonneg (-(Real.sqrt 3 / 2) * (P - 1).re + (1 / 2 : ℝ) * (P - 1).im),
      norm_nonneg (P - 1)]
  have hs3_gt : (1 : ℝ) < Real.sqrt 3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  constructor
  · rw [hre_eq]
    have hlt : 0 < 1 / 2 + ((1 / 2) * (P - 1).re + (Real.sqrt 3 / 2) * (P - 1).im) := by
      have := abs_lt.mp (lt_of_le_of_lt hCS1 hP); linarith
    exact mul_pos (inv_pos.mpr hr_pos) hlt
  · rw [him_eq]
    have hlt : -Real.sqrt 3 / 2 + (-(Real.sqrt 3 / 2) * (P - 1).re + (1 / 2) * (P - 1).im) < 0 := by
      have := abs_lt.mp (lt_of_le_of_lt hCS2 hP); linarith
    exact mul_neg_of_pos_of_neg (inv_pos.mpr hr_pos) hlt

private lemma negConj_omega : negConj omega = ModularGroup.T⁻¹ • omega := by
  ext
  have hTinv : ((ModularGroup.T⁻¹ • omega : ℍ) : ℂ) = (omega : ℂ) - 1 := by
    have h := congrArg (fun w : ℍ => (w : ℂ)) (UpperHalfPlane.modular_T_smul (ModularGroup.T⁻¹ • omega))
    rw [smul_inv_smul] at h
    simp only [UpperHalfPlane.coe_vadd, Complex.ofReal_one] at h
    linear_combination -h
  rw [hTinv]
  simp [negConj, omega, mul3, tauStar, map_ofNat]; ring

private lemma S_omega : ModularGroup.S • omega = negConj tauStar := by
  ext
  simp only [UpperHalfPlane.modular_S_smul, negConj_coe, omega, mul3_coe, tauStar]
  have hsq11 : (Real.sqrt 11 : ℂ) ^ 2 = 11 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hne : (3 : ℂ) * (1 / 6 + Complex.I * ((Real.sqrt 11 / 6 : ℝ) : ℂ)) ≠ 0 := by
    intro h0; have := congrArg Complex.re h0; simp at this
  rw [← mul_right_inj' hne, inv_neg, mul_neg, mul_inv_cancel₀ hne]
  simp only [map_add, map_div₀, map_one, map_ofNat, map_mul, Complex.conj_I, Complex.conj_ofReal]
  push_cast
  ring_nf
  rw [Complex.I_sq, hsq11]; ring

private lemma mul3_tau0 : mul3 tau0 = ModularGroup.T • omega := by
  ext
  rw [UpperHalfPlane.modular_T_smul]
  simp [mul3, tau0, omega, tauStar]; ring

private lemma norm_E2_sub_one_le (w : ℍ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : 2 * r < 1)
    (hw : ‖Function.Periodic.qParam (1 : ℝ) w‖ ≤ r) :
    ‖E2 w - 1‖ ≤ 24 * (r + (9 / 8 : ℝ) * ((2 * r) ^ 2 / (1 - 2 * r))) := by
  have hq_eq : Complex.exp (2 * π * Complex.I * (w : ℂ)) = Function.Periodic.qParam (1 : ℝ) w := by
    simp [Function.Periodic.qParam]
  rw [E2_eq_tsum_cexp, sub_sub_cancel_left, norm_neg, norm_mul,
    show ‖(24 : ℂ)‖ = 24 by norm_num]
  have hn2 : ∀ n : ℕ, (n : ℝ) ^ 2 ≤ (9 / 8 : ℝ) * (2 : ℝ) ^ n := by
    intro n
    have h4 : ∀ m : ℕ, 4 ≤ m → (m : ℝ) ^ 2 ≤ (2 : ℝ) ^ m := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base => norm_num
      | succ k hk ih =>
        have hk4 : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        rw [pow_succ' (2 : ℝ) k]
        have hsq : ((k + 1 : ℕ) : ℝ) ^ 2 ≤ 2 * (k : ℝ) ^ 2 := by push_cast; nlinarith
        calc ((k + 1 : ℕ) : ℝ) ^ 2 ≤ 2 * (k : ℝ) ^ 2 := hsq
          _ ≤ 2 * (2 : ℝ) ^ k := by linarith
    match n with
    | 0 => norm_num
    | 1 => norm_num
    | 2 => norm_num
    | 3 => norm_num
    | k + 4 =>
      have := h4 (k + 4) (by omega)
      have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ (k + 4) := by positivity
      linarith
  have hsumm_geom : Summable (fun k : ℕ => (9 / 8 : ℝ) * (2 * r) ^ (k + 2)) := by
    have h := (summable_geometric_of_lt_one (by linarith) hr1).mul_left ((9 / 8 : ℝ) * (2 * r) ^ 2)
    refine h.congr fun k => ?_; rw [pow_add]; ring
  have hterm : ∀ k : ℕ, ‖(ArithmeticFunction.sigma 1 (k + 1) : ℂ) *
      Complex.exp (2 * π * Complex.I * (w : ℂ)) ^ (k + 1)‖ ≤
      (if k = 0 then r else (9 / 8 : ℝ) * (2 * r) ^ (k + 1)) := by
    intro k
    rw [norm_mul, norm_pow, hq_eq, Complex.norm_natCast]
    cases k with
    | zero =>
      simp only [zero_add, pow_one, ite_true]
      have hs1 : ArithmeticFunction.sigma 1 1 = 1 := by decide
      rw [hs1]; simpa using hw
    | succ k' =>
      simp only [Nat.succ_ne_zero, ite_false]
      have hs : (ArithmeticFunction.sigma 1 (k' + 2) : ℝ) ≤ ((k' + 2 : ℕ) : ℝ) ^ 2 := by
        exact_mod_cast ArithmeticFunction.sigma_le_pow_succ 1 (k' + 2)
      have hle1 : ((k' + 2 : ℕ) : ℝ) ^ 2 ≤ (9 / 8 : ℝ) * (2 : ℝ) ^ (k' + 2) := hn2 (k' + 2)
      have hle2 : ‖Function.Periodic.qParam (1 : ℝ) w‖ ^ (k' + 2) ≤ r ^ (k' + 2) :=
        pow_le_pow_left₀ (norm_nonneg _) hw _
      calc
        (ArithmeticFunction.sigma 1 (k' + 2) : ℝ) * ‖Function.Periodic.qParam (1 : ℝ) w‖ ^ (k' + 2)
          ≤ ((9 / 8 : ℝ) * (2 : ℝ) ^ (k' + 2)) * r ^ (k' + 2) :=
            mul_le_mul (le_trans hs hle1) hle2 (by positivity) (by positivity)
        _ = (9 / 8 : ℝ) * (2 * r) ^ (k' + 2) := by rw [mul_pow]; ring
  have hsumm_rhs : Summable (fun k : ℕ => if k = 0 then r else (9 / 8 : ℝ) * (2 * r) ^ (k + 1)) := by
    rw [← summable_nat_add_iff 1]
    simpa [Nat.succ_ne_zero] using hsumm_geom
  have htsum_rhs : ∑' k : ℕ, (if k = 0 then r else (9 / 8 : ℝ) * (2 * r) ^ (k + 1)) =
      r + (9 / 8 : ℝ) * ((2 * r) ^ 2 / (1 - 2 * r)) := by
    rw [hsumm_rhs.tsum_eq_zero_add]
    simp only [ite_true, Nat.succ_ne_zero, ite_false]
    congr 1
    have hg := tsum_geometric_of_lt_one (by linarith : 0 ≤ 2 * r) hr1
    calc
      ∑' k : ℕ, (9 / 8 : ℝ) * (2 * r) ^ (k + 2)
        = ∑' k : ℕ, ((9 / 8 : ℝ) * (2 * r) ^ 2) * (2 * r) ^ k := by
          apply tsum_congr; intro k; rw [pow_add]; ring
      _ = ((9 / 8 : ℝ) * (2 * r) ^ 2) * ∑' k : ℕ, (2 * r) ^ k := tsum_mul_left
      _ = (9 / 8 : ℝ) * ((2 * r) ^ 2 / (1 - 2 * r)) := by rw [hg, div_eq_mul_inv]; ring
  have hsumm_lhs : Summable (fun k : ℕ => ‖(ArithmeticFunction.sigma 1 (k + 1) : ℂ) *
      Complex.exp (2 * π * Complex.I * (w : ℂ)) ^ (k + 1)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm hsumm_rhs
  have hpnat : ∑' n : ℕ+, (ArithmeticFunction.sigma 1 n : ℂ) *
      Complex.exp (2 * π * Complex.I * (w : ℂ)) ^ (n : ℕ) =
      ∑' k : ℕ, (ArithmeticFunction.sigma 1 (k + 1) : ℂ) *
        Complex.exp (2 * π * Complex.I * (w : ℂ)) ^ (k + 1) :=
    tsum_pnat_eq_tsum_succ (f := fun n : ℕ => (ArithmeticFunction.sigma 1 n : ℂ) *
      Complex.exp (2 * π * Complex.I * (w : ℂ)) ^ n)
  rw [hpnat]
  have hbd : ‖∑' k : ℕ, (ArithmeticFunction.sigma 1 (k + 1) : ℂ) *
      Complex.exp (2 * π * Complex.I * (w : ℂ)) ^ (k + 1)‖ ≤
      r + (9 / 8 : ℝ) * ((2 * r) ^ 2 / (1 - 2 * r)) := by
    calc
      _ ≤ ∑' k : ℕ, ‖(ArithmeticFunction.sigma 1 (k + 1) : ℂ) *
            Complex.exp (2 * π * Complex.I * (w : ℂ)) ^ (k + 1)‖ := norm_tsum_le_tsum_norm hsumm_lhs
      _ ≤ ∑' k : ℕ, (if k = 0 then r else (9 / 8 : ℝ) * (2 * r) ^ (k + 1)) :=
            Summable.tsum_le_tsum hterm hsumm_lhs hsumm_rhs
      _ = _ := htsum_rhs
  nlinarith

private lemma E2star_re_pos_of_q_lt (z : ℍ)
    (hq : ‖Function.Periodic.qParam (1 : ℝ) z‖ < 315 / 10000) :
    0 < (E2star z).re ∧ E2star z ≠ 0 := by
  have h1 := norm_E2_sub_one_le z (by norm_num) (by norm_num : 2 * (315 / 10000 : ℝ) < 1) hq.le
  have hq3 : ‖Function.Periodic.qParam (1 : ℝ) (mul3 z)‖ ≤ (315 / 10000 : ℝ) ^ 3 := by
    have hq_pow : Function.Periodic.qParam (1 : ℝ) (mul3 z) = Function.Periodic.qParam (1 : ℝ) z ^ 3 := by
      simp only [Function.Periodic.qParam, ofReal_one, div_one, mul3_coe, ← Complex.exp_nat_mul]
      congr 1; ring
    rw [hq_pow, norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hq.le 3
  have h3 := norm_E2_sub_one_le (mul3 z) (by positivity) (by norm_num) hq3
  have hdiff : E2star z - 1 = (3 * (E2 (mul3 z) - 1) - (E2 z - 1)) / 2 := by
    simp only [E2star]; ring
  have hnorm_lt : ‖E2star z - 1‖ < 1 := by
    rw [hdiff, norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num]
    have htri : ‖3 * (E2 (mul3 z) - 1) - (E2 z - 1)‖ ≤
        3 * ‖E2 (mul3 z) - 1‖ + ‖E2 z - 1‖ := by
      calc
        ‖3 * (E2 (mul3 z) - 1) - (E2 z - 1)‖ ≤ ‖3 * (E2 (mul3 z) - 1)‖ + ‖E2 z - 1‖ :=
          norm_sub_le _ _
        _ = 3 * ‖E2 (mul3 z) - 1‖ + ‖E2 z - 1‖ := by rw [norm_mul]; norm_num
    have hnum1 : 24 * ((315 / 10000 : ℝ) + (9 / 8 : ℝ) * ((2 * (315 / 10000 : ℝ)) ^ 2 /
        (1 - 2 * (315 / 10000 : ℝ)))) < 9 / 10 := by norm_num
    have hnum3 : 24 * ((315 / 10000 : ℝ) ^ 3 + (9 / 8 : ℝ) * ((2 * (315 / 10000 : ℝ) ^ 3) ^ 2 /
        (1 - 2 * (315 / 10000 : ℝ) ^ 3))) < 1 / 100 := by norm_num
    linarith
  have hre : 0 < (E2star z).re := by
    have hle : (1 - E2star z).re ≤ ‖E2star z - 1‖ := by
      rw [← norm_neg, neg_sub]; exact Complex.re_le_norm _
    simp only [Complex.sub_re, Complex.one_re] at hle
    linarith
  exact ⟨hre, fun h0 => by rw [h0, Complex.zero_re] at hre; exact lt_irrefl 0 hre⟩

theorem hMod_tauStar : hMod tauStar = 5 - 8 * Complex.I * Real.sqrt 11 := by
  have hq_norm : ‖Function.Periodic.qParam (1 : ℝ) tauStar‖ < 315 / 10000 := by
    rw [qParam_tauStar_norm]; exact exp_neg_pi_sqrt11_div_3_lt
  have hre_im := hMod_tauStar_re_pos_im_neg
  have h27 : hMod tauStar + 27 ≠ 0 := by
    intro h0; have := congrArg Complex.re h0; simp at this; linarith [hre_im.1]
  have hE2s : E2star tauStar ≠ 0 := (E2star_re_pos_of_q_lt tauStar hq_norm).2
  have hj_real : starRingEnd ℂ ((E₄ : ℍ → ℂ) omega ^ 3 / (CuspForm.discriminant : ℍ → ℂ) omega) =
      (E₄ : ℍ → ℂ) omega ^ 3 / (CuspForm.discriminant : ℍ → ℂ) omega := by
    rw [map_div₀, map_pow, ← E4_negConj, ← delta_negConj, negConj_omega]
    have hE4_T : (E₄ : ℍ → ℂ) (ModularGroup.T⁻¹ • omega) = (E₄ : ℍ → ℂ) omega := by
      set w : ℍ := ModularGroup.T⁻¹ • omega
      have h := congrFun (SlashInvariantFormClass.slash_action_eq E₄ _ ⟨ModularGroup.T, rfl⟩) w
      have hden : denom ModularGroup.T w = 1 := by rw [denom_SL_eq]; simp [ModularGroup.T]
      have h' : ((E₄ : ℍ → ℂ) ∣[(4 : ℤ)] ModularGroup.T) w = (E₄ : ℍ → ℂ) w := h
      simp only [ModularForm.SL_slash_apply, w, smul_inv_smul, hden, one_zpow, mul_one] at h'
      exact h'.symm
    have hD_T : (CuspForm.discriminant : ℍ → ℂ) (ModularGroup.T⁻¹ • omega) =
        (CuspForm.discriminant : ℍ → ℂ) omega := by
      set w : ℍ := ModularGroup.T⁻¹ • omega
      have h := congrFun (SlashInvariantFormClass.slash_action_eq CuspForm.discriminant _
        ⟨ModularGroup.T, rfl⟩) w
      have hden : denom ModularGroup.T w = 1 := by rw [denom_SL_eq]; simp [ModularGroup.T]
      have h' : ((CuspForm.discriminant : ℍ → ℂ) ∣[(12 : ℤ)] ModularGroup.T) w =
          (CuspForm.discriminant : ℍ → ℂ) w := h
      simp only [ModularForm.SL_slash_apply, w, smul_inv_smul, hden, one_zpow, mul_one] at h'
      exact h'.symm
    rw [hE4_T, hD_T]
  have hj_S : (E₄ : ℍ → ℂ) (ModularGroup.S • omega) ^ 3 /
      (CuspForm.discriminant : ℍ → ℂ) (ModularGroup.S • omega) =
      (E₄ : ℍ → ℂ) omega ^ 3 / (CuspForm.discriminant : ℍ → ℂ) omega := by
    have hden : denom ModularGroup.S omega = (omega : ℂ) := by rw [denom_SL_eq]; simp [ModularGroup.S]
    have hw : (omega : ℂ) ≠ 0 := omega.ne_zero
    have hE4 : (E₄ : ℍ → ℂ) (ModularGroup.S • omega) = (omega : ℂ) ^ 4 * (E₄ : ℍ → ℂ) omega := by
      have h := congrFun (SlashInvariantFormClass.slash_action_eq E₄ _ ⟨ModularGroup.S, rfl⟩) omega
      have h' : ((E₄ : ℍ → ℂ) ∣[(4 : ℤ)] ModularGroup.S) omega = (E₄ : ℍ → ℂ) omega := h
      simp only [ModularForm.SL_slash_apply, hden, zpow_neg, show (4 : ℤ) = (4 : ℕ) from rfl,
        zpow_natCast] at h'
      rw [← h']; field_simp [hw]
    have hD : (CuspForm.discriminant : ℍ → ℂ) (ModularGroup.S • omega) =
        (omega : ℂ) ^ 12 * (CuspForm.discriminant : ℍ → ℂ) omega := by
      have h := congrFun (SlashInvariantFormClass.slash_action_eq CuspForm.discriminant _
        ⟨ModularGroup.S, rfl⟩) omega
      have h' : ((CuspForm.discriminant : ℍ → ℂ) ∣[(12 : ℤ)] ModularGroup.S) omega =
          (CuspForm.discriminant : ℍ → ℂ) omega := h
      simp only [ModularForm.SL_slash_apply, hden, zpow_neg, show (12 : ℤ) = (12 : ℕ) from rfl,
        zpow_natCast] at h'
      rw [← h']; field_simp [hw]
    have hD_ne : (CuspForm.discriminant : ℍ → ℂ) omega ≠ 0 := by
      simpa using ModularForm.discriminant_ne_zero omega
    rw [hE4, hD]; field_simp [hw, hD_ne]
  have hj_eq : (E₄ : ℍ → ℂ) (mul3 tauStar) ^ 3 / (CuspForm.discriminant : ℍ → ℂ) (mul3 tauStar) =
      (E₄ : ℍ → ℂ) tauStar ^ 3 / (CuspForm.discriminant : ℍ → ℂ) tauStar := by
    have h1 : starRingEnd ℂ ((E₄ : ℍ → ℂ) tauStar ^ 3 / (CuspForm.discriminant : ℍ → ℂ) tauStar) =
        (E₄ : ℍ → ℂ) omega ^ 3 / (CuspForm.discriminant : ℍ → ℂ) omega := by
      rw [map_div₀, map_pow, ← E4_negConj, ← delta_negConj, ← S_omega, hj_S]
    have h2 := congrArg (starRingEnd ℂ) h1
    simp only [RingHomCompTriple.comp_apply, RingHom.id_apply, hj_real] at h2
    exact h2.symm
  rw [j_mul3_eq_hMod tauStar h27 hE2s, j_eq_hMod tauStar h27 hE2s] at hj_eq
  have hh_ne : hMod tauStar ≠ 0 := hMod_ne_zero tauStar
  have hpoly : (hMod tauStar - 27) * (hMod tauStar ^ 2 - 10 * hMod tauStar + 729) *
      (hMod tauStar ^ 2 + 46 * hMod tauStar + 729) = 0 := by
    field_simp [hh_ne, h27] at hj_eq
    linear_combination hj_eq
  have hne27 : hMod tauStar - 27 ≠ 0 := by
    intro h0; have := congrArg Complex.im h0; simp at this; linarith [hre_im.2]
  have hne46 : hMod tauStar ^ 2 + 46 * hMod tauStar + 729 ≠ 0 := by
    intro h0
    have hsq : (hMod tauStar + 23) ^ 2 = -200 := by linear_combination h0
    have him := congrArg Complex.im hsq
    simp only [sq, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.neg_im,
      show ((23 : ℂ)).re = 23 by norm_num, show ((23 : ℂ)).im = 0 by norm_num,
      show ((200 : ℂ)).im = 0 by norm_num] at him
    nlinarith [hre_im.1, hre_im.2]
  have hquad : hMod tauStar ^ 2 - 10 * hMod tauStar + 729 = 0 := by
    rcases mul_eq_zero.mp hpoly with h12 | h3
    · exact (mul_eq_zero.mp h12).resolve_left hne27
    · exact absurd h3 hne46
  have hsq11 : (Real.sqrt 11 : ℂ) ^ 2 = 11 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hfac : (hMod tauStar - (5 - 8 * Complex.I * Real.sqrt 11)) *
      (hMod tauStar - (5 + 8 * Complex.I * Real.sqrt 11)) = 0 := by
    calc
      (hMod tauStar - (5 - 8 * Complex.I * Real.sqrt 11)) *
          (hMod tauStar - (5 + 8 * Complex.I * Real.sqrt 11))
        = (hMod tauStar ^ 2 - 10 * hMod tauStar + 729) - 704 - 64 * Complex.I ^ 2 * (Real.sqrt 11 : ℂ) ^ 2 := by
          ring
      _ = 0 := by rw [hquad, Complex.I_sq, hsq11]; norm_num
  rcases mul_eq_zero.mp hfac with hminus | hplus
  · linear_combination hminus
  · exfalso
    have him := congrArg Complex.im hplus
    simp only [Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.zero_im,
      show ((5 : ℂ)).im = 0 by norm_num, show ((8 : ℂ)).re = 8 by norm_num,
      show ((8 : ℂ)).im = 0 by norm_num] at him
    have hs11 : 0 < Real.sqrt 11 := Real.sqrt_pos.mpr (by norm_num)
    linarith [hre_im.2]

theorem j_omega :
    (E₄ : ℍ → ℂ) omega ^ 3 / (CuspForm.discriminant : ℍ → ℂ) omega = -32768 := by
  have hq_norm : ‖Function.Periodic.qParam (1 : ℝ) tauStar‖ < 315 / 10000 := by
    rw [qParam_tauStar_norm]; exact exp_neg_pi_sqrt11_div_3_lt
  have h27 : hMod tauStar + 27 ≠ 0 := by
    intro h0; have := congrArg Complex.re h0; simp at this; linarith [hMod_tauStar_re_pos_im_neg.1]
  have hE2s : E2star tauStar ≠ 0 := (E2star_re_pos_of_q_lt tauStar hq_norm).2
  change (E₄ : ℍ → ℂ) (mul3 tauStar) ^ 3 / (CuspForm.discriminant : ℍ → ℂ) (mul3 tauStar) = -32768
  rw [j_mul3_eq_hMod tauStar h27 hE2s, hMod_tauStar]
  have hh_ne : (5 - 8 * Complex.I * Real.sqrt 11 : ℂ) ≠ 0 := by
    intro h0; have := congrArg Complex.re h0; simp at this
  have hsq11 : (Real.sqrt 11 : ℂ) ^ 2 = 11 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  field_simp [hh_ne]
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, hI2]; ring
  have hI4 : Complex.I ^ 4 = 1 := by rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, hI2]; norm_num
  have hs11_3 : (Real.sqrt 11 : ℂ) ^ 3 = 11 * (Real.sqrt 11 : ℂ) := by rw [pow_succ, hsq11]
  have hs11_4 : (Real.sqrt 11 : ℂ) ^ 4 = 121 := by
    rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, hsq11]; norm_num
  ring_nf
  rw [hI2, hI3, hI4, hsq11, hs11_3, hs11_4]; ring

theorem hMod_tau0 : hMod tau0 = -((23 + 4 * Real.sqrt 33 : ℝ) : ℂ) := by
  have hq_norm := qParam_tau0_norm
  have hq_lt : ‖Function.Periodic.qParam (1 : ℝ) tau0‖ < 315 / 10000 := by
    rw [hq_norm]; exact exp_neg_pi_sqrt11_div_3_lt
  have hE2s : E2star tau0 ≠ 0 := (E2star_re_pos_of_q_lt tau0 hq_lt).2
  have hj3 : (E₄ : ℍ → ℂ) (mul3 tau0) ^ 3 / (CuspForm.discriminant : ℍ → ℂ) (mul3 tau0) = -32768 := by
    rw [mul3_tau0]
    have hE4_T : (E₄ : ℍ → ℂ) (ModularGroup.T • omega) = (E₄ : ℍ → ℂ) omega := by
      have h := congrFun (SlashInvariantFormClass.slash_action_eq E₄ _ ⟨ModularGroup.T, rfl⟩) omega
      have hden : denom ModularGroup.T omega = 1 := by rw [denom_SL_eq]; simp [ModularGroup.T]
      have h' : ((E₄ : ℍ → ℂ) ∣[(4 : ℤ)] ModularGroup.T) omega = (E₄ : ℍ → ℂ) omega := h
      simpa only [ModularForm.SL_slash_apply, hden, one_zpow, mul_one] using h'
    have hD_T : (CuspForm.discriminant : ℍ → ℂ) (ModularGroup.T • omega) =
        (CuspForm.discriminant : ℍ → ℂ) omega := by
      have h := congrFun (SlashInvariantFormClass.slash_action_eq CuspForm.discriminant _
        ⟨ModularGroup.T, rfl⟩) omega
      have hden : denom ModularGroup.T omega = 1 := by rw [denom_SL_eq]; simp [ModularGroup.T]
      have h' : ((CuspForm.discriminant : ℍ → ℂ) ∣[(12 : ℤ)] ModularGroup.T) omega =
          (CuspForm.discriminant : ℍ → ℂ) omega := h
      simpa only [ModularForm.SL_slash_apply, hden, one_zpow, mul_one] using h'
    rw [hE4_T, hD_T, j_omega]
  have h27 : hMod tau0 + 27 ≠ 0 := by
    intro h0
    have hh27 : hMod tau0 = -27 := by linear_combination h0
    have hrel := hMod_mul_E4_sub_E2star_sq tau0
    rw [hh27] at hrel
    have hE2s0 : E2star tau0 ^ 2 = 0 := by linear_combination -hrel / 216
    exact hE2s (eq_zero_of_pow_eq_zero hE2s0)
  rw [j_mul3_eq_hMod tau0 h27 hE2s] at hj3
  have hh_ne : hMod tau0 ≠ 0 := hMod_ne_zero tau0
  have hpoly : (hMod tau0 ^ 2 + 46 * hMod tau0 + 1) * (hMod tau0 ^ 2 - 10 * hMod tau0 + 729) = 0 := by
    field_simp [hh_ne] at hj3
    linear_combination hj3
  obtain ⟨r, hr_neg, hr_eq⟩ := hMod_half_real_neg tau0 (Real.sqrt 11 / 6)
    (by positivity [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 11)]) rfl
  have hP := hMod_prod_sub_one_lt_half tau0 hq_lt
  have hP_ge : (1 / 2 : ℝ) < ‖hMod tau0 * Function.Periodic.qParam (1 : ℝ) tau0‖ := by
    have h1 := norm_sub_norm_le (1 : ℂ) (hMod tau0 * Function.Periodic.qParam (1 : ℝ) tau0)
    rw [norm_one, norm_sub_rev] at h1
    linarith
  have hr_lt_neg1 : r < -1 := by
    rw [norm_mul, hr_eq, Complex.norm_real, Real.norm_of_nonpos hr_neg.le] at hP_ge
    have hq_pos : 0 < ‖Function.Periodic.qParam (1 : ℝ) tau0‖ := by
      rw [hq_norm]; exact Real.exp_pos _
    nlinarith
  rw [hr_eq] at hpoly ⊢
  have hpoly_r : (r ^ 2 + 46 * r + 1) * (r ^ 2 - 10 * r + 729) = 0 := by exact_mod_cast hpoly
  have hpos2 : 0 < r ^ 2 - 10 * r + 729 := by nlinarith [sq_nonneg (r - 5)]
  have hquad_r : r ^ 2 + 46 * r + 1 = 0 := (mul_eq_zero.mp hpoly_r).resolve_right hpos2.ne'
  have hsq33 : Real.sqrt 33 ^ 2 = 33 := Real.sq_sqrt (by norm_num)
  have hfac_r : (r + (23 + 4 * Real.sqrt 33)) * (r + (23 - 4 * Real.sqrt 33)) = 0 := by
    linear_combination hquad_r - 16 * hsq33
  have hs33_gt : (22 : ℝ) < 4 * Real.sqrt 33 := by
    have : (11 / 2 : ℝ) < Real.sqrt 33 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    linarith
  have hne_plus : r + (23 - 4 * Real.sqrt 33) ≠ 0 := by linarith
  have hr_val : r = -(23 + 4 * Real.sqrt 33) := by
    linear_combination (mul_eq_zero.mp hfac_r).resolve_right hne_plus
  rw [hr_val]; push_cast; ring

theorem xMod_tau0 :
    (hMod tau0 + 27) ^ 2 / hMod tau0 = ((32 * (91 * Real.sqrt 33 - 523) : ℝ) : ℂ) := by
  rw [hMod_tau0]
  have hs33 : (Real.sqrt 33 : ℂ) ^ 2 = 33 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hne : -((23 + 4 * Real.sqrt 33 : ℝ) : ℂ) ≠ 0 := by
    intro h0
    have := congrArg Complex.re h0
    simp only [Complex.neg_re, Complex.ofReal_re, Complex.zero_re] at this
    linarith [Real.sqrt_nonneg 33]
  rw [div_eq_iff hne]
  push_cast
  ring_nf
  rw [hs33]; ring

theorem hMod_tau0_ratio :
    (hMod tau0 - 27) / (hMod tau0 + 27) = (((91 + 27 * Real.sqrt 33) / 64 : ℝ) : ℂ) := by
  rw [hMod_tau0]
  have hs33 : (Real.sqrt 33 : ℂ) ^ 2 = 33 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hne : -((23 + 4 * Real.sqrt 33 : ℝ) : ℂ) + 27 ≠ 0 := by
    intro h0
    have := congrArg Complex.re h0
    simp only [Complex.add_re, Complex.neg_re, Complex.ofReal_re, Complex.zero_re,
      show ((27 : ℂ)).re = 27 by norm_num] at this
    have : (5 : ℝ) < Real.sqrt 33 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    linarith
  rw [div_eq_iff hne]
  push_cast
  ring_nf
  rw [hs33]; ring

/-! ### Section 2B: Non-holomorphic E2hat and Maass–Shimura derivative at tau0 -/

private noncomputable def E2hat (z : ℍ) : ℂ :=
  E2 z - 3 / (π * (z.im : ℂ))

private lemma E2hat_negConj (z : ℍ) : E2hat (negConj z) = starRingEnd ℂ (E2hat z) := by
  simp only [E2hat, E2_negConj, negConj_im, map_sub, map_div₀, map_ofNat, map_mul,
    Complex.conj_ofReal]

private lemma E2hat_T_smul (z : ℍ) : E2hat (ModularGroup.T • z) = E2hat z := by
  have hE2 : E2 (ModularGroup.T • z) = E2 z := by
    have h := congrFun (E2_slash_action ModularGroup.T) z
    have hden : denom ModularGroup.T z = 1 := by rw [denom_SL_eq]; simp [ModularGroup.T]
    simp only [ModularForm.SL_slash_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      D2_T, Pi.zero_apply, mul_zero, sub_zero, hden, one_zpow, mul_one] at h
    exact h
  have him : (ModularGroup.T • z).im = z.im := by rw [UpperHalfPlane.modular_T_smul]; simp
  simp only [E2hat, hE2, him]

private lemma E2hat_S_smul (z : ℍ) : E2hat (ModularGroup.S • z) = (z : ℂ) ^ 2 * E2hat z := by
  have hS := congrFun (E2_slash_action ModularGroup.S) z
  have hden : denom ModularGroup.S z = (z : ℂ) := by rw [denom_SL_eq]; simp [ModularGroup.S]
  have hz : (z : ℂ) ≠ 0 := z.ne_zero
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have him_ne : (z.im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr z.im_pos.ne'
  simp only [ModularForm.SL_slash_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    D2_S, hden, riemannZeta_two] at hS
  have hE2_S : E2 (ModularGroup.S • z) =
      (z : ℂ) ^ 2 * E2 z - 6 * Complex.I * (z : ℂ) / π := by
    have h1 : E2 (ModularGroup.S • z) * ((z : ℂ) ^ 2)⁻¹ =
        E2 z - 1 / (2 * ((π : ℂ) ^ 2 / 6)) * (2 * ↑π * Complex.I / (z : ℂ)) := by
      simpa [zpow_neg, zpow_two] using hS
    have h2 : E2 (ModularGroup.S • z) =
        (z : ℂ) ^ 2 * (E2 z - 1 / (2 * ((π : ℂ) ^ 2 / 6)) * (2 * ↑π * Complex.I / (z : ℂ))) := by
      rw [← h1]; field_simp [hz]
    rw [h2]; field_simp [hpi, hz]
  have him_S : ((ModularGroup.S • z).im : ℂ) = (z.im : ℂ) / ((z : ℂ) * starRingEnd ℂ (z : ℂ)) := by
    have hcoe : ((ModularGroup.S • z : ℍ) : ℂ) = -(z : ℂ)⁻¹ := by
      rw [UpperHalfPlane.modular_S_smul]; simp
    have him' : (ModularGroup.S • z).im = z.im / Complex.normSq (z : ℂ) := by
      rw [← UpperHalfPlane.coe_im, hcoe, Complex.neg_im, Complex.inv_im]
      simp [neg_div]
    rw [him', Complex.ofReal_div, Complex.mul_conj]
  have hconj_ne : starRingEnd ℂ (z : ℂ) ≠ 0 := (map_ne_zero (starRingEnd ℂ)).mpr hz
  have hsub_conj : (z : ℂ) - starRingEnd ℂ (z : ℂ) = 2 * Complex.I * (z.im : ℂ) := by
    rw [Complex.sub_conj, UpperHalfPlane.coe_im]; push_cast; ring
  simp only [E2hat, hE2_S, him_S]
  have hterm : 3 / ((π : ℂ) * ((z.im : ℂ) / ((z : ℂ) * starRingEnd ℂ (z : ℂ)))) =
      (z : ℂ) ^ 2 * (3 / ((π : ℂ) * (z.im : ℂ))) - 6 * Complex.I * (z : ℂ) / (π : ℂ) := by
    have hconj_eq : starRingEnd ℂ (z : ℂ) = (z : ℂ) - 2 * Complex.I * (z.im : ℂ) := by
      linear_combination -hsub_conj
    rw [hconj_eq]
    field_simp [hpi, hz, him_ne]
    ring
  rw [hterm]; ring

private lemma E2star_eq_E2hat (z : ℍ) : E2star z = (3 * E2hat (mul3 z) - E2hat z) / 2 := by
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have him : (z.im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr z.im_pos.ne'
  simp only [E2star, E2hat, mul3_im]
  push_cast
  field_simp [hpi, him]; ring

theorem E2hat_omega_sq :
    E2hat omega ^ 2 = (2 / 11 : ℂ) * (E₄ : ℍ → ℂ) omega := by
  have hreal_w : starRingEnd ℂ (E2hat omega) = E2hat omega := by
    rw [← E2hat_negConj, negConj_omega]
    have h := E2hat_T_smul (ModularGroup.T⁻¹ • omega)
    rw [smul_inv_smul] at h; exact h.symm
  have hS := E2hat_S_smul omega
  rw [S_omega, E2hat_negConj] at hS
  have hconj_S := congrArg (starRingEnd ℂ) hS
  simp only [RingHomCompTriple.comp_apply, RingHom.id_apply, map_mul,
    map_pow, hreal_w] at hconj_S
  have hE2s_eq : E2star tauStar = ((11 + Complex.I * Real.sqrt 11) / 4) * E2hat omega := by
    rw [E2star_eq_E2hat, show mul3 tauStar = omega from rfl, hconj_S]
    have hsq11 : (Real.sqrt 11 : ℂ) ^ 2 = 11 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have hcw : starRingEnd ℂ (omega : ℂ) = (1 - Complex.I * Real.sqrt 11) / 2 := by
      simp only [omega, mul3_coe, tauStar, map_mul, map_add, map_div₀, map_one, map_ofNat,
        Complex.conj_I, Complex.conj_ofReal]
      push_cast; ring
    rw [hcw]
    ring_nf
    rw [Complex.I_sq, hsq11]; ring
  have h27 : hMod tauStar + 27 ≠ 0 := by
    intro h0; have := congrArg Complex.re h0; simp at this; linarith [hMod_tauStar_re_pos_im_neg.1]
  have hE4 := E4_mul3_eq_E2star_sq_mul tauStar h27
  change (E₄ : ℍ → ℂ) omega = E2star tauStar ^ 2 * (hMod tauStar + 3) / (hMod tauStar + 27) at hE4
  rw [hE2s_eq, hMod_tauStar] at hE4
  have hden : (5 - 8 * Complex.I * Real.sqrt 11 + 27 : ℂ) ≠ 0 := by
    intro h0; have := congrArg Complex.re h0; simp at this; norm_num at this
  have hsq11 : (Real.sqrt 11 : ℂ) ^ 2 = 11 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, hI2]; ring
  have hs11_3 : (Real.sqrt 11 : ℂ) ^ 3 = 11 * (Real.sqrt 11 : ℂ) := by rw [pow_succ, hsq11]
  have hE4_mul : (E₄ : ℍ → ℂ) omega * (5 - 8 * Complex.I * ↑(Real.sqrt 11) + 27) =
      ((11 + Complex.I * ↑(Real.sqrt 11)) / 4 * E2hat omega) ^ 2 *
        (5 - 8 * Complex.I * ↑(Real.sqrt 11) + 3) := (eq_div_iff hden).mp hE4
  have hsimp : (E₄ : ℍ → ℂ) omega * (32 - 8 * Complex.I * Real.sqrt 11) =
      (11 / 2 : ℂ) * E2hat omega ^ 2 * (32 - 8 * Complex.I * Real.sqrt 11) := by
    calc
      (E₄ : ℍ → ℂ) omega * (32 - 8 * Complex.I * ↑(Real.sqrt 11))
        = (E₄ : ℍ → ℂ) omega * (5 - 8 * Complex.I * ↑(Real.sqrt 11) + 27) := by ring
      _ = ((11 + Complex.I * ↑(Real.sqrt 11)) / 4 * E2hat omega) ^ 2 *
            (5 - 8 * Complex.I * ↑(Real.sqrt 11) + 3) := hE4_mul
      _ = (11 / 2 : ℂ) * E2hat omega ^ 2 * (32 - 8 * Complex.I * ↑(Real.sqrt 11)) := by
            ring_nf
            rw [hI2, hI3, hsq11, hs11_3]
            ring
  have hden' : (32 - 8 * Complex.I * ↑(Real.sqrt 11) : ℂ) ≠ 0 := by
    convert hden using 1; ring
  have hE4_val : (E₄ : ℍ → ℂ) omega = (11 / 2 : ℂ) * E2hat omega ^ 2 :=
    mul_right_cancel₀ hden' hsimp
  linear_combination -(2 / 11 : ℂ) * hE4_val

theorem E2hat_mul3_tau0_div :
    E2hat (mul3 tau0) / E2star tau0 = (((11 + 3 * Real.sqrt 33) / 44 : ℝ) : ℂ) := by
  have hq_lt : ‖Function.Periodic.qParam (1 : ℝ) tau0‖ < 315 / 10000 := by
    rw [qParam_tau0_norm]; exact exp_neg_pi_sqrt11_div_3_lt
  have hE2s_pos := E2star_re_pos_of_q_lt tau0 hq_lt
  have hE2s_ne : E2star tau0 ≠ 0 := hE2s_pos.2
  have hE2hat_eq : E2hat (mul3 tau0) = E2hat omega := by
    rw [mul3_tau0, E2hat_T_smul]
  have hE4_eq : (E₄ : ℍ → ℂ) (mul3 tau0) = (E₄ : ℍ → ℂ) omega := by
    rw [mul3_tau0]
    have h := congrFun (SlashInvariantFormClass.slash_action_eq E₄ _ ⟨ModularGroup.T, rfl⟩) omega
    have hden : denom ModularGroup.T omega = 1 := by rw [denom_SL_eq]; simp [ModularGroup.T]
    have h' : ((E₄ : ℍ → ℂ) ∣[(4 : ℤ)] ModularGroup.T) omega = (E₄ : ℍ → ℂ) omega := h
    simpa only [ModularForm.SL_slash_apply, hden, one_zpow, mul_one] using h'
  have h27 : hMod tau0 + 27 ≠ 0 := by
    rw [hMod_tau0]
    intro h0; have := congrArg Complex.re h0
    simp only [Complex.add_re, Complex.neg_re, Complex.ofReal_re, Complex.zero_re,
      show ((27 : ℂ)).re = 27 by norm_num] at this
    have : (5 : ℝ) < Real.sqrt 33 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    linarith
  have hsq_eq : (E2hat (mul3 tau0) / E2star tau0) ^ 2 =
      ((((11 + 3 * Real.sqrt 33) / 44 : ℝ) : ℂ)) ^ 2 := by
    rw [div_pow, hE2hat_eq, E2hat_omega_sq, ← hE4_eq, E4_mul3_eq_E2star_sq_mul tau0 h27, hMod_tau0]
    have hs33 : (Real.sqrt 33 : ℂ) ^ 2 = 33 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have hs33_3 : (Real.sqrt 33 : ℂ) ^ 3 = 33 * (Real.sqrt 33 : ℂ) := by rw [pow_succ, hs33]
    have hden : -((23 + 4 * Real.sqrt 33 : ℝ) : ℂ) + 27 ≠ 0 := by
      rw [← hMod_tau0]; exact h27
    have hE2s2 : E2star tau0 ^ 2 ≠ 0 := pow_ne_zero 2 hE2s_ne
    have hmul : (2 / 11 : ℂ) * (E2star tau0 ^ 2 * (-((23 + 4 * Real.sqrt 33 : ℝ) : ℂ) + 3) /
        (-((23 + 4 * Real.sqrt 33 : ℝ) : ℂ) + 27)) / E2star tau0 ^ 2 =
        (2 / 11 : ℂ) * (-((23 + 4 * Real.sqrt 33 : ℝ) : ℂ) + 3) /
        (-((23 + 4 * Real.sqrt 33 : ℝ) : ℂ) + 27) := by
      field_simp [hE2s2, hden]
    rw [hmul, div_eq_iff hden]
    push_cast
    ring_nf
    rw [hs33, hs33_3]; ring
  have hE2hat_re_pos : 0 < (E2hat (mul3 tau0)).re := by
    have hq3 : ‖Function.Periodic.qParam (1 : ℝ) (mul3 tau0)‖ ≤ (315 / 10000 : ℝ) ^ 3 := by
      have hq_pow : Function.Periodic.qParam (1 : ℝ) (mul3 tau0) =
          Function.Periodic.qParam (1 : ℝ) tau0 ^ 3 := by
        simp only [Function.Periodic.qParam, ofReal_one, div_one, mul3_coe, ← Complex.exp_nat_mul]
        congr 1; ring
      rw [hq_pow, norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hq_lt.le 3
    have hE2_bd := norm_E2_sub_one_le (mul3 tau0) (by positivity) (by norm_num) hq3
    have hE2_re : (99 / 100 : ℝ) < (E2 (mul3 tau0)).re := by
      have h1 : (1 - E2 (mul3 tau0)).re ≤ ‖E2 (mul3 tau0) - 1‖ := by
        rw [← norm_neg, neg_sub]; exact Complex.re_le_norm _
      simp only [Complex.sub_re, Complex.one_re] at h1
      have hnum : 24 * ((315 / 10000 : ℝ) ^ 3 + (9 / 8 : ℝ) * ((2 * (315 / 10000 : ℝ) ^ 3) ^ 2 /
          (1 - 2 * (315 / 10000 : ℝ) ^ 3))) < 1 / 100 := by norm_num
      linarith
    have him3 : (mul3 tau0).im = Real.sqrt 11 / 2 := by
      rw [mul3_im, tau0_im]; ring
    have hpi3 : (3 : ℝ) < π := Real.pi_gt_three
    have hs11 : (3 : ℝ) < Real.sqrt 11 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    have hcorr : 3 / (π * (Real.sqrt 11 / 2)) < 9 / 10 := by
      rw [div_lt_iff₀ (by positivity [Real.pi_pos])]
      nlinarith
    have hre : (E2hat (mul3 tau0)).re = (E2 (mul3 tau0)).re - 3 / (π * (Real.sqrt 11 / 2)) := by
      simp only [E2hat, him3]
      rw [Complex.sub_re, show (3 : ℂ) / ((π : ℂ) * ((Real.sqrt 11 / 2 : ℝ) : ℂ)) =
        ((3 / (π * (Real.sqrt 11 / 2)) : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_re]
    linarith
  have hreal_E2hat3 : starRingEnd ℂ (E2hat (mul3 tau0)) = E2hat (mul3 tau0) := by
    rw [hE2hat_eq, ← E2hat_negConj, negConj_omega]
    have h := E2hat_T_smul (ModularGroup.T⁻¹ • omega)
    rw [smul_inv_smul] at h; exact h.symm
  have hreal_E2s : starRingEnd ℂ (E2star tau0) = E2star tau0 := by
    have hnc : negConj tau0 = ModularGroup.T⁻¹ • tau0 := by
      ext
      have h := congrArg (fun w : ℍ => (w : ℂ)) (UpperHalfPlane.modular_T_smul (ModularGroup.T⁻¹ • tau0))
      rw [smul_inv_smul] at h
      simp only [UpperHalfPlane.coe_vadd, Complex.ofReal_one] at h
      have hTinv : ((ModularGroup.T⁻¹ • tau0 : ℍ) : ℂ) = (tau0 : ℂ) - 1 := by linear_combination -h
      rw [hTinv]
      simp [negConj, tau0, map_ofNat]; ring
    have hT : E2star (ModularGroup.T⁻¹ • tau0) = E2star tau0 := E2star_T_inv_smul tau0
    have h1 : E2star (negConj tau0) = starRingEnd ℂ (E2star tau0) := by
      have hm : mul3 (negConj tau0) = negConj (mul3 tau0) := by ext; simp [mul3, negConj, map_ofNat]
      simp only [E2star, hm, E2_negConj, map_div₀, map_sub, map_mul, map_ofNat]
    rw [← h1, hnc, hT]
  have hr_div : ((E2hat (mul3 tau0)).re / (E2star tau0).re : ℂ) = E2hat (mul3 tau0) / E2star tau0 := by
    rw [← Complex.conj_eq_iff_re.mp hreal_E2hat3, ← Complex.conj_eq_iff_re.mp hreal_E2s]
    simp only [Complex.ofReal_re]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq_eq with hpos | hneg
  · exact hpos
  · exfalso
    rw [← hr_div] at hneg
    have hre_neg : (E2hat (mul3 tau0)).re / (E2star tau0).re = -((11 + 3 * Real.sqrt 33) / 44) := by
      have := congrArg Complex.re hneg
      simpa using this
    have hpos_l : 0 < (E2hat (mul3 tau0)).re / (E2star tau0).re :=
      div_pos hE2hat_re_pos hE2s_pos.1
    have hpos_r : 0 < (11 + 3 * Real.sqrt 33) / 44 := by positivity [Real.sqrt_nonneg 33]
    linarith

theorem E2hat_tau0_div :
    E2hat tau0 / E2star tau0 = (((-55 + 9 * Real.sqrt 33) / 44 : ℝ) : ℂ) := by
  have h1 := E2star_eq_E2hat tau0
  have h2 := E2hat_mul3_tau0_div
  have hq_lt : ‖Function.Periodic.qParam (1 : ℝ) tau0‖ < 315 / 10000 := by
    rw [qParam_tau0_norm]; exact exp_neg_pi_sqrt11_div_3_lt
  have hE2s_ne : E2star tau0 ≠ 0 := (E2star_re_pos_of_q_lt tau0 hq_lt).2
  field_simp [hE2s_ne] at h2 ⊢
  push_cast at h2 ⊢
  linear_combination 3 * h2 + 2 * h1

theorem DE2star_tau0_comb :
    (D_op E2star tau0 + E2star tau0 / (-2 * π * (Real.sqrt 11 / 6))) / E2star tau0 ^ 2 =
      (((-363 - 75 * Real.sqrt 33) / 704 : ℝ) : ℂ) := by
  have hD_E2s : D_op E2star tau0 =
      (9 * (E2 (mul3 tau0) ^ 2 - (E₄ : ℍ → ℂ) (mul3 tau0)) -
        (E2 tau0 ^ 2 - (E₄ : ℍ → ℂ) tau0)) / 24 := by
    have hD1 := ramanujan_D_E2 tau0
    have hD3 := ramanujan_D_E2 (mul3 tau0)
    have hD_comp : D_op (fun w : ℍ => E2 (mul3 w)) tau0 = 3 * D_op E2 (mul3 tau0) := by
      have hdiff : DifferentiableAt ℂ (E2 ∘ ofComplex) (mul3 tau0 : ℂ) :=
        (UpperHalfPlane.mdifferentiable_iff.mp E2_mdifferentiable).differentiableAt
          (isOpen_upperHalfPlaneSet.mem_nhds (mul3 tau0).im_pos)
      have hlin : HasDerivAt (fun w : ℂ => (3 : ℂ) * w) 3 (tau0 : ℂ) := by
        simpa using (hasDerivAt_id (tau0 : ℂ)).const_mul (3 : ℂ)
      have hcomp : ((fun w : ℍ => E2 (mul3 w)) ∘ ofComplex) =ᶠ[𝓝 (tau0 : ℂ)]
          ((E2 ∘ ofComplex) ∘ fun w : ℂ => (3 : ℂ) * w) := by
        filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds tau0.im_pos] with w hw
        have hw3 : 0 < ((3 : ℂ) * w).im := by simp [hw]
        simp [Function.comp_apply, ofComplex_apply_of_im_pos hw,
          ofComplex_apply_of_im_pos hw3, mul3]
      have hd := (hdiff.hasDerivAt.comp (tau0 : ℂ) hlin).deriv
      rw [D_op, normalizedDerivOfComplex, hcomp.deriv_eq, hd, D_op, normalizedDerivOfComplex]
      simp only [mul3_coe]; ring
    have hlin_D : D_op E2star tau0 =
        (3 * D_op (fun w : ℍ => E2 (mul3 w)) tau0 - D_op E2 tau0) / 2 := by
      have h1 := congrFun (normalizedDerivOfComplex_smul (2 : ℂ)⁻¹
        ((3 : ℂ) • (fun w : ℍ => E2 (mul3 w)) - E2)
        (((mdiff_comp_mul3 E2_mdifferentiable).const_smul (3 : ℂ)).sub E2_mdifferentiable)) tau0
      have h2 := congrFun (normalizedDerivOfComplex_sub ((3 : ℂ) • (fun w : ℍ => E2 (mul3 w))) E2
        ((mdiff_comp_mul3 E2_mdifferentiable).const_smul (3 : ℂ)) E2_mdifferentiable) tau0
      have h3 := congrFun (normalizedDerivOfComplex_smul (3 : ℂ) (fun w : ℍ => E2 (mul3 w))
        (mdiff_comp_mul3 E2_mdifferentiable)) tau0
      have hE2s_fn : E2star = (2 : ℂ)⁻¹ • ((3 : ℂ) • (fun w : ℍ => E2 (mul3 w)) - E2) := by
        ext w; simp [E2star, div_eq_mul_inv, mul_comm]
      rw [D_op, hE2s_fn, h1]
      simp only [Pi.smul_apply, smul_eq_mul, Pi.sub_apply] at h2 h3 ⊢
      rw [h2, h3]; simp only [D_op]; ring
    rw [hlin_D, hD_comp, hD1, hD3]; ring
  have him0 := tau0_im
  have hL0 : (-2 * π * (Real.sqrt 11 / 6) : ℂ) ≠ 0 := by
    have hs11 : Real.sqrt 11 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    simp [Real.pi_ne_zero, hs11]
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hs11_ne : (Real.sqrt 11 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hE2_1 : E2 tau0 = E2hat tau0 - 6 / (-2 * π * (Real.sqrt 11 / 6)) := by
    simp only [E2hat, him0]; push_cast; field_simp [hpi, hs11_ne]; ring
  have hE2_3 : E2 (mul3 tau0) = E2hat (mul3 tau0) - 2 / (-2 * π * (Real.sqrt 11 / 6)) := by
    simp only [E2hat, mul3_im, him0]; push_cast; field_simp [hpi, hs11_ne]; ring
  have hq_lt : ‖Function.Periodic.qParam (1 : ℝ) tau0‖ < 315 / 10000 := by
    rw [qParam_tau0_norm]; exact exp_neg_pi_sqrt11_div_3_lt
  have hE2s_ne : E2star tau0 ≠ 0 := (E2star_re_pos_of_q_lt tau0 hq_lt).2
  have h27 : hMod tau0 + 27 ≠ 0 := by
    rw [hMod_tau0]
    intro h0; have := congrArg Complex.re h0
    simp only [Complex.add_re, Complex.neg_re, Complex.ofReal_re, Complex.zero_re,
      show ((27 : ℂ)).re = 27 by norm_num] at this
    have : (5 : ℝ) < Real.sqrt 33 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    linarith
  have hMS : D_op E2star tau0 + E2star tau0 / (-2 * π * (Real.sqrt 11 / 6)) =
      (9 * E2hat (mul3 tau0) ^ 2 - E2hat tau0 ^ 2 -
        9 * (E₄ : ℍ → ℂ) (mul3 tau0) + (E₄ : ℍ → ℂ) tau0) / 24 := by
    rw [hD_E2s, hE2_1, hE2_3, E2star_eq_E2hat]
    field_simp [hL0]; ring
  rw [hMS, E4_eq_E2star_sq_mul tau0 h27, E4_mul3_eq_E2star_sq_mul tau0 h27]
  have he1' : E2hat tau0 = (((-55 + 9 * Real.sqrt 33) / 44 : ℝ) : ℂ) * E2star tau0 := by
    rw [← E2hat_tau0_div]; field_simp [hE2s_ne]
  have he3' : E2hat (mul3 tau0) = (((11 + 3 * Real.sqrt 33) / 44 : ℝ) : ℂ) * E2star tau0 := by
    rw [← E2hat_mul3_tau0_div]; field_simp [hE2s_ne]
  rw [he1', he3', hMod_tau0]
  have hden : -((23 + 4 * Real.sqrt 33 : ℝ) : ℂ) + 27 ≠ 0 := by
    rw [← hMod_tau0]; exact h27
  have hE2s2 : E2star tau0 ^ 2 ≠ 0 := pow_ne_zero 2 hE2s_ne
  have hs33 : (Real.sqrt 33 : ℂ) ^ 2 = 33 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  set a : ℂ := (((11 + 3 * Real.sqrt 33) / 44 : ℝ) : ℂ)
  set b : ℂ := (((-55 + 9 * Real.sqrt 33) / 44 : ℝ) : ℂ)
  set h0 : ℂ := -((23 + 4 * Real.sqrt 33 : ℝ) : ℂ)
  have hd : h0 + 27 ≠ 0 := hden
  have hcancel : (9 * (a * E2star tau0) ^ 2 - (b * E2star tau0) ^ 2 -
      9 * (E2star tau0 ^ 2 * (h0 + 3) / (h0 + 27)) +
      E2star tau0 ^ 2 * (h0 + 243) / (h0 + 27)) / 24 / E2star tau0 ^ 2 =
      ((9 * a ^ 2 - b ^ 2) * (h0 + 27) - 9 * (h0 + 3) + (h0 + 243)) / (24 * (h0 + 27)) := by
    field_simp [hE2s2, hd]
  rw [hcancel, div_eq_iff (mul_ne_zero (by norm_num : (24 : ℂ) ≠ 0) hd)]
  simp only [a, b, h0]
  push_cast
  ring_nf
  rw [hs33]; ring

/-! ### Section 3: Hypergeometric Power Series, ODE Bridge, and Evaluation at τ₀ -/

private noncomputable def t1Val : ℝ := Real.sqrt 3 / 6
private noncomputable def t0Val : ℝ := Real.sqrt 11 / 6

private lemma t1Val_pos : 0 < t1Val := by
  unfold t1Val; positivity [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)]

private lemma t0Val_pos : 0 < t0Val := by
  unfold t0Val; positivity [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 11)]

private lemma t1Val_lt_t0Val : t1Val < t0Val := by
  unfold t1Val t0Val
  have : Real.sqrt 3 < Real.sqrt 11 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

private noncomputable def tauLine3 (t : ℝ) (ht : 0 < t) : ℍ :=
  ⟨1 / 2 + Complex.I * (t : ℂ), by simp [ht]⟩

private lemma tauLine3_t1 : tauLine3 t1Val t1Val_pos = tau1 := by
  ext; simp [tauLine3, tau1, t1Val]

private lemma tauLine3_t0 : tauLine3 t0Val t0Val_pos = tau0 := by
  ext; simp [tauLine3, tau0, t0Val]

/-! #### Section 3A: Power series `ySer m x`, derivatives, and 3rd-order ODE -/

noncomputable def cCoeff (k : ℕ) : ℝ :=
  if k = 0 then 0 else
    1 / ((k : ℝ) ^ 3 * (Nat.choose (2 * k) k : ℝ) ^ 2 * (Nat.choose (3 * k) k : ℝ))

private lemma choose_two_mul_succ (k : ℕ) :
    (k + 1) * Nat.choose (2 * (k + 1)) (k + 1) = 2 * (2 * k + 1) * Nat.choose (2 * k) k := by
  have h1 := Nat.choose_mul_factorial_mul_factorial (show k ≤ 2 * k by omega)
  have h2 := Nat.choose_mul_factorial_mul_factorial (show k + 1 ≤ 2 * (k + 1) by omega)
  have hsub1 : 2 * k - k = k := by omega
  have hsub2 : 2 * (k + 1) - (k + 1) = k + 1 := by omega
  rw [hsub1] at h1; rw [hsub2] at h2
  have hfac : (2 * (k + 1)).factorial = (2 * k + 2) * ((2 * k + 1) * (2 * k).factorial) := by
    have : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    rw [this, Nat.factorial_succ, Nat.factorial_succ]
  have hfk : (k + 1).factorial = (k + 1) * k.factorial := Nat.factorial_succ k
  have hmul : (k + 1) * Nat.choose (2 * (k + 1)) (k + 1) * ((k + 1) * k.factorial * k.factorial) =
      2 * (2 * k + 1) * Nat.choose (2 * k) k * ((k + 1) * k.factorial * k.factorial) := by
    have hL : (k + 1) * Nat.choose (2 * (k + 1)) (k + 1) * ((k + 1) * k.factorial * k.factorial) =
        Nat.choose (2 * (k + 1)) (k + 1) * (k + 1).factorial * (k + 1).factorial := by
      rw [hfk]; ring
    rw [hL, h2, hfac]
    have hR : 2 * (2 * k + 1) * Nat.choose (2 * k) k * ((k + 1) * k.factorial * k.factorial) =
        (2 * k + 2) * ((2 * k + 1) * (Nat.choose (2 * k) k * k.factorial * k.factorial)) := by ring
    rw [hR, h1]
  have hpos : 0 < (k + 1) * k.factorial * k.factorial := by
    positivity [Nat.factorial_pos k]
  exact Nat.eq_of_mul_eq_mul_right hpos hmul

private lemma choose_three_mul_succ (k : ℕ) :
    2 * (k + 1) * (2 * k + 1) * Nat.choose (3 * (k + 1)) (k + 1) =
      3 * (3 * k + 2) * (3 * k + 1) * Nat.choose (3 * k) k := by
  have h1 := Nat.choose_mul_factorial_mul_factorial (show k ≤ 3 * k by omega)
  have h2 := Nat.choose_mul_factorial_mul_factorial (show k + 1 ≤ 3 * (k + 1) by omega)
  have hsub1 : 3 * k - k = 2 * k := by omega
  have hsub2 : 3 * (k + 1) - (k + 1) = 2 * k + 2 := by omega
  rw [hsub1] at h1; rw [hsub2] at h2
  have hfac3 : (3 * (k + 1)).factorial = (3 * k + 3) * ((3 * k + 2) * ((3 * k + 1) * (3 * k).factorial)) := by
    have : 3 * (k + 1) = ((3 * k + 1) + 1) + 1 := by omega
    rw [this, Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ]
  have hfac2 : (2 * k + 2).factorial = (2 * k + 2) * ((2 * k + 1) * (2 * k).factorial) := by
    rw [Nat.factorial_succ, Nat.factorial_succ]
  have hfk : (k + 1).factorial = (k + 1) * k.factorial := Nat.factorial_succ k
  have hmul : 2 * (k + 1) * (2 * k + 1) * Nat.choose (3 * (k + 1)) (k + 1) *
        ((k + 1) * k.factorial * (2 * k).factorial) =
      3 * (3 * k + 2) * (3 * k + 1) * Nat.choose (3 * k) k *
        ((k + 1) * k.factorial * (2 * k).factorial) := by
    have hL : 2 * (k + 1) * (2 * k + 1) * Nat.choose (3 * (k + 1)) (k + 1) *
          ((k + 1) * k.factorial * (2 * k).factorial) =
        Nat.choose (3 * (k + 1)) (k + 1) * (k + 1).factorial * (2 * k + 2).factorial := by
      rw [hfk, hfac2]; ring
    rw [hL, h2, hfac3]
    have hR : 3 * (3 * k + 2) * (3 * k + 1) * Nat.choose (3 * k) k *
          ((k + 1) * k.factorial * (2 * k).factorial) =
        (3 * k + 3) * ((3 * k + 2) * ((3 * k + 1) * (Nat.choose (3 * k) k * k.factorial * (2 * k).factorial))) := by
      ring
    rw [hR, h1]
  have hpos : 0 < (k + 1) * k.factorial * (2 * k).factorial := by
    positivity [Nat.factorial_pos k, Nat.factorial_pos (2 * k)]
  exact Nat.eq_of_mul_eq_mul_right hpos hmul

private lemma cCoeff_recurrence (k : ℕ) (hk : 1 ≤ k) :
    cCoeff (k + 1) * (108 * ((k : ℝ) ^ 3 + (3 / 2 : ℝ) * (k : ℝ) ^ 2 + (13 / 18 : ℝ) * (k : ℝ) + 1 / 9)) =
      cCoeff k * (k : ℝ) ^ 3 := by
  have hk0 : k ≠ 0 := by omega
  have h2 : ((k + 1 : ℝ)) * (Nat.choose (2 * (k + 1)) (k + 1) : ℝ) =
      2 * (2 * (k : ℝ) + 1) * (Nat.choose (2 * k) k : ℝ) := by
    exact_mod_cast choose_two_mul_succ k
  have h3 : 2 * ((k + 1 : ℝ)) * (2 * (k : ℝ) + 1) * (Nat.choose (3 * (k + 1)) (k + 1) : ℝ) =
      3 * (3 * (k : ℝ) + 2) * (3 * (k : ℝ) + 1) * (Nat.choose (3 * k) k : ℝ) := by
    exact_mod_cast choose_three_mul_succ k
  have hc2_pos : (0 : ℝ) < (Nat.choose (2 * k) k : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hc3_pos : (0 : ℝ) < (Nat.choose (3 * k) k : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hc2s_pos : (0 : ℝ) < (Nat.choose (2 * (k + 1)) (k + 1) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hc3s_pos : (0 : ℝ) < (Nat.choose (3 * (k + 1)) (k + 1) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hks_pos : (0 : ℝ) < (k : ℝ) + 1 := by linarith
  have h2k1_pos : (0 : ℝ) < 2 * (k : ℝ) + 1 := by linarith
  have hc2s : (Nat.choose (2 * (k + 1)) (k + 1) : ℝ) =
      2 * (2 * (k : ℝ) + 1) * (Nat.choose (2 * k) k : ℝ) / ((k : ℝ) + 1) := by
    field_simp [hks_pos.ne']; linarith
  have hc3s : (Nat.choose (3 * (k + 1)) (k + 1) : ℝ) =
      3 * (3 * (k : ℝ) + 2) * (3 * (k : ℝ) + 1) * (Nat.choose (3 * k) k : ℝ) /
        (2 * ((k : ℝ) + 1) * (2 * (k : ℝ) + 1)) := by
    field_simp [hks_pos.ne', h2k1_pos.ne']; linarith
  unfold cCoeff
  rw [if_neg (Nat.succ_ne_zero k), if_neg hk0, hc2s, hc3s]
  push_cast
  field_simp [hk_pos.ne', hks_pos.ne', h2k1_pos.ne', hc2_pos.ne', hc3_pos.ne']
  ring

private lemma cCoeff_one : cCoeff 1 = 1 / 12 := by
  unfold cCoeff; norm_num [Nat.choose]

private lemma cCoeff_bound (k : ℕ) : 0 ≤ cCoeff k ∧ cCoeff k ≤ 9 * (108 : ℝ)⁻¹ ^ k := by
  induction k with
  | zero => unfold cCoeff; norm_num
  | succ k ih =>
    by_cases hk : k = 0
    · subst hk; rw [cCoeff_one]; norm_num
    · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk
      have hrec := cCoeff_recurrence k hk1
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
      have hpoly : 108 * (k : ℝ) ^ 3 ≤
          108 * ((k : ℝ) ^ 3 + (3 / 2 : ℝ) * (k : ℝ) ^ 2 + (13 / 18 : ℝ) * (k : ℝ) + 1 / 9) := by
        nlinarith [sq_nonneg (k : ℝ)]
      have hpoly_pos : 0 < 108 * ((k : ℝ) ^ 3 + (3 / 2 : ℝ) * (k : ℝ) ^ 2 + (13 / 18 : ℝ) * (k : ℝ) + 1 / 9) := by
        nlinarith [pow_pos hk_pos 3]
      have hnonneg : 0 ≤ cCoeff (k + 1) := by
        unfold cCoeff; rw [if_neg (Nat.succ_ne_zero k)]; positivity
      refine ⟨hnonneg, ?_⟩
      have hle1 : cCoeff (k + 1) * (108 * (k : ℝ) ^ 3) ≤ cCoeff k * (k : ℝ) ^ 3 := by
        calc cCoeff (k + 1) * (108 * (k : ℝ) ^ 3)
            ≤ cCoeff (k + 1) * (108 * ((k : ℝ) ^ 3 + (3 / 2 : ℝ) * (k : ℝ) ^ 2 +
                (13 / 18 : ℝ) * (k : ℝ) + 1 / 9)) := mul_le_mul_of_nonneg_left hpoly hnonneg
          _ = cCoeff k * (k : ℝ) ^ 3 := hrec
      have hle2 : cCoeff (k + 1) * 108 ≤ cCoeff k := by
        have hk3 : 0 < (k : ℝ) ^ 3 := pow_pos hk_pos 3
        nlinarith
      rw [pow_succ']
      linarith [ih.2]

noncomputable def ySer (m : ℕ) (x : ℝ) : ℝ :=
  ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ m * cCoeff (k + 1) * x ^ (k + 1)

private lemma summable_pow_mul_geom (m : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun k : ℕ => ((k + 1 : ℕ) : ℝ) ^ m * r ^ k) := by
  have h1 : Tendsto (fun k : ℕ => ((k : ℝ) ^ m * r ^ k)) atTop (𝓝 0) := by
    have := tendsto_pow_const_mul_const_pow_of_abs_lt_one m (by rwa [abs_of_nonneg hr0])
    exact this
  have hgeom : Summable (fun k : ℕ => ((r + 1) / 2) ^ k) :=
    summable_geometric_of_lt_one (by linarith) (by linarith)
  have hratio : r / ((r + 1) / 2) < 1 := by
    rw [div_lt_one (by linarith)]; linarith
  have hratio0 : 0 ≤ r / ((r + 1) / 2) := div_nonneg hr0 (by linarith)
  have htend : Tendsto (fun k : ℕ => ((k + 1 : ℕ) : ℝ) ^ m * (r / ((r + 1) / 2)) ^ k) atTop (𝓝 0) := by
    have h0 := tendsto_pow_const_mul_const_pow_of_abs_lt_one m (by rwa [abs_of_nonneg hratio0])
    have hshift : Tendsto (fun k : ℕ => ((k + 1 : ℕ) : ℝ) ^ m * (r / ((r + 1) / 2)) ^ (k + 1)) atTop (𝓝 0) :=
      h0.comp (tendsto_add_atTop_nat 1)
    by_cases hr' : r = 0
    · subst hr'
      refine tendsto_atTop_of_eventually_const (i₀ := 1) fun k hk => ?_
      have hk0 : k ≠ 0 := by omega
      simp [zero_pow hk0]
    · have hrp : 0 < r / ((r + 1) / 2) := div_pos (lt_of_le_of_ne hr0 (Ne.symm hr')) (by linarith)
      have hdiv := hshift.div_const (r / ((r + 1) / 2))
      rw [zero_div] at hdiv
      refine hdiv.congr fun k => ?_
      rw [pow_succ, ← mul_assoc, mul_div_cancel_right₀ _ hrp.ne']
  have hev : ∀ᶠ k : ℕ in atTop, ((k + 1 : ℕ) : ℝ) ^ m * (r / ((r + 1) / 2)) ^ k ≤ 1 :=
    (htend.eventually (gt_mem_nhds one_pos)).mono fun _ hk => hk.le
  refine Summable.of_norm_bounded_eventually_nat hgeom ?_
  filter_upwards [hev] with k hk
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hden : 0 < ((r + 1) / 2) ^ k := pow_pos (by linarith) k
  have hrew : ((k + 1 : ℕ) : ℝ) ^ m * r ^ k =
      (((k + 1 : ℕ) : ℝ) ^ m * (r / ((r + 1) / 2)) ^ k) * ((r + 1) / 2) ^ k := by
    rw [div_pow, mul_assoc, div_mul_cancel₀ _ hden.ne']
  rw [hrew]
  exact mul_le_of_le_one_left hden.le hk

private lemma summable_ySer_term (m : ℕ) {x : ℝ} (hx : |x| < 108) :
    Summable (fun k : ℕ => ((k + 1 : ℕ) : ℝ) ^ m * cCoeff (k + 1) * x ^ (k + 1)) := by
  have hr0 : 0 ≤ |x| / 108 := div_nonneg (abs_nonneg x) (by norm_num)
  have hr1 : |x| / 108 < 1 := by rw [div_lt_one (by norm_num)]; exact hx
  have hs := (summable_pow_mul_geom m hr0 hr1).mul_left (9 * (|x| / 108))
  refine Summable.of_norm_bounded hs fun k => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_pow,
    abs_of_nonneg (Nat.cast_nonneg (k + 1)),
    abs_of_nonneg (cCoeff_bound (k + 1)).1]
  have hcb := (cCoeff_bound (k + 1)).2
  have h1 : ((k + 1 : ℕ) : ℝ) ^ m * cCoeff (k + 1) * |x| ^ (k + 1) ≤
      ((k + 1 : ℕ) : ℝ) ^ m * (9 * (108 : ℝ)⁻¹ ^ (k + 1)) * |x| ^ (k + 1) := by
    gcongr
  refine h1.trans_eq ?_
  rw [pow_succ', pow_succ', div_eq_mul_inv |x| 108, mul_pow]
  ring

private lemma summable_ySer_deriv_bound (m : ℕ) {R : ℝ} (hR0 : 0 ≤ R) (hR1 : R < 108) :
    Summable (fun k : ℕ => 9 / 108 * (((k + 1 : ℕ) : ℝ) ^ (m + 1) * (R / 108) ^ k)) :=
  (summable_pow_mul_geom (m + 1) (div_nonneg hR0 (by norm_num))
    (by rw [div_lt_one (by norm_num)]; exact hR1)).mul_left (9 / 108)

private lemma hasDerivAt_ySer (m : ℕ) {x : ℝ} (hx : |x| < 108) (hx0 : x ≠ 0) :
    HasDerivAt (ySer m) (ySer (m + 1) x / x) x := by
  set R : ℝ := (|x| + 108) / 2
  have hR0 : 0 ≤ R := by simp only [R]; linarith [abs_nonneg x]
  have hR1 : R < 108 := by simp only [R]; linarith
  have hxR : |x| < R := by simp only [R]; linarith
  have hmem : x ∈ Set.Ioo (-R) R := abs_lt.mp hxR
  let f : ℕ → ℝ → ℝ := fun k y => ((k + 1 : ℕ) : ℝ) ^ m * cCoeff (k + 1) * y ^ (k + 1)
  let f' : ℕ → ℝ → ℝ := fun k y => ((k + 1 : ℕ) : ℝ) ^ (m + 1) * cCoeff (k + 1) * y ^ k
  have hderiv : ∀ k : ℕ, ∀ y ∈ Set.Ioo (-R) R, HasDerivAt (f k) (f' k y) y := by
    intro k y _
    have hpow : HasDerivAt (fun z : ℝ => z ^ (k + 1)) (((k + 1 : ℕ) : ℝ) * y ^ k) y := by
      simpa using hasDerivAt_pow (k + 1) y
    have hmul := hpow.const_mul (((k + 1 : ℕ) : ℝ) ^ m * cCoeff (k + 1))
    have hval : ((k + 1 : ℕ) : ℝ) ^ m * cCoeff (k + 1) * (((k + 1 : ℕ) : ℝ) * y ^ k) = f' k y := by
      simp only [f', pow_succ]; ring
    rwa [hval] at hmul
  have hbound : ∀ k : ℕ, ∀ y ∈ Set.Ioo (-R) R,
      ‖f' k y‖ ≤ 9 / 108 * (((k + 1 : ℕ) : ℝ) ^ (m + 1) * (R / 108) ^ k) := by
    intro k y hy
    have hyR : |y| ≤ R := (abs_lt.mpr hy).le
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_pow,
      abs_of_nonneg (Nat.cast_nonneg (k + 1)),
      abs_of_nonneg (cCoeff_bound (k + 1)).1]
    have h1 : ((k + 1 : ℕ) : ℝ) ^ (m + 1) * cCoeff (k + 1) * |y| ^ k ≤
        ((k + 1 : ℕ) : ℝ) ^ (m + 1) * (9 * (108 : ℝ)⁻¹ ^ (k + 1)) * R ^ k := by
      have hcb := (cCoeff_bound (k + 1)).2
      have hpow_le : |y| ^ k ≤ R ^ k := pow_le_pow_left₀ (abs_nonneg y) hyR k
      have hmul1 : ((k + 1 : ℕ) : ℝ) ^ (m + 1) * cCoeff (k + 1) ≤
          ((k + 1 : ℕ) : ℝ) ^ (m + 1) * (9 * (108 : ℝ)⁻¹ ^ (k + 1)) := by gcongr
      exact mul_le_mul hmul1 hpow_le (pow_nonneg (abs_nonneg y) k) (by positivity)
    refine h1.trans_eq ?_
    rw [pow_succ', div_eq_mul_inv R 108, mul_pow, div_eq_mul_inv (9 : ℝ) 108]
    ring
  have htsum := hasDerivAt_tsum_of_isPreconnected
    (summable_ySer_deriv_bound m hR0 hR1)
    isOpen_Ioo isPreconnected_Ioo hderiv hbound hmem
    (summable_ySer_term m hx) hmem
  have hval : (∑' k : ℕ, f' k x) = ySer (m + 1) x / x := by
    rw [ySer, ← tsum_div_const]
    refine tsum_congr fun k => ?_
    simp only [f', pow_succ]
    field_simp [hx0]
  rwa [hval] at htsum

private lemma ySer_ode {x : ℝ} (hx : |x| < 108) :
    (1 - x / 108) * ySer 3 x - (3 / 2 : ℝ) * ySer 2 x +
      (13 / 18 : ℝ) * ySer 1 x - (1 / 9 : ℝ) * ySer 0 x = x / 108 := by
  have hs0 := summable_ySer_term 0 hx
  have hs1 := summable_ySer_term 1 hx
  have hs2 := summable_ySer_term 2 hx
  have hs3 := summable_ySer_term 3 hx
  have hcomb : ySer 3 x - (3 / 2 : ℝ) * ySer 2 x + (13 / 18 : ℝ) * ySer 1 x - (1 / 9 : ℝ) * ySer 0 x =
      ∑' k : ℕ, ((((k + 1 : ℕ) : ℝ) ^ 3 - (3 / 2 : ℝ) * ((k + 1 : ℕ) : ℝ) ^ 2 +
        (13 / 18 : ℝ) * ((k + 1 : ℕ) : ℝ) - 1 / 9) * cCoeff (k + 1) * x ^ (k + 1)) := by
    unfold ySer
    rw [← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left]
    rw [← hs3.tsum_sub (hs2.mul_left _),
      ← (hs3.sub (hs2.mul_left _)).tsum_add (hs1.mul_left _),
      ← ((hs3.sub (hs2.mul_left _)).add (hs1.mul_left _)).tsum_sub (hs0.mul_left _)]
    refine tsum_congr fun k => by ring
  have hhs : Summable (fun k : ℕ => ((((k + 1 : ℕ) : ℝ) ^ 3 - (3 / 2 : ℝ) * ((k + 1 : ℕ) : ℝ) ^ 2 +
      (13 / 18 : ℝ) * ((k + 1 : ℕ) : ℝ) - 1 / 9) * cCoeff (k + 1) * x ^ (k + 1))) := by
    have h0 := ((hs3.sub (hs2.mul_left (3 / 2 : ℝ))).add (hs1.mul_left (13 / 18 : ℝ))).sub
      (hs0.mul_left (1 / 9 : ℝ))
    refine h0.congr fun k => by ring
  rw [hhs.tsum_eq_zero_add] at hcomb
  have hfirst : (((1 : ℕ) : ℝ) ^ 3 - (3 / 2 : ℝ) * ((1 : ℕ) : ℝ) ^ 2 +
      (13 / 18 : ℝ) * ((1 : ℕ) : ℝ) - 1 / 9) * cCoeff 1 * x ^ 1 = x / 108 := by
    rw [cCoeff_one]; norm_num; ring
  have htail : (∑' k : ℕ, ((((k + 2 : ℕ) : ℝ) ^ 3 - (3 / 2 : ℝ) * ((k + 2 : ℕ) : ℝ) ^ 2 +
      (13 / 18 : ℝ) * ((k + 2 : ℕ) : ℝ) - 1 / 9) * cCoeff (k + 2) * x ^ (k + 2))) =
      (x / 108) * ySer 3 x := by
    rw [ySer, ← tsum_mul_left]
    refine tsum_congr fun k => ?_
    have hrec := cCoeff_recurrence (k + 1) (Nat.succ_pos k)
    have hpoly : (((k + 2 : ℕ) : ℝ) ^ 3 - (3 / 2 : ℝ) * ((k + 2 : ℕ) : ℝ) ^ 2 +
        (13 / 18 : ℝ) * ((k + 2 : ℕ) : ℝ) - 1 / 9) =
        (((k + 1 : ℕ) : ℝ) ^ 3 + (3 / 2 : ℝ) * ((k + 1 : ℕ) : ℝ) ^ 2 +
          (13 / 18 : ℝ) * ((k + 1 : ℕ) : ℝ) + 1 / 9) := by push_cast; ring
    rw [hpoly]
    have hrec' : cCoeff (k + 2) * ((((k + 1 : ℕ) : ℝ) ^ 3 + (3 / 2 : ℝ) * ((k + 1 : ℕ) : ℝ) ^ 2 +
        (13 / 18 : ℝ) * ((k + 1 : ℕ) : ℝ) + 1 / 9)) =
        cCoeff (k + 1) * ((k + 1 : ℕ) : ℝ) ^ 3 / 108 := by
      linarith
    have hpow : x ^ (k + 2) = x * x ^ (k + 1) := by rw [pow_succ']
    rw [hpow]
    linear_combination x * x ^ (k + 1) * hrec'
  have hcomb' : ySer 3 x - (3 / 2 : ℝ) * ySer 2 x + (13 / 18 : ℝ) * ySer 1 x - (1 / 9 : ℝ) * ySer 0 x =
      x / 108 + (x / 108) * ySer 3 x := by
    rw [hcomb, hfirst, htail]
  linarith

private lemma ySer_abs_le (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, |x| ≤ 54 → |ySer m x| ≤ C * |x| := by
  let g : ℕ → ℝ := fun k => 9 / 108 * (((k + 1 : ℕ) : ℝ) ^ m * (54 / 108 : ℝ) ^ k)
  have hsg : Summable g :=
    (summable_pow_mul_geom m (by norm_num) (by norm_num)).mul_left (9 / 108)
  refine ⟨∑' k : ℕ, g k, tsum_nonneg (fun k => by positivity), fun x hx => ?_⟩
  have hx108 : |x| < 108 := by linarith
  have hs := summable_ySer_term m hx108
  calc |ySer m x|
      = ‖∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ m * cCoeff (k + 1) * x ^ (k + 1)‖ := rfl
    _ ≤ ∑' k : ℕ, ‖((k + 1 : ℕ) : ℝ) ^ m * cCoeff (k + 1) * x ^ (k + 1)‖ :=
        norm_tsum_le_tsum_norm hs.norm
    _ ≤ ∑' k : ℕ, g k * |x| := by
        refine Summable.tsum_le_tsum (fun k => ?_) hs.norm (hsg.mul_right |x|)
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_pow,
          abs_of_nonneg (Nat.cast_nonneg (k + 1)),
          abs_of_nonneg (cCoeff_bound (k + 1)).1]
        have hcb := (cCoeff_bound (k + 1)).2
        have hpow_le : |x| ^ k ≤ 54 ^ k := pow_le_pow_left₀ (abs_nonneg x) hx k
        rw [pow_succ' |x| k]
        have h1 : ((k + 1 : ℕ) : ℝ) ^ m * cCoeff (k + 1) * (|x| * |x| ^ k) ≤
            ((k + 1 : ℕ) : ℝ) ^ m * (9 * (108 : ℝ)⁻¹ ^ (k + 1)) * (|x| * 54 ^ k) := by
          have hA : ((k + 1 : ℕ) : ℝ) ^ m * cCoeff (k + 1) ≤
              ((k + 1 : ℕ) : ℝ) ^ m * (9 * (108 : ℝ)⁻¹ ^ (k + 1)) := by gcongr
          have hB : |x| * |x| ^ k ≤ |x| * 54 ^ k := by gcongr
          exact mul_le_mul hA hB (by positivity) (by positivity)
        refine h1.trans_eq ?_
        dsimp [g]; rw [pow_succ', div_eq_mul_inv (54 : ℝ) 108, mul_pow, div_eq_mul_inv (9 : ℝ) 108]; ring
    _ = (∑' k : ℕ, g k) * |x| := tsum_mul_right

/-! #### Section 3B: Real-valuedness, positivity of `E₄(3τ)` and `E2star`, and bounds on `hMod` -/

private noncomputable def hReal (t : ℝ) : ℝ :=
  if h : 0 < t then (hMod (tauLine3 t h)).re else 0

private noncomputable def E2sReal (t : ℝ) : ℝ :=
  if h : 0 < t then (E2star (tauLine3 t h)).re else 0

private noncomputable def bReal (t : ℝ) : ℝ :=
  if h : 0 < t then (E2 (mul3 (tauLine3 t h))).re else 0

private noncomputable def E4m3Real (t : ℝ) : ℝ :=
  if h : 0 < t then ((E₄ : ℍ → ℂ) (mul3 (tauLine3 t h))).re else 0

private noncomputable def E4Real (t : ℝ) : ℝ :=
  if h : 0 < t then ((E₄ : ℍ → ℂ) (tauLine3 t h)).re else 0

private noncomputable def xReal (t : ℝ) : ℝ :=
  (hReal t + 27) ^ 2 / hReal t

private lemma T_inv_smul_coe (z : ℍ) : ((ModularGroup.T⁻¹ • z : ℍ) : ℂ) = (z : ℂ) - 1 := by
  have h := congrArg UpperHalfPlane.coe (UpperHalfPlane.modular_T_zpow_smul z (-1 : ℤ))
  simpa [sub_eq_add_neg, add_comm] using h

private lemma negConj_tauLine3 {t : ℝ} (ht : 0 < t) :
    negConj (tauLine3 t ht) = ModularGroup.T⁻¹ • tauLine3 t ht := by
  ext
  rw [T_inv_smul_coe]; simp [negConj, tauLine3, map_ofNat]; ring

private lemma E2_T_inv_smul (z : ℍ) : E2 (ModularGroup.T⁻¹ • z) = E2 z := by
  have h1 := T_inv_smul_coe z
  have hper := E2_periodic ((z : ℂ) - 1)
  have h2 : ofComplex ((z : ℂ) - 1 + 1) = z := by
    rw [sub_add_cancel]; exact ofComplex_apply_of_im_pos z.im_pos
  have h3 : ofComplex ((z : ℂ) - 1) = ModularGroup.T⁻¹ • z := by
    rw [← h1]; exact ofComplex_apply_of_im_pos (ModularGroup.T⁻¹ • z).im_pos
  simpa [Function.comp_apply, h2, h3] using hper.symm

private lemma E2_mul3_T_inv_smul (z : ℍ) : E2 (mul3 (ModularGroup.T⁻¹ • z)) = E2 (mul3 z) := by
  have h1 : mul3 (ModularGroup.T⁻¹ • z) = ModularGroup.T⁻¹ • (ModularGroup.T⁻¹ • (ModularGroup.T⁻¹ • mul3 z)) := by
    ext
    rw [mul3_coe, T_inv_smul_coe, T_inv_smul_coe, T_inv_smul_coe, T_inv_smul_coe, mul3_coe]; ring
  rw [h1, E2_T_inv_smul, E2_T_inv_smul, E2_T_inv_smul]

private lemma E4_T_inv_smul (z : ℍ) : (E₄ : ℍ → ℂ) (ModularGroup.T⁻¹ • z) = (E₄ : ℍ → ℂ) z := by
  have h1 : ((E₄ : ℍ → ℂ) ∣[(4 : ℤ)] ModularGroup.T⁻¹) z = (E₄ : ℍ → ℂ) z :=
    congrFun (SlashInvariantFormClass.slash_action_eq E₄ _ ⟨ModularGroup.T⁻¹, rfl⟩) z
  simp only [ModularForm.SL_slash_apply, denom_SL_eq] at h1
  have h10 : (ModularGroup.T⁻¹ : SL(2, ℤ)) 1 0 = 0 := by decide
  have h11 : (ModularGroup.T⁻¹ : SL(2, ℤ)) 1 1 = 1 := by decide
  rw [h10, h11] at h1
  simpa using h1

private lemma E4_mul3_T_inv_smul (z : ℍ) :
    (E₄ : ℍ → ℂ) (mul3 (ModularGroup.T⁻¹ • z)) = (E₄ : ℍ → ℂ) (mul3 z) := by
  have h1 : mul3 (ModularGroup.T⁻¹ • z) = ModularGroup.T⁻¹ • (ModularGroup.T⁻¹ • (ModularGroup.T⁻¹ • mul3 z)) := by
    ext
    rw [mul3_coe, T_inv_smul_coe, T_inv_smul_coe, T_inv_smul_coe, T_inv_smul_coe, mul3_coe]; ring
  rw [h1, E4_T_inv_smul, E4_T_inv_smul, E4_T_inv_smul]

private lemma negConj_mul3 (z : ℍ) : negConj (mul3 z) = mul3 (negConj z) := by
  ext; simp [negConj, mul3, map_ofNat]

private lemma eq_ofReal_re_of_conj_eq {w : ℂ} (h : starRingEnd ℂ w = w) : ((w.re : ℝ) : ℂ) = w := by
  have him : w.im = 0 := by
    have := congrArg Complex.im h; simp at this; linarith
  exact Complex.ext rfl (by simp [him])

private lemma hMod_tauLine3_eq {t : ℝ} (ht : 0 < t) : hMod (tauLine3 t ht) = (hReal t : ℂ) := by
  obtain ⟨r, _, hr⟩ := hMod_half_real_neg (tauLine3 t ht) t ht rfl
  simp only [hReal, ht, ↓reduceDIte, hr, Complex.ofReal_re]

private lemma hReal_neg {t : ℝ} (ht : 0 < t) : hReal t < 0 := by
  obtain ⟨r, hr0, hr⟩ := hMod_half_real_neg (tauLine3 t ht) t ht rfl
  simp only [hReal, ht, ↓reduceDIte, hr, Complex.ofReal_re]
  exact hr0

private lemma E2_mul3_tauLine3_eq {t : ℝ} (ht : 0 < t) :
    E2 (mul3 (tauLine3 t ht)) = (bReal t : ℂ) := by
  simp only [bReal, ht, ↓reduceDIte]
  refine (eq_ofReal_re_of_conj_eq ?_).symm
  rw [← E2_negConj, negConj_mul3, negConj_tauLine3, E2_mul3_T_inv_smul]

private lemma E2star_tauLine3_eq {t : ℝ} (ht : 0 < t) :
    E2star (tauLine3 t ht) = (E2sReal t : ℂ) := by
  simp only [E2sReal, ht, ↓reduceDIte]
  refine (eq_ofReal_re_of_conj_eq ?_).symm
  have hE1 : starRingEnd ℂ (E2 (tauLine3 t ht)) = E2 (tauLine3 t ht) := by
    rw [← E2_negConj, negConj_tauLine3, E2_T_inv_smul]
  have hE3 : starRingEnd ℂ (E2 (mul3 (tauLine3 t ht))) = E2 (mul3 (tauLine3 t ht)) := by
    rw [← E2_negConj, negConj_mul3, negConj_tauLine3, E2_mul3_T_inv_smul]
  simp only [E2star, map_div₀, map_sub, map_mul, map_ofNat, hE1, hE3]

private lemma E4_tauLine3_eq {t : ℝ} (ht : 0 < t) :
    (E₄ : ℍ → ℂ) (tauLine3 t ht) = (E4Real t : ℂ) := by
  simp only [E4Real, ht, ↓reduceDIte]
  refine (eq_ofReal_re_of_conj_eq ?_).symm
  rw [← E4_negConj, negConj_tauLine3, E4_T_inv_smul]

private lemma E4_mul3_tauLine3_eq {t : ℝ} (ht : 0 < t) :
    (E₄ : ℍ → ℂ) (mul3 (tauLine3 t ht)) = (E4m3Real t : ℂ) := by
  simp only [E4m3Real, ht, ↓reduceDIte]
  refine (eq_ofReal_re_of_conj_eq ?_).symm
  rw [← E4_negConj, negConj_mul3, negConj_tauLine3, E4_mul3_T_inv_smul]

private lemma hasDerivAt_comp_tauLine3 {f : ℍ → ℂ} (hf : MDiff f) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s : ℝ => if hs : 0 < s then (f (tauLine3 s hs)).re else 0)
      (-2 * π * (D_op f (tauLine3 t ht)).re) t := by
  have hf_diff : DifferentiableAt ℂ (f ∘ ofComplex) (tauLine3 t ht : ℂ) :=
    (UpperHalfPlane.mdifferentiable_iff.mp hf).differentiableAt
      (isOpen_upperHalfPlaneSet.mem_nhds (tauLine3 t ht).im_pos)
  have hline : HasDerivAt (fun s : ℝ => (1 / 2 : ℂ) + Complex.I * (s : ℂ)) Complex.I t := by
    have h1 : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
    simpa using (h1.const_mul Complex.I).const_add (1 / 2 : ℂ)
  have hcomp : HasDerivAt (fun s : ℝ => (f ∘ ofComplex) ((1 / 2 : ℂ) + Complex.I * (s : ℂ)))
      (deriv (f ∘ ofComplex) (tauLine3 t ht : ℂ) * Complex.I) t := by
    have hfd := (hf_diff.hasDerivAt.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t hline
    exact hfd.congr_deriv (by simp [mul_comm])
  have hderiv_eq : deriv (f ∘ ofComplex) (tauLine3 t ht : ℂ) * Complex.I =
      (-2 * π : ℂ) * D_op f (tauLine3 t ht) := by
    have h2piI : (2 * π * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
    rw [D_op, normalizedDerivOfComplex]
    field_simp [h2piI]
    linear_combination deriv (f ∘ ofComplex) (tauLine3 t ht : ℂ) * Complex.I_sq
  rw [hderiv_eq] at hcomp
  have hre : HasDerivAt (fun s : ℝ => ((f ∘ ofComplex) ((1 / 2 : ℂ) + Complex.I * (s : ℂ))).re)
      (((-2 * π : ℂ) * D_op f (tauLine3 t ht)).re) t :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hcomp
  have hval : (((-2 * π : ℂ) * D_op f (tauLine3 t ht)).re) =
      -2 * π * (D_op f (tauLine3 t ht)).re := by
    have h1 : (-2 * π : ℂ) = ((-2 * π : ℝ) : ℂ) := by push_cast; rfl
    rw [h1]; simp
  rw [hval] at hre
  refine hre.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioi.mem_nhds ht] with s hs
  have hs' : 0 < s := hs
  simp only [hs', ↓reduceDIte, Function.comp_apply]
  have hof : ofComplex ((1 / 2 : ℂ) + Complex.I * (s : ℂ)) = tauLine3 s hs' := by
    have him : 0 < ((1 / 2 : ℂ) + Complex.I * (s : ℂ)).im := by simp; exact hs'
    rw [ofComplex_apply_of_im_pos him]; rfl
  rw [hof]

private lemma E4_qSeries_eq (z : ℍ) :
    (E₄ : ℍ → ℂ) z = 1 + 240 * ∑' N : ℕ, (ArithmeticFunction.sigma 3 (N + 1) : ℂ) *
      Function.Periodic.qParam (1 : ℝ) z ^ (N + 1) := by
  have hper : Function.Periodic ((E₄ : ℍ → ℂ) ∘ ofComplex) (1 : ℝ) :=
    periodic_of_SL_T (SlashInvariantFormClass.slash_action_eq E₄ _ ⟨ModularGroup.T, rfl⟩)
  have hsum : HasSum (fun n : ℕ => (qExpansion 1 E₄).coeff n *
      Function.Periodic.qParam (1 : ℝ) z ^ n) ((E₄ : ℍ → ℂ) z) := by
    simpa [smul_eq_mul] using hasSum_qExpansion one_pos hper E₄.holo'
      (ModularFormClass.bdd_at_infty E₄) z
  have hcoeff0 : (qExpansion 1 E₄).coeff 0 = 1 := by
    rw [E_qExpansion_coeff (by norm_num : 3 ≤ 4) ⟨2, rfl⟩ 0]; simp
  have hcoeffS : ∀ N : ℕ, (qExpansion 1 E₄).coeff (N + 1) =
      240 * (ArithmeticFunction.sigma 3 (N + 1) : ℂ) := by
    intro N
    rw [E_qExpansion_coeff (by norm_num : 3 ≤ 4) ⟨2, rfl⟩ (N + 1)]
    have hb4 : bernoulli 4 = -1 / 30 := by decide +kernel
    simp only [Nat.succ_ne_zero, ↓reduceIte, hb4]
    push_cast; ring
  rw [← hsum.tsum_eq, hsum.summable.tsum_eq_zero_add, hcoeff0, pow_zero, mul_one]
  congr 1
  rw [← tsum_mul_left]
  refine tsum_congr fun N => by rw [hcoeffS N]; ring

private lemma E4m3Real_eq_series {t : ℝ} (ht : 0 < t) :
    E4m3Real t = 1 + 240 * ∑' N : ℕ, (ArithmeticFunction.sigma 3 (N + 1) : ℝ) *
      (-Real.exp (-6 * π * t)) ^ (N + 1) := by
  have hq : Function.Periodic.qParam (1 : ℝ) (mul3 (tauLine3 t ht)) =
      ((-Real.exp (-6 * π * t) : ℝ) : ℂ) := by
    simp only [Function.Periodic.qParam, ofReal_one, div_one, mul3_coe, tauLine3]
    have hexp : 2 * π * Complex.I * (3 * (1 / 2 + Complex.I * (t : ℂ))) =
        (3 : ℕ) * (π * Complex.I) + ((-6 * π * t : ℝ) : ℂ) := by
      push_cast; linear_combination 6 * (π : ℂ) * (t : ℂ) * Complex.I_sq
    rw [hexp, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_pi_mul_I, ← Complex.ofReal_exp]
    norm_num
  have h4 := E4_qSeries_eq (mul3 (tauLine3 t ht))
  rw [hq] at h4
  have hre : E4m3Real t = ((E₄ : ℍ → ℂ) (mul3 (tauLine3 t ht))).re := by simp [E4m3Real, ht]
  rw [hre, h4]
  have hs_real : Summable (fun N : ℕ => (ArithmeticFunction.sigma 3 (N + 1) : ℝ) *
      (-Real.exp (-6 * π * t)) ^ (N + 1)) := by
    have hr0 : 0 ≤ Real.exp (-6 * π * t) := (Real.exp_pos _).le
    have hr1 : Real.exp (-6 * π * t) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])
    have hs := (summable_pow_mul_geom 4 hr0 hr1).mul_left (Real.exp (-6 * π * t))
    refine Summable.of_norm_bounded hs fun N => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_of_pos (Real.exp_pos _),
      abs_of_nonneg (Nat.cast_nonneg _)]
    have hsig : (ArithmeticFunction.sigma 3 (N + 1) : ℝ) ≤ ((N + 1 : ℕ) : ℝ) ^ 4 := by
      have hnat : ArithmeticFunction.sigma 3 (N + 1) ≤ (N + 1) ^ 4 := by
        rw [ArithmeticFunction.sigma_apply]
        calc ∑ d ∈ (N + 1).divisors, d ^ 3
            ≤ ∑ _d ∈ (N + 1).divisors, (N + 1) ^ 3 :=
              Finset.sum_le_sum fun d hd => Nat.pow_le_pow_left
                (Nat.le_of_dvd (Nat.succ_pos N) (Nat.mem_divisors.mp hd).1) 3
          _ = (N + 1).divisors.card * (N + 1) ^ 3 := by rw [Finset.sum_const, smul_eq_mul]
          _ ≤ (N + 1) * (N + 1) ^ 3 := by
              have hcard : (N + 1).divisors.card ≤ N + 1 := by
                calc (N + 1).divisors.card
                    ≤ (Finset.Icc 1 (N + 1)).card := Finset.card_le_card fun d hd => by
                      rw [Finset.mem_Icc]
                      exact ⟨Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 (Nat.succ_pos N),
                        Nat.le_of_dvd (Nat.succ_pos N) (Nat.mem_divisors.mp hd).1⟩
                  _ = N + 1 := by simp
              exact Nat.mul_le_mul_right _ hcard
          _ = (N + 1) ^ 4 := by ring
      exact_mod_cast hnat
    rw [pow_succ']
    calc (ArithmeticFunction.sigma 3 (N + 1) : ℝ) * (Real.exp (-6 * π * t) * Real.exp (-6 * π * t) ^ N)
        ≤ ((N + 1 : ℕ) : ℝ) ^ 4 * (Real.exp (-6 * π * t) * Real.exp (-6 * π * t) ^ N) := by gcongr
      _ = Real.exp (-6 * π * t) * (((N + 1 : ℕ) : ℝ) ^ 4 * Real.exp (-6 * π * t) ^ N) := by ring
  have hmap : (∑' N : ℕ, (ArithmeticFunction.sigma 3 (N + 1) : ℂ) *
      ((-Real.exp (-6 * π * t) : ℝ) : ℂ) ^ (N + 1)) =
      ((∑' N : ℕ, (ArithmeticFunction.sigma 3 (N + 1) : ℝ) * (-Real.exp (-6 * π * t)) ^ (N + 1) : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]
    refine tsum_congr fun N => by push_cast; rfl
  rw [hmap]
  simp

private lemma exp_neg_pi_sqrt3_lt : Real.exp (-π * Real.sqrt 3) < 1 / 100 := by
  have hpi : (314 / 100 : ℝ) < π := by linarith [Real.pi_gt_d2]
  have hs3 : (173 / 100 : ℝ) < Real.sqrt 3 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h5 : (5 : ℝ) < π * Real.sqrt 3 := by nlinarith
  have hexp5 : (100 : ℝ) < Real.exp 5 := by
    have hsum := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 5 by norm_num) 7
    have hval : ∑ i ∈ Finset.range 7, (5 : ℝ) ^ i / (i.factorial : ℝ) = 16289 / 144 := by
      norm_num [Finset.sum_range_succ, Nat.factorial]
    linarith
  have hlt : Real.exp 5 < Real.exp (π * Real.sqrt 3) := Real.exp_lt_exp.mpr h5
  rw [show -π * Real.sqrt 3 = -(π * Real.sqrt 3) by ring, Real.exp_neg]
  rw [inv_lt_comm₀ (Real.exp_pos _) (by norm_num : (0 : ℝ) < 1 / 100)]
  linarith

private lemma nat_pow5_le_eight_pow (n : ℕ) (hn : 2 ≤ n) : (n : ℝ) ^ 5 ≤ (8 : ℝ) ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hratio : ((k : ℝ) + 1) ^ 5 ≤ 8 * (k : ℝ) ^ 5 := by
      have h1 : (k : ℝ) + 1 ≤ (3 / 2 : ℝ) * (k : ℝ) := by linarith
      have h2 : ((k : ℝ) + 1) ^ 5 ≤ ((3 / 2 : ℝ) * (k : ℝ)) ^ 5 :=
        pow_le_pow_left₀ (by linarith) h1 5
      have h3 : ((3 / 2 : ℝ) * (k : ℝ)) ^ 5 = (243 / 32 : ℝ) * (k : ℝ) ^ 5 := by ring
      nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ (k : ℝ)) 5]
    push_cast
    rw [pow_succ' (8 : ℝ) k]
    linarith

private lemma hasDerivAt_E4m3Real_pos {t : ℝ} (ht : t1Val ≤ t) :
    ∃ d : ℝ, 0 < d ∧ HasDerivAt E4m3Real d t := by
  have ht_pos : 0 < t := lt_of_lt_of_le t1Val_pos ht
  set a : ℝ := t1Val / 2
  have ha : 0 < a := by simp only [a]; linarith [t1Val_pos]
  have hmem : t ∈ Set.Ioi a := by show t1Val / 2 < t; linarith [t1Val_pos]
  let f : ℕ → ℝ → ℝ := fun N s =>
    (ArithmeticFunction.sigma 3 (N + 1) : ℝ) * (-Real.exp (-6 * π * s)) ^ (N + 1)
  let f' : ℕ → ℝ → ℝ := fun N s =>
    (-6 * π * ((N + 1 : ℕ) : ℝ)) * (ArithmeticFunction.sigma 3 (N + 1) : ℝ) *
      (-Real.exp (-6 * π * s)) ^ (N + 1)
  have hderiv : ∀ N : ℕ, ∀ s ∈ Set.Ioi a, HasDerivAt (f N) (f' N s) s := by
    intro N s _
    have h1 : HasDerivAt (fun u : ℝ => -6 * π * u) (-6 * π) s := by
      simpa using (hasDerivAt_id s).const_mul (-6 * π)
    have h2 : HasDerivAt (fun u : ℝ => -Real.exp (-6 * π * u)) (6 * π * Real.exp (-6 * π * s)) s := by
      have := h1.exp.neg
      have hv : -(Real.exp (-6 * π * s) * (-6 * π)) = 6 * π * Real.exp (-6 * π * s) := by ring
      rwa [hv] at this
    have h3 := (h2.fun_pow (N + 1)).const_mul (ArithmeticFunction.sigma 3 (N + 1) : ℝ)
    simp only [Nat.add_sub_cancel] at h3
    have hval : (ArithmeticFunction.sigma 3 (N + 1) : ℝ) *
        (((N + 1 : ℕ) : ℝ) * (-Real.exp (-6 * π * s)) ^ N * (6 * π * Real.exp (-6 * π * s))) =
        f' N s := by
      simp only [f', pow_succ]; ring
    rwa [hval] at h3
  have hra0 : 0 ≤ Real.exp (-6 * π * a) := (Real.exp_pos _).le
  have hra1 : Real.exp (-6 * π * a) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos, ha])
  let u : ℕ → ℝ := fun N =>
    (6 * π * Real.exp (-6 * π * a)) * (((N + 1 : ℕ) : ℝ) ^ 5 * Real.exp (-6 * π * a) ^ N)
  have hu_sum : Summable u :=
    (summable_pow_mul_geom 5 hra0 hra1).mul_left (6 * π * Real.exp (-6 * π * a))
  have hsig_le : ∀ N : ℕ, (ArithmeticFunction.sigma 3 (N + 1) : ℝ) ≤ ((N + 1 : ℕ) : ℝ) ^ 4 := by
    intro N
    have hnat : ArithmeticFunction.sigma 3 (N + 1) ≤ (N + 1) ^ 4 := by
      rw [ArithmeticFunction.sigma_apply]
      calc ∑ d ∈ (N + 1).divisors, d ^ 3
          ≤ ∑ _d ∈ (N + 1).divisors, (N + 1) ^ 3 :=
            Finset.sum_le_sum fun d hd => Nat.pow_le_pow_left
              (Nat.le_of_dvd (Nat.succ_pos N) (Nat.mem_divisors.mp hd).1) 3
        _ = (N + 1).divisors.card * (N + 1) ^ 3 := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ (N + 1) * (N + 1) ^ 3 := by
            have hcard : (N + 1).divisors.card ≤ N + 1 := by
              calc (N + 1).divisors.card
                  ≤ (Finset.Icc 1 (N + 1)).card := Finset.card_le_card fun d hd => by
                    rw [Finset.mem_Icc]
                    exact ⟨Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 (Nat.succ_pos N),
                      Nat.le_of_dvd (Nat.succ_pos N) (Nat.mem_divisors.mp hd).1⟩
                _ = N + 1 := by simp
            exact Nat.mul_le_mul_right _ hcard
        _ = (N + 1) ^ 4 := by ring
    exact_mod_cast hnat
  have hbound : ∀ N : ℕ, ∀ s ∈ Set.Ioi a, ‖f' N s‖ ≤ u N := by
    intro N s hs
    have hle_exp : Real.exp (-6 * π * s) ≤ Real.exp (-6 * π * a) :=
      Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos, hs.out])
    rw [Real.norm_eq_abs, show f' N s = (-6 * π * ((N + 1 : ℕ) : ℝ)) *
        (ArithmeticFunction.sigma 3 (N + 1) : ℝ) * (-Real.exp (-6 * π * s)) ^ (N + 1) from rfl,
      abs_mul, abs_mul, abs_pow, abs_neg, abs_of_pos (Real.exp_pos _),
      show |-6 * π * ((N + 1 : ℕ) : ℝ)| = 6 * π * ((N + 1 : ℕ) : ℝ) by
        rw [abs_of_nonpos (by nlinarith [Real.pi_pos, Nat.cast_nonneg (α := ℝ) (N + 1)])]; ring,
      abs_of_nonneg (Nat.cast_nonneg (ArithmeticFunction.sigma 3 (N + 1)))]
    have h1 : 6 * π * ((N + 1 : ℕ) : ℝ) * (ArithmeticFunction.sigma 3 (N + 1) : ℝ) *
          Real.exp (-6 * π * s) ^ (N + 1) ≤
        6 * π * ((N + 1 : ℕ) : ℝ) * ((N + 1 : ℕ) : ℝ) ^ 4 * Real.exp (-6 * π * a) ^ (N + 1) := by
      have hA : 6 * π * ((N + 1 : ℕ) : ℝ) * (ArithmeticFunction.sigma 3 (N + 1) : ℝ) ≤
          6 * π * ((N + 1 : ℕ) : ℝ) * ((N + 1 : ℕ) : ℝ) ^ 4 := by
        have := hsig_le N; have : 0 ≤ 6 * π * ((N + 1 : ℕ) : ℝ) := by positivity [Real.pi_pos]
        gcongr
      have hB : Real.exp (-6 * π * s) ^ (N + 1) ≤ Real.exp (-6 * π * a) ^ (N + 1) :=
        pow_le_pow_left₀ (Real.exp_pos _).le hle_exp (N + 1)
      exact mul_le_mul hA hB (by positivity) (by positivity)
    refine h1.trans_eq ?_
    dsimp [u]; rw [pow_succ']; ring
  have hf_sum : Summable (fun N : ℕ => f N t) := by
    have hrt0 : 0 ≤ Real.exp (-6 * π * t) := (Real.exp_pos _).le
    have hrt1 : Real.exp (-6 * π * t) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])
    refine Summable.of_norm_bounded ((summable_pow_mul_geom 4 hrt0 hrt1).mul_left (Real.exp (-6 * π * t))) fun N => ?_
    rw [Real.norm_eq_abs, show f N t = _ from rfl, abs_mul, abs_pow, abs_neg,
      abs_of_pos (Real.exp_pos _), abs_of_nonneg (Nat.cast_nonneg _), pow_succ']
    have := hsig_le N
    have h1 : (ArithmeticFunction.sigma 3 (N + 1) : ℝ) * (Real.exp (-6 * π * t) * Real.exp (-6 * π * t) ^ N) ≤
        ((N + 1 : ℕ) : ℝ) ^ 4 * (Real.exp (-6 * π * t) * Real.exp (-6 * π * t) ^ N) := by gcongr
    linarith
  have htsum := hasDerivAt_tsum_of_isPreconnected hu_sum isOpen_Ioi isPreconnected_Ioi
    hderiv hbound hmem hf_sum hmem
  have hd_E4 : HasDerivAt E4m3Real (240 * ∑' N : ℕ, f' N t) t := by
    have h1 := (htsum.const_mul 240).const_add 1
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioi.mem_nhds ht_pos] with s hs
    exact E4m3Real_eq_series hs
  refine ⟨240 * ∑' N : ℕ, f' N t, ?_, hd_E4⟩
  -- Show ∑' N, f' N t > 0: the N = 0 term is +6πr and tail has norm ≤ 6πr * (64/92)
  set r : ℝ := Real.exp (-6 * π * t)
  have hr_pos : 0 < r := Real.exp_pos _
  have hr_lt : r < 1 / 100 := by
    have h1 : -6 * π * t ≤ -π * Real.sqrt 3 := by
      have : Real.sqrt 3 / 6 ≤ t := ht
      nlinarith [Real.pi_pos]
    exact lt_of_le_of_lt (Real.exp_le_exp.mpr h1) exp_neg_pi_sqrt3_lt
  have hf'_sum : Summable (fun N : ℕ => f' N t) :=
    Summable.of_norm_bounded hu_sum (fun N => hbound N t hmem)
  rw [hf'_sum.tsum_eq_zero_add]
  have hf0 : f' 0 t = 6 * π * r := by
    have hsig1 : ArithmeticFunction.sigma 3 1 = 1 := by decide
    simp only [f', r, zero_add, hsig1, Nat.cast_one, pow_one]
    ring
  have htail_sum : Summable (fun N : ℕ => f' (N + 1) t) := (summable_nat_add_iff 1).mpr hf'_sum
  have hgeom8 : Summable (fun N : ℕ => (6 * π * (8 * r) ^ 2) * (8 * r) ^ N) :=
    (summable_geometric_of_lt_one (by linarith) (by linarith)).mul_left _
  have htail_le : ‖∑' N : ℕ, f' (N + 1) t‖ ≤ 6 * π * (8 * r) ^ 2 / (1 - 8 * r) := by
    calc ‖∑' N : ℕ, f' (N + 1) t‖
        ≤ ∑' N : ℕ, ‖f' (N + 1) t‖ := norm_tsum_le_tsum_norm htail_sum.norm
      _ ≤ ∑' N : ℕ, (6 * π * (8 * r) ^ 2) * (8 * r) ^ N := by
          refine Summable.tsum_le_tsum (fun N => ?_) htail_sum.norm hgeom8
          rw [Real.norm_eq_abs, show f' (N + 1) t = (-6 * π * ((N + 2 : ℕ) : ℝ)) *
              (ArithmeticFunction.sigma 3 (N + 2) : ℝ) * (-r) ^ (N + 2) from rfl,
            abs_mul, abs_mul, abs_pow, abs_neg, abs_of_pos hr_pos,
            show |-6 * π * ((N + 2 : ℕ) : ℝ)| = 6 * π * ((N + 2 : ℕ) : ℝ) by
              rw [abs_of_nonpos (by nlinarith [Real.pi_pos, Nat.cast_nonneg (α := ℝ) (N + 2)])]; ring,
            abs_of_nonneg (Nat.cast_nonneg (ArithmeticFunction.sigma 3 (N + 2)))]
          have hsig := hsig_le (N + 1)
          have h5 : ((N + 2 : ℕ) : ℝ) ^ 5 ≤ (8 : ℝ) ^ (N + 2) := nat_pow5_le_eight_pow (N + 2) (by omega)
          have h1 : 6 * π * ((N + 2 : ℕ) : ℝ) * (ArithmeticFunction.sigma 3 (N + 2) : ℝ) * r ^ (N + 2) ≤
              6 * π * ((N + 2 : ℕ) : ℝ) ^ 5 * r ^ (N + 2) := by
            have hA : ((N + 2 : ℕ) : ℝ) * (ArithmeticFunction.sigma 3 (N + 2) : ℝ) ≤
                ((N + 2 : ℕ) : ℝ) ^ 5 := by
              calc ((N + 2 : ℕ) : ℝ) * (ArithmeticFunction.sigma 3 (N + 2) : ℝ)
                  ≤ ((N + 2 : ℕ) : ℝ) * ((N + 2 : ℕ) : ℝ) ^ 4 := by gcongr
                _ = ((N + 2 : ℕ) : ℝ) ^ 5 := by ring
            calc 6 * π * ((N + 2 : ℕ) : ℝ) * (ArithmeticFunction.sigma 3 (N + 2) : ℝ) * r ^ (N + 2)
                = 6 * π * (((N + 2 : ℕ) : ℝ) * (ArithmeticFunction.sigma 3 (N + 2) : ℝ)) * r ^ (N + 2) := by ring
              _ ≤ 6 * π * ((N + 2 : ℕ) : ℝ) ^ 5 * r ^ (N + 2) := by gcongr
          have h2 : 6 * π * ((N + 2 : ℕ) : ℝ) ^ 5 * r ^ (N + 2) ≤ 6 * π * (8 : ℝ) ^ (N + 2) * r ^ (N + 2) := by
            gcongr
          refine (h1.trans h2).trans_eq ?_
          rw [mul_pow, pow_add, pow_add]; ring
      _ = (6 * π * (8 * r) ^ 2) * (1 - 8 * r)⁻¹ := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one (by linarith) (by linarith)]
      _ = 6 * π * (8 * r) ^ 2 / (1 - 8 * r) := by rw [div_eq_mul_inv]
  have htail_lt : 6 * π * (8 * r) ^ 2 / (1 - 8 * r) < 6 * π * r := by
    rw [div_lt_iff₀ (by linarith)]
    have h6pr : 0 < 6 * π * r := by positivity [Real.pi_pos]
    nlinarith
  rw [hf0]
  have htail_ge : -(6 * π * (8 * r) ^ 2 / (1 - 8 * r)) ≤ ∑' N : ℕ, f' (N + 1) t :=
    neg_le_of_abs_le (by simpa [Real.norm_eq_abs] using htail_le)
  linarith

private lemma E4m3Real_t1 : E4m3Real t1Val = 0 := by
  have h4_0 : (E₄ : ℍ → ℂ) (mul3 tau1) = 0 := by
    let rho : ℍ := ⟨1 / 2 + Complex.I * (Real.sqrt 3 / 2), by simp⟩
    have hmul3 : mul3 tau1 = ModularGroup.T • rho := by
      ext; rw [UpperHalfPlane.modular_T_smul]; simp [mul3, tau1, rho]; ring
    have hS : ModularGroup.S • rho = ModularGroup.T⁻¹ • rho := by
      ext
      have hS1 : ((ModularGroup.S • rho : ℍ) : ℂ) = -(rho : ℂ)⁻¹ := by
        have h := congrArg UpperHalfPlane.coe (UpperHalfPlane.modular_S_smul rho)
        simpa using h
      have hT1 := T_inv_smul_coe rho
      rw [hS1, hT1]
      have hne : (rho : ℂ) ≠ 0 := rho.ne_zero
      have hprod : (rho : ℂ) * (1 - (rho : ℂ)) = 1 := by
        simp only [rho]
        have hs3 : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
          rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
        ring_nf
        rw [Complex.I_sq, hs3]; ring
      have hinv : (rho : ℂ)⁻¹ = 1 - (rho : ℂ) := by
        apply mul_left_cancel₀ hne; rw [mul_inv_cancel₀ hne, hprod]
      rw [hinv]; ring
    have hE4_S : (E₄ : ℍ → ℂ) (ModularGroup.S • rho) = (rho : ℂ) ^ 4 * (E₄ : ℍ → ℂ) rho := by
      have h1 : ((E₄ : ℍ → ℂ) ∣[(4 : ℤ)] ModularGroup.S) rho = (E₄ : ℍ → ℂ) rho :=
        congrFun (SlashInvariantFormClass.slash_action_eq E₄ _ ⟨ModularGroup.S, rfl⟩) rho
      simp only [ModularForm.SL_slash_apply, denom_SL_eq] at h1
      have h10 : (ModularGroup.S : SL(2, ℤ)) 1 0 = 1 := by decide
      have h11 : (ModularGroup.S : SL(2, ℤ)) 1 1 = 0 := by decide
      rw [h10, h11] at h1
      simp only [Int.cast_one, one_mul, Int.cast_zero, add_zero] at h1
      have hne : (rho : ℂ) ≠ 0 := rho.ne_zero
      have hpow : (rho : ℂ) ^ (-4 : ℤ) = ((rho : ℂ) ^ 4)⁻¹ := by norm_cast
      rw [hpow] at h1
      calc (E₄ : ℍ → ℂ) (ModularGroup.S • rho)
          = (rho : ℂ) ^ 4 * ((E₄ : ℍ → ℂ) (ModularGroup.S • rho) * ((rho : ℂ) ^ 4)⁻¹) := by
            field_simp [pow_ne_zero 4 hne]
        _ = (rho : ℂ) ^ 4 * (E₄ : ℍ → ℂ) rho := by rw [h1]
    rw [hS, E4_T_inv_smul] at hE4_S
    have hrho4 : (rho : ℂ) ^ 4 ≠ 1 := by
      intro h1
      have hs3 : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
        rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
      have hs3_3 : (Real.sqrt 3 : ℂ) ^ 3 = 3 * Real.sqrt 3 := by
        linear_combination (Real.sqrt 3 : ℂ) * hs3
      have hs3_4 : (Real.sqrt 3 : ℂ) ^ 4 = 9 := by
        linear_combination ((Real.sqrt 3 : ℂ) ^ 2 + 3) * hs3
      have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
      have hI3 : Complex.I ^ 3 = -Complex.I := by linear_combination Complex.I * hI2
      have hI4 : Complex.I ^ 4 = 1 := by linear_combination (Complex.I ^ 2 - 1) * hI2
      have hval : (rho : ℂ) ^ 4 = -1 / 2 - Complex.I * (Real.sqrt 3 / 2) := by
        simp only [rho]
        ring_nf
        rw [hI4, hI3, hI2, hs3_4, hs3_3, hs3]; ring
      have hre := congrArg Complex.re (hval.symm.trans h1)
      simp at hre
      norm_num at hre
    have hE4_rho : (E₄ : ℍ → ℂ) rho = 0 := by
      have : ((rho : ℂ) ^ 4 - 1) * (E₄ : ℍ → ℂ) rho = 0 := by linear_combination hE4_S.symm
      exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hrho4)
    have hE4_T : (E₄ : ℍ → ℂ) (ModularGroup.T • rho) = (E₄ : ℍ → ℂ) rho := by
      have h1 : ((E₄ : ℍ → ℂ) ∣[(4 : ℤ)] ModularGroup.T) rho = (E₄ : ℍ → ℂ) rho :=
        congrFun (SlashInvariantFormClass.slash_action_eq E₄ _ ⟨ModularGroup.T, rfl⟩) rho
      simp only [ModularForm.SL_slash_apply, denom_SL_eq] at h1
      have h10 : (ModularGroup.T : SL(2, ℤ)) 1 0 = 0 := by decide
      have h11 : (ModularGroup.T : SL(2, ℤ)) 1 1 = 1 := by decide
      rw [h10, h11] at h1
      simpa using h1
    rw [hmul3, hE4_T, hE4_rho]
  simp only [E4m3Real, t1Val_pos, ↓reduceDIte, tauLine3_t1, h4_0, Complex.zero_re]

private lemma E4m3Real_pos {t : ℝ} (ht : t1Val < t) : 0 < E4m3Real t := by
  have hmono : StrictMonoOn E4m3Real (Set.Ici t1Val) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici t1Val) ?_ ?_
    · exact fun s hs => (hasDerivAt_E4m3Real_pos hs).choose_spec.2.continuousAt.continuousWithinAt
    · intro s hs
      have h1 : t1Val ≤ s := le_of_lt (by simpa [interior_Ici] using hs)
      obtain ⟨d, hd_pos, hd⟩ := hasDerivAt_E4m3Real_pos h1
      rwa [hd.deriv]
  rw [← E4m3Real_t1]
  exact hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr (le_of_lt ht)) ht

private lemma E2sReal_ne_zero {t : ℝ} (ht : t1Val < t) : E2sReal t ≠ 0 := by
  have ht_pos : 0 < t := lt_trans t1Val_pos ht
  intro h0
  have hE2s : E2star (tauLine3 t ht_pos) = 0 := by rw [E2star_tauLine3_eq ht_pos, h0]; simp
  have hdel := delta_mul3_identity (tauLine3 t ht_pos)
  rw [hE2s] at hdel
  have hE4_pow : ((E₄ : ℍ → ℂ) (tauLine3 t ht_pos)) ^ 4 = 0 := by
    linear_combination -hdel
  have hE4_0 : (E₄ : ℍ → ℂ) (tauLine3 t ht_pos) = 0 := eq_zero_of_pow_eq_zero hE4_pow
  have hadd := E4_add_nine_E4_mul3 (tauLine3 t ht_pos)
  rw [hE2s, hE4_0] at hadd
  have hE4_3 : (E₄ : ℍ → ℂ) (mul3 (tauLine3 t ht_pos)) = 0 := by linear_combination hadd / 9
  have hre : E4m3Real t = 0 := by simp [E4m3Real, ht_pos, hE4_3]
  linarith [E4m3Real_pos ht]

private lemma E2sReal_pos {t : ℝ} (ht : t1Val < t) : 0 < E2sReal t := by
  have hpos0 : 0 < E2sReal t0Val := by
    have hq_lt : ‖Function.Periodic.qParam (1 : ℝ) tau0‖ < 315 / 10000 := by
      rw [qParam_tau0_norm]; exact exp_neg_pi_sqrt11_div_3_lt
    have h1 := (E2star_re_pos_of_q_lt tau0 hq_lt).1
    simpa [E2sReal, t0Val_pos, tauLine3_t0] using h1
  have hcont : ContinuousOn E2sReal (Set.Ioi t1Val) := by
    intro s hs
    have hs_pos : 0 < s := lt_trans t1Val_pos hs
    exact (hasDerivAt_comp_tauLine3 E2star_mdiff hs_pos).continuousAt.continuousWithinAt
  by_contra hle
  push Not at hle
  have hneg : E2sReal t < 0 := lt_of_le_of_ne hle (E2sReal_ne_zero ht)
  by_cases hcmp : t ≤ t0Val
  · have hsub : Set.Icc t t0Val ⊆ Set.Ioi t1Val := fun s hs => lt_of_lt_of_le ht hs.1
    have hmem : (0 : ℝ) ∈ Set.Icc (E2sReal t) (E2sReal t0Val) := ⟨hneg.le, hpos0.le⟩
    obtain ⟨c, hc_mem, hc0⟩ := intermediate_value_Icc hcmp (hcont.mono hsub) hmem
    exact E2sReal_ne_zero (hsub hc_mem) hc0
  · have hcmp' : t0Val ≤ t := le_of_not_ge hcmp
    have hsub : Set.Icc t0Val t ⊆ Set.Ioi t1Val := fun s hs => lt_of_lt_of_le t1Val_lt_t0Val hs.1
    have hmem : (0 : ℝ) ∈ Set.Icc (E2sReal t) (E2sReal t0Val) := ⟨hneg.le, hpos0.le⟩
    obtain ⟨c, hc_mem, hc0⟩ := intermediate_value_Icc' hcmp' (hcont.mono hsub) hmem
    exact E2sReal_ne_zero (hsub hc_mem) hc0

private lemma hasDerivAt_hReal {t : ℝ} (ht : 0 < t) :
    HasDerivAt hReal (2 * π * hReal t * E2sReal t) t := by
  have hd := hasDerivAt_comp_tauLine3 hMod_mdiff ht
  have hval : -2 * π * (D_op hMod (tauLine3 t ht)).re = 2 * π * hReal t * E2sReal t := by
    rw [D_hMod, hMod_tauLine3_eq ht, E2star_tauLine3_eq ht]
    have : (-(hReal t : ℂ) * (E2sReal t : ℂ)).re = -(hReal t * E2sReal t) := by
      rw [← Complex.ofReal_neg, ← Complex.ofReal_mul, Complex.ofReal_re]; ring
    rw [this]; ring
  rwa [hval] at hd

private lemma hReal_t1 : hReal t1Val = -27 := by
  simp only [hReal, t1Val_pos, ↓reduceDIte, tauLine3_t1, hMod_tau1]; norm_num

private lemma hReal_t0 : hReal t0Val = -(23 + 4 * Real.sqrt 33) := by
  simp only [hReal, t0Val_pos, ↓reduceDIte, tauLine3_t0, hMod_tau0, Complex.neg_re, Complex.ofReal_re]

private lemma hReal_strictAnti : StrictAntiOn hReal (Set.Ici t1Val) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici t1Val) ?_ ?_
  · exact fun s hs => (hasDerivAt_hReal (lt_of_lt_of_le t1Val_pos hs)).continuousAt.continuousWithinAt
  · intro s hs
    have hs1 : t1Val < s := by simpa [interior_Ici] using hs
    have hs0 : 0 < s := lt_trans t1Val_pos hs1
    rw [(hasDerivAt_hReal hs0).deriv]
    have h1 : 0 < 2 * π * E2sReal s := mul_pos (by positivity [Real.pi_pos]) (E2sReal_pos hs1)
    have h2 : hReal s < 0 := hReal_neg hs0
    nlinarith

private lemma hReal_bounds {t : ℝ} (ht1 : t1Val < t) (ht0 : t ≤ t0Val) :
    -(23 + 4 * Real.sqrt 33) ≤ hReal t ∧ hReal t < -27 := by
  refine ⟨?_, ?_⟩
  · rw [← hReal_t0]
    by_cases heq : t = t0Val
    · rw [heq]
    · exact (hReal_strictAnti (le_of_lt ht1) (le_of_lt t1Val_lt_t0Val) (lt_of_le_of_ne ht0 heq)).le
  · rw [← hReal_t1]
    exact hReal_strictAnti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr (le_of_lt ht1)) ht1

private lemma xReal_abs_lt_54 {t : ℝ} (ht1 : t1Val < t) (ht0 : t ≤ t0Val) :
    |xReal t| < 54 ∧ xReal t ≠ 0 := by
  have ⟨hlo, hhi⟩ := hReal_bounds ht1 ht0
  have hs33 : Real.sqrt 33 < 6 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hgt : -47 < hReal t := by linarith
  have hu_neg : hReal t + 27 < 0 := by linarith
  have hu_gt : -20 < hReal t + 27 := by linarith
  have hh_lt : hReal t < -27 := hhi
  have hh_ne : hReal t ≠ 0 := by linarith
  refine ⟨?_, div_ne_zero (pow_ne_zero 2 hu_neg.ne) hh_ne⟩
  unfold xReal
  rw [abs_div, abs_pow, abs_of_neg hu_neg, abs_of_neg (show hReal t < 0 by linarith),
    div_lt_iff₀ (by linarith)]
  nlinarith

/-! #### Section 3C: Differential system and `D^3 F = calE4Real` on `(t1Val, t0Val]` -/

private lemma hasDerivAt_bReal {t : ℝ} (ht : t1Val < t) :
    HasDerivAt bReal
      (-2 * π * ((bReal t ^ 2 - E2sReal t ^ 2 * (hReal t + 3) / (hReal t + 27)) / 4)) t := by
  have ht0 : 0 < t := lt_trans t1Val_pos ht
  have hd := hasDerivAt_comp_tauLine3 (mdiff_comp_mul3 E2_mdifferentiable) ht0
  have hD_comp : D_op (fun w : ℍ => E2 (mul3 w)) (tauLine3 t ht0) =
      3 * D_op E2 (mul3 (tauLine3 t ht0)) := by
    have hdiff : DifferentiableAt ℂ (E2 ∘ ofComplex) (mul3 (tauLine3 t ht0) : ℂ) :=
      (UpperHalfPlane.mdifferentiable_iff.mp E2_mdifferentiable).differentiableAt
        (isOpen_upperHalfPlaneSet.mem_nhds (mul3 (tauLine3 t ht0)).im_pos)
    have hlin : HasDerivAt (fun w : ℂ => (3 : ℂ) * w) 3 (tauLine3 t ht0 : ℂ) := by
      simpa using (hasDerivAt_id (tauLine3 t ht0 : ℂ)).const_mul (3 : ℂ)
    have hcomp : ((fun w : ℍ => E2 (mul3 w)) ∘ ofComplex) =ᶠ[𝓝 (tauLine3 t ht0 : ℂ)]
        ((E2 ∘ ofComplex) ∘ fun w : ℂ => (3 : ℂ) * w) := by
      filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds (tauLine3 t ht0).im_pos] with w hw
      have hw3 : 0 < ((3 : ℂ) * w).im := by simp [hw]
      simp [Function.comp_apply, ofComplex_apply_of_im_pos hw, ofComplex_apply_of_im_pos hw3, mul3]
    have hd1 := (hdiff.hasDerivAt.comp (tauLine3 t ht0 : ℂ) hlin).deriv
    rw [D_op, normalizedDerivOfComplex, hcomp.deriv_eq, hd1, D_op, normalizedDerivOfComplex]
    simp only [mul3_coe]; ring
  have hh27 : hReal t + 27 ≠ 0 := by
    have : hReal t < -27 := by rw [← hReal_t1]; exact hReal_strictAnti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr (le_of_lt ht)) ht
    linarith
  have hh27C : hMod (tauLine3 t ht0) + 27 ≠ 0 := by
    rw [hMod_tauLine3_eq ht0]; exact_mod_cast hh27
  have hval : -2 * π * (D_op (fun w : ℍ => E2 (mul3 w)) (tauLine3 t ht0)).re =
      -2 * π * ((bReal t ^ 2 - E2sReal t ^ 2 * (hReal t + 3) / (hReal t + 27)) / 4) := by
    rw [hD_comp, ramanujan_D_E2, E4_mul3_eq_E2star_sq_mul _ hh27C,
      E2_mul3_tauLine3_eq ht0, E2star_tauLine3_eq ht0, hMod_tauLine3_eq ht0]
    have hC : (3 * (((bReal t : ℂ) ^ 2 - (E2sReal t : ℂ) ^ 2 * ((hReal t : ℂ) + 3) / ((hReal t : ℂ) + 27)) / 12)) =
        ((((bReal t ^ 2 - E2sReal t ^ 2 * (hReal t + 3) / (hReal t + 27)) / 4 : ℝ)) : ℂ) := by
      push_cast; ring
    rw [hC, Complex.ofReal_re]
  rwa [hval] at hd

private lemma hasDerivAt_E2sReal {t : ℝ} (ht : t1Val < t) :
    HasDerivAt E2sReal
      (-2 * π * (bReal t * E2sReal t / 2 + E2sReal t ^ 2 * (9 - hReal t) / (2 * (hReal t + 27)))) t := by
  have ht0 : 0 < t := lt_trans t1Val_pos ht
  have hd := hasDerivAt_comp_tauLine3 E2star_mdiff ht0
  have hD_comp : D_op (fun w : ℍ => E2 (mul3 w)) (tauLine3 t ht0) =
      3 * D_op E2 (mul3 (tauLine3 t ht0)) := by
    have hdiff : DifferentiableAt ℂ (E2 ∘ ofComplex) (mul3 (tauLine3 t ht0) : ℂ) :=
      (UpperHalfPlane.mdifferentiable_iff.mp E2_mdifferentiable).differentiableAt
        (isOpen_upperHalfPlaneSet.mem_nhds (mul3 (tauLine3 t ht0)).im_pos)
    have hlin : HasDerivAt (fun w : ℂ => (3 : ℂ) * w) 3 (tauLine3 t ht0 : ℂ) := by
      simpa using (hasDerivAt_id (tauLine3 t ht0 : ℂ)).const_mul (3 : ℂ)
    have hcomp : ((fun w : ℍ => E2 (mul3 w)) ∘ ofComplex) =ᶠ[𝓝 (tauLine3 t ht0 : ℂ)]
        ((E2 ∘ ofComplex) ∘ fun w : ℂ => (3 : ℂ) * w) := by
      filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds (tauLine3 t ht0).im_pos] with w hw
      have hw3 : 0 < ((3 : ℂ) * w).im := by simp [hw]
      simp [Function.comp_apply, ofComplex_apply_of_im_pos hw, ofComplex_apply_of_im_pos hw3, mul3]
    have hd1 := (hdiff.hasDerivAt.comp (tauLine3 t ht0 : ℂ) hlin).deriv
    rw [D_op, normalizedDerivOfComplex, hcomp.deriv_eq, hd1, D_op, normalizedDerivOfComplex]
    simp only [mul3_coe]; ring
  have hD_E2s : D_op E2star (tauLine3 t ht0) =
      (9 * (E2 (mul3 (tauLine3 t ht0)) ^ 2 - (E₄ : ℍ → ℂ) (mul3 (tauLine3 t ht0))) -
        (E2 (tauLine3 t ht0) ^ 2 - (E₄ : ℍ → ℂ) (tauLine3 t ht0))) / 24 := by
    have h1 := congrFun (normalizedDerivOfComplex_smul (2 : ℂ)⁻¹
      ((3 : ℂ) • (fun w : ℍ => E2 (mul3 w)) - E2)
      (((mdiff_comp_mul3 E2_mdifferentiable).const_smul (3 : ℂ)).sub E2_mdifferentiable)) (tauLine3 t ht0)
    have h2 := congrFun (normalizedDerivOfComplex_sub ((3 : ℂ) • (fun w : ℍ => E2 (mul3 w))) E2
      ((mdiff_comp_mul3 E2_mdifferentiable).const_smul (3 : ℂ)) E2_mdifferentiable) (tauLine3 t ht0)
    have h3 := congrFun (normalizedDerivOfComplex_smul (3 : ℂ) (fun w : ℍ => E2 (mul3 w))
      (mdiff_comp_mul3 E2_mdifferentiable)) (tauLine3 t ht0)
    have hfn : E2star = (2 : ℂ)⁻¹ • ((3 : ℂ) • (fun w : ℍ => E2 (mul3 w)) - E2) := by
      ext w; simp [E2star, div_eq_mul_inv, mul_comm]
    rw [D_op, hfn, h1]
    simp only [Pi.smul_apply, smul_eq_mul, Pi.sub_apply] at h2 h3 ⊢
    rw [h2, h3]
    change (2 : ℂ)⁻¹ * (3 * D_op (fun w : ℍ => E2 (mul3 w)) (tauLine3 t ht0) - D_op E2 (tauLine3 t ht0)) = _
    rw [hD_comp, ramanujan_D_E2, ramanujan_D_E2]; ring
  have hh27 : hReal t + 27 ≠ 0 := by
    have : hReal t < -27 := by rw [← hReal_t1]; exact hReal_strictAnti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr (le_of_lt ht)) ht
    linarith
  have hh27C : hMod (tauLine3 t ht0) + 27 ≠ 0 := by
    rw [hMod_tauLine3_eq ht0]; exact_mod_cast hh27
  have hE2_1 : E2 (tauLine3 t ht0) = (3 * bReal t - 2 * E2sReal t : ℂ) := by
    have hdef : E2star (tauLine3 t ht0) = (3 * E2 (mul3 (tauLine3 t ht0)) - E2 (tauLine3 t ht0)) / 2 := rfl
    rw [E2star_tauLine3_eq ht0, E2_mul3_tauLine3_eq ht0] at hdef
    linear_combination 2 * hdef
  have hval : -2 * π * (D_op E2star (tauLine3 t ht0)).re =
      -2 * π * (bReal t * E2sReal t / 2 + E2sReal t ^ 2 * (9 - hReal t) / (2 * (hReal t + 27))) := by
    rw [hD_E2s, E4_eq_E2star_sq_mul _ hh27C, E4_mul3_eq_E2star_sq_mul _ hh27C,
      E2_mul3_tauLine3_eq ht0, hE2_1, E2star_tauLine3_eq ht0, hMod_tauLine3_eq ht0]
    have hC : (9 * ((bReal t : ℂ) ^ 2 - (E2sReal t : ℂ) ^ 2 * ((hReal t : ℂ) + 3) / ((hReal t : ℂ) + 27)) -
        ((3 * (bReal t : ℂ) - 2 * (E2sReal t : ℂ)) ^ 2 -
          (E2sReal t : ℂ) ^ 2 * ((hReal t : ℂ) + 243) / ((hReal t : ℂ) + 27))) / 24 =
        ((bReal t * E2sReal t / 2 + E2sReal t ^ 2 * (9 - hReal t) / (2 * (hReal t + 27)) : ℝ) : ℂ) := by
      have hh27C' : ((hReal t : ℂ) + 27) ≠ 0 := by exact_mod_cast hh27
      push_cast; field_simp [hh27C']; ring
    rw [hC, Complex.ofReal_re]
  rwa [hval] at hd

private lemma hasDerivAt_xReal {t : ℝ} (ht : t1Val < t) :
    HasDerivAt xReal (-2 * π * (xReal t * (54 / (hReal t + 27) - 1) * E2sReal t)) t := by
  have ht0 : 0 < t := lt_trans t1Val_pos ht
  have hh_ne : hReal t ≠ 0 := (hReal_neg ht0).ne
  have hu_ne : hReal t + 27 ≠ 0 := by
    have : hReal t < -27 := by rw [← hReal_t1]; exact hReal_strictAnti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr (le_of_lt ht)) ht
    linarith
  have hd_h := hasDerivAt_hReal ht0
  have hd_u : HasDerivAt (fun s => hReal s + 27) (2 * π * hReal t * E2sReal t) t := by
    simpa using hd_h.add_const 27
  have hd_x := (hd_u.pow 2).div hd_h hh_ne
  have hval : ((2 * (hReal t + 27) ^ 1 * (2 * π * hReal t * E2sReal t)) * hReal t -
      (hReal t + 27) ^ 2 * (2 * π * hReal t * E2sReal t)) / hReal t ^ 2 =
      -2 * π * (xReal t * (54 / (hReal t + 27) - 1) * E2sReal t) := by
    unfold xReal; field_simp [hh_ne, hu_ne]; ring
  simpa only [xReal] using (hval ▸ hd_x)

private lemma hasDerivAt_ySer_comp_xReal (m : ℕ) {t : ℝ} (ht1 : t1Val < t) (ht0 : t ≤ t0Val) :
    HasDerivAt (fun s => ySer m (xReal s))
      (-2 * π * (ySer (m + 1) (xReal t) * (54 / (hReal t + 27) - 1) * E2sReal t)) t := by
  have ⟨hx54, hx0⟩ := xReal_abs_lt_54 ht1 ht0
  have hd_y := hasDerivAt_ySer m (by linarith : |xReal t| < 108) hx0
  have hd_x := hasDerivAt_xReal ht1
  have hcomp := hd_y.comp t hd_x
  have hval : ySer (m + 1) (xReal t) / xReal t *
      (-2 * π * (xReal t * (54 / (hReal t + 27) - 1) * E2sReal t)) =
      -2 * π * (ySer (m + 1) (xReal t) * (54 / (hReal t + 27) - 1) * E2sReal t) := by
    field_simp [hx0]
  rwa [hval] at hcomp

noncomputable def F_fn (t : ℝ) : ℝ :=
  ySer 0 (xReal t) / E2sReal t

noncomputable def DF_fn (t : ℝ) : ℝ :=
  let u := hReal t + 27
  let E := E2sReal t
  let b := bReal t
  (-18 / u - b / (2 * E) + 1 / 2) * ySer 0 (xReal t) + (54 / u - 1) * ySer 1 (xReal t)

noncomputable def D2F_fn (t : ℝ) : ℝ :=
  let u := hReal t + 27
  let E := E2sReal t
  let b := bReal t
  (486 * E / u ^ 2 + 9 * b / u - 21 * E / u + b ^ 2 / (8 * E) - b / 4 + E / 8) * ySer 0 (xReal t) +
  (-2430 * E / u ^ 2 - 27 * b / u + 99 * E / u + b / 2 - E / 2) * ySer 1 (xReal t) +
  (2916 * E / u ^ 2 - 108 * E / u + E) * ySer 2 (xReal t)

noncomputable def H_fn (t : ℝ) : ℝ :=
  DF_fn t - F_fn t / (-2 * π * t)

private lemma hasDerivAt_F_fn {t : ℝ} (ht1 : t1Val < t) (ht0 : t ≤ t0Val) :
    HasDerivAt F_fn (-2 * π * DF_fn t) t := by
  have hE_ne : E2sReal t ≠ 0 := (E2sReal_pos ht1).ne'
  have hu_ne : hReal t + 27 ≠ 0 := by linarith [(hReal_bounds ht1 ht0).2]
  have hd_y0 := hasDerivAt_ySer_comp_xReal 0 ht1 ht0
  have hd_E := hasDerivAt_E2sReal ht1
  have hd := hd_y0.div hd_E hE_ne
  have hval : ((-2 * π * (ySer 1 (xReal t) * (54 / (hReal t + 27) - 1) * E2sReal t)) * E2sReal t -
      ySer 0 (xReal t) * (-2 * π * (bReal t * E2sReal t / 2 +
        E2sReal t ^ 2 * (9 - hReal t) / (2 * (hReal t + 27))))) / E2sReal t ^ 2 =
      -2 * π * DF_fn t := by
    simp only [DF_fn]
    field_simp [hE_ne, hu_ne]; ring
  simpa only [F_fn] using (hval ▸ hd)

private lemma hasDerivAt_DF_fn {t : ℝ} (ht1 : t1Val < t) (ht0 : t ≤ t0Val) :
    HasDerivAt DF_fn (-2 * π * D2F_fn t) t := by
  have ht_pos : 0 < t := lt_trans t1Val_pos ht1
  have hE_ne : E2sReal t ≠ 0 := (E2sReal_pos ht1).ne'
  have hu_ne : hReal t + 27 ≠ 0 := by linarith [(hReal_bounds ht1 ht0).2]
  have hd_u : HasDerivAt (fun s => hReal s + 27) (2 * π * hReal t * E2sReal t) t := by
    simpa using (hasDerivAt_hReal ht_pos).add_const 27
  have hd_E := hasDerivAt_E2sReal ht1
  have hd_b := hasDerivAt_bReal ht1
  have hd_y0 := hasDerivAt_ySer_comp_xReal 0 ht1 ht0
  have hd_y1 := hasDerivAt_ySer_comp_xReal 1 ht1 ht0
  have hd_c0 : HasDerivAt (fun s => -18 / (hReal s + 27) - bReal s / (2 * E2sReal s) + 1 / 2)
      (((-18 : ℝ) * -(2 * π * hReal t * E2sReal t) / (hReal t + 27) ^ 2) -
       (((-2 * π * ((bReal t ^ 2 - E2sReal t ^ 2 * (hReal t + 3) / (hReal t + 27)) / 4)) * (2 * E2sReal t) -
         bReal t * (2 * (-2 * π * (bReal t * E2sReal t / 2 +
           E2sReal t ^ 2 * (9 - hReal t) / (2 * (hReal t + 27)))))) / (2 * E2sReal t) ^ 2)) t := by
    have h1 : HasDerivAt (fun s => -18 / (hReal s + 27))
        ((-18 : ℝ) * -(2 * π * hReal t * E2sReal t) / (hReal t + 27) ^ 2) t := by
      have h1a := (hd_u.fun_inv hu_ne).const_mul (-18 : ℝ)
      have hfn : (fun s => (-18 : ℝ) * (hReal s + 27)⁻¹) = (fun s => -18 / (hReal s + 27)) := by
        ext s; rw [div_eq_mul_inv]
      have hv : (-18 : ℝ) * (-(2 * π * hReal t * E2sReal t) / (hReal t + 27) ^ 2) =
          (-18 : ℝ) * -(2 * π * hReal t * E2sReal t) / (hReal t + 27) ^ 2 := by ring
      rwa [hfn, hv] at h1a
    have h2 : HasDerivAt (fun s => bReal s / (2 * E2sReal s)) _ t :=
      hd_b.fun_div (hd_E.const_mul 2) (mul_ne_zero two_ne_zero hE_ne)
    simpa using (h1.fun_sub h2).add_const (1 / 2 : ℝ)
  have hd_c1 : HasDerivAt (fun s => 54 / (hReal s + 27) - 1)
      ((54 : ℝ) * -(2 * π * hReal t * E2sReal t) / (hReal t + 27) ^ 2) t := by
    have h1a := (hd_u.fun_inv hu_ne).const_mul (54 : ℝ)
    have hfn : (fun s => (54 : ℝ) * (hReal s + 27)⁻¹) = (fun s => 54 / (hReal s + 27)) := by
      ext s; rw [div_eq_mul_inv]
    have hv : (54 : ℝ) * (-(2 * π * hReal t * E2sReal t) / (hReal t + 27) ^ 2) =
        (54 : ℝ) * -(2 * π * hReal t * E2sReal t) / (hReal t + 27) ^ 2 := by ring
    rw [hfn, hv] at h1a
    simpa using h1a.sub_const 1
  have hd_tot := (hd_c0.fun_mul hd_y0).fun_add (hd_c1.fun_mul hd_y1)
  exact hd_tot.congr_deriv (by
    simp only [D2F_fn, Nat.zero_add]
    field_simp [hE_ne, hu_ne]; ring)

set_option maxHeartbeats 400000 in
private lemma hasDerivAt_D2F_fn {t : ℝ} (ht1 : t1Val < t) (ht0 : t ≤ t0Val) :
    HasDerivAt D2F_fn (-2 * π * ((9 * E4m3Real t - E4Real t) / 8)) t := by
  have ht_pos : 0 < t := lt_trans t1Val_pos ht1
  have hE_ne : E2sReal t ≠ 0 := (E2sReal_pos ht1).ne'
  have hu_ne : hReal t + 27 ≠ 0 := by linarith [(hReal_bounds ht1 ht0).2]
  have hh_ne : hReal t ≠ 0 := (hReal_neg ht_pos).ne
  have ⟨hx54, _⟩ := xReal_abs_lt_54 ht1 ht0
  have hd_u : HasDerivAt (fun s => hReal s + 27) (2 * π * hReal t * E2sReal t) t := by
    simpa using (hasDerivAt_hReal ht_pos).add_const 27
  have hd_E := hasDerivAt_E2sReal ht1
  have hd_b := hasDerivAt_bReal ht1
  have hd_y0 := hasDerivAt_ySer_comp_xReal 0 ht1 ht0
  have hd_y1 := hasDerivAt_ySer_comp_xReal 1 ht1 ht0
  have hd_y2 := hasDerivAt_ySer_comp_xReal 2 ht1 ht0
  have hd_u2 : HasDerivAt (fun s => (hReal s + 27) ^ 2)
      (2 * (hReal t + 27) * (2 * π * hReal t * E2sReal t)) t := by
    simpa [pow_one] using hd_u.fun_pow 2
  have hd_E_u2 := hd_E.fun_div hd_u2 (pow_ne_zero 2 hu_ne)
  have hd_b_u := hd_b.fun_div hd_u hu_ne
  have hd_E_u := hd_E.fun_div hd_u hu_ne
  have hd_b2_8E := (hd_b.fun_pow 2).fun_div (hd_E.const_mul 8) (mul_ne_zero (by norm_num) hE_ne)
  have hd_A0 := (((((hd_E_u2.const_mul 486).fun_add (hd_b_u.const_mul 9)).fun_sub
    (hd_E_u.const_mul 21)).fun_add hd_b2_8E).fun_sub (hd_b.div_const 4)).fun_add (hd_E.div_const 8)
  have hd_A1 := ((((hd_E_u2.const_mul (-2430)).fun_sub (hd_b_u.const_mul 27)).fun_add
    (hd_E_u.const_mul 99)).fun_add (hd_b.div_const 2)).fun_sub (hd_E.div_const 2)
  have hd_A2 := ((hd_E_u2.const_mul 2916).fun_sub (hd_E_u.const_mul 108)).fun_add hd_E
  have hd_tot := ((hd_A0.fun_mul hd_y0).fun_add (hd_A1.fun_mul hd_y1)).fun_add (hd_A2.fun_mul hd_y2)
  have hE4_comb : (9 * E4m3Real t - E4Real t) / 8 =
      E2sReal t ^ 2 * (hReal t - 27) / (hReal t + 27) := by
    have hh27C : hMod (tauLine3 t ht_pos) + 27 ≠ 0 := by
      rw [hMod_tauLine3_eq ht_pos]; exact_mod_cast hu_ne
    have hC := E4_comb_eq_E2star_sq_mul (tauLine3 t ht_pos) hh27C
    rw [E4_mul3_tauLine3_eq ht_pos, E4_tauLine3_eq ht_pos,
      E2star_tauLine3_eq ht_pos, hMod_tauLine3_eq ht_pos] at hC
    exact_mod_cast hC
  have hode := ySer_ode (by linarith : |xReal t| < 108)
  have hode' : -(hReal t - 27) ^ 2 * ySer 3 (xReal t) =
      (hReal t + 27) ^ 2 + 108 * hReal t *
        ((3 / 2 : ℝ) * ySer 2 (xReal t) - (13 / 18 : ℝ) * ySer 1 (xReal t) +
          (1 / 9 : ℝ) * ySer 0 (xReal t)) := by
    unfold xReal at hode
    have hmul := congrArg (· * (108 * hReal t)) hode
    have hL : (1 - (hReal t + 27) ^ 2 / hReal t / 108) * (108 * hReal t) = -(hReal t - 27) ^ 2 := by
      field_simp [hh_ne]; ring
    have hR : ((hReal t + 27) ^ 2 / hReal t / 108) * (108 * hReal t) = (hReal t + 27) ^ 2 := by
      field_simp [hh_ne]
    unfold xReal
    linear_combination hmul - ySer 3 ((hReal t + 27) ^ 2 / hReal t) * hL + hR
  have hfn_eq : (fun s =>
      ((486 * (E2sReal s / (hReal s + 27) ^ 2) + 9 * (bReal s / (hReal s + 27)) -
        21 * (E2sReal s / (hReal s + 27)) + bReal s ^ 2 / (8 * E2sReal s) -
        bReal s / 4 + E2sReal s / 8) * ySer 0 (xReal s) +
      (-2430 * (E2sReal s / (hReal s + 27) ^ 2) - 27 * (bReal s / (hReal s + 27)) +
        99 * (E2sReal s / (hReal s + 27)) + bReal s / 2 - E2sReal s / 2) * ySer 1 (xReal s)) +
      (2916 * (E2sReal s / (hReal s + 27) ^ 2) - 108 * (E2sReal s / (hReal s + 27)) + E2sReal s) *
        ySer 2 (xReal s)) = D2F_fn := by
    ext s; simp only [D2F_fn]; ring
  rw [hfn_eq] at hd_tot
  exact hd_tot.congr_deriv (by
    rw [hE4_comb]
    simp only [Nat.zero_add, show (1 + 1 : ℕ) = 2 from rfl, show (2 + 1 : ℕ) = 3 from rfl]
    field_simp [hE_ne, hu_ne]
    linear_combination -512 * E2sReal t ^ 3 * (hReal t - 27) * hode')

private lemma hasDerivAt_L_mul_H_fn {t : ℝ} (ht1 : t1Val < t) (ht0 : t ≤ t0Val) :
    HasDerivAt (fun s : ℝ => (-2 * π * s) * H_fn s) (-2 * π * ((-2 * π * t) * D2F_fn t)) t := by
  have ht_pos : 0 < t := lt_trans t1Val_pos ht1
  have hL_ne : ∀ s : ℝ, 0 < s → (-2 * π * s) ≠ 0 := fun s hs => by
    have : 0 < 2 * π * s := by positivity [Real.pi_pos]
    linarith
  have hd_L : HasDerivAt (fun s : ℝ => -2 * π * s) (-2 * π) t := by
    simpa using (hasDerivAt_id t).const_mul (-2 * π)
  have hd := (hd_L.fun_mul (hasDerivAt_DF_fn ht1 ht0)).fun_sub (hasDerivAt_F_fn ht1 ht0)
  have hval : (-2 * π) * DF_fn t + (-2 * π * t) * (-2 * π * D2F_fn t) - (-2 * π * DF_fn t) =
      -2 * π * ((-2 * π * t) * D2F_fn t) := by ring
  rw [hval] at hd
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioi.mem_nhds ht_pos] with s hs
  have hs' : 0 < s := hs
  unfold H_fn
  field_simp [hL_ne s hs']; ring

/-! #### Section 3D: Right-hand limits at `t1Val` (`t → t1Val⁺`) -/

private lemma tendsto_u_sq_div_E_t1 :
    Tendsto (fun t : ℝ => (hReal t + 27) ^ 2 / E2sReal t) (𝓝[>] t1Val) (𝓝 0) := by
  -- Step 1: (hReal t + 27) / (t - t1Val) → 0
  have hd_h1 : HasDerivAt hReal 0 t1Val := by
    have h := hasDerivAt_hReal t1Val_pos
    have hE1 : E2sReal t1Val = 0 := by
      simp [E2sReal, t1Val_pos, tauLine3_t1, E2star_tau1]
    rw [hE1, mul_zero] at h; exact h
  have hslope_h : Tendsto (fun t : ℝ => (hReal t + 27) / (t - t1Val)) (𝓝[>] t1Val) (𝓝 0) := by
    have h1 := hd_h1.tendsto_slope_zero_right
    have hmap : Tendsto (fun t : ℝ => t - t1Val) (𝓝[>] t1Val) (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      have h0 : Tendsto (fun t : ℝ => t - t1Val) (𝓝 t1Val) (𝓝 0) := by
        simpa using (tendsto_id (x := 𝓝 t1Val)).sub (tendsto_const_nhds (x := t1Val))
      exact ⟨h0.mono_left nhdsWithin_le_nhds,
        eventually_nhdsWithin_of_forall fun t ht => Set.mem_Ioi.mpr (sub_pos.mpr ht)⟩
    have h2 : Tendsto (fun t : ℝ => (t - t1Val)⁻¹ * (hReal t - hReal t1Val)) (𝓝[>] t1Val) (𝓝 0) :=
      (h1.comp hmap).congr fun t => by simp [smul_eq_mul, add_sub_cancel]
    refine h2.congr fun t => by rw [hReal_t1]; ring
  -- Step 2: E4m3Real t / (t - t1Val) → d > 0
  obtain ⟨d, hd_pos, hd_E4⟩ := hasDerivAt_E4m3Real_pos le_rfl
  have hslope_E4 : Tendsto (fun t : ℝ => E4m3Real t / (t - t1Val)) (𝓝[>] t1Val) (𝓝 d) := by
    have h1 := hd_E4.tendsto_slope_zero_right
    have hmap : Tendsto (fun t : ℝ => t - t1Val) (𝓝[>] t1Val) (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      have h0 : Tendsto (fun t : ℝ => t - t1Val) (𝓝 t1Val) (𝓝 0) := by
        simpa using (tendsto_id (x := 𝓝 t1Val)).sub (tendsto_const_nhds (x := t1Val))
      exact ⟨h0.mono_left nhdsWithin_le_nhds,
        eventually_nhdsWithin_of_forall fun t ht => Set.mem_Ioi.mpr (sub_pos.mpr ht)⟩
    have h2 := h1.comp hmap
    refine h2.congr fun t => by simp [smul_eq_mul, E4m3Real_t1, div_eq_inv_mul]
  -- Step 3: (hReal t + 27) / E4m3Real t → 0
  have hquot : Tendsto (fun t : ℝ => (hReal t + 27) / E4m3Real t) (𝓝[>] t1Val) (𝓝 0) := by
    have hdiv := hslope_h.div hslope_E4 hd_pos.ne'
    rw [zero_div] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hne : t - t1Val ≠ 0 := (sub_pos.mpr ht).ne'
    dsimp; field_simp [hne]
  -- Step 4: ((hReal t + 27)^2 / E2sReal t)^2 = (hReal t + 27)^2 * (hReal t + 3) * ((hReal t + 27) / E4m3Real t) → 0
  have hcont_h : Tendsto hReal (𝓝[>] t1Val) (𝓝 (-27)) := by
    rw [← hReal_t1]
    exact (hasDerivAt_hReal t1Val_pos).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hsq_tend : Tendsto (fun t : ℝ => ((hReal t + 27) ^ 2 / E2sReal t) ^ 2) (𝓝[>] t1Val) (𝓝 0) := by
    have hprod := (((hcont_h.add (tendsto_const_nhds (x := (27 : ℝ)))).pow 2).mul
      (hcont_h.add (tendsto_const_nhds (x := (3 : ℝ))))).mul hquot
    have h0 : ((-27 + 27 : ℝ) ^ 2 * (-27 + 3)) * 0 = 0 := by norm_num
    rw [h0] at hprod
    refine hprod.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht_pos : 0 < t := lt_trans t1Val_pos ht
    have hE_ne : E2sReal t ≠ 0 := (E2sReal_pos ht).ne'
    have hu_ne : hReal t + 27 ≠ 0 := by
      have : hReal t < -27 := by rw [← hReal_t1]; exact hReal_strictAnti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr (le_of_lt ht)) ht
      linarith
    have hh27C : hMod (tauLine3 t ht_pos) + 27 ≠ 0 := by
      rw [hMod_tauLine3_eq ht_pos]; exact_mod_cast hu_ne
    have hE4_eq : E4m3Real t = E2sReal t ^ 2 * (hReal t + 3) / (hReal t + 27) := by
      have hC := E4_mul3_eq_E2star_sq_mul (tauLine3 t ht_pos) hh27C
      rw [E4_mul3_tauLine3_eq ht_pos, E2star_tauLine3_eq ht_pos, hMod_tauLine3_eq ht_pos] at hC
      exact_mod_cast hC
    have hE4_ne : E4m3Real t ≠ 0 := (E4m3Real_pos ht).ne'
    rw [hE4_eq]
    have hh3_ne : hReal t + 3 ≠ 0 := by
      intro h3; rw [h3, mul_zero, zero_div] at hE4_eq; exact hE4_ne hE4_eq
    field_simp [hE_ne, hu_ne, hh3_ne]
  have hsqrt : Tendsto (fun t : ℝ => Real.sqrt (((hReal t + 27) ^ 2 / E2sReal t) ^ 2)) (𝓝[>] t1Val) (𝓝 0) := by
    have h0 := (Real.continuous_sqrt.tendsto 0).comp hsq_tend
    rw [Real.sqrt_zero] at h0
    exact h0
  have habs : Tendsto (fun t : ℝ => ‖(hReal t + 27) ^ 2 / E2sReal t‖) (𝓝[>] t1Val) (𝓝 0) :=
    hsqrt.congr fun t => by rw [Real.sqrt_sq_eq_abs, ← Real.norm_eq_abs]
  exact tendsto_zero_iff_norm_tendsto_zero.mpr habs

private lemma tendsto_F_DF_D2F_t1 :
    Tendsto F_fn (𝓝[>] t1Val) (𝓝 0) ∧
    Tendsto H_fn (𝓝[>] t1Val) (𝓝 0) ∧
    Tendsto D2F_fn (𝓝[>] t1Val) (𝓝 0) := by
  have hIoo : Set.Ioo t1Val t0Val ∈ 𝓝[>] t1Val := Ioo_mem_nhdsGT t1Val_lt_t0Val
  have hcont_h : Tendsto hReal (𝓝[>] t1Val) (𝓝 (-27)) := by
    rw [← hReal_t1]
    exact (hasDerivAt_hReal t1Val_pos).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hcont_u : Tendsto (fun t => hReal t + 27) (𝓝[>] t1Val) (𝓝 0) := by
    have h1 := hcont_h.add (tendsto_const_nhds (x := (27 : ℝ)))
    simpa using h1
  have hcont_E : Tendsto E2sReal (𝓝[>] t1Val) (𝓝 0) := by
    have hE1 : E2sReal t1Val = 0 := by simp [E2sReal, t1Val_pos, tauLine3_t1, E2star_tau1]
    rw [← hE1]
    exact (hasDerivAt_comp_tauLine3 E2star_mdiff t1Val_pos).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hcont_b : Tendsto bReal (𝓝[>] t1Val) (𝓝 (bReal t1Val)) :=
    (hasDerivAt_comp_tauLine3 (mdiff_comp_mul3 E2_mdifferentiable) t1Val_pos).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds
  have hu2E := tendsto_u_sq_div_E_t1
  have hkill : ∀ m : ℕ, ∀ g : ℝ → ℝ, Tendsto g (𝓝[>] t1Val) (𝓝 0) →
      Tendsto (fun t => g t * (ySer m (xReal t) / (hReal t + 27) ^ 2)) (𝓝[>] t1Val) (𝓝 0) := by
    intro m g hg
    obtain ⟨C, hC0, hC⟩ := ySer_abs_le m
    have hbound : Tendsto (fun t => |g t| * (C / 27)) (𝓝[>] t1Val) (𝓝 0) := by
      have hg' : Tendsto (fun t => |g t|) (𝓝[>] t1Val) (𝓝 0) := by
        simpa [Real.norm_eq_abs] using tendsto_zero_iff_norm_tendsto_zero.mp hg
      simpa using hg'.mul_const (C / 27)
    refine squeeze_zero_norm' ?_ hbound
    filter_upwards [hIoo] with t ⟨ht1, ht0⟩
    have ⟨hx54, _⟩ := xReal_abs_lt_54 ht1 ht0.le
    have hh_lt : hReal t < -27 := (hReal_bounds ht1 ht0.le).2
    have hu_ne : hReal t + 27 ≠ 0 := by linarith
    have hy_le := hC (xReal t) hx54.le
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow]
    have hx_eq : |xReal t| / |hReal t + 27| ^ 2 = (|hReal t|)⁻¹ := by
      unfold xReal; rw [abs_div, abs_pow, div_div, mul_comm, ← div_div,
        div_self (pow_ne_zero 2 (abs_ne_zero.mpr hu_ne)), one_div]
    have hdiv_le : |ySer m (xReal t)| / |hReal t + 27| ^ 2 ≤ C / 27 := by
      calc |ySer m (xReal t)| / |hReal t + 27| ^ 2
          ≤ (C * |xReal t|) / |hReal t + 27| ^ 2 := by gcongr
        _ = C * (|xReal t| / |hReal t + 27| ^ 2) := by ring
        _ = C * (|hReal t|)⁻¹ := by rw [hx_eq]
        _ ≤ C * (27 : ℝ)⁻¹ := by
            have h27 : (27 : ℝ) ≤ |hReal t| := by rw [abs_of_neg (by linarith)]; linarith
            exact mul_le_mul_of_nonneg_left (inv_anti₀ (by norm_num) h27) hC0
        _ = C / 27 := by rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left hdiv_le (abs_nonneg _)
  have hF : Tendsto F_fn (𝓝[>] t1Val) (𝓝 0) := by
    refine (hkill 0 _ hu2E).congr' ?_
    filter_upwards [hIoo] with t ⟨ht1, ht0⟩
    have hu_ne : hReal t + 27 ≠ 0 := by linarith [(hReal_bounds ht1 ht0.le).2]
    unfold F_fn; field_simp [hu_ne]
  have hDF : Tendsto DF_fn (𝓝[>] t1Val) (𝓝 0) := by
    have hg0 : Tendsto (fun t => (-18 * (hReal t + 27) - bReal t / 2 * ((hReal t + 27) ^ 2 / E2sReal t) +
        (1 / 2 : ℝ) * (hReal t + 27) ^ 2)) (𝓝[>] t1Val) (𝓝 0) := by
      have h1 := (hcont_u.const_mul (-18 : ℝ)).sub ((hcont_b.div_const 2).mul hu2E)
      have h2 := h1.add ((hcont_u.pow 2).const_mul (1 / 2 : ℝ))
      simpa using h2
    have hg1 : Tendsto (fun t => 54 * (hReal t + 27) - (hReal t + 27) ^ 2) (𝓝[>] t1Val) (𝓝 0) := by
      simpa using (hcont_u.const_mul 54).sub (hcont_u.pow 2)
    have hsum := (hkill 0 _ hg0).add (hkill 1 _ hg1)
    rw [add_zero] at hsum
    refine hsum.congr' ?_
    filter_upwards [hIoo] with t ⟨ht1, ht0⟩
    have hu_ne : hReal t + 27 ≠ 0 := by linarith [(hReal_bounds ht1 ht0.le).2]
    have hE_ne : E2sReal t ≠ 0 := (E2sReal_pos ht1).ne'
    simp only [DF_fn]; field_simp [hu_ne, hE_ne]
  have hH : Tendsto H_fn (𝓝[>] t1Val) (𝓝 0) := by
    have hL : Tendsto (fun t : ℝ => -2 * π * t) (𝓝[>] t1Val) (𝓝 (-2 * π * t1Val)) :=
      ((continuous_const.mul continuous_id).tendsto t1Val).mono_left nhdsWithin_le_nhds
    have hL_ne : -2 * π * t1Val ≠ 0 := by
      have : 0 < 2 * π * t1Val := by positivity [Real.pi_pos, t1Val_pos]
      linarith
    have hsub := hDF.sub (hF.div hL hL_ne)
    rw [zero_div, sub_zero] at hsub
    exact hsub
  have hD2F : Tendsto D2F_fn (𝓝[>] t1Val) (𝓝 0) := by
    have hg0 : Tendsto (fun t => 486 * E2sReal t + 9 * bReal t * (hReal t + 27) -
        21 * E2sReal t * (hReal t + 27) + bReal t ^ 2 / 8 * ((hReal t + 27) ^ 2 / E2sReal t) -
        bReal t / 4 * (hReal t + 27) ^ 2 + E2sReal t / 8 * (hReal t + 27) ^ 2) (𝓝[>] t1Val) (𝓝 0) := by
      have h1 := ((hcont_E.const_mul 486).add ((hcont_b.const_mul 9).mul hcont_u)).sub
        ((hcont_E.const_mul 21).mul hcont_u)
      have h2 := h1.add (((hcont_b.pow 2).div_const 8).mul hu2E)
      have h3 := (h2.sub ((hcont_b.div_const 4).mul (hcont_u.pow 2))).add
        ((hcont_E.div_const 8).mul (hcont_u.pow 2))
      simpa using h3
    have hg1 : Tendsto (fun t => -2430 * E2sReal t - 27 * bReal t * (hReal t + 27) +
        99 * E2sReal t * (hReal t + 27) + bReal t / 2 * (hReal t + 27) ^ 2 -
        E2sReal t / 2 * (hReal t + 27) ^ 2) (𝓝[>] t1Val) (𝓝 0) := by
      have h1 := ((hcont_E.const_mul (-2430)).sub ((hcont_b.const_mul 27).mul hcont_u)).add
        ((hcont_E.const_mul 99).mul hcont_u)
      have h2 := (h1.add ((hcont_b.div_const 2).mul (hcont_u.pow 2))).sub
        ((hcont_E.div_const 2).mul (hcont_u.pow 2))
      simpa using h2
    have hg2 : Tendsto (fun t => 2916 * E2sReal t - 108 * E2sReal t * (hReal t + 27) +
        E2sReal t * (hReal t + 27) ^ 2) (𝓝[>] t1Val) (𝓝 0) := by
      have h1 := ((hcont_E.const_mul 2916).sub ((hcont_E.const_mul 108).mul hcont_u)).add
        (hcont_E.mul (hcont_u.pow 2))
      simpa using h1
    have hsum := ((hkill 0 _ hg0).add (hkill 1 _ hg1)).add (hkill 2 _ hg2)
    rw [add_zero, add_zero] at hsum
    refine hsum.congr' ?_
    filter_upwards [hIoo] with t ⟨ht1, ht0⟩
    have hu_ne : hReal t + 27 ≠ 0 := by linarith [(hReal_bounds ht1 ht0.le).2]
    have hE_ne : E2sReal t ≠ 0 := (E2sReal_pos ht1).ne'
    simp only [D2F_fn]; field_simp [hu_ne, hE_ne]
  exact ⟨hF, hH, hD2F⟩

/-! #### Section 3E: Evaluation of `H_fn t0Val` and Z.-W. Sun's series -/

theorem sun_hasSum_eq_H_t0 :
    HasSum (fun k : ℕ =>
      (32 * (91 * Real.sqrt 33 - 523)) ^ (k + 1) /
        (((k + 1 : ℕ) : ℝ) ^ 3 * (Nat.choose (2 * (k + 1)) (k + 1) : ℝ) ^ 2 *
          (Nat.choose (3 * (k + 1)) (k + 1) : ℝ)) *
        ((91 * Real.sqrt 33 + 891) * ((k + 1 : ℕ) : ℝ) - 33 * Real.sqrt 33 - 225))
      (-64 * Real.sqrt 33 * H_fn t0Val) := by
  have hx0_eq : xReal t0Val = 32 * (91 * Real.sqrt 33 - 523) := by
    have hC := xMod_tau0
    have h1 : (hMod tau0 + 27) ^ 2 / hMod tau0 = (xReal t0Val : ℂ) := by
      unfold xReal
      have : hMod tau0 = (hReal t0Val : ℂ) := by
        rw [← tauLine3_t0]; exact hMod_tauLine3_eq t0Val_pos
      rw [this]; push_cast; rfl
    exact_mod_cast h1.symm.trans hC
  have hx0_lt : |xReal t0Val| < 108 := by linarith [(xReal_abs_lt_54 t1Val_lt_t0Val le_rfl).1]
  have hs0 := summable_ySer_term 0 hx0_lt
  have hs1 := summable_ySer_term 1 hx0_lt
  -- Relate H_fn t0Val to ySer 1 (xReal t0Val) and ySer 0 (xReal t0Val)
  have hH0 : -64 * Real.sqrt 33 * H_fn t0Val =
      (91 * Real.sqrt 33 + 891) * ySer 1 (xReal t0Val) +
      (-33 * Real.sqrt 33 - 225) * ySer 0 (xReal t0Val) := by
    have hE0_ne : E2sReal t0Val ≠ 0 := (E2sReal_pos t1Val_lt_t0Val).ne'
    have hu0_ne : hReal t0Val + 27 ≠ 0 := by linarith [(hReal_bounds t1Val_lt_t0Val le_rfl).2]
    have hL0_ne : -2 * π * t0Val ≠ 0 := by
      have : 0 < 2 * π * t0Val := by positivity [Real.pi_pos, t0Val_pos]
      linarith
    -- First coefficient: -64√33 * (54/(h0+27) - 1) = 91√33 + 891
    have hc1 : -64 * Real.sqrt 33 * (54 / (hReal t0Val + 27) - 1) = 91 * Real.sqrt 33 + 891 := by
      have hrat : (hReal t0Val - 27) / (hReal t0Val + 27) = (91 + 27 * Real.sqrt 33) / 64 := by
        have hC := hMod_tau0_ratio
        have h1 : (hMod tau0 - 27) / (hMod tau0 + 27) = (((hReal t0Val - 27) / (hReal t0Val + 27) : ℝ) : ℂ) := by
          rw [← tauLine3_t0, hMod_tauLine3_eq t0Val_pos]; push_cast; rfl
        exact_mod_cast h1.symm.trans hC
      have hrew : 54 / (hReal t0Val + 27) - 1 = -((hReal t0Val - 27) / (hReal t0Val + 27)) := by
        field_simp [hu0_ne]; ring
      rw [hrew, hrat]
      have hs33 : Real.sqrt 33 ^ 2 = 33 := Real.sq_sqrt (by norm_num)
      linear_combination 27 * hs33
    -- Second coefficient: from DE2star_tau0_comb
    have hD_E2s_eq : (D_op E2star tau0).re =
        bReal t0Val * E2sReal t0Val / 2 + E2sReal t0Val ^ 2 * (9 - hReal t0Val) / (2 * (hReal t0Val + 27)) := by
      have h1 := hasDerivAt_E2sReal t1Val_lt_t0Val
      have h2 := hasDerivAt_comp_tauLine3 E2star_mdiff t0Val_pos
      have heq := h1.unique h2
      rw [tauLine3_t0] at heq
      have h2pi : (-2 * π : ℝ) ≠ 0 := by linarith [Real.pi_pos]
      exact mul_left_cancel₀ h2pi heq.symm
    have hDE_comb : ((D_op E2star tau0).re + E2sReal t0Val / (-2 * π * t0Val)) / E2sReal t0Val ^ 2 =
        (-363 - 75 * Real.sqrt 33) / 704 := by
      have hC := DE2star_tau0_comb
      have hE0C : E2star tau0 = (E2sReal t0Val : ℂ) := by
        rw [← tauLine3_t0]; exact E2star_tauLine3_eq t0Val_pos
      have hD0C : D_op E2star tau0 = (((D_op E2star tau0).re : ℝ) : ℂ) := by
        -- From hD_E2s in hasDerivAt_E2sReal: D_op E2star tau0 is real
        have h1 := hC
        rw [hE0C] at h1
        have hL0C : (-2 * π * (Real.sqrt 11 / 6) : ℂ) = ((-2 * π * t0Val : ℝ) : ℂ) := by
          unfold t0Val; push_cast; rfl
        rw [hL0C] at h1
        have hE0C2 : ((E2sReal t0Val : ℂ) ^ 2) ≠ 0 := pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hE0_ne)
        have h2 : D_op E2star tau0 = ((((-363 - 75 * Real.sqrt 33) / 704 : ℝ) * E2sReal t0Val ^ 2 -
            E2sReal t0Val / (-2 * π * t0Val) : ℝ) : ℂ) := by
          have h1' := (div_eq_iff hE0C2).mp h1
          push_cast at h1' ⊢
          linear_combination h1'
        rw [h2, Complex.ofReal_re]
      have hL0C : (-2 * π * (Real.sqrt 11 / 6) : ℂ) = ((-2 * π * t0Val : ℝ) : ℂ) := by
        unfold t0Val; push_cast; rfl
      rw [hD0C, hE0C, hL0C] at hC
      exact_mod_cast hC
    have hc0 : -64 * Real.sqrt 33 *
        ((-18 / (hReal t0Val + 27) - bReal t0Val / (2 * E2sReal t0Val) + 1 / 2) -
          1 / (E2sReal t0Val * (-2 * π * t0Val))) = -33 * Real.sqrt 33 - 225 := by
      have hrew : (-18 / (hReal t0Val + 27) - bReal t0Val / (2 * E2sReal t0Val) + 1 / 2) -
          1 / (E2sReal t0Val * (-2 * π * t0Val)) =
          -((bReal t0Val * E2sReal t0Val / 2 + E2sReal t0Val ^ 2 * (9 - hReal t0Val) / (2 * (hReal t0Val + 27)) +
            E2sReal t0Val / (-2 * π * t0Val)) / E2sReal t0Val ^ 2) := by
        field_simp [hE0_ne, hu0_ne, hL0_ne]; ring
      rw [hrew, ← hD_E2s_eq, hDE_comb]
      have hs33 : Real.sqrt 33 ^ 2 = 33 := Real.sq_sqrt (by norm_num)
      linear_combination -(75 / 11 : ℝ) * hs33
    have hH_expand : H_fn t0Val =
        (54 / (hReal t0Val + 27) - 1) * ySer 1 (xReal t0Val) +
        ((-18 / (hReal t0Val + 27) - bReal t0Val / (2 * E2sReal t0Val) + 1 / 2) -
          1 / (E2sReal t0Val * (-2 * π * t0Val))) * ySer 0 (xReal t0Val) := by
      simp only [H_fn, DF_fn, F_fn]; field_simp [hE0_ne, hL0_ne]; ring
    rw [hH_expand]
    linear_combination ySer 1 (xReal t0Val) * hc1 + ySer 0 (xReal t0Val) * hc0
  rw [hH0]
  have hsum := (hs1.hasSum.mul_left (91 * Real.sqrt 33 + 891)).add
    (hs0.hasSum.mul_left (-33 * Real.sqrt 33 - 225))
  refine hsum.congr_fun fun k => ?_
  rw [← hx0_eq]
  unfold cCoeff
  rw [if_neg (Nat.succ_ne_zero k)]
  simp only [pow_one, pow_zero, one_mul]
  ring

end Sun2506

end Sun2506Parts123

section Sun2506Part4Sec

open scoped UpperHalfPlane Real Complex
open UpperHalfPlane Filter Topology

namespace Sun2506Part4

private noncomputable def mul3 (z : ℍ) : ℍ :=
  ⟨(3 : ℂ) * (z : ℂ), by simp [z.im_pos]⟩

@[simp] private lemma mul3_coe (z : ℍ) : (mul3 z : ℂ) = 3 * (z : ℂ) := rfl
@[simp] private lemma mul3_im (z : ℍ) : (mul3 z).im = 3 * z.im := by simp [mul3]

private noncomputable def negConj (z : ℍ) : ℍ :=
  ⟨-(starRingEnd ℂ (z : ℂ)), by simp [z.im_pos]⟩

@[simp] private lemma negConj_coe (z : ℍ) : (negConj z : ℂ) = -(starRingEnd ℂ (z : ℂ)) := rfl
@[simp] private lemma negConj_im (z : ℍ) : (negConj z).im = z.im := by simp [negConj]

private noncomputable def W3 (z : ℍ) : ℍ := ModularGroup.S • mul3 z

/-! ### Section 4A: Real-analytic Eisenstein series E*(z, 2) and symmetries -/

noncomputable def ErealTerm (z : ℍ) (p : ℤ × ℤ) : ℝ :=
  if p = (0, 0) then 0 else z.im ^ 2 / ‖(p.1 : ℂ) * (z : ℂ) + (p.2 : ℂ)‖ ^ 4

noncomputable def Ereal (z : ℍ) : ℝ :=
  ∑' p : ℤ × ℤ, ErealTerm z p

private lemma int_inv_one_add_sq_summable : Summable (fun n : ℤ => (1 : ℝ) / (1 + (n : ℝ) ^ 2)) := by
  have hnat : Summable (fun n : ℕ => (1 : ℝ) / (1 + (n : ℝ) ^ 2)) := by
    have hp : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) := by
      simp
    have h0s : Summable (fun n : ℕ => if n = 0 then (1 : ℝ) else 0) :=
      summable_of_ne_finset_zero (s := {0}) (fun n hn => by simp at hn; simp [hn])
    refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) (hp.add h0s)
    by_cases h0 : n = 0
    · subst h0; simp
    · have h1 : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
      have h2 : (1 : ℝ) / (1 + (n : ℝ) ^ 2) ≤ 1 / (n : ℝ) ^ 2 :=
        one_div_le_one_div_of_le h1 (by linarith)
      simp only [h0, ↓reduceIte, add_zero]
      exact h2
  rw [summable_int_iff_summable_nat_and_neg]
  exact ⟨by simpa using hnat, by simpa using hnat⟩

private lemma int_quad_lower_bound (u a : ℝ) (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℤ, (1 + (n : ℝ) ^ 2) ≤ C * ((u + (n : ℝ)) ^ 2 + a ^ 2) := by
  set C : ℝ := max 2 ((1 + 2 * u ^ 2) / a ^ 2)
  have hC : 0 < C := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  refine ⟨C, hC, fun n => ?_⟩
  have h1 : (n : ℝ) ^ 2 ≤ 2 * (u + (n : ℝ)) ^ 2 + 2 * u ^ 2 := by
    nlinarith [sq_nonneg (2 * u + (n : ℝ))]
  have hle1 : 2 ≤ C := le_max_left _ _
  have hle2 : (1 + 2 * u ^ 2) / a ^ 2 ≤ C := le_max_right _ _
  have htmp : ((1 + 2 * u ^ 2) / a ^ 2) * a ^ 2 = 1 + 2 * u ^ 2 := by field_simp [ha.ne']
  nlinarith [sq_nonneg (u + (n : ℝ)), sq_pos_of_pos ha]

private lemma lattice_norm_sq_lower_bound (z : ℍ) :
    ∃ C : ℝ, 0 < C ∧ ∀ m n : ℤ,
      ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) ≤ C * ‖(m : ℂ) * (z : ℂ) + (n : ℂ)‖ ^ 2 := by
  set C : ℝ := max 2 ((1 + 2 * z.re ^ 2) / z.im ^ 2)
  have hC : 0 < C := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  refine ⟨C, hC, fun m n => ?_⟩
  set u : ℝ := (m : ℝ) * z.re + (n : ℝ)
  set v : ℝ := (m : ℝ) * z.im
  have hnorm : ‖(m : ℂ) * (z : ℂ) + (n : ℂ)‖ ^ 2 = u ^ 2 + v ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    have hre : ((m : ℂ) * (z : ℂ) + (n : ℂ)).re = u := by simp [u]
    have him : ((m : ℂ) * (z : ℂ) + (n : ℂ)).im = v := by simp [v]
    rw [hre, him]; ring
  rw [hnorm]
  have him2 : 0 < z.im ^ 2 := sq_pos_of_pos z.im_pos
  have hm2 : (m : ℝ) ^ 2 = v ^ 2 / z.im ^ 2 := by
    simp only [v]; field_simp [z.im_pos.ne']
  have hn2 : (n : ℝ) ^ 2 ≤ 2 * u ^ 2 + 2 * z.re ^ 2 * (m : ℝ) ^ 2 := by
    have h1 : (n : ℝ) = u - (m : ℝ) * z.re := by simp only [u]; ring
    rw [h1]
    nlinarith [sq_nonneg (u + (m : ℝ) * z.re)]
  have hsum : (m : ℝ) ^ 2 + (n : ℝ) ^ 2 ≤ 2 * u ^ 2 + ((1 + 2 * z.re ^ 2) / z.im ^ 2) * v ^ 2 := by
    have htmp : (1 + 2 * z.re ^ 2) * (v ^ 2 / z.im ^ 2) =
        ((1 + 2 * z.re ^ 2) / z.im ^ 2) * v ^ 2 := by ring
    nlinarith [hm2, hn2, htmp]
  have hle1 : 2 ≤ C := le_max_left _ _
  have hle2 : (1 + 2 * z.re ^ 2) / z.im ^ 2 ≤ C := le_max_right _ _
  nlinarith [sq_nonneg u, sq_nonneg v]

theorem Ereal_summable (z : ℍ) : Summable (ErealTerm z) := by
  obtain ⟨C, hC, hbd⟩ := lattice_norm_sq_lower_bound z
  have hprod : Summable (fun p : ℤ × ℤ =>
      (3 * C ^ 2 * z.im ^ 2) * ((1 / (1 + (p.1 : ℝ) ^ 2)) * (1 / (1 + (p.2 : ℝ) ^ 2)))) :=
    (int_inv_one_add_sq_summable.mul_of_nonneg int_inv_one_add_sq_summable
      (fun _ => by positivity) (fun _ => by positivity)).mul_left (3 * C ^ 2 * z.im ^ 2)
  refine Summable.of_nonneg_of_le (fun p => by
    unfold ErealTerm; split_ifs <;> positivity) (fun p => ?_) hprod
  unfold ErealTerm
  split_ifs with hp
  · positivity
  · have hmn_ge : (1 : ℝ) ≤ (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 := by
      have hne : p.1 ≠ 0 ∨ p.2 ≠ 0 := by
        by_contra h; push Not at h; exact hp (Prod.ext h.1 h.2)
      rcases hne with h1 | h2
      · have h1z : (1 : ℤ) ≤ p.1 ^ 2 := by rcases lt_or_gt_of_ne h1 with hlt | hgt <;> nlinarith
        have h1r : (1 : ℝ) ≤ (p.1 : ℝ) ^ 2 := by exact_mod_cast h1z
        nlinarith [sq_nonneg (p.2 : ℝ)]
      · have h2z : (1 : ℤ) ≤ p.2 ^ 2 := by rcases lt_or_gt_of_ne h2 with hlt | hgt <;> nlinarith
        have h2r : (1 : ℝ) ≤ (p.2 : ℝ) ^ 2 := by exact_mod_cast h2z
        nlinarith [sq_nonneg (p.1 : ℝ)]
    have hmul_le : (1 + (p.1 : ℝ) ^ 2) * (1 + (p.2 : ℝ) ^ 2) ≤
        3 * ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) ^ 2 := by
      have ha : (p.1 : ℝ) ^ 2 * (p.2 : ℝ) ^ 2 ≤ ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) ^ 2 := by
        nlinarith [sq_nonneg ((p.1 : ℝ) ^ 2), sq_nonneg ((p.2 : ℝ) ^ 2)]
      nlinarith
    have hnorm_sq : ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) ≤ C * ‖(p.1 : ℂ) * (z : ℂ) + (p.2 : ℂ)‖ ^ 2 :=
      hbd p.1 p.2
    have hnorm4 : ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) ^ 2 ≤
        C ^ 2 * ‖(p.1 : ℂ) * (z : ℂ) + (p.2 : ℂ)‖ ^ 4 := by
      have h1 := pow_le_pow_left₀ (by linarith) hnorm_sq 2
      have h2 : (C * ‖(p.1 : ℂ) * (z : ℂ) + (p.2 : ℂ)‖ ^ 2) ^ 2 =
          C ^ 2 * ‖(p.1 : ℂ) * (z : ℂ) + (p.2 : ℂ)‖ ^ 4 := by ring
      linarith
    have hpos_n4 : 0 < ‖(p.1 : ℂ) * (z : ℂ) + (p.2 : ℂ)‖ ^ 4 := by
      have hpos : 0 < C ^ 2 * ‖(p.1 : ℂ) * (z : ℂ) + (p.2 : ℂ)‖ ^ 4 := by nlinarith
      exact pos_of_mul_pos_right hpos (by positivity)
    have hden : (1 + (p.1 : ℝ) ^ 2) * (1 + (p.2 : ℝ) ^ 2) ≤
        3 * C ^ 2 * ‖(p.1 : ℂ) * (z : ℂ) + (p.2 : ℂ)‖ ^ 4 := by nlinarith
    have hinv : 1 / (3 * C ^ 2 * ‖(p.1 : ℂ) * (z : ℂ) + (p.2 : ℂ)‖ ^ 4) ≤
        1 / ((1 + (p.1 : ℝ) ^ 2) * (1 + (p.2 : ℝ) ^ 2)) :=
      one_div_le_one_div_of_le (by positivity) hden
    rw [one_div_mul_one_div]
    have hscale := mul_le_mul_of_nonneg_left hinv (show 0 ≤ 3 * C ^ 2 * z.im ^ 2 by positivity)
    have hsimp : (3 * C ^ 2 * z.im ^ 2) * (1 / (3 * C ^ 2 * ‖(p.1 : ℂ) * (z : ℂ) + (p.2 : ℂ)‖ ^ 4)) =
        z.im ^ 2 / ‖(p.1 : ℂ) * (z : ℂ) + (p.2 : ℂ)‖ ^ 4 := by
      field_simp [hC.ne', hpos_n4.ne']
    linarith

lemma Ereal_S_smul (z : ℍ) : Ereal (ModularGroup.S • z) = Ereal z := by
  let e : ℤ × ℤ ≃ ℤ × ℤ :=
    { toFun := fun p => (-p.2, p.1)
      invFun := fun p => (p.2, -p.1)
      left_inv := fun ⟨a, b⟩ => by simp
      right_inv := fun ⟨a, b⟩ => by simp }
  rw [Ereal, Ereal, ← Equiv.tsum_eq e]
  apply tsum_congr
  intro ⟨m, n⟩
  have he : e (m, n) = (-n, m) := rfl
  rw [he]
  unfold ErealTerm
  have hiff : (-n, m) = (0, 0) ↔ (m, n) = (0, 0) := by
    constructor <;> intro h <;> simp only [Prod.mk.injEq, neg_eq_zero] at h ⊢ <;> exact ⟨h.2, h.1⟩
  by_cases h0 : (m, n) = (0, 0)
  · simp [h0, hiff.mpr h0]
  · simp only [h0, hiff.not.mpr h0, ↓reduceIte]
    have hcoe : ((ModularGroup.S • z : ℍ) : ℂ) = -(z : ℂ)⁻¹ := by
      rw [UpperHalfPlane.modular_S_smul]; simp
    have him : (ModularGroup.S • z).im = z.im / ‖(z : ℂ)‖ ^ 2 := by
      rw [← UpperHalfPlane.coe_im, hcoe, Complex.neg_im, Complex.inv_im, Complex.sq_norm,
        UpperHalfPlane.coe_im]
      ring
    have hz_ne : (z : ℂ) ≠ 0 := z.ne_zero
    have hnorm : ‖((-n : ℤ) : ℂ) * ((ModularGroup.S • z : ℍ) : ℂ) + (m : ℂ)‖ =
        ‖(m : ℂ) * (z : ℂ) + (n : ℂ)‖ / ‖(z : ℂ)‖ := by
      rw [hcoe]
      have h1 : ((-n : ℤ) : ℂ) * (-(z : ℂ)⁻¹) + (m : ℂ) = ((m : ℂ) * (z : ℂ) + (n : ℂ)) / (z : ℂ) := by
        push_cast; field_simp [hz_ne]; ring
      rw [h1, norm_div]
    rw [him, hnorm]
    have hnz : ‖(z : ℂ)‖ ≠ 0 := norm_ne_zero_iff.mpr hz_ne
    field_simp [hnz]

lemma Ereal_T_smul (z : ℍ) : Ereal (ModularGroup.T • z) = Ereal z := by
  let e : ℤ × ℤ ≃ ℤ × ℤ :=
    { toFun := fun p => (p.1, p.2 - p.1)
      invFun := fun p => (p.1, p.2 + p.1)
      left_inv := fun ⟨a, b⟩ => by simp
      right_inv := fun ⟨a, b⟩ => by simp }
  rw [Ereal, Ereal, ← Equiv.tsum_eq e]
  apply tsum_congr
  intro ⟨m, n⟩
  have he : e (m, n) = (m, n - m) := rfl
  rw [he]
  unfold ErealTerm
  have hiff : (m, n - m) = (0, 0) ↔ (m, n) = (0, 0) := by
    constructor <;> intro h <;> simp only [Prod.mk.injEq] at h ⊢
    · exact ⟨h.1, by omega⟩
    · exact ⟨h.1, by omega⟩
  by_cases h0 : (m, n) = (0, 0)
  · simp [h0, hiff.mpr h0]
  · simp only [h0, hiff.not.mpr h0, ↓reduceIte]
    have hcoe : ((ModularGroup.T • z : ℍ) : ℂ) = (z : ℂ) + 1 := by
      rw [UpperHalfPlane.modular_T_smul]; simp [add_comm]
    have him : (ModularGroup.T • z).im = z.im := by
      rw [← UpperHalfPlane.coe_im, hcoe]; simp
    rw [him, hcoe]
    congr 2; push_cast; ring

lemma Ereal_negConj (z : ℍ) : Ereal (negConj z) = Ereal z := by
  let e : ℤ × ℤ ≃ ℤ × ℤ :=
    { toFun := fun p => (-p.1, p.2)
      invFun := fun p => (-p.1, p.2)
      left_inv := fun ⟨a, b⟩ => by simp
      right_inv := fun ⟨a, b⟩ => by simp }
  rw [Ereal, Ereal, ← Equiv.tsum_eq e]
  apply tsum_congr
  intro ⟨m, n⟩
  have he : e (m, n) = (-m, n) := rfl
  rw [he]
  unfold ErealTerm
  have hiff : (-m, n) = (0, 0) ↔ (m, n) = (0, 0) := by
    constructor <;> intro h <;> simp only [Prod.mk.injEq, neg_eq_zero] at h ⊢ <;> exact h
  by_cases h0 : (m, n) = (0, 0)
  · simp [h0, hiff.mpr h0]
  · simp only [h0, hiff.not.mpr h0, ↓reduceIte, negConj_im, negConj_coe]
    have hnorm : ‖((-m : ℤ) : ℂ) * -(starRingEnd ℂ (z : ℂ)) + (n : ℂ)‖ =
        ‖(m : ℂ) * (z : ℂ) + (n : ℂ)‖ := by
      have h1 : ((-m : ℤ) : ℂ) * -(starRingEnd ℂ (z : ℂ)) + (n : ℂ) =
          starRingEnd ℂ ((m : ℂ) * (z : ℂ) + (n : ℂ)) := by
        simp [map_add, map_mul]
      rw [h1, Complex.norm_conj]
    rw [hnorm]

lemma Ereal_diff_W3 (z : ℍ) :
    Ereal (mul3 (W3 z)) - Ereal (W3 z) = -(Ereal (mul3 z) - Ereal z) := by
  have h1 : mul3 (W3 z) = ModularGroup.S • z := by
    ext
    simp only [mul3_coe, W3, UpperHalfPlane.modular_S_smul]
    field_simp [z.ne_zero]
  rw [h1, Ereal_S_smul, W3, Ereal_S_smul]; ring

/-! ### Section 4B: 1D partial-fraction Fourier expansion via Mathlib cotangent -/

private lemma partial_fraction_fourth (u a : ℝ) (ha : a ≠ 0) :
    1 / ((u ^ 2 + a ^ 2) ^ 2) =
      -(1 / (2 * a ^ 2)) * (1 / ((u : ℂ) + Complex.I * (a : ℂ)) ^ 2).re -
      (1 / (2 * a ^ 3)) * (1 / ((u : ℂ) + Complex.I * (a : ℂ))).im := by
  set w : ℂ := (u : ℂ) + Complex.I * (a : ℂ)
  have hD_pos : 0 < u ^ 2 + a ^ 2 := by positivity
  have hw_im : (1 / w).im = -a / (u ^ 2 + a ^ 2) := by
    rw [one_div, Complex.inv_im, Complex.normSq_apply]
    simp [w]; ring
  have hw2_re : (1 / w ^ 2).re = (u ^ 2 - a ^ 2) / (u ^ 2 + a ^ 2) ^ 2 := by
    rw [one_div, Complex.inv_re, map_pow Complex.normSq, Complex.normSq_apply]
    simp only [w, sq, Complex.mul_re, Complex.add_re, Complex.add_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im]
    ring
  rw [hw_im, hw2_re]
  field_simp [ha, hD_pos.ne']
  ring

private lemma tsum_int_eq_zero_add_nat {f : ℤ → ℝ} (hf : Summable f) :
    ∑' n : ℤ, f n = f 0 + ∑' n : ℕ, (f ((n : ℤ) + 1) + f (-((n : ℤ) + 1))) := by
  have h1 : ∑' n : ℤ, f n = f 0 + ∑' n : {z : ℤ // z ≠ 0}, f n.1 := by
    have h := (hf.subtype ({0} : Set ℤ)).tsum_add_tsum_compl (hf.subtype ({0} : Set ℤ)ᶜ)
    rw [← h]
    congr 1
    rw [tsum_eq_single ⟨0, rfl⟩]
    intro ⟨x, hx⟩ hne
    have hx0 : x = 0 := hx
    exact absurd (Subtype.ext hx0) hne
  rw [h1]
  congr 1
  let e : Bool × ℕ ≃ {z : ℤ // z ≠ 0} :=
    { toFun := fun p =>
        if p.1 then ⟨(p.2 : ℤ) + 1, by omega⟩ else ⟨-((p.2 : ℤ) + 1), by omega⟩
      invFun := fun z =>
        if 0 < z.1 then (true, (z.1 - 1).toNat) else (false, (-z.1 - 1).toNat)
      left_inv := fun ⟨b, n⟩ => by
        cases b
        · have hlt : ¬ ((0 : ℤ) < -((n : ℤ) + 1)) := by omega
          simp only [Bool.false_eq_true, ↓reduceIte, hlt, Prod.mk.injEq, true_and]; omega
        · have hgt : (0 : ℤ) < (n : ℤ) + 1 := by omega
          simp only [↓reduceIte, hgt, Prod.mk.injEq, true_and]; omega
      right_inv := fun ⟨z, hz⟩ => by
        by_cases hp : 0 < z
        · simp only [hp, ↓reduceIte]; apply Subtype.ext; dsimp; omega
        · simp only [hp, ↓reduceIte, Bool.false_eq_true]; apply Subtype.ext; dsimp; omega }
  rw [← Equiv.tsum_eq e]
  have hsub : Summable (fun z : {z : ℤ // z ≠ 0} => f z.1) := hf.subtype ({0} : Set ℤ)ᶜ
  have hbp : Summable (fun p : Bool × ℕ => f (e p).1) := hsub.comp_injective e.injective
  have hinner : ∀ b : Bool, Summable (fun n : ℕ => f (e (b, n)).1) := fun b =>
    hbp.comp_injective (fun n1 n2 h => by simpa using h)
  rw [hbp.tsum_prod' hinner, tsum_fintype, Fintype.sum_bool]
  have ht : Summable (fun n : ℕ => f ((n : ℤ) + 1)) := by simpa [e] using hinner true
  have hf' : Summable (fun n : ℕ => f (-((n : ℤ) + 1))) := by simpa [e] using hinner false
  simpa [e] using (ht.tsum_add hf').symm

private lemma tsum_int_im_inv_eq (w : ℍ) :
    ∑' n : ℤ, (1 / ((w : ℂ) + (n : ℂ))).im =
      -π - 2 * π * ∑' k : ℕ, (Complex.exp (2 * π * Complex.I * (w : ℂ)) ^ (k + 1)).re := by
  have hw_cint : (w : ℂ) ∈ (Set.range ((↑) : ℤ → ℂ))ᶜ := by
    intro ⟨n, hn⟩
    have h1 := congrArg Complex.im hn
    simp only [Complex.intCast_im, UpperHalfPlane.coe_im] at h1
    linarith [w.im_pos]
  have hcot := cot_series_rep' hw_cint
  have hq := pi_mul_cot_pi_q_exp w
  have hq_norm : ‖Complex.exp (2 * π * Complex.I * (w : ℂ))‖ < 1 :=
    UpperHalfPlane.norm_exp_two_pi_I_lt_one w
  have hgeom : Summable (fun k : ℕ => Complex.exp (2 * π * Complex.I * (w : ℂ)) ^ k) :=
    summable_geometric_of_norm_lt_one hq_norm
  have hq_shift : ∑' k : ℕ, Complex.exp (2 * π * Complex.I * (w : ℂ)) ^ k =
      1 + ∑' k : ℕ, Complex.exp (2 * π * Complex.I * (w : ℂ)) ^ (k + 1) := by
    rw [hgeom.tsum_eq_zero_add, pow_zero]
  have hrhs : ((π : ℂ) * Complex.cot ((π : ℂ) * (w : ℂ))).im =
      -π - 2 * π * ∑' k : ℕ, (Complex.exp (2 * π * Complex.I * (w : ℂ)) ^ (k + 1)).re := by
    rw [hq, hq_shift]
    have hsum1 : Summable (fun k : ℕ => Complex.exp (2 * π * Complex.I * (w : ℂ)) ^ (k + 1)) :=
      (summable_nat_add_iff 1).mpr hgeom
    have him_tsum : (∑' k : ℕ, Complex.exp (2 * π * Complex.I * (w : ℂ)) ^ (k + 1)).re =
        ∑' k : ℕ, (Complex.exp (2 * π * Complex.I * (w : ℂ)) ^ (k + 1)).re :=
      Complex.reCLM.map_tsum hsum1
    simp only [Complex.sub_im, Complex.mul_im, Complex.add_im, Complex.add_re, Complex.one_re,
      Complex.one_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat]
    rw [him_tsum]; ring
  rw [← hrhs]
  have hcot2 : (π : ℂ) * Complex.cot ((π : ℂ) * (w : ℂ)) =
      1 / (w : ℂ) + ∑' n : ℕ, (1 / ((w : ℂ) - ((n : ℂ) + 1)) + 1 / ((w : ℂ) + ((n : ℂ) + 1))) := by
    linear_combination hcot
  rw [hcot2]
  have hsumm_im : Summable (fun n : ℤ => (1 / ((w : ℂ) + (n : ℂ))).im) := by
    obtain ⟨C, hC, hCbd⟩ := int_quad_lower_bound w.re w.im w.im_pos
    refine Summable.of_norm_bounded (int_inv_one_add_sq_summable.mul_left (C * w.im)) (fun n => ?_)
    have him : (1 / ((w : ℂ) + (n : ℂ))).im = -w.im / ((w.re + (n : ℝ)) ^ 2 + w.im ^ 2) := by
      rw [one_div, Complex.inv_im, Complex.normSq_apply]
      simp [UpperHalfPlane.coe_im, UpperHalfPlane.coe_re]; ring
    rw [him, Real.norm_eq_abs, abs_div, abs_neg, abs_of_pos w.im_pos,
      abs_of_pos (by positivity [w.im_pos])]
    have hinv := one_div_le_one_div_of_le (show 0 < 1 + (n : ℝ) ^ 2 by positivity) (hCbd n)
    have hscale := mul_le_mul_of_nonneg_left hinv (show 0 ≤ C * w.im by positivity [w.im_pos])
    have hsimp : C * w.im * (1 / (C * ((w.re + (n : ℝ)) ^ 2 + w.im ^ 2))) =
        w.im / ((w.re + (n : ℝ)) ^ 2 + w.im ^ 2) := by
      field_simp [hC.ne', (show 0 < (w.re + (n : ℝ)) ^ 2 + w.im ^ 2 by positivity [w.im_pos]).ne']
    linarith
  have hcot_summ : Summable (fun n : ℕ => 1 / ((w : ℂ) - ((n : ℂ) + 1)) + 1 / ((w : ℂ) + ((n : ℂ) + 1))) := by
    refine (summable_cotTerm hw_cint).congr fun n => ?_
    have hne1 : (w : ℂ) + ((n : ℂ) + 1) ≠ 0 := by
      intro h0; have := congrArg Complex.im h0; simp [UpperHalfPlane.coe_im] at this; linarith [w.im_pos]
    have hne2 : (w : ℂ) - ((n : ℂ) + 1) ≠ 0 := by
      intro h0; have := congrArg Complex.im h0; simp [UpperHalfPlane.coe_im] at this; linarith [w.im_pos]
    rw [cotTerm_identity hw_cint n]
    field_simp [hne1, hne2]; ring
  have him_sum : (1 / (w : ℂ) + ∑' n : ℕ, (1 / ((w : ℂ) - ((n : ℂ) + 1)) +
      1 / ((w : ℂ) + ((n : ℂ) + 1)))).im =
      (1 / (w : ℂ)).im + ∑' n : ℕ, ((1 / ((w : ℂ) - ((n : ℂ) + 1))).im +
        (1 / ((w : ℂ) + ((n : ℂ) + 1))).im) := by
    rw [Complex.add_im]
    have hmap := Complex.imCLM.map_tsum hcot_summ
    simp only [Complex.imCLM_apply] at hmap
    rw [hmap]
    congr 1
  rw [him_sum, tsum_int_eq_zero_add_nat hsumm_im]
  simp only [Int.cast_zero, add_zero]
  congr 1; apply tsum_congr; intro n
  rw [add_comm]
  have h1 : (w : ℂ) + (-((n : ℤ) + 1) : ℤ) = (w : ℂ) - ((n : ℂ) + 1) := by push_cast; ring
  have h2 : (w : ℂ) + (((n : ℤ) + 1) : ℤ) = (w : ℂ) + ((n : ℂ) + 1) := by push_cast; rfl
  rw [h1, h2]

private lemma tsum_int_inv_sq_eq (w : ℍ) :
    ∑' n : ℤ, 1 / ((w : ℂ) + (n : ℂ)) ^ 2 =
      -4 * (π : ℂ) ^ 2 * ∑' k : ℕ, ((k + 1 : ℕ) : ℂ) * Complex.exp (2 * π * Complex.I * (w : ℂ)) ^ (k + 1) := by
  have hw_open : (w : ℂ) ∈ UpperHalfPlane.upperHalfPlaneSet := w.im_pos
  have hit := iteratedDerivWithin_cot_pi_mul_eq_mul_tsum_div_pow (k := 1) le_rfl hw_open
  rw [iteratedDerivWithin_one] at hit
  have hderiv_eq : derivWithin (fun z : ℂ => (π : ℂ) * Complex.cot ((π : ℂ) * z))
      UpperHalfPlane.upperHalfPlaneSet (w : ℂ) =
      deriv (fun z : ℂ => (π : ℂ) * Complex.cot ((π : ℂ) * z)) (w : ℂ) :=
    derivWithin_of_isOpen isOpen_upperHalfPlaneSet hw_open
  rw [hderiv_eq] at hit
  have hfn_eq : (fun z : ℂ => (π : ℂ) * Complex.cot ((π : ℂ) * z)) =ᶠ[𝓝 (w : ℂ)]
      (fun z : ℂ => (π : ℂ) * Complex.I - 2 * (π : ℂ) * Complex.I *
        (1 - Complex.exp (2 * (π : ℂ) * Complex.I * z))⁻¹) := by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds hw_open] with z hz
    set e : ℂ := Complex.exp (2 * (π : ℂ) * Complex.I * z)
    have hq_lt : ‖e‖ < 1 := UpperHalfPlane.norm_exp_two_pi_I_lt_one ⟨z, hz⟩
    have hne : (1 : ℂ) - e ≠ 0 := by
      intro h0
      have h1 : e = 1 := by linear_combination -h0
      rw [h1, norm_one] at hq_lt; exact lt_irrefl 1 hq_lt
    rw [Complex.cot_pi_eq_exp_ratio]
    change (π : ℂ) * ((e + 1) / (Complex.I * (1 - e))) = (π : ℂ) * Complex.I - 2 * (π : ℂ) * Complex.I * (1 - e)⁻¹
    field_simp [hne, Complex.I_ne_zero]
    ring_nf; rw [Complex.I_sq]; ring
  set q : ℂ := Complex.exp (2 * (π : ℂ) * Complex.I * (w : ℂ))
  have hq_lt : ‖q‖ < 1 := UpperHalfPlane.norm_exp_two_pi_I_lt_one w
  have hne : (1 : ℂ) - q ≠ 0 := by
    intro h0
    have h1 : q = 1 := by linear_combination -h0
    rw [h1, norm_one] at hq_lt; exact lt_irrefl 1 hq_lt
  have hderiv_val : HasDerivAt (fun z : ℂ => (π : ℂ) * Complex.I - 2 * (π : ℂ) * Complex.I *
      (1 - Complex.exp (2 * (π : ℂ) * Complex.I * z))⁻¹)
      (4 * (π : ℂ) ^ 2 * q / (1 - q) ^ 2) (w : ℂ) := by
    have h1 : HasDerivAt (fun z : ℂ => 2 * (π : ℂ) * Complex.I * z) (2 * (π : ℂ) * Complex.I) (w : ℂ) := by
      simpa using (hasDerivAt_id (w : ℂ)).const_mul (2 * (π : ℂ) * Complex.I)
    have h2 : HasDerivAt (fun z : ℂ => 1 - Complex.exp (2 * (π : ℂ) * Complex.I * z))
        (-(q * (2 * (π : ℂ) * Complex.I))) (w : ℂ) :=
      h1.cexp.const_sub 1
    have h3 : HasDerivAt (fun z : ℂ => (1 - Complex.exp (2 * (π : ℂ) * Complex.I * z))⁻¹)
        (-(-(q * (2 * (π : ℂ) * Complex.I))) / (1 - q) ^ 2) (w : ℂ) :=
      h2.inv hne
    have h4 := (h3.const_mul (2 * (π : ℂ) * Complex.I)).const_sub ((π : ℂ) * Complex.I)
    have hval : -(2 * (π : ℂ) * Complex.I * (-(-(q * (2 * (π : ℂ) * Complex.I))) / (1 - q) ^ 2)) =
        4 * (π : ℂ) ^ 2 * q / (1 - q) ^ 2 := by
      field_simp [hne]; ring_nf; rw [Complex.I_sq]; ring
    rwa [hval] at h4
  rw [hfn_eq.deriv_eq, hderiv_val.deriv] at hit
  have hsum_k : ∑' k : ℕ, ((k + 1 : ℕ) : ℂ) * q ^ (k + 1) = q / (1 - q) ^ 2 := by
    have h := (hasSum_coe_mul_geometric_of_norm_lt_one hq_lt).tsum_eq
    have h2 : ∑' k : ℕ, ((k + 1 : ℕ) : ℂ) * q ^ (k + 1) =
        ∑' k : ℕ, (k : ℂ) * q ^ k := by
      have hsumm : Summable (fun k : ℕ => (k : ℂ) * q ^ k) :=
        (hasSum_coe_mul_geometric_of_norm_lt_one hq_lt).summable
      rw [hsumm.tsum_eq_zero_add]
      simp
    rw [h2, h]
  rw [hsum_k]
  simp only [pow_one, Nat.factorial_one, Nat.cast_one, mul_one, neg_mul, one_mul,
    show (1 + 1 : ℕ) = 2 by norm_num] at hit
  linear_combination hit

private lemma tsum_int_inv_sq_summable (w : ℍ) :
    Summable (fun n : ℤ => 1 / ((w : ℂ) + (n : ℂ)) ^ 2) := by
  obtain ⟨C, hC, hCbd⟩ := int_quad_lower_bound w.re w.im w.im_pos
  refine Summable.of_norm_bounded (int_inv_one_add_sq_summable.mul_left C) (fun n => ?_)
  rw [one_div, norm_inv, norm_pow, Complex.sq_norm, Complex.normSq_apply]
  have hre : ((w : ℂ) + (n : ℂ)).re = w.re + (n : ℝ) := by simp [UpperHalfPlane.coe_re]
  have him : ((w : ℂ) + (n : ℂ)).im = w.im := by simp [UpperHalfPlane.coe_im]
  rw [hre, him]
  have hinv := one_div_le_one_div_of_le (show 0 < 1 + (n : ℝ) ^ 2 by positivity) (hCbd n)
  have hscale := mul_le_mul_of_nonneg_left hinv hC.le
  have hsimp : C * (1 / (C * ((w.re + (n : ℝ)) ^ 2 + w.im ^ 2))) = ((w.re + (n : ℝ)) * (w.re + (n : ℝ)) + w.im * w.im)⁻¹ := by
    rw [← sq, ← sq]; field_simp [hC.ne', (show 0 < (w.re + (n : ℝ)) ^ 2 + w.im ^ 2 by positivity [w.im_pos]).ne']
  linarith

private lemma tsum_int_re_inv_sq_eq (w : ℍ) :
    ∑' n : ℤ, (1 / ((w : ℂ) + (n : ℂ)) ^ 2).re =
      -4 * π ^ 2 * ∑' k : ℕ, ((k : ℝ) + 1) * (Complex.exp (2 * π * Complex.I * (w : ℂ)) ^ (k + 1)).re := by
  have hsumm_sq := tsum_int_inv_sq_summable w
  have hmap := Complex.reCLM.map_tsum hsumm_sq
  simp only [Complex.reCLM_apply] at hmap
  rw [← hmap, tsum_int_inv_sq_eq w]
  have hq_lt : ‖Complex.exp (2 * π * Complex.I * (w : ℂ))‖ < 1 :=
    UpperHalfPlane.norm_exp_two_pi_I_lt_one w
  have hsumm_k : Summable (fun k : ℕ => ((k + 1 : ℕ) : ℂ) * Complex.exp (2 * π * Complex.I * (w : ℂ)) ^ (k + 1)) :=
    (summable_nat_add_iff (f := fun k : ℕ => (k : ℂ) * Complex.exp (2 * π * Complex.I * (w : ℂ)) ^ k) 1).mpr
      (hasSum_coe_mul_geometric_of_norm_lt_one hq_lt).summable
  have hreal_c : (-4 * (π : ℂ) ^ 2 * ∑' k : ℕ, ((k + 1 : ℕ) : ℂ) *
      Complex.exp (2 * π * Complex.I * (w : ℂ)) ^ (k + 1)).re =
      -4 * π ^ 2 * (∑' k : ℕ, ((k + 1 : ℕ) : ℂ) *
        Complex.exp (2 * π * Complex.I * (w : ℂ)) ^ (k + 1)).re := by
    have : (-4 * (π : ℂ) ^ 2 : ℂ) = ((-4 * π ^ 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [this, Complex.re_ofReal_mul]
  rw [hreal_c]
  have hmap2 := Complex.reCLM.map_tsum hsumm_k
  simp only [Complex.reCLM_apply] at hmap2
  rw [hmap2]
  congr 1; apply tsum_congr; intro k
  have : (((k + 1 : ℕ) : ℂ)) = (((k : ℝ) + 1 : ℝ) : ℂ) := by push_cast; rfl
  rw [this, Complex.re_ofReal_mul]

set_option maxHeartbeats 400000 in
private lemma tsum_int_inv_norm_pow_four_aux (w : ℍ) :
    ∑' n : ℤ, 1 / ((w.re + (n : ℝ)) ^ 2 + w.im ^ 2) ^ 2 =
      π / (2 * w.im ^ 3) +
      (π / w.im ^ 3) * ∑' k : ℕ, (1 + 2 * π * w.im * ((k : ℝ) + 1)) *
        Real.exp (-2 * π * w.im * ((k : ℝ) + 1)) * Real.cos (2 * π * w.re * ((k : ℝ) + 1)) := by
  have ha : 0 < w.im := w.im_pos
  have hw_coe : (w : ℂ) = (w.re : ℂ) + Complex.I * (w.im : ℂ) := by
    apply Complex.ext <;> simp
  have hterm : ∀ n : ℤ, 1 / ((w.re + (n : ℝ)) ^ 2 + w.im ^ 2) ^ 2 =
      -(1 / (2 * w.im ^ 2)) * (1 / ((w : ℂ) + (n : ℂ)) ^ 2).re -
      (1 / (2 * w.im ^ 3)) * (1 / ((w : ℂ) + (n : ℂ))).im := by
    intro n
    have h1 : (w : ℂ) + (n : ℂ) = (((w.re + (n : ℝ) : ℝ) : ℂ) + Complex.I * (w.im : ℂ)) := by
      rw [hw_coe]; push_cast; ring
    rw [h1]
    exact partial_fraction_fourth (w.re + (n : ℝ)) w.im ha.ne'
  obtain ⟨C, hC, hCbd⟩ := int_quad_lower_bound w.re w.im ha
  have hsumm_im : Summable (fun n : ℤ => (1 / ((w : ℂ) + (n : ℂ))).im) := by
    refine Summable.of_norm_bounded (int_inv_one_add_sq_summable.mul_left (C * w.im)) (fun n => ?_)
    have him : (1 / ((w : ℂ) + (n : ℂ))).im = -w.im / ((w.re + (n : ℝ)) ^ 2 + w.im ^ 2) := by
      rw [one_div, Complex.inv_im, Complex.normSq_apply]; simp [hw_coe]; ring
    rw [him, Real.norm_eq_abs, abs_div, abs_neg, abs_of_pos ha, abs_of_pos (by positivity)]
    have hinv := one_div_le_one_div_of_le (show 0 < 1 + (n : ℝ) ^ 2 by positivity) (hCbd n)
    have hscale := mul_le_mul_of_nonneg_left hinv (show 0 ≤ C * w.im by positivity)
    have hsimp : C * w.im * (1 / (C * ((w.re + (n : ℝ)) ^ 2 + w.im ^ 2))) = w.im / ((w.re + (n : ℝ)) ^ 2 + w.im ^ 2) := by
      field_simp [hC.ne', (show 0 < (w.re + (n : ℝ)) ^ 2 + w.im ^ 2 by positivity).ne']
    linarith
  have hsumm_re : Summable (fun n : ℤ => (1 / ((w : ℂ) + (n : ℂ)) ^ 2).re) :=
    Complex.reCLM.summable (tsum_int_inv_sq_summable w)
  have hq_lt : ‖Complex.exp (2 * π * Complex.I * (w : ℂ))‖ < 1 :=
    UpperHalfPlane.norm_exp_two_pi_I_lt_one w
  have hre_pow : ∀ k : ℕ, (Complex.exp (2 * π * Complex.I * (w : ℂ)) ^ (k + 1)).re =
      Real.exp (-2 * π * w.im * ((k : ℝ) + 1)) * Real.cos (2 * π * w.re * ((k : ℝ) + 1)) := by
    intro k
    rw [← Complex.exp_nat_mul]
    have hexp : ((k + 1 : ℕ) : ℂ) * (2 * (π : ℂ) * Complex.I * (w : ℂ)) =
        ((-2 * π * w.im * ((k : ℝ) + 1) : ℝ) : ℂ) + ((2 * π * w.re * ((k : ℝ) + 1) : ℝ) : ℂ) * Complex.I := by
      rw [hw_coe]; push_cast
      linear_combination 2 * (π : ℂ) * (w.im : ℂ) * ((k : ℂ) + 1) * Complex.I_sq
    rw [hexp, Complex.exp_add, ← Complex.ofReal_exp, Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.re_ofReal_mul]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im]
    ring
  have hs1 : Summable (fun k : ℕ => (Complex.exp (2 * π * Complex.I * (w : ℂ)) ^ (k + 1)).re) :=
    Complex.reCLM.summable ((summable_nat_add_iff (f := fun k : ℕ => Complex.exp (2 * π * Complex.I * (w : ℂ)) ^ k) 1).mpr
      (summable_geometric_of_norm_lt_one hq_lt))
  have hs2 : Summable (fun k : ℕ => ((k : ℝ) + 1) * (Complex.exp (2 * π * Complex.I * (w : ℂ)) ^ (k + 1)).re) := by
    have h := Complex.reCLM.summable ((summable_nat_add_iff
      (f := fun k : ℕ => (k : ℂ) * Complex.exp (2 * π * Complex.I * (w : ℂ)) ^ k) 1).mpr
      (hasSum_coe_mul_geometric_of_norm_lt_one hq_lt).summable)
    refine h.congr fun k => ?_
    have : (((k + 1 : ℕ) : ℂ)) = (((k : ℝ) + 1 : ℝ) : ℂ) := by push_cast; rfl
    rw [Complex.reCLM_apply, this, Complex.re_ofReal_mul]
  rw [tsum_congr hterm, (hsumm_re.mul_left _).tsum_sub (hsumm_im.mul_left _),
    tsum_mul_left, tsum_mul_left, tsum_int_re_inv_sq_eq w, tsum_int_im_inv_eq w]
  have hterm_eq : ∀ k : ℕ, (1 + 2 * π * w.im * ((k : ℝ) + 1)) *
      Real.exp (-2 * π * w.im * ((k : ℝ) + 1)) * Real.cos (2 * π * w.re * ((k : ℝ) + 1)) =
      (Complex.exp (2 * π * Complex.I * (w : ℂ)) ^ (k + 1)).re +
      (2 * π * w.im) * (((k : ℝ) + 1) * (Complex.exp (2 * π * Complex.I * (w : ℂ)) ^ (k + 1)).re) := by
    intro k; rw [hre_pow k]; ring
  rw [tsum_congr hterm_eq, hs1.tsum_add (hs2.mul_left _), tsum_mul_left]
  generalize (∑' k : ℕ, (Complex.exp (2 * π * Complex.I * (w : ℂ)) ^ (k + 1)).re) = S1
  generalize (∑' k : ℕ, ((k : ℝ) + 1) * (Complex.exp (2 * π * Complex.I * (w : ℂ)) ^ (k + 1)).re) = S2
  field_simp [ha.ne']; ring

lemma tsum_int_inv_norm_pow_four (u a : ℝ) (ha : 0 < a) :
    ∑' n : ℤ, 1 / ((u + (n : ℝ)) ^ 2 + a ^ 2) ^ 2 =
      π / (2 * a ^ 3) +
      (π / a ^ 3) * ∑' k : ℕ, (1 + 2 * π * a * ((k : ℝ) + 1)) *
        Real.exp (-2 * π * a * ((k : ℝ) + 1)) * Real.cos (2 * π * u * ((k : ℝ) + 1)) := by
  let w : ℍ := ⟨(u : ℂ) + Complex.I * (a : ℂ), by simp [ha]⟩
  have hre : w.re = u := by simp [w]
  have him : w.im = a := by simp [w]
  simpa only [hre, him] using tsum_int_inv_norm_pow_four_aux w

/-! ### Section 4C: 2D Fourier expansion of E*(x + i y, 2) -/

noncomputable def zeta3 : ℝ :=
  ∑' m : ℕ, (1 : ℝ) / ((m : ℝ) + 1) ^ 3

noncomputable def ErealFourierTerm (x y : ℝ) (N : ℕ) : ℝ :=
  (ArithmeticFunction.sigma 3 (N + 1) : ℝ) / ((N : ℝ) + 1) ^ 2 *
    (1 + 1 / (2 * π * ((N : ℝ) + 1) * y)) *
    Real.exp (-2 * π * ((N : ℝ) + 1) * y) * Real.cos (2 * π * ((N : ℝ) + 1) * x)

private lemma summable_poly_mul_exp (p : ℕ) {a : ℝ} (ha : 0 < a) :
    Summable (fun N : ℕ => ((N : ℝ) + 1) ^ p * Real.exp (-2 * a * ((N : ℝ) + 1))) := by
  have hr_lt : Real.exp (-a) < 1 := by
    rw [Real.exp_lt_one_iff]; linarith
  have hgeom : Summable (fun N : ℕ => ((p.factorial : ℝ) / a ^ p) * (Real.exp (-a)) ^ (N + 1)) := by
    have h := (summable_geometric_of_lt_one (Real.exp_pos (-a)).le hr_lt).mul_left
      (((p.factorial : ℝ) / a ^ p) * Real.exp (-a))
    refine h.congr fun N => ?_; rw [pow_succ']; ring
  refine Summable.of_nonneg_of_le (fun N => by positivity) (fun N => ?_) hgeom
  have hx : 0 ≤ a * ((N : ℝ) + 1) := by positivity
  have hexp_ge : (a * ((N : ℝ) + 1)) ^ p / (p.factorial : ℝ) ≤ Real.exp (a * ((N : ℝ) + 1)) :=
    Real.pow_div_factorial_le_exp _ hx p
  have hfac_pos : (0 : ℝ) < (p.factorial : ℝ) := by positivity
  have h1 : ((N : ℝ) + 1) ^ p ≤ ((p.factorial : ℝ) / a ^ p) * Real.exp (a * ((N : ℝ) + 1)) := by
    rw [mul_pow] at hexp_ge
    have h2 : a ^ p * ((N : ℝ) + 1) ^ p ≤ Real.exp (a * ((N : ℝ) + 1)) * (p.factorial : ℝ) :=
      (div_le_iff₀ hfac_pos).mp hexp_ge
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : (0 : ℝ) < a ^ p)]
    linarith
  have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-2 * a * ((N : ℝ) + 1))).le
  have hrew : Real.exp (a * ((N : ℝ) + 1)) * Real.exp (-2 * a * ((N : ℝ) + 1)) =
      (Real.exp (-a)) ^ (N + 1) := by
    rw [← Real.exp_add, ← Real.exp_nat_mul]
    congr 1; push_cast; ring
  calc
    ((N : ℝ) + 1) ^ p * Real.exp (-2 * a * ((N : ℝ) + 1))
      ≤ ((p.factorial : ℝ) / a ^ p) * Real.exp (a * ((N : ℝ) + 1)) * Real.exp (-2 * a * ((N : ℝ) + 1)) := h2
    _ = ((p.factorial : ℝ) / a ^ p) * (Real.exp (-a)) ^ (N + 1) := by rw [mul_assoc, hrew]

private lemma ErealFourierTerm_summable (x : ℝ) {y : ℝ} (hy : 0 < y) :
    Summable (ErealFourierTerm x y) := by
  have ha : 0 < π * y := by positivity [Real.pi_pos]
  have hdom : Summable (fun N : ℕ =>
      (1 + 1 / (2 * π * y)) * (((N : ℝ) + 1) ^ 2 * Real.exp (-2 * (π * y) * ((N : ℝ) + 1)))) :=
    (summable_poly_mul_exp 2 ha).mul_left (1 + 1 / (2 * π * y))
  refine Summable.of_norm_bounded hdom fun N => ?_
  unfold ErealFourierTerm
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_div]
  have hs_le : (ArithmeticFunction.sigma 3 (N + 1) : ℝ) ≤ ((N : ℝ) + 1) ^ 4 := by
    have h := ArithmeticFunction.sigma_le_pow_succ 3 (N + 1)
    have h' : (ArithmeticFunction.sigma 3 (N + 1) : ℝ) ≤ ((N + 1 : ℕ) : ℝ) ^ (3 + 1) := by
      exact_mod_cast h
    simpa [Nat.cast_add, Nat.cast_one] using h'
  have hN1 : (1 : ℝ) ≤ (N : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) N]
  have hdiv_le : |(ArithmeticFunction.sigma 3 (N + 1) : ℝ)| / |((N : ℝ) + 1) ^ 2| ≤ ((N : ℝ) + 1) ^ 2 := by
    rw [abs_of_nonneg (Nat.cast_nonneg _), abs_of_pos (by positivity : (0 : ℝ) < ((N : ℝ) + 1) ^ 2),
      div_le_iff₀ (by positivity)]
    nlinarith
  have hfac_le : |1 + 1 / (2 * π * ((N : ℝ) + 1) * y)| ≤ 1 + 1 / (2 * π * y) := by
    rw [abs_of_pos (by positivity [Real.pi_pos])]
    have hle : 2 * π * y ≤ 2 * π * ((N : ℝ) + 1) * y := by nlinarith [Real.pi_pos]
    have := one_div_le_one_div_of_le (by positivity [Real.pi_pos]) hle
    linarith
  have hcos : |Real.cos (2 * π * ((N : ℝ) + 1) * x)| ≤ 1 := Real.abs_cos_le_one _
  have hexp_eq : |Real.exp (-2 * π * ((N : ℝ) + 1) * y)| = Real.exp (-2 * (π * y) * ((N : ℝ) + 1)) := by
    rw [abs_of_pos (Real.exp_pos _)]; congr 1; ring
  rw [hexp_eq]
  calc
    |(ArithmeticFunction.sigma 3 (N + 1) : ℝ)| / |((N : ℝ) + 1) ^ 2| *
        |1 + 1 / (2 * π * ((N : ℝ) + 1) * y)| * Real.exp (-2 * (π * y) * ((N : ℝ) + 1)) *
        |Real.cos (2 * π * ((N : ℝ) + 1) * x)|
      ≤ ((N : ℝ) + 1) ^ 2 * (1 + 1 / (2 * π * y)) * Real.exp (-2 * (π * y) * ((N : ℝ) + 1)) * 1 := by
        gcongr
    _ = (1 + 1 / (2 * π * y)) * (((N : ℝ) + 1) ^ 2 * Real.exp (-2 * (π * y) * ((N : ℝ) + 1))) := by ring

private lemma sigma3_div_cube (N : ℕ) :
    ∑ d ∈ (N + 1).divisors, (1 : ℝ) / (d : ℝ) ^ 3 =
      (ArithmeticFunction.sigma 3 (N + 1) : ℝ) / ((N : ℝ) + 1) ^ 3 := by
  have hN : (N + 1 : ℕ) ≠ 0 := Nat.succ_ne_zero N
  have hN_r : ((N : ℝ) + 1) ^ 3 ≠ 0 := by positivity
  rw [eq_div_iff hN_r, Finset.sum_mul, ArithmeticFunction.sigma_apply]
  push_cast
  have hrew : ∀ d ∈ (N + 1).divisors, (1 : ℝ) / (d : ℝ) ^ 3 * ((N : ℝ) + 1) ^ 3 =
      (((N + 1) / d : ℕ) : ℝ) ^ 3 := by
    intro d hd
    have hd_dvd : d ∣ N + 1 := Nat.dvd_of_mem_divisors hd
    have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
    have hmul : (d : ℝ) * (((N + 1) / d : ℕ) : ℝ) = (N : ℝ) + 1 := by
      have hnat : d * ((N + 1) / d) = N + 1 := Nat.mul_div_cancel' hd_dvd
      exact_mod_cast hnat
    have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
    rw [← hmul, mul_pow]; field_simp [hd_ne]
  rw [Finset.sum_congr rfl hrew]
  exact Nat.sum_div_divisors (N + 1) (fun d => (d : ℝ) ^ 3)

theorem Ereal_fourier (x y : ℝ) (hy : 0 < y) :
    Ereal ⟨(x : ℂ) + Complex.I * (y : ℂ), by simp [hy]⟩ =
      (π ^ 4 / 45) * y ^ 2 + (π * zeta3) / y +
      4 * π ^ 2 * ∑' N : ℕ, ErealFourierTerm x y N := by
  let z : ℍ := ⟨(x : ℂ) + Complex.I * (y : ℂ), by simp [hy]⟩
  have hz_coe : (z : ℂ) = (x : ℂ) + Complex.I * (y : ℂ) := rfl
  have hz_im : z.im = y := by simp [z]
  have hsumm := Ereal_summable z
  have hnonneg : ∀ p : ℤ × ℤ, 0 ≤ ErealTerm z p := fun p => by unfold ErealTerm; split_ifs <;> positivity
  have hprod_nn := (summable_prod_of_nonneg hnonneg).mp hsumm
  have hprod_split : Ereal z = ∑' m : ℤ, ∑' n : ℤ, ErealTerm z (m, n) :=
    hsumm.tsum_prod' hprod_nn.1
  rw [show Ereal ⟨(x : ℂ) + Complex.I * (y : ℂ), by simp [hy]⟩ = Ereal z from rfl, hprod_split]
  have houter_summ : Summable (fun m : ℤ => ∑' n : ℤ, ErealTerm z (m, n)) := hprod_nn.2
  rw [tsum_int_eq_zero_add_nat houter_summ]
  -- m = 0 term
  have hm0 : ∑' n : ℤ, ErealTerm z (0, n) = (π ^ 4 / 45) * y ^ 2 := by
    have hsumm0 : Summable (fun n : ℤ => ErealTerm z (0, n)) :=
      hsumm.comp_injective (fun a b h => by simpa using h)
    rw [tsum_int_eq_zero_add_nat hsumm0]
    have h00 : ErealTerm z (0, 0) = 0 := by simp [ErealTerm]
    rw [h00, zero_add]
    have hterm0 : ∀ n : ℕ, ErealTerm z (0, (n : ℤ) + 1) + ErealTerm z (0, -((n : ℤ) + 1)) =
        (2 * y ^ 2) * (1 / ((n : ℝ) + 1) ^ 4) := by
      intro n
      have hne1 : ((0 : ℤ), (n : ℤ) + 1) ≠ (0, 0) := by simp; omega
      have hne2 : ((0 : ℤ), -((n : ℤ) + 1)) ≠ (0, 0) := by simp; omega
      simp only [ErealTerm, hne1, hne2, ↓reduceIte, Int.cast_zero, zero_mul, zero_add, hz_im]
      have hn1 : ‖(((n : ℤ) + 1 : ℤ) : ℂ)‖ = (n : ℝ) + 1 := by
        have : (((n : ℤ) + 1 : ℤ) : ℂ) = (((n : ℝ) + 1 : ℝ) : ℂ) := by push_cast; rfl
        rw [this, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have hn2 : ‖((-((n : ℤ) + 1) : ℤ) : ℂ)‖ = (n : ℝ) + 1 := by
        have : ((-((n : ℤ) + 1) : ℤ) : ℂ) = (-(((n : ℝ) + 1 : ℝ) : ℂ)) := by push_cast; ring
        rw [this, norm_neg, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      rw [hn1, hn2]; ring
    rw [tsum_congr hterm0, tsum_mul_left]
    have hzeta4 : ∑' n : ℕ, (1 : ℝ) / ((n : ℝ) + 1) ^ 4 = π ^ 4 / 90 := by
      have h := hasSum_zeta_four.tsum_eq
      have hsumm4 : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 4) := hasSum_zeta_four.summable
      rw [hsumm4.tsum_eq_zero_add] at h
      simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        div_zero, zero_add, Nat.cast_add, Nat.cast_one] at h
      exact h
    rw [hzeta4]; ring
  rw [hm0]
  -- m ≠ 0 symmetry: -(m+1) equals +(m+1)
  have hsymm : ∀ m : ℕ, ∑' n : ℤ, ErealTerm z (-((m : ℤ) + 1), n) =
      ∑' n : ℤ, ErealTerm z ((m : ℤ) + 1, n) := by
    intro m
    let e : ℤ ≃ ℤ := Equiv.neg ℤ
    rw [← Equiv.tsum_eq e]
    apply tsum_congr; intro n
    have h1 : (-((m : ℤ) + 1), -n) ≠ (0, 0) := by simp; omega
    have h2 : (((m : ℤ) + 1), n) ≠ (0, 0) := by simp; omega
    simp only [e, Equiv.neg_apply, ErealTerm, h1, h2, ↓reduceIte]
    have hnorm : ‖((-((m : ℤ) + 1) : ℤ) : ℂ) * (z : ℂ) + ((-n : ℤ) : ℂ)‖ =
        ‖((((m : ℤ) + 1) : ℤ) : ℂ) * (z : ℂ) + (n : ℂ)‖ := by
      have : ((-((m : ℤ) + 1) : ℤ) : ℂ) * (z : ℂ) + ((-n : ℤ) : ℂ) =
          -((((((m : ℤ) + 1) : ℤ) : ℂ) * (z : ℂ) + (n : ℂ))) := by push_cast; ring
      rw [this, norm_neg]
    rw [hnorm]
  -- rewrite each positive m inner sum via tsum_int_inv_norm_pow_four
  have hm_eval : ∀ m : ℕ, ∑' n : ℤ, ErealTerm z ((m : ℤ) + 1, n) +
      ∑' n : ℤ, ErealTerm z (-((m : ℤ) + 1), n) =
      (π / y) * (1 / ((m : ℝ) + 1) ^ 3) +
      (2 * π / y) * ∑' k : ℕ, (1 + 2 * π * ((m : ℝ) + 1) * ((k : ℝ) + 1) * y) / ((m : ℝ) + 1) ^ 3 *
        Real.exp (-2 * π * ((m : ℝ) + 1) * ((k : ℝ) + 1) * y) *
        Real.cos (2 * π * ((m : ℝ) + 1) * ((k : ℝ) + 1) * x) := by
    intro m
    rw [hsymm m, ← two_mul]
    have hinner : ∀ n : ℤ, ErealTerm z ((m : ℤ) + 1, n) =
        y ^ 2 * (1 / ((((m : ℝ) + 1) * x + (n : ℝ)) ^ 2 + (((m : ℝ) + 1) * y) ^ 2) ^ 2) := by
      intro n
      have hne : (((m : ℤ) + 1), n) ≠ (0, 0) := by simp; omega
      simp only [ErealTerm, hne, ↓reduceIte, hz_im]
      have hnorm4 : ‖((((m : ℤ) + 1) : ℤ) : ℂ) * (z : ℂ) + (n : ℂ)‖ ^ 4 =
          ((((m : ℝ) + 1) * x + (n : ℝ)) ^ 2 + (((m : ℝ) + 1) * y) ^ 2) ^ 2 := by
        have hsq : ‖((((m : ℤ) + 1) : ℤ) : ℂ) * (z : ℂ) + (n : ℂ)‖ ^ 2 =
            (((m : ℝ) + 1) * x + (n : ℝ)) ^ 2 + (((m : ℝ) + 1) * y) ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply, hz_coe]
          have hre : ((((m : ℤ) + 1 : ℤ) : ℂ) * ((x : ℂ) + Complex.I * (y : ℂ)) + (n : ℂ)).re =
              ((m : ℝ) + 1) * x + (n : ℝ) := by simp
          have him : ((((m : ℤ) + 1 : ℤ) : ℂ) * ((x : ℂ) + Complex.I * (y : ℂ)) + (n : ℂ)).im =
              ((m : ℝ) + 1) * y := by simp
          rw [hre, him]; ring
        rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, hsq]
      rw [hnorm4]; ring
    rw [tsum_congr hinner, tsum_mul_left, ← mul_assoc,
      tsum_int_inv_norm_pow_four (((m : ℝ) + 1) * x) (((m : ℝ) + 1) * y) (by positivity)]
    have hm_ne : ((m : ℝ) + 1) ≠ 0 := by positivity
    have hmul_in : (2 * y ^ 2) * (π / (((m : ℝ) + 1) * y) ^ 3 *
        ∑' k : ℕ, (1 + 2 * π * (((m : ℝ) + 1) * y) * ((k : ℝ) + 1)) *
          Real.exp (-2 * π * (((m : ℝ) + 1) * y) * ((k : ℝ) + 1)) *
          Real.cos (2 * π * (((m : ℝ) + 1) * x) * ((k : ℝ) + 1))) =
        (2 * π / y) * ∑' k : ℕ, (1 + 2 * π * ((m : ℝ) + 1) * ((k : ℝ) + 1) * y) / ((m : ℝ) + 1) ^ 3 *
          Real.exp (-2 * π * ((m : ℝ) + 1) * ((k : ℝ) + 1) * y) *
          Real.cos (2 * π * ((m : ℝ) + 1) * ((k : ℝ) + 1) * x) := by
      have hfactor : ∀ k : ℕ, (1 + 2 * π * ((m : ℝ) + 1) * ((k : ℝ) + 1) * y) / ((m : ℝ) + 1) ^ 3 *
          Real.exp (-2 * π * ((m : ℝ) + 1) * ((k : ℝ) + 1) * y) *
          Real.cos (2 * π * ((m : ℝ) + 1) * ((k : ℝ) + 1) * x) =
          (1 / ((m : ℝ) + 1) ^ 3) * ((1 + 2 * π * (((m : ℝ) + 1) * y) * ((k : ℝ) + 1)) *
            Real.exp (-2 * π * (((m : ℝ) + 1) * y) * ((k : ℝ) + 1)) *
            Real.cos (2 * π * (((m : ℝ) + 1) * x) * ((k : ℝ) + 1))) := by
        intro k
        have he1 : -2 * π * ((m : ℝ) + 1) * ((k : ℝ) + 1) * y = -2 * π * (((m : ℝ) + 1) * y) * ((k : ℝ) + 1) := by ring
        have he2 : 2 * π * ((m : ℝ) + 1) * ((k : ℝ) + 1) * x = 2 * π * (((m : ℝ) + 1) * x) * ((k : ℝ) + 1) := by ring
        rw [he1, he2]; ring
      rw [tsum_congr hfactor, tsum_mul_left]
      set S := ∑' k : ℕ, (1 + 2 * π * (((m : ℝ) + 1) * y) * ((k : ℝ) + 1)) *
        Real.exp (-2 * π * (((m : ℝ) + 1) * y) * ((k : ℝ) + 1)) *
        Real.cos (2 * π * (((m : ℝ) + 1) * x) * ((k : ℝ) + 1))
      field_simp [hm_ne, hy.ne']
    rw [mul_add, hmul_in]
    congr 1; field_simp [hm_ne, hy.ne']
  rw [tsum_congr hm_eval]
  -- Define double term g (m, k)
  let g : ℕ × ℕ → ℝ := fun p =>
    (1 + 2 * π * ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1) * y) / ((p.1 : ℝ) + 1) ^ 3 *
      Real.exp (-2 * π * ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1) * y) *
      Real.cos (2 * π * ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1) * x)
  have hg_summ : Summable g := by
    have ha : 0 < π * y / 2 := by positivity [Real.pi_pos]
    have hs1 : Summable (fun m : ℕ => ((m : ℝ) + 1) * Real.exp (-2 * (π * y / 2) * ((m : ℝ) + 1))) := by
      simpa only [pow_one] using summable_poly_mul_exp 1 ha
    have hs2 : Summable (fun k : ℕ => ((k : ℝ) + 1) * Real.exp (-2 * (π * y / 2) * ((k : ℝ) + 1))) := by
      simpa only [pow_one] using summable_poly_mul_exp 1 ha
    have hprod := (hs1.mul_of_nonneg hs2 (fun _ => by positivity) (fun _ => by positivity)).mul_left
      (1 + 2 * π * y)
    refine Summable.of_norm_bounded hprod fun ⟨m, k⟩ => ?_
    simp only [g, Real.norm_eq_abs, abs_mul, abs_div]
    have hm1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
    have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hprod_ge : ((m : ℝ) + 1) + ((k : ℝ) + 1) ≤ 2 * (((m : ℝ) + 1) * ((k : ℝ) + 1)) := by nlinarith
    have hexp_le : Real.exp (-2 * π * ((m : ℝ) + 1) * ((k : ℝ) + 1) * y) ≤
        Real.exp (-2 * (π * y / 2) * ((m : ℝ) + 1)) * Real.exp (-2 * (π * y / 2) * ((k : ℝ) + 1)) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      nlinarith [Real.pi_pos]
    have hfac1 : |1 + 2 * π * ((m : ℝ) + 1) * ((k : ℝ) + 1) * y| / |((m : ℝ) + 1) ^ 3| ≤
        (1 + 2 * π * y) * (((m : ℝ) + 1) * ((k : ℝ) + 1)) := by
      rw [abs_of_pos (by positivity [Real.pi_pos]), abs_of_pos (by positivity : (0 : ℝ) < ((m : ℝ) + 1) ^ 3)]
      have hden_ge : (1 : ℝ) ≤ ((m : ℝ) + 1) ^ 3 := one_le_pow₀ hm1
      have hnum_le : 1 + 2 * π * ((m : ℝ) + 1) * ((k : ℝ) + 1) * y ≤
          (1 + 2 * π * y) * (((m : ℝ) + 1) * ((k : ℝ) + 1)) := by nlinarith [Real.pi_pos]
      have h1 : (1 + 2 * π * ((m : ℝ) + 1) * ((k : ℝ) + 1) * y) / ((m : ℝ) + 1) ^ 3 ≤
          1 + 2 * π * ((m : ℝ) + 1) * ((k : ℝ) + 1) * y :=
        div_le_self (by positivity [Real.pi_pos]) hden_ge
      linarith
    have hcos : |Real.cos (2 * π * ((m : ℝ) + 1) * ((k : ℝ) + 1) * x)| ≤ 1 := Real.abs_cos_le_one _
    rw [abs_of_pos (Real.exp_pos _)]
    calc
      |1 + 2 * π * ((m : ℝ) + 1) * ((k : ℝ) + 1) * y| / |((m : ℝ) + 1) ^ 3| *
          Real.exp (-2 * π * ((m : ℝ) + 1) * ((k : ℝ) + 1) * y) *
          |Real.cos (2 * π * ((m : ℝ) + 1) * ((k : ℝ) + 1) * x)|
        ≤ ((1 + 2 * π * y) * (((m : ℝ) + 1) * ((k : ℝ) + 1))) *
            (Real.exp (-2 * (π * y / 2) * ((m : ℝ) + 1)) * Real.exp (-2 * (π * y / 2) * ((k : ℝ) + 1))) * 1 := by
          gcongr
      _ = (1 + 2 * π * y) * (((m : ℝ) + 1) * Real.exp (-2 * (π * y / 2) * ((m : ℝ) + 1)) *
            (((k : ℝ) + 1) * Real.exp (-2 * (π * y / 2) * ((k : ℝ) + 1)))) := by ring
  have hzeta3_summ : Summable (fun m : ℕ => (π / y) * (1 / ((m : ℝ) + 1) ^ 3)) := by
    have h3 : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 3) := by
      simp
    exact (((summable_nat_add_iff (f := fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 3) 1).mpr h3).congr
      (fun n => by push_cast; rfl)).mul_left (π / y)
  have hg_abs_nn := (summable_prod_of_nonneg (fun p : ℕ × ℕ => abs_nonneg (g p))).mp hg_summ.abs
  have hg_inner : ∀ m : ℕ, Summable (fun k : ℕ => g (m, k)) :=
    fun m => Summable.of_abs (hg_abs_nn.1 m)
  have hg_left : Summable (fun m : ℕ => (2 * π / y) * ∑' k : ℕ, g (m, k)) := by
    have h1 : Summable (fun m : ℕ => ∑' k : ℕ, g (m, k)) :=
      Summable.of_norm_bounded hg_abs_nn.2 fun m => by
        simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm (hg_inner m).norm
    exact h1.mul_left (2 * π / y)
  rw [hzeta3_summ.tsum_add hg_left, tsum_mul_left, tsum_mul_left, ← hg_summ.tsum_prod' hg_inner]
  -- Regroup ∑' p : ℕ × ℕ, g p by fiber f p = (p.1 + 1) * (p.2 + 1) - 1
  let f : ℕ × ℕ → ℕ := fun p => (p.1 + 1) * (p.2 + 1) - 1
  have hfib : ∑' p : ℕ × ℕ, g p = ∑' N : ℕ, ∑' p : {p : ℕ × ℕ // f p = N}, g p.1 := by
    let e := Equiv.sigmaFiberEquiv f
    rw [← Equiv.tsum_eq e]
    have hse : Summable (fun x : Σ N : ℕ, {p : ℕ × ℕ // f p = N} => g (e x)) :=
      hg_summ.comp_injective e.injective
    exact hse.tsum_sigma' (fun N => hse.comp_injective sigma_mk_injective)
  rw [hfib]
  have hfib_eval : ∀ N : ℕ, (2 * π / y) * (∑' p : {p : ℕ × ℕ // f p = N}, g p.1) = 4 * π ^ 2 * ErealFourierTerm x y N := by
    intro N
    let φ : {d : ℕ // d ∈ (N + 1).divisors} ≃ {p : ℕ × ℕ // f p = N} :=
      { toFun := fun ⟨d, hd⟩ =>
          ⟨(d - 1, (N + 1) / d - 1), by
            have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
            have hd_dvd : d ∣ N + 1 := Nat.dvd_of_mem_divisors hd
            have hq_pos : 0 < (N + 1) / d := Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos N) hd_dvd) hd_pos
            simp only [f]
            rw [Nat.sub_add_cancel hd_pos, Nat.sub_add_cancel hq_pos, Nat.mul_div_cancel' hd_dvd]
            omega⟩
        invFun := fun ⟨p, hp⟩ =>
          ⟨p.1 + 1, by
            rw [Nat.mem_divisors]
            have hmul : (p.1 + 1) * (p.2 + 1) = N + 1 := by
              simp only [f] at hp
              have hpos : 1 ≤ (p.1 + 1) * (p.2 + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
              omega
            exact ⟨⟨p.2 + 1, hmul.symm⟩, Nat.succ_ne_zero N⟩⟩
        left_inv := fun ⟨d, hd⟩ => by
          ext; exact Nat.sub_add_cancel (Nat.pos_of_mem_divisors hd)
        right_inv := fun ⟨p, hp⟩ => by
          have hmul : (p.1 + 1) * (p.2 + 1) = N + 1 := by
            simp only [f] at hp
            have hpos : 1 ≤ (p.1 + 1) * (p.2 + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
            omega
          ext
          · simp
          · simp [← hmul] }
    have hsum_eq : ∑' p : {p : ℕ × ℕ // f p = N}, g p.1 = ∑ d ∈ (N + 1).divisors,
        ((1 + 2 * π * ((N : ℝ) + 1) * y) * Real.exp (-2 * π * ((N : ℝ) + 1) * y) *
          Real.cos (2 * π * ((N : ℝ) + 1) * x)) * (1 / (d : ℝ) ^ 3) := by
      rw [← Equiv.tsum_eq φ, tsum_fintype, ← Finset.sum_coe_sort (N + 1).divisors]
      apply Finset.sum_congr rfl
      intro ⟨d, hd⟩ _
      have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
      have hd_dvd : d ∣ N + 1 := Nat.dvd_of_mem_divisors hd
      have hq_pos : 0 < (N + 1) / d := Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos N) hd_dvd) hd_pos
      have hd1 : (((d - 1 : ℕ) : ℝ) + 1) = (d : ℝ) := by
        exact_mod_cast Nat.sub_add_cancel hd_pos
      have hq1 : ((((N + 1) / d - 1 : ℕ) : ℝ) + 1) = (((N + 1) / d : ℕ) : ℝ) := by
        exact_mod_cast Nat.sub_add_cancel hq_pos
      have hmul : (d : ℝ) * (((N + 1) / d : ℕ) : ℝ) = (N : ℝ) + 1 := by
        exact_mod_cast Nat.mul_div_cancel' hd_dvd
      simp only [φ, Equiv.coe_fn_mk, g, hd1, hq1]
      have ha1 : 2 * π * (d : ℝ) * (((N + 1) / d : ℕ) : ℝ) * y = 2 * π * ((N : ℝ) + 1) * y := by
        rw [mul_assoc (2 * π), hmul]
      have ha2 : -2 * π * (d : ℝ) * (((N + 1) / d : ℕ) : ℝ) * y = -2 * π * ((N : ℝ) + 1) * y := by
        rw [mul_assoc (-2 * π), hmul]
      have ha3 : 2 * π * (d : ℝ) * (((N + 1) / d : ℕ) : ℝ) * x = 2 * π * ((N : ℝ) + 1) * x := by
        rw [mul_assoc (2 * π), hmul]
      rw [ha1, ha2, ha3]; ring
    rw [hsum_eq, ← Finset.mul_sum, sigma3_div_cube N]
    unfold ErealFourierTerm
    have hN_ne : (N : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hy.ne', Real.pi_ne_zero, hN_ne]
    ring
  have hfinal : (2 * π / y) * ∑' N : ℕ, ∑' p : {p : ℕ × ℕ // f p = N}, g p.1 =
      4 * π ^ 2 * ∑' N : ℕ, ErealFourierTerm x y N := by
    rw [← tsum_mul_left, tsum_congr hfib_eval, tsum_mul_left]
  rw [hfinal]
  have hzeta_eq : (π / y) * ∑' m : ℕ, (1 : ℝ) / ((m : ℝ) + 1) ^ 3 = π * zeta3 / y := by
    rw [zeta3]; ring
  rw [hzeta_eq]; ring

/-! ### Section 4D: Phi(t), differential equation, and vanishing at t₁ = √3 / 6 -/

noncomputable def tauLine (t : ℝ) (ht : 0 < t) : ℍ :=
  ⟨1 / 2 + Complex.I * (t : ℂ), by simp [ht]⟩

noncomputable def Phi (t : ℝ) : ℝ :=
  if h : 0 < t then
    (15 / (2 * π ^ 2)) * (Ereal (mul3 (tauLine t h)) - Ereal (tauLine t h))
  else 0

noncomputable def PhiSeriesTerm (t : ℝ) (N : ℕ) : ℝ :=
  (ArithmeticFunction.sigma 3 (N + 1) : ℝ) / ((N : ℝ) + 1) ^ 2 *
    ((1 - 1 / (3 * ((N : ℝ) + 1) * (-2 * π * t))) * (-Real.exp (-2 * π * t)) ^ (3 * (N + 1)) -
     (1 - 1 / (((N : ℝ) + 1) * (-2 * π * t))) * (-Real.exp (-2 * π * t)) ^ (N + 1))

noncomputable def PhiSeries (t : ℝ) : ℝ :=
  (-2 * π * t) ^ 2 / 3 + 10 * zeta3 / (-2 * π * t) + 30 * ∑' N : ℕ, PhiSeriesTerm t N

noncomputable def Phi2 (t : ℝ) : ℝ :=
  (-2 * π * t) +
    90 * ∑' N : ℕ, (ArithmeticFunction.sigma 3 (N + 1) : ℝ) / ((N : ℝ) + 1) *
      (-Real.exp (-2 * π * t)) ^ (3 * (N + 1)) -
    30 * ∑' N : ℕ, (ArithmeticFunction.sigma 3 (N + 1) : ℝ) / ((N : ℝ) + 1) *
      (-Real.exp (-2 * π * t)) ^ (N + 1)

noncomputable def calE4Real (t : ℝ) : ℝ :=
  1 +
    270 * ∑' N : ℕ, (ArithmeticFunction.sigma 3 (N + 1) : ℝ) *
      (-Real.exp (-2 * π * t)) ^ (3 * (N + 1)) -
    30 * ∑' N : ℕ, (ArithmeticFunction.sigma 3 (N + 1) : ℝ) *
      (-Real.exp (-2 * π * t)) ^ (N + 1)

private lemma cos_pi_mul_nat (m : ℕ) : Real.cos (2 * π * (m : ℝ) * (1 / 2)) = (-1 : ℝ) ^ m := by
  have : 2 * π * (m : ℝ) * (1 / 2) = (m : ℝ) * π := by ring
  rw [this, Real.cos_nat_mul_pi]

private lemma cos_three_halves_pi_mul_nat (m : ℕ) :
    Real.cos (2 * π * (m : ℝ) * (3 / 2)) = (-1 : ℝ) ^ (3 * m) := by
  have : 2 * π * (m : ℝ) * (3 / 2) = ((3 * m : ℕ) : ℝ) * π := by push_cast; ring
  rw [this, Real.cos_nat_mul_pi]

private lemma neg_exp_pow (t : ℝ) (m : ℕ) :
    (-Real.exp (-2 * π * t)) ^ m = (-1 : ℝ) ^ m * Real.exp (-2 * π * (m : ℝ) * t) := by
  rw [neg_eq_neg_one_mul, mul_pow, ← Real.exp_nat_mul]
  congr 2; ring

theorem Phi_eq_PhiSeries {t : ℝ} (ht : 0 < t) : Phi t = PhiSeries t := by
  simp only [Phi, ht, ↓reduceDIte]
  have h1 : Ereal (tauLine t ht) =
      (π ^ 4 / 45) * t ^ 2 + (π * zeta3) / t + 4 * π ^ 2 * ∑' N : ℕ, ErealFourierTerm (1 / 2) t N := by
    have h := Ereal_fourier (1 / 2) t ht
    convert h using 2
    ext; simp [tauLine]
  have h3 : Ereal (mul3 (tauLine t ht)) =
      (π ^ 4 / 45) * (3 * t) ^ 2 + (π * zeta3) / (3 * t) +
      4 * π ^ 2 * ∑' N : ℕ, ErealFourierTerm (3 / 2) (3 * t) N := by
    have h := Ereal_fourier (3 / 2) (3 * t) (by linarith)
    convert h using 2
    ext; simp [mul3, tauLine]; ring
  rw [h1, h3]
  have hs1 := ErealFourierTerm_summable (1 / 2) ht
  have hs3 := ErealFourierTerm_summable (3 / 2) (by linarith : 0 < 3 * t)
  have hterm : ∀ N : ℕ, ErealFourierTerm (3 / 2) (3 * t) N - ErealFourierTerm (1 / 2) t N =
      PhiSeriesTerm t N := by
    intro N
    unfold ErealFourierTerm PhiSeriesTerm
    have hN : (N : ℝ) + 1 ≠ 0 := by positivity
    have hc1 : Real.cos (2 * π * ((N : ℝ) + 1) * (1 / 2)) = (-1 : ℝ) ^ (N + 1) := by
      simpa [Nat.cast_add, Nat.cast_one] using cos_pi_mul_nat (N + 1)
    have hc3 : Real.cos (2 * π * ((N : ℝ) + 1) * (3 / 2)) = (-1 : ℝ) ^ (3 * (N + 1)) := by
      simpa [Nat.cast_add, Nat.cast_one] using cos_three_halves_pi_mul_nat (N + 1)
    have he1 : Real.exp (-2 * π * ((N : ℝ) + 1) * t) * (-1 : ℝ) ^ (N + 1) =
        (-Real.exp (-2 * π * t)) ^ (N + 1) := by
      rw [neg_exp_pow, mul_comm]; congr 2; push_cast; ring
    have he3 : Real.exp (-2 * π * ((N : ℝ) + 1) * (3 * t)) * (-1 : ℝ) ^ (3 * (N + 1)) =
        (-Real.exp (-2 * π * t)) ^ (3 * (N + 1)) := by
      rw [neg_exp_pow, mul_comm]; congr 2; push_cast; ring
    rw [hc1, hc3, mul_assoc _ (Real.exp _), he3, mul_assoc _ (Real.exp _), he1]
    have ha1 : 1 + 1 / (2 * π * ((N : ℝ) + 1) * t) = 1 - 1 / (((N : ℝ) + 1) * (-2 * π * t)) := by
      field_simp [Real.pi_ne_zero, ht.ne', hN]; ring
    have ha3 : 1 + 1 / (2 * π * ((N : ℝ) + 1) * (3 * t)) = 1 - 1 / (3 * ((N : ℝ) + 1) * (-2 * π * t)) := by
      field_simp [Real.pi_ne_zero, ht.ne', hN]; ring
    rw [ha1, ha3]; ring
  have hdiff_sum : (∑' N : ℕ, ErealFourierTerm (3 / 2) (3 * t) N) -
      (∑' N : ℕ, ErealFourierTerm (1 / 2) t N) = ∑' N : ℕ, PhiSeriesTerm t N := by
    rw [← hs3.tsum_sub hs1, tsum_congr hterm]
  unfold PhiSeries
  have halg : (15 / (2 * π ^ 2)) *
      (((π ^ 4 / 45) * (3 * t) ^ 2 + (π * zeta3) / (3 * t) + 4 * π ^ 2 * ∑' N : ℕ, ErealFourierTerm (3 / 2) (3 * t) N) -
       ((π ^ 4 / 45) * t ^ 2 + (π * zeta3) / t + 4 * π ^ 2 * ∑' N : ℕ, ErealFourierTerm (1 / 2) t N)) =
      (-2 * π * t) ^ 2 / 3 + 10 * zeta3 / (-2 * π * t) +
      30 * ((∑' N : ℕ, ErealFourierTerm (3 / 2) (3 * t) N) - (∑' N : ℕ, ErealFourierTerm (1 / 2) t N)) := by
    field_simp [Real.pi_ne_zero, ht.ne']; ring
  rw [halg, hdiff_sum]

private lemma summable_sigma3_mul_exp (k : ℕ) {c : ℝ} (hc : 0 < c) :
    Summable (fun N : ℕ => (ArithmeticFunction.sigma 3 (N + 1) : ℝ) * ((N : ℝ) + 1) ^ k *
      Real.exp (-2 * π * c * ((N : ℝ) + 1))) := by
  refine Summable.of_nonneg_of_le (fun N => by positivity) (fun N => ?_)
    (summable_poly_mul_exp (4 + k) (by positivity [Real.pi_pos] : 0 < π * c))
  have hs_le : (ArithmeticFunction.sigma 3 (N + 1) : ℝ) ≤ ((N : ℝ) + 1) ^ 4 := by
    have h := ArithmeticFunction.sigma_le_pow_succ 3 (N + 1)
    have h' : (ArithmeticFunction.sigma 3 (N + 1) : ℝ) ≤ ((N + 1 : ℕ) : ℝ) ^ (3 + 1) := by exact_mod_cast h
    simpa [Nat.cast_add, Nat.cast_one] using h'
  have h1 : (ArithmeticFunction.sigma 3 (N + 1) : ℝ) * ((N : ℝ) + 1) ^ k ≤ ((N : ℝ) + 1) ^ (4 + k) := by
    rw [pow_add]
    exact mul_le_mul_of_nonneg_right hs_le (by positivity)
  have hexp : Real.exp (-2 * π * c * ((N : ℝ) + 1)) = Real.exp (-2 * (π * c) * ((N : ℝ) + 1)) := by
    congr 1; ring
  rw [hexp]
  exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le

private lemma hasDerivAt_neg_exp_pow (m : ℕ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => (-Real.exp (-2 * π * s)) ^ m)
      (-2 * π * (m : ℝ) * (-Real.exp (-2 * π * t)) ^ m) t := by
  have h1 : HasDerivAt (fun s : ℝ => -2 * π * s) (-2 * π) t := by
    simpa using (hasDerivAt_id t).const_mul (-2 * π)
  have h2 : HasDerivAt (fun s : ℝ => -Real.exp (-2 * π * s))
      (-(Real.exp (-2 * π * t) * (-2 * π))) t := h1.exp.neg
  have h3 : HasDerivAt (fun s : ℝ => (-Real.exp (-2 * π * s)) ^ m)
      ((m : ℝ) * (-Real.exp (-2 * π * t)) ^ (m - 1) * (-(Real.exp (-2 * π * t) * (-2 * π)))) t :=
    h2.fun_pow m
  have hval : (m : ℝ) * (-Real.exp (-2 * π * t)) ^ (m - 1) * (-(Real.exp (-2 * π * t) * (-2 * π))) =
      -2 * π * (m : ℝ) * (-Real.exp (-2 * π * t)) ^ m := by
    cases m with
    | zero => simp
    | succ k =>
      simp only [Nat.add_sub_cancel, pow_succ]; push_cast; ring
  rwa [hval] at h3

theorem hasDerivAt_L_mul_Phi {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s : ℝ => (-2 * π * s) * Phi s)
      (-2 * π * ((-2 * π * t) * Phi2 t)) t := by
  set a : ℝ := t / 2
  have ha : 0 < a := by simp only [a]; linarith
  have hmem : t ∈ Set.Ioi a := by show t / 2 < t; linarith
  have heq : (fun s : ℝ => (-2 * π * s) * Phi s) =ᶠ[𝓝 t]
      (fun s : ℝ => (-2 * π * s) ^ 3 / 3 + 10 * zeta3 +
        30 * ∑' N : ℕ, ((-2 * π * s) * PhiSeriesTerm s N)) := by
    filter_upwards [isOpen_Ioi.mem_nhds hmem] with s hs
    have hs_pos : 0 < s := lt_trans ha hs
    rw [Phi_eq_PhiSeries hs_pos, PhiSeries]
    have hs_ne : (-2 * π * s) ≠ 0 := by
      have : 0 < 2 * π * s := by positivity [Real.pi_pos]
      linarith
    have hmul : (-2 * π * s) * ((-2 * π * s) ^ 2 / 3 + 10 * zeta3 / (-2 * π * s) +
        30 * ∑' N : ℕ, PhiSeriesTerm s N) =
        (-2 * π * s) ^ 3 / 3 + 10 * zeta3 + 30 * ((-2 * π * s) * ∑' N : ℕ, PhiSeriesTerm s N) := by
      field_simp [hs_ne]; ring
    rw [hmul, ← tsum_mul_left]
  refine HasDerivAt.congr_of_eventuallyEq ?_ heq
  let g : ℕ → ℝ → ℝ := fun N s => (-2 * π * s) * PhiSeriesTerm s N
  let g' : ℕ → ℝ → ℝ := fun N s =>
    (-2 * π) * ((-2 * π * s) * (ArithmeticFunction.sigma 3 (N + 1) : ℝ) / ((N : ℝ) + 1) *
      (3 * (-Real.exp (-2 * π * s)) ^ (3 * (N + 1)) - (-Real.exp (-2 * π * s)) ^ (N + 1)))
  have hg_deriv : ∀ N : ℕ, ∀ s ∈ Set.Ioi a, HasDerivAt (g N) (g' N s) s := by
    intro N s hs
    have hs_pos : 0 < s := lt_trans ha hs
    have hs_ne : (-2 * π * s) ≠ 0 := by
      have : 0 < 2 * π * s := by positivity [Real.pi_pos]
      linarith
    have hN_ne : (N : ℝ) + 1 ≠ 0 := by positivity
    -- Simplify g N on a neighborhood of s
    have hgeq : g N =ᶠ[𝓝 s] fun u : ℝ =>
        (ArithmeticFunction.sigma 3 (N + 1) : ℝ) / ((N : ℝ) + 1) ^ 2 *
          (((-2 * π * u) - 1 / (3 * ((N : ℝ) + 1))) * (-Real.exp (-2 * π * u)) ^ (3 * (N + 1)) -
           ((-2 * π * u) - 1 / ((N : ℝ) + 1)) * (-Real.exp (-2 * π * u)) ^ (N + 1)) := by
      filter_upwards [isOpen_Ioi.mem_nhds hs] with u hu
      have hu_pos : 0 < u := lt_trans ha hu
      have hu_ne : (-2 * π * u) ≠ 0 := by
        have : 0 < 2 * π * u := by positivity [Real.pi_pos]
        linarith
      simp only [g, PhiSeriesTerm]
      field_simp [hu_ne, hN_ne]; ring
    refine HasDerivAt.congr_of_eventuallyEq ?_ hgeq
    have hL : HasDerivAt (fun u : ℝ => -2 * π * u) (-2 * π) s := by
      simpa using (hasDerivAt_id s).const_mul (-2 * π)
    have hA := (hL.sub_const (1 / (3 * ((N : ℝ) + 1)))).fun_mul (hasDerivAt_neg_exp_pow (3 * (N + 1)) s)
    have hB := (hL.sub_const (1 / ((N : ℝ) + 1))).fun_mul (hasDerivAt_neg_exp_pow (N + 1) s)
    have hC := (hA.fun_sub hB).const_mul ((ArithmeticFunction.sigma 3 (N + 1) : ℝ) / ((N : ℝ) + 1) ^ 2)
    have hval : (ArithmeticFunction.sigma 3 (N + 1) : ℝ) / ((N : ℝ) + 1) ^ 2 *
        ((-2 * π * (-Real.exp (-2 * π * s)) ^ (3 * (N + 1)) +
          (-2 * π * s - 1 / (3 * ((N : ℝ) + 1))) *
            (-2 * π * ((3 * (N + 1) : ℕ) : ℝ) * (-Real.exp (-2 * π * s)) ^ (3 * (N + 1)))) -
         (-2 * π * (-Real.exp (-2 * π * s)) ^ (N + 1) +
          (-2 * π * s - 1 / ((N : ℝ) + 1)) *
            (-2 * π * ((N + 1 : ℕ) : ℝ) * (-Real.exp (-2 * π * s)) ^ (N + 1)))) = g' N s := by
      simp only [g']; push_cast; field_simp [hN_ne]; ring
    rwa [hval] at hC
  let u2 : ℕ → ℝ := fun N =>
    (16 * π) * (ArithmeticFunction.sigma 3 (N + 1) : ℝ) * Real.exp (-2 * π * (a / 2) * ((N : ℝ) + 1))
  have hu2_summ : Summable u2 := by
    have h := (summable_sigma3_mul_exp 0 (by positivity : 0 < a / 2)).mul_left (16 * π)
    refine h.congr fun N => ?_; simp only [u2, pow_zero, mul_one]; ring
  have hg'_bd : ∀ N : ℕ, ∀ s ∈ Set.Ioi a, ‖g' N s‖ ≤ u2 N := by
    intro N s hs
    have hs_pos : 0 < s := lt_trans ha hs
    have hN_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    simp only [g', u2, Real.norm_eq_abs]
    have h1 : |(-2 * π) * ((-2 * π * s) * (ArithmeticFunction.sigma 3 (N + 1) : ℝ) / ((N : ℝ) + 1) *
        (3 * (-Real.exp (-2 * π * s)) ^ (3 * (N + 1)) - (-Real.exp (-2 * π * s)) ^ (N + 1)))| =
        (4 * π ^ 2 * s * (ArithmeticFunction.sigma 3 (N + 1) : ℝ) / ((N : ℝ) + 1)) *
        |3 * (-Real.exp (-2 * π * s)) ^ (3 * (N + 1)) - (-Real.exp (-2 * π * s)) ^ (N + 1)| := by
      simp only [abs_mul, abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        abs_of_pos Real.pi_pos, abs_of_pos hs_pos,
        abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (ArithmeticFunction.sigma 3 (N + 1))),
        abs_of_pos hN_pos]
      ring
    rw [h1]
    have htri : |3 * (-Real.exp (-2 * π * s)) ^ (3 * (N + 1)) - (-Real.exp (-2 * π * s)) ^ (N + 1)| ≤
        4 * Real.exp (-2 * π * s * ((N : ℝ) + 1)) := by
      have hsub := abs_sub (3 * (-Real.exp (-2 * π * s)) ^ (3 * (N + 1))) ((-Real.exp (-2 * π * s)) ^ (N + 1))
      have he1 : |(-Real.exp (-2 * π * s)) ^ (N + 1)| = Real.exp (-2 * π * s * ((N : ℝ) + 1)) := by
        rw [abs_pow, abs_neg, abs_of_pos (Real.exp_pos _), ← Real.exp_nat_mul]
        congr 1; push_cast; ring
      have he3 : |3 * (-Real.exp (-2 * π * s)) ^ (3 * (N + 1))| ≤ 3 * Real.exp (-2 * π * s * ((N : ℝ) + 1)) := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_pow, abs_neg, abs_of_pos (Real.exp_pos _),
          ← Real.exp_nat_mul]
        have hle : Real.exp (((3 * (N + 1) : ℕ) : ℝ) * (-2 * π * s)) ≤ Real.exp (-2 * π * s * ((N : ℝ) + 1)) := by
          apply Real.exp_le_exp.mpr
          have hps : 0 ≤ 2 * π * s * ((N : ℝ) + 1) := by positivity [Real.pi_pos]
          push_cast; nlinarith
        linarith
      linarith
    have hs_exp : π * s * ((N : ℝ) + 1) * Real.exp (-2 * π * s * ((N : ℝ) + 1)) ≤
        Real.exp (-2 * π * (a / 2) * ((N : ℝ) + 1)) := by
      have hge := Real.add_one_le_exp (π * s * ((N : ℝ) + 1))
      have h2 : π * s * ((N : ℝ) + 1) ≤ Real.exp (π * s * ((N : ℝ) + 1)) := by linarith
      have h3 := mul_le_mul_of_nonneg_right h2 (Real.exp_pos (-2 * π * s * ((N : ℝ) + 1))).le
      rw [← Real.exp_add] at h3
      have h4 : Real.exp (π * s * ((N : ℝ) + 1) + -2 * π * s * ((N : ℝ) + 1)) ≤
          Real.exp (-2 * π * (a / 2) * ((N : ℝ) + 1)) := by
        apply Real.exp_le_exp.mpr
        have hgt : a < s := hs
        have hpN : 0 ≤ π * ((N : ℝ) + 1) := by positivity [Real.pi_pos]
        nlinarith
      exact le_trans h3 h4
    have hprod_le : (4 * π ^ 2 * s * (ArithmeticFunction.sigma 3 (N + 1) : ℝ) / ((N : ℝ) + 1)) *
        (4 * Real.exp (-2 * π * s * ((N : ℝ) + 1))) ≤
        (16 * π) * (ArithmeticFunction.sigma 3 (N + 1) : ℝ) * Real.exp (-2 * π * (a / 2) * ((N : ℝ) + 1)) := by
      have hrew : (4 * π ^ 2 * s * (ArithmeticFunction.sigma 3 (N + 1) : ℝ) / ((N : ℝ) + 1)) *
          (4 * Real.exp (-2 * π * s * ((N : ℝ) + 1))) =
          (16 * π * (ArithmeticFunction.sigma 3 (N + 1) : ℝ) / ((N : ℝ) + 1) ^ 2) *
          (π * s * ((N : ℝ) + 1) * Real.exp (-2 * π * s * ((N : ℝ) + 1))) := by
        field_simp [hN_pos.ne']; ring
      rw [hrew]
      have hN1 : (1 : ℝ) ≤ ((N : ℝ) + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) N]
      have hdiv : (16 * π * (ArithmeticFunction.sigma 3 (N + 1) : ℝ)) / ((N : ℝ) + 1) ^ 2 ≤
          16 * π * (ArithmeticFunction.sigma 3 (N + 1) : ℝ) :=
        div_le_self (by positivity [Real.pi_pos]) hN1
      calc
        _ ≤ (16 * π * (ArithmeticFunction.sigma 3 (N + 1) : ℝ)) *
            Real.exp (-2 * π * (a / 2) * ((N : ℝ) + 1)) := by gcongr
        _ = (16 * π) * (ArithmeticFunction.sigma 3 (N + 1) : ℝ) *
            Real.exp (-2 * π * (a / 2) * ((N : ℝ) + 1)) := by ring
    calc
      _ ≤ (4 * π ^ 2 * s * (ArithmeticFunction.sigma 3 (N + 1) : ℝ) / ((N : ℝ) + 1)) *
          (4 * Real.exp (-2 * π * s * ((N : ℝ) + 1))) := by gcongr
      _ ≤ _ := hprod_le
  have hg0 : Summable (fun N : ℕ => g N t) := by
    have hs1 := ErealFourierTerm_summable (1 / 2) ht
    have hs3 := ErealFourierTerm_summable (3 / 2) (by linarith : 0 < 3 * t)
    have hphi_summ : Summable (PhiSeriesTerm t) := by
      refine (hs3.sub hs1).congr fun N => ?_
      unfold ErealFourierTerm PhiSeriesTerm
      have hN : (N : ℝ) + 1 ≠ 0 := by positivity
      have hc1 : Real.cos (2 * π * ((N : ℝ) + 1) * (1 / 2)) = (-1 : ℝ) ^ (N + 1) := by
        simpa [Nat.cast_add, Nat.cast_one] using cos_pi_mul_nat (N + 1)
      have hc3 : Real.cos (2 * π * ((N : ℝ) + 1) * (3 / 2)) = (-1 : ℝ) ^ (3 * (N + 1)) := by
        simpa [Nat.cast_add, Nat.cast_one] using cos_three_halves_pi_mul_nat (N + 1)
      have he1 : Real.exp (-2 * π * ((N : ℝ) + 1) * t) * (-1 : ℝ) ^ (N + 1) =
          (-Real.exp (-2 * π * t)) ^ (N + 1) := by
        rw [neg_exp_pow, mul_comm]; congr 2; push_cast; ring
      have he3 : Real.exp (-2 * π * ((N : ℝ) + 1) * (3 * t)) * (-1 : ℝ) ^ (3 * (N + 1)) =
          (-Real.exp (-2 * π * t)) ^ (3 * (N + 1)) := by
        rw [neg_exp_pow, mul_comm]; congr 2; push_cast; ring
      rw [hc1, hc3, mul_assoc _ (Real.exp _), he3, mul_assoc _ (Real.exp _), he1]
      have ha1 : 1 + 1 / (2 * π * ((N : ℝ) + 1) * t) = 1 - 1 / (((N : ℝ) + 1) * (-2 * π * t)) := by
        field_simp [Real.pi_ne_zero, ht.ne', hN]; ring
      have ha3 : 1 + 1 / (2 * π * ((N : ℝ) + 1) * (3 * t)) = 1 - 1 / (3 * ((N : ℝ) + 1) * (-2 * π * t)) := by
        field_simp [Real.pi_ne_zero, ht.ne', hN]; ring
      rw [ha1, ha3]; ring
    exact hphi_summ.mul_left (-2 * π * t)
  have htsum_d := hasDerivAt_tsum_of_isPreconnected hu2_summ isOpen_Ioi (convex_Ioi a).isPreconnected
    hg_deriv hg'_bd hmem hg0 hmem
  have hpoly_d : HasDerivAt (fun s : ℝ => (-2 * π * s) ^ 3 / 3 + 10 * zeta3)
      ((-2 * π) * (-2 * π * t) ^ 2) t := by
    have hL : HasDerivAt (fun s : ℝ => -2 * π * s) (-2 * π) t := by
      simpa using (hasDerivAt_id t).const_mul (-2 * π)
    have h1 := ((hL.fun_pow 3).div_const 3).add_const (10 * zeta3)
    have hval : ((3 : ℕ) : ℝ) * (-2 * π * t) ^ (3 - 1) * (-2 * π) / 3 = (-2 * π) * (-2 * π * t) ^ 2 := by
      norm_num; ring
    rwa [hval] at h1
  have htot := hpoly_d.fun_add (htsum_d.const_mul 30)
  have hs_a : Summable (fun N : ℕ => (ArithmeticFunction.sigma 3 (N + 1) : ℝ) / ((N : ℝ) + 1) *
      (-Real.exp (-2 * π * t)) ^ (3 * (N + 1))) := by
    refine Summable.of_norm_bounded (summable_sigma3_mul_exp 0 (by positivity : 0 < 3 * t)) fun N => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_nonneg (Nat.cast_nonneg _),
      abs_of_pos (by positivity : (0 : ℝ) < (N : ℝ) + 1), abs_pow, abs_neg,
      abs_of_pos (Real.exp_pos _), ← Real.exp_nat_mul]
    have hdiv : (ArithmeticFunction.sigma 3 (N + 1) : ℝ) / ((N : ℝ) + 1) ≤ (ArithmeticFunction.sigma 3 (N + 1) : ℝ) :=
      div_le_self (Nat.cast_nonneg _) (by linarith [Nat.cast_nonneg (α := ℝ) N])
    have heq : Real.exp (((3 * (N + 1) : ℕ) : ℝ) * (-2 * π * t)) =
        Real.exp (-2 * π * (3 * t) * ((N : ℝ) + 1)) := by congr 1; push_cast; ring
    rw [heq, pow_zero, mul_one]
    exact mul_le_mul_of_nonneg_right hdiv (Real.exp_pos _).le
  have hs_b : Summable (fun N : ℕ => (ArithmeticFunction.sigma 3 (N + 1) : ℝ) / ((N : ℝ) + 1) *
      (-Real.exp (-2 * π * t)) ^ (N + 1)) := by
    refine Summable.of_norm_bounded (summable_sigma3_mul_exp 0 ht) fun N => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_nonneg (Nat.cast_nonneg _),
      abs_of_pos (by positivity : (0 : ℝ) < (N : ℝ) + 1), abs_pow, abs_neg,
      abs_of_pos (Real.exp_pos _), ← Real.exp_nat_mul]
    have hdiv : (ArithmeticFunction.sigma 3 (N + 1) : ℝ) / ((N : ℝ) + 1) ≤ (ArithmeticFunction.sigma 3 (N + 1) : ℝ) :=
      div_le_self (Nat.cast_nonneg _) (by linarith [Nat.cast_nonneg (α := ℝ) N])
    have heq : Real.exp (((N + 1 : ℕ) : ℝ) * (-2 * π * t)) =
        Real.exp (-2 * π * t * ((N : ℝ) + 1)) := by congr 1; push_cast; ring
    rw [heq, pow_zero, mul_one]
    exact mul_le_mul_of_nonneg_right hdiv (Real.exp_pos _).le
  have hsum_g' : ∑' N : ℕ, g' N t =
      (-2 * π) * (-2 * π * t) * (3 * (∑' N : ℕ, (ArithmeticFunction.sigma 3 (N + 1) : ℝ) / ((N : ℝ) + 1) *
        (-Real.exp (-2 * π * t)) ^ (3 * (N + 1))) -
      (∑' N : ℕ, (ArithmeticFunction.sigma 3 (N + 1) : ℝ) / ((N : ℝ) + 1) *
        (-Real.exp (-2 * π * t)) ^ (N + 1))) := by
    have hrew : ∀ N : ℕ, g' N t = ((-2 * π) * (-2 * π * t)) *
        (3 * ((ArithmeticFunction.sigma 3 (N + 1) : ℝ) / ((N : ℝ) + 1) *
          (-Real.exp (-2 * π * t)) ^ (3 * (N + 1))) -
         ((ArithmeticFunction.sigma 3 (N + 1) : ℝ) / ((N : ℝ) + 1) *
          (-Real.exp (-2 * π * t)) ^ (N + 1))) := by
      intro N; simp only [g']; ring
    rw [tsum_congr hrew, tsum_mul_left, (hs_a.mul_left 3).tsum_sub hs_b, tsum_mul_left]
  rw [hsum_g'] at htot
  have hfinal_val : (-2 * π) * (-2 * π * t) ^ 2 +
      30 * ((-2 * π) * (-2 * π * t) * (3 * (∑' N : ℕ, (ArithmeticFunction.sigma 3 (N + 1) : ℝ) / ((N : ℝ) + 1) *
        (-Real.exp (-2 * π * t)) ^ (3 * (N + 1))) -
      (∑' N : ℕ, (ArithmeticFunction.sigma 3 (N + 1) : ℝ) / ((N : ℝ) + 1) *
        (-Real.exp (-2 * π * t)) ^ (N + 1)))) =
      -2 * π * ((-2 * π * t) * Phi2 t) := by
    rw [Phi2]; ring
  rwa [hfinal_val] at htot

theorem hasDerivAt_Phi2 {t : ℝ} (ht : 0 < t) :
    HasDerivAt Phi2 (-2 * π * calE4Real t) t := by
  set a : ℝ := t / 2
  have ha : 0 < a := by simp only [a]; linarith
  have hmem : t ∈ Set.Ioi a := by show t / 2 < t; linarith
  have hdiff_gen : ∀ m : ℕ, 1 ≤ m →
      HasDerivAt (fun s : ℝ => ∑' N : ℕ, (ArithmeticFunction.sigma 3 (N + 1) : ℝ) / ((N : ℝ) + 1) *
          (-Real.exp (-2 * π * s)) ^ (m * (N + 1)))
        (-2 * π * (m : ℝ) * ∑' N : ℕ, (ArithmeticFunction.sigma 3 (N + 1) : ℝ) *
          (-Real.exp (-2 * π * t)) ^ (m * (N + 1))) t := by
    intro m hm
    let fn : ℕ → ℝ → ℝ := fun N s =>
      (ArithmeticFunction.sigma 3 (N + 1) : ℝ) / ((N : ℝ) + 1) * (-Real.exp (-2 * π * s)) ^ (m * (N + 1))
    let fn' : ℕ → ℝ → ℝ := fun N s =>
      (-2 * π * (m : ℝ)) * ((ArithmeticFunction.sigma 3 (N + 1) : ℝ) * (-Real.exp (-2 * π * s)) ^ (m * (N + 1)))
    have hderiv : ∀ N : ℕ, ∀ s ∈ Set.Ioi a, HasDerivAt (fn N) (fn' N s) s := by
      intro N s _
      have h1 := (hasDerivAt_neg_exp_pow (m * (N + 1)) s).const_mul
        ((ArithmeticFunction.sigma 3 (N + 1) : ℝ) / ((N : ℝ) + 1))
      have hval : (ArithmeticFunction.sigma 3 (N + 1) : ℝ) / ((N : ℝ) + 1) *
          (-2 * π * ((m * (N + 1) : ℕ) : ℝ) * (-Real.exp (-2 * π * s)) ^ (m * (N + 1))) = fn' N s := by
        simp only [fn']; push_cast
        have hN : (N : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hN]
      rwa [hval] at h1
    let u : ℕ → ℝ := fun N =>
      (2 * π * (m : ℝ)) * (ArithmeticFunction.sigma 3 (N + 1) : ℝ) * Real.exp (-2 * π * a * ((N : ℝ) + 1))
    have hu : Summable u := by
      have h := (summable_sigma3_mul_exp 0 ha).mul_left (2 * π * (m : ℝ))
      refine h.congr fun N => ?_; simp only [u, pow_zero, mul_one]; ring
    have hbd : ∀ N : ℕ, ∀ s ∈ Set.Ioi a, ‖fn' N s‖ ≤ u N := by
      intro N s hs
      have hs_gt : a < s := hs
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
      simp only [fn', u, Real.norm_eq_abs, abs_mul, abs_neg,
        abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos Real.pi_pos, abs_of_pos hm_pos,
        abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (ArithmeticFunction.sigma 3 (N + 1))),
        abs_pow, abs_of_pos (Real.exp_pos _), ← Real.exp_nat_mul]
      have hexp : Real.exp (((m * (N + 1) : ℕ) : ℝ) * (-2 * π * s)) ≤ Real.exp (-2 * π * a * ((N : ℝ) + 1)) := by
        apply Real.exp_le_exp.mpr
        have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        have hpN : 0 ≤ 2 * π * ((N : ℝ) + 1) := by positivity [Real.pi_pos]
        have hma : a ≤ (m : ℝ) * s := by nlinarith
        push_cast
        nlinarith
      have hpos1 : 0 ≤ 2 * π * (m : ℝ) * (ArithmeticFunction.sigma 3 (N + 1) : ℝ) := by positivity [Real.pi_pos]
      calc
        _ = (2 * π * (m : ℝ) * (ArithmeticFunction.sigma 3 (N + 1) : ℝ)) *
              Real.exp (((m * (N + 1) : ℕ) : ℝ) * (-2 * π * s)) := by ring
        _ ≤ (2 * π * (m : ℝ) * (ArithmeticFunction.sigma 3 (N + 1) : ℝ)) *
              Real.exp (-2 * π * a * ((N : ℝ) + 1)) := mul_le_mul_of_nonneg_left hexp hpos1
    have hf0 : Summable (fun N : ℕ => fn N t) := by
      refine Summable.of_norm_bounded (summable_sigma3_mul_exp 0 ht) fun N => ?_
      simp only [fn, Real.norm_eq_abs, abs_mul, abs_div,
        abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (ArithmeticFunction.sigma 3 (N + 1))),
        abs_of_pos (by positivity : (0 : ℝ) < (N : ℝ) + 1), abs_pow, abs_neg,
        abs_of_pos (Real.exp_pos _), ← Real.exp_nat_mul]
      have hdiv : (ArithmeticFunction.sigma 3 (N + 1) : ℝ) / ((N : ℝ) + 1) ≤ (ArithmeticFunction.sigma 3 (N + 1) : ℝ) :=
        div_le_self (Nat.cast_nonneg _) (by linarith [Nat.cast_nonneg (α := ℝ) N])
      have hexp : Real.exp (((m * (N + 1) : ℕ) : ℝ) * (-2 * π * t)) ≤ Real.exp (-2 * π * t * ((N : ℝ) + 1)) := by
        apply Real.exp_le_exp.mpr
        have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        have hpt : 0 ≤ 2 * π * t * ((N : ℝ) + 1) := by positivity [Real.pi_pos]
        push_cast; nlinarith
      rw [pow_zero, mul_one]
      exact mul_le_mul hdiv hexp (Real.exp_pos _).le (Nat.cast_nonneg _)
    have hd := hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioi (convex_Ioi a).isPreconnected
      hderiv hbd hmem hf0 hmem
    simpa only [fn', tsum_mul_left] using hd
  have h1 := hdiff_gen 1 le_rfl
  have h3 := hdiff_gen 3 (by norm_num)
  have hL : HasDerivAt (fun s : ℝ => -2 * π * s) (-2 * π) t := by
    simpa using (hasDerivAt_id t).const_mul (-2 * π)
  have htot := (hL.fun_add (h3.const_mul 90)).fun_sub (h1.const_mul 30)
  have hfn_eq : (fun s : ℝ => -2 * π * s + 90 * ∑' N : ℕ, (ArithmeticFunction.sigma 3 (N + 1) : ℝ) / ((N : ℝ) + 1) *
        (-Real.exp (-2 * π * s)) ^ (3 * (N + 1)) -
      30 * ∑' N : ℕ, (ArithmeticFunction.sigma 3 (N + 1) : ℝ) / ((N : ℝ) + 1) *
        (-Real.exp (-2 * π * s)) ^ (1 * (N + 1))) = Phi2 := by
    ext s; simp only [Phi2, one_mul]
  have hval : -2 * π +
      90 * (-2 * π * (3 : ℕ) * ∑' N : ℕ, (ArithmeticFunction.sigma 3 (N + 1) : ℝ) * (-Real.exp (-2 * π * t)) ^ (3 * (N + 1))) -
      30 * (-2 * π * (1 : ℕ) * ∑' N : ℕ, (ArithmeticFunction.sigma 3 (N + 1) : ℝ) * (-Real.exp (-2 * π * t)) ^ (1 * (N + 1))) =
      -2 * π * calE4Real t := by
    simp only [calE4Real, one_mul, Nat.cast_ofNat, Nat.cast_one]; ring
  rwa [hfn_eq, hval] at htot

theorem Phi_t1 : Phi (Real.sqrt 3 / 6) = 0 := by
  have ht1 : 0 < Real.sqrt 3 / 6 := by positivity [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)]
  simp only [Phi, ht1, ↓reduceDIte]
  set z1 : ℍ := tauLine (Real.sqrt 3 / 6) ht1
  have hW3 : W3 z1 = ModularGroup.T⁻¹ • z1 := by
    ext
    have hTinv : ((ModularGroup.T⁻¹ • z1 : ℍ) : ℂ) = (z1 : ℂ) - 1 := by
      have h := congrArg (fun w : ℍ => (w : ℂ)) (UpperHalfPlane.modular_T_smul (ModularGroup.T⁻¹ • z1))
      rw [smul_inv_smul] at h
      simp only [UpperHalfPlane.coe_vadd, Complex.ofReal_one] at h
      linear_combination -h
    rw [hTinv]
    simp only [W3, UpperHalfPlane.modular_S_smul, mul3_coe, z1, tauLine]
    have hsq3 : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have hne : (3 : ℂ) * (1 / 2 + Complex.I * ((Real.sqrt 3 / 6 : ℝ) : ℂ)) ≠ 0 := by
      intro h0; have := congrArg Complex.im h0; simp at this
    rw [← mul_right_inj' hne, inv_neg, mul_neg, mul_inv_cancel₀ hne]
    push_cast; ring_nf; rw [Complex.I_sq, hsq3]; norm_num
  have hdiff := Ereal_diff_W3 z1
  rw [hW3] at hdiff
  have hT1 : Ereal (ModularGroup.T⁻¹ • z1) = Ereal z1 := by
    have h := Ereal_T_smul (ModularGroup.T⁻¹ • z1)
    rw [smul_inv_smul] at h; exact h.symm
  have hT3 : Ereal (mul3 (ModularGroup.T⁻¹ • z1)) = Ereal (mul3 z1) := by
    have hmul : mul3 (ModularGroup.T⁻¹ • z1) = ModularGroup.T⁻¹ • (ModularGroup.T⁻¹ • (ModularGroup.T⁻¹ • mul3 z1)) := by
      ext
      have hTinv : ∀ w : ℍ, ((ModularGroup.T⁻¹ • w : ℍ) : ℂ) = (w : ℂ) - 1 := by
        intro w
        have h := congrArg (fun u : ℍ => (u : ℂ)) (UpperHalfPlane.modular_T_smul (ModularGroup.T⁻¹ • w))
        rw [smul_inv_smul] at h
        simp only [UpperHalfPlane.coe_vadd, Complex.ofReal_one] at h
        linear_combination -h
      simp only [mul3_coe, hTinv]; ring
    have hTinv_eq : ∀ w : ℍ, Ereal (ModularGroup.T⁻¹ • w) = Ereal w := by
      intro w; have h := Ereal_T_smul (ModularGroup.T⁻¹ • w); rw [smul_inv_smul] at h; exact h.symm
    rw [hmul, hTinv_eq, hTinv_eq, hTinv_eq]
  rw [hT1, hT3] at hdiff
  have h0 : Ereal (mul3 z1) - Ereal z1 = 0 := by linarith
  rw [h0, mul_zero]

private noncomputable def ErealDy (x y : ℝ) : ℝ :=
  (2 * π ^ 4 / 45) * y - (π * zeta3) / y ^ 2 +
    4 * π ^ 2 * ∑' N : ℕ, (ArithmeticFunction.sigma 3 (N + 1) : ℝ) / ((N : ℝ) + 1) ^ 2 *
      (-1 / (2 * π * ((N : ℝ) + 1) * y ^ 2) -
        (2 * π * ((N : ℝ) + 1)) * (1 + 1 / (2 * π * ((N : ℝ) + 1) * y))) *
      Real.exp (-2 * π * ((N : ℝ) + 1) * y) * Real.cos (2 * π * ((N : ℝ) + 1) * x)

private lemma hasDerivAt_Ereal_along_curve (x y x' y' : ℝ → ℝ) (t0 δ c M : ℝ)
    (hδ : 0 < δ) (hc : 0 < c) (hM : 0 < M)
    (hx : ∀ t ∈ Set.Ioo (t0 - δ) (t0 + δ), HasDerivAt x (x' t) t)
    (hy : ∀ t ∈ Set.Ioo (t0 - δ) (t0 + δ), HasDerivAt y (y' t) t)
    (hyc : ∀ t ∈ Set.Ioo (t0 - δ) (t0 + δ), c ≤ y t)
    (hx'M : ∀ t ∈ Set.Ioo (t0 - δ) (t0 + δ), |x' t| ≤ M)
    (hy'M : ∀ t ∈ Set.Ioo (t0 - δ) (t0 + δ), |y' t| ≤ M)
    (hx_half : ∃ k : ℤ, 2 * x t0 = (k : ℝ)) :
    HasDerivAt (fun t : ℝ => if h : 0 < y t then Ereal ⟨(x t : ℂ) + Complex.I * (y t : ℂ), by simp [h]⟩ else 0)
      (y' t0 * ErealDy (x t0) (y t0)) t0 := by
  have ht0_mem : t0 ∈ Set.Ioo (t0 - δ) (t0 + δ) := ⟨by linarith, by linarith⟩
  have hy0_pos : 0 < y t0 := lt_of_lt_of_le hc (hyc t0 ht0_mem)
  have heq : (fun t : ℝ => if h : 0 < y t then Ereal ⟨(x t : ℂ) + Complex.I * (y t : ℂ), by simp [h]⟩ else 0) =ᶠ[𝓝 t0]
      (fun t : ℝ => (π ^ 4 / 45) * (y t) ^ 2 + (π * zeta3) / (y t) +
        4 * π ^ 2 * ∑' N : ℕ, ErealFourierTerm (x t) (y t) N) := by
    filter_upwards [isOpen_Ioo.mem_nhds ht0_mem] with t ht
    have hyt : 0 < y t := lt_of_lt_of_le hc (hyc t ht)
    simp only [hyt, ↓reduceDIte]
    exact Ereal_fourier (x t) (y t) hyt
  refine HasDerivAt.congr_of_eventuallyEq ?_ heq
  let g : ℕ → ℝ → ℝ := fun N t => ErealFourierTerm (x t) (y t) N
  let g' : ℕ → ℝ → ℝ := fun N t =>
    (ArithmeticFunction.sigma 3 (N + 1) : ℝ) / ((N : ℝ) + 1) ^ 2 *
      (y' t * (-1 / (2 * π * ((N : ℝ) + 1) * (y t) ^ 2) -
          (2 * π * ((N : ℝ) + 1)) * (1 + 1 / (2 * π * ((N : ℝ) + 1) * y t))) *
        Real.exp (-2 * π * ((N : ℝ) + 1) * y t) * Real.cos (2 * π * ((N : ℝ) + 1) * x t) +
       (1 + 1 / (2 * π * ((N : ℝ) + 1) * y t)) * Real.exp (-2 * π * ((N : ℝ) + 1) * y t) *
        (-Real.sin (2 * π * ((N : ℝ) + 1) * x t) * (2 * π * ((N : ℝ) + 1) * x' t)))
  have hg_deriv : ∀ N : ℕ, ∀ t ∈ Set.Ioo (t0 - δ) (t0 + δ), HasDerivAt (g N) (g' N t) t := by
    intro N t ht
    have hyt : 0 < y t := lt_of_lt_of_le hc (hyc t ht)
    have hN : (N : ℝ) + 1 ≠ 0 := by positivity
    have hxt := hx t ht
    have hytd := hy t ht
    have h1 : HasDerivAt (fun s : ℝ => 1 + 1 / (2 * π * ((N : ℝ) + 1) * y s))
        (-(y' t) / (2 * π * ((N : ℝ) + 1) * (y t) ^ 2)) t := by
      have ha : HasDerivAt (fun s : ℝ => 2 * π * ((N : ℝ) + 1) * y s)
          (2 * π * ((N : ℝ) + 1) * y' t) t := hytd.const_mul _
      have hb : HasDerivAt (fun s : ℝ => (2 * π * ((N : ℝ) + 1) * y s)⁻¹)
          (-(2 * π * ((N : ℝ) + 1) * y' t) / (2 * π * ((N : ℝ) + 1) * y t) ^ 2) t :=
        ha.fun_inv (by positivity [Real.pi_pos])
      have hc' := hb.const_add 1
      have hfn : (fun s : ℝ => 1 + (2 * π * ((N : ℝ) + 1) * y s)⁻¹) =
          (fun s : ℝ => 1 + 1 / (2 * π * ((N : ℝ) + 1) * y s)) := by ext s; simp [one_div]
      have hval : -(2 * π * ((N : ℝ) + 1) * y' t) / (2 * π * ((N : ℝ) + 1) * y t) ^ 2 =
          -(y' t) / (2 * π * ((N : ℝ) + 1) * (y t) ^ 2) := by
        field_simp [Real.pi_ne_zero, hN, hyt.ne']
      rwa [hfn, hval] at hc'
    have h2 : HasDerivAt (fun s : ℝ => Real.exp (-2 * π * ((N : ℝ) + 1) * y s))
        (Real.exp (-2 * π * ((N : ℝ) + 1) * y t) * (-2 * π * ((N : ℝ) + 1) * y' t)) t :=
      (hytd.const_mul (-2 * π * ((N : ℝ) + 1))).exp
    have h3 : HasDerivAt (fun s : ℝ => Real.cos (2 * π * ((N : ℝ) + 1) * x s))
        (-Real.sin (2 * π * ((N : ℝ) + 1) * x t) * (2 * π * ((N : ℝ) + 1) * x' t)) t :=
      (hxt.const_mul (2 * π * ((N : ℝ) + 1))).cos
    have h4 := ((h1.fun_mul h2).fun_mul h3).const_mul ((ArithmeticFunction.sigma 3 (N + 1) : ℝ) / ((N : ℝ) + 1) ^ 2)
    have hfn4 : (fun s : ℝ => (ArithmeticFunction.sigma 3 (N + 1) : ℝ) / ((N : ℝ) + 1) ^ 2 *
        ((1 + 1 / (2 * π * ((N : ℝ) + 1) * y s)) * Real.exp (-2 * π * ((N : ℝ) + 1) * y s) *
          Real.cos (2 * π * ((N : ℝ) + 1) * x s))) = g N := by
      ext s; simp only [g, ErealFourierTerm]; ring
    have hval4 : (ArithmeticFunction.sigma 3 (N + 1) : ℝ) / ((N : ℝ) + 1) ^ 2 *
        (((-(y' t) / (2 * π * ((N : ℝ) + 1) * (y t) ^ 2) * Real.exp (-2 * π * ((N : ℝ) + 1) * y t) +
          (1 + 1 / (2 * π * ((N : ℝ) + 1) * y t)) *
            (Real.exp (-2 * π * ((N : ℝ) + 1) * y t) * (-2 * π * ((N : ℝ) + 1) * y' t))) *
          Real.cos (2 * π * ((N : ℝ) + 1) * x t)) +
         (1 + 1 / (2 * π * ((N : ℝ) + 1) * y t)) * Real.exp (-2 * π * ((N : ℝ) + 1) * y t) *
          (-Real.sin (2 * π * ((N : ℝ) + 1) * x t) * (2 * π * ((N : ℝ) + 1) * x' t))) = g' N t := by
      simp only [g']; ring
    rwa [hfn4, hval4] at h4
  let C0 : ℝ := M * (1 / (2 * π * c ^ 2) + 4 * π * (1 + 1 / (2 * π * c)))
  let u : ℕ → ℝ := fun N => C0 * (((N : ℝ) + 1) ^ 3 * Real.exp (-2 * (π * c) * ((N : ℝ) + 1)))
  have hu : Summable u := (summable_poly_mul_exp 3 (by positivity [Real.pi_pos] : 0 < π * c)).mul_left C0
  have hg'_bd : ∀ N : ℕ, ∀ t ∈ Set.Ioo (t0 - δ) (t0 + δ), ‖g' N t‖ ≤ u N := by
    intro N t ht
    have hyt_ge : c ≤ y t := hyc t ht
    have hyt : 0 < y t := lt_of_lt_of_le hc hyt_ge
    have hN1 : (1 : ℝ) ≤ (N : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) N]
    have hs_le : (ArithmeticFunction.sigma 3 (N + 1) : ℝ) / ((N : ℝ) + 1) ^ 2 ≤ ((N : ℝ) + 1) ^ 2 := by
      have h := ArithmeticFunction.sigma_le_pow_succ 3 (N + 1)
      have h' : (ArithmeticFunction.sigma 3 (N + 1) : ℝ) ≤ ((N : ℝ) + 1) ^ 4 := by
        have h1 : (ArithmeticFunction.sigma 3 (N + 1) : ℝ) ≤ ((N + 1 : ℕ) : ℝ) ^ (3 + 1) := by exact_mod_cast h
        simpa [Nat.cast_add, Nat.cast_one] using h1
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    have hexp_le : Real.exp (-2 * π * ((N : ℝ) + 1) * y t) ≤ Real.exp (-2 * (π * c) * ((N : ℝ) + 1)) := by
      apply Real.exp_le_exp.mpr
      have hpN : 0 ≤ 2 * π * ((N : ℝ) + 1) := by positivity [Real.pi_pos]
      nlinarith
    have hinv1 : 1 / (2 * π * ((N : ℝ) + 1) * y t) ≤ 1 / (2 * π * c) := by
      have hp : 0 ≤ 2 * π := by positivity [Real.pi_pos]
      have hcy : c ≤ ((N : ℝ) + 1) * y t := by nlinarith
      exact one_div_le_one_div_of_le (by positivity [Real.pi_pos]) (by nlinarith)
    have hinv2 : 1 / (2 * π * ((N : ℝ) + 1) * (y t) ^ 2) ≤ 1 / (2 * π * c ^ 2) := by
      have hc2 : c ^ 2 ≤ (y t) ^ 2 := pow_le_pow_left₀ hc.le hyt_ge 2
      have hp : 0 ≤ 2 * π := by positivity [Real.pi_pos]
      have hcy2 : c ^ 2 ≤ ((N : ℝ) + 1) * (y t) ^ 2 := by nlinarith
      exact one_div_le_one_div_of_le (by positivity [Real.pi_pos]) (by nlinarith)
    simp only [g', u, C0, Real.norm_eq_abs, abs_mul]
    rw [abs_of_nonneg (by positivity : 0 ≤ (ArithmeticFunction.sigma 3 (N + 1) : ℝ) / ((N : ℝ) + 1) ^ 2)]
    set A := y' t * (-1 / (2 * π * ((N : ℝ) + 1) * (y t) ^ 2) -
        (2 * π * ((N : ℝ) + 1)) * (1 + 1 / (2 * π * ((N : ℝ) + 1) * y t))) *
      Real.exp (-2 * π * ((N : ℝ) + 1) * y t) * Real.cos (2 * π * ((N : ℝ) + 1) * x t)
    set B := (1 + 1 / (2 * π * ((N : ℝ) + 1) * y t)) * Real.exp (-2 * π * ((N : ℝ) + 1) * y t) *
      (-Real.sin (2 * π * ((N : ℝ) + 1) * x t) * (2 * π * ((N : ℝ) + 1) * x' t))
    have hA : |A| ≤ M * (1 / (2 * π * c ^ 2) + 2 * π * (1 + 1 / (2 * π * c))) *
        ((N : ℝ) + 1) * Real.exp (-2 * (π * c) * ((N : ℝ) + 1)) := by
      simp only [A, abs_mul, abs_of_pos (Real.exp_pos _)]
      have hmid : |-1 / (2 * π * ((N : ℝ) + 1) * (y t) ^ 2) -
          2 * π * ((N : ℝ) + 1) * (1 + 1 / (2 * π * ((N : ℝ) + 1) * y t))| ≤
          (1 / (2 * π * c ^ 2) + 2 * π * (1 + 1 / (2 * π * c))) * ((N : ℝ) + 1) := by
        have hneg : -1 / (2 * π * ((N : ℝ) + 1) * (y t) ^ 2) -
            2 * π * ((N : ℝ) + 1) * (1 + 1 / (2 * π * ((N : ℝ) + 1) * y t)) =
            -(1 / (2 * π * ((N : ℝ) + 1) * (y t) ^ 2) +
              2 * π * ((N : ℝ) + 1) * (1 + 1 / (2 * π * ((N : ℝ) + 1) * y t))) := by ring
        rw [hneg, abs_neg, abs_of_pos (by positivity [Real.pi_pos])]
        have h1 : 1 / (2 * π * c ^ 2) ≤ (1 / (2 * π * c ^ 2)) * ((N : ℝ) + 1) :=
          le_mul_of_one_le_right (by positivity [Real.pi_pos]) hN1
        have h2 : 2 * π * ((N : ℝ) + 1) * (1 + 1 / (2 * π * ((N : ℝ) + 1) * y t)) ≤
            2 * π * ((N : ℝ) + 1) * (1 + 1 / (2 * π * c)) :=
          mul_le_mul_of_nonneg_left (by linarith [hinv1]) (by positivity [Real.pi_pos])
        linarith
      have hcos : |Real.cos (2 * π * ((N : ℝ) + 1) * x t)| ≤ 1 := Real.abs_cos_le_one _
      have hy' : |y' t| ≤ M := hy'M t ht
      calc
        |y' t| * |-1 / (2 * π * ((N : ℝ) + 1) * (y t) ^ 2) -
              2 * π * ((N : ℝ) + 1) * (1 + 1 / (2 * π * ((N : ℝ) + 1) * y t))| *
            Real.exp (-2 * π * ((N : ℝ) + 1) * y t) * |Real.cos (2 * π * ((N : ℝ) + 1) * x t)|
          ≤ M * ((1 / (2 * π * c ^ 2) + 2 * π * (1 + 1 / (2 * π * c))) * ((N : ℝ) + 1)) *
              Real.exp (-2 * (π * c) * ((N : ℝ) + 1)) * 1 := by gcongr
        _ = _ := by ring
    have hB : |B| ≤ M * (2 * π * (1 + 1 / (2 * π * c))) *
        ((N : ℝ) + 1) * Real.exp (-2 * (π * c) * ((N : ℝ) + 1)) := by
      simp only [B, abs_mul, abs_neg, abs_of_pos (Real.exp_pos _)]
      rw [abs_of_pos (by positivity [Real.pi_pos] : 0 < 1 + 1 / (2 * π * ((N : ℝ) + 1) * y t)),
        abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos Real.pi_pos,
        abs_of_pos (by positivity : (0 : ℝ) < (N : ℝ) + 1)]
      have hsin : |Real.sin (2 * π * ((N : ℝ) + 1) * x t)| ≤ 1 := Real.abs_sin_le_one _
      have hx' : |x' t| ≤ M := hx'M t ht
      calc
        (1 + 1 / (2 * π * ((N : ℝ) + 1) * y t)) * Real.exp (-2 * π * ((N : ℝ) + 1) * y t) *
            (|Real.sin (2 * π * ((N : ℝ) + 1) * x t)| * (2 * π * ((N : ℝ) + 1) * |x' t|))
          ≤ (1 + 1 / (2 * π * c)) * Real.exp (-2 * (π * c) * ((N : ℝ) + 1)) *
              (1 * (2 * π * ((N : ℝ) + 1) * M)) := by gcongr
        _ = _ := by ring
    have hAB : |A + B| ≤ M * (1 / (2 * π * c ^ 2) + 4 * π * (1 + 1 / (2 * π * c))) *
        ((N : ℝ) + 1) * Real.exp (-2 * (π * c) * ((N : ℝ) + 1)) := by
      have htri := abs_add_le A B
      linarith
    calc
      (ArithmeticFunction.sigma 3 (N + 1) : ℝ) / ((N : ℝ) + 1) ^ 2 * |A + B|
        ≤ ((N : ℝ) + 1) ^ 2 * (M * (1 / (2 * π * c ^ 2) + 4 * π * (1 + 1 / (2 * π * c))) *
            ((N : ℝ) + 1) * Real.exp (-2 * (π * c) * ((N : ℝ) + 1))) := by gcongr
      _ = M * (1 / (2 * π * c ^ 2) + 4 * π * (1 + 1 / (2 * π * c))) *
            (((N : ℝ) + 1) ^ 3 * Real.exp (-2 * (π * c) * ((N : ℝ) + 1))) := by ring
  have hg0 : Summable (fun N : ℕ => g N t0) := ErealFourierTerm_summable (x t0) hy0_pos
  have htsum_d := hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo (convex_Ioo _ _).isPreconnected
    hg_deriv hg'_bd ht0_mem hg0 ht0_mem
  have hsin0 : ∀ N : ℕ, Real.sin (2 * π * ((N : ℝ) + 1) * x t0) = 0 := by
    intro N
    obtain ⟨k, hk⟩ := hx_half
    have harg : 2 * π * ((N : ℝ) + 1) * x t0 = (((k * ((N : ℤ) + 1) : ℤ) : ℝ) * π) := by
      push_cast; linear_combination π * ((N : ℝ) + 1) * hk
    rw [harg, Real.sin_int_mul_pi]
  have htsum_val : ∑' N : ℕ, g' N t0 =
      y' t0 * ∑' N : ℕ, (ArithmeticFunction.sigma 3 (N + 1) : ℝ) / ((N : ℝ) + 1) ^ 2 *
        (-1 / (2 * π * ((N : ℝ) + 1) * (y t0) ^ 2) -
          (2 * π * ((N : ℝ) + 1)) * (1 + 1 / (2 * π * ((N : ℝ) + 1) * y t0))) *
        Real.exp (-2 * π * ((N : ℝ) + 1) * y t0) * Real.cos (2 * π * ((N : ℝ) + 1) * x t0) := by
    rw [← tsum_mul_left]
    apply tsum_congr; intro N
    simp only [g', hsin0 N, neg_zero, zero_mul, mul_zero, add_zero]; ring
  have hpoly1 : HasDerivAt (fun t : ℝ => (π ^ 4 / 45) * (y t) ^ 2)
      (y' t0 * ((2 * π ^ 4 / 45) * y t0)) t0 := by
    have h := ((hy t0 ht0_mem).fun_pow 2).const_mul (π ^ 4 / 45)
    have hval : π ^ 4 / 45 * (((2 : ℕ) : ℝ) * y t0 ^ (2 - 1) * y' t0) = y' t0 * ((2 * π ^ 4 / 45) * y t0) := by
      norm_num; ring
    rwa [hval] at h
  have hpoly2 : HasDerivAt (fun t : ℝ => (π * zeta3) / (y t))
      (y' t0 * (-(π * zeta3) / (y t0) ^ 2)) t0 := by
    have h := ((hy t0 ht0_mem).fun_inv hy0_pos.ne').const_mul (π * zeta3)
    have hfn : (fun t : ℝ => π * zeta3 * (y t)⁻¹) = (fun t : ℝ => (π * zeta3) / (y t)) := by
      ext s; ring
    have hval : π * zeta3 * (-(y' t0) / y t0 ^ 2) = y' t0 * (-(π * zeta3) / (y t0) ^ 2) := by ring
    rwa [hfn, hval] at h
  have htot := (hpoly1.fun_add hpoly2).fun_add (htsum_d.const_mul (4 * π ^ 2))
  have hval_tot : y' t0 * ((2 * π ^ 4 / 45) * y t0) + y' t0 * (-(π * zeta3) / (y t0) ^ 2) +
      4 * π ^ 2 * ∑' N : ℕ, g' N t0 = y' t0 * ErealDy (x t0) (y t0) := by
    rw [htsum_val, ErealDy]; ring
  rwa [hval_tot] at htot

theorem hasDerivAt_Phi_t1 : HasDerivAt Phi 0 (Real.sqrt 3 / 6) := by
  set t1 : ℝ := Real.sqrt 3 / 6
  have ht1_pos : 0 < t1 := by positivity [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)]
  have ht1_sq : t1 ^ 2 = 1 / 12 := by
    simp only [t1, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
  have hd1 : HasDerivAt (fun t : ℝ => if h : 0 < t then Ereal (tauLine t h) else 0)
      (1 * ErealDy (1 / 2) t1) t1 := by
    have h := hasDerivAt_Ereal_along_curve (fun _ => 1 / 2) (fun t => t) (fun _ => 0) (fun _ => 1)
      t1 (t1 / 2) (t1 / 2) 1 (by linarith) (by linarith) (by norm_num)
      (fun t _ => hasDerivAt_const t (1 / 2))
      (fun t _ => hasDerivAt_id' t)
      (fun t ht => by simp only [Set.mem_Ioo] at ht; linarith)
      (fun _ _ => by norm_num)
      (fun _ _ => by norm_num)
      ⟨1, by norm_num⟩
    have hfn : (fun t : ℝ => if h : 0 < t then Ereal ⟨((1 / 2 : ℝ) : ℂ) + Complex.I * (t : ℂ), by simp [h]⟩ else 0) =
        (fun t : ℝ => if h : 0 < t then Ereal (tauLine t h) else 0) := by
      ext t; split_ifs with ht
      · congr 1; apply UpperHalfPlane.ext; simp [tauLine]
      · rfl
    rwa [hfn] at h
  have hd3 : HasDerivAt (fun t : ℝ => if h : 0 < t then Ereal (mul3 (tauLine t h)) else 0)
      (3 * ErealDy (3 / 2) (3 * t1)) t1 := by
    have h := hasDerivAt_Ereal_along_curve (fun _ => 3 / 2) (fun t => 3 * t) (fun _ => 0) (fun _ => 3)
      t1 (t1 / 2) (3 * t1 / 2) 3 (by linarith) (by linarith) (by norm_num)
      (fun t _ => hasDerivAt_const t (3 / 2))
      (fun t _ => by simpa using (hasDerivAt_id' t).const_mul 3)
      (fun t ht => by simp only [Set.mem_Ioo] at ht; linarith)
      (fun _ _ => by norm_num)
      (fun _ _ => by norm_num)
      ⟨3, by norm_num⟩
    have heq : (fun t : ℝ => if h : 0 < t then Ereal (mul3 (tauLine t h)) else 0) =ᶠ[𝓝 t1]
        (fun t : ℝ => if h : 0 < 3 * t then Ereal ⟨((3 / 2 : ℝ) : ℂ) + Complex.I * ((3 * t : ℝ) : ℂ), by simp [h]⟩ else 0) := by
      filter_upwards [isOpen_Ioi.mem_nhds ht1_pos] with t ht
      have htp : 0 < t := ht
      have ht3 : 0 < 3 * t := by linarith
      simp only [htp, ht3, ↓reduceDIte]
      congr 1; apply UpperHalfPlane.ext; simp [mul3, tauLine]; ring
    exact h.congr_of_eventuallyEq heq
  have hdPhi : HasDerivAt Phi ((15 / (2 * π ^ 2)) * (3 * ErealDy (3 / 2) (3 * t1) - 1 * ErealDy (1 / 2) t1)) t1 := by
    have heq : Phi =ᶠ[𝓝 t1] fun t : ℝ => (15 / (2 * π ^ 2)) *
        ((if h : 0 < t then Ereal (mul3 (tauLine t h)) else 0) -
         (if h : 0 < t then Ereal (tauLine t h) else 0)) := by
      filter_upwards [isOpen_Ioi.mem_nhds ht1_pos] with t ht
      have htp : 0 < t := ht
      simp [Phi, htp]
    exact ((hd3.fun_sub hd1).const_mul (15 / (2 * π ^ 2))).congr_of_eventuallyEq heq
  let xW : ℝ → ℝ := fun t => -1 / (6 * (t ^ 2 + 1 / 4))
  let yW : ℝ → ℝ := fun t => t / (3 * (t ^ 2 + 1 / 4))
  let xW' : ℝ → ℝ := fun t => t / (3 * (t ^ 2 + 1 / 4) ^ 2)
  let yW' : ℝ → ℝ := fun t => (1 / 4 - t ^ 2) / (3 * (t ^ 2 + 1 / 4) ^ 2)
  have hxW_d : ∀ t : ℝ, HasDerivAt xW (xW' t) t := by
    intro t
    have hden : 6 * (t ^ 2 + 1 / 4) ≠ 0 := by positivity
    have h1 : HasDerivAt (fun s : ℝ => 6 * (s ^ 2 + 1 / 4)) (12 * t) t := by
      have h := (((hasDerivAt_id' t).fun_pow 2).add_const (1 / 4 : ℝ)).const_mul 6
      have hval : 6 * (((2 : ℕ) : ℝ) * t ^ (2 - 1) * 1) = 12 * t := by norm_num; ring
      rwa [hval] at h
    have h2 := (h1.fun_inv hden).const_mul (-1 : ℝ)
    have hfn : (fun s : ℝ => (-1 : ℝ) * (6 * (s ^ 2 + 1 / 4))⁻¹) = xW := by
      ext s; simp only [xW, div_eq_mul_inv]
    have hval : (-1 : ℝ) * (-(12 * t) / (6 * (t ^ 2 + 1 / 4)) ^ 2) = xW' t := by
      simp only [xW']; field_simp [hden]; ring
    rwa [hfn, hval] at h2
  have hyW_d : ∀ t : ℝ, HasDerivAt yW (yW' t) t := by
    intro t
    have hden : 3 * (t ^ 2 + 1 / 4) ≠ 0 := by positivity
    have h1 : HasDerivAt (fun s : ℝ => 3 * (s ^ 2 + 1 / 4)) (6 * t) t := by
      have h := (((hasDerivAt_id' t).fun_pow 2).add_const (1 / 4 : ℝ)).const_mul 3
      have hval : 3 * (((2 : ℕ) : ℝ) * t ^ (2 - 1) * 1) = 6 * t := by norm_num; ring
      rwa [hval] at h
    have h2 := (hasDerivAt_id' t).fun_div h1 hden
    have hval : (1 * (3 * (t ^ 2 + 1 / 4)) - t * (6 * t)) / (3 * (t ^ 2 + 1 / 4)) ^ 2 = yW' t := by
      simp only [yW']; field_simp [hden]; ring
    rwa [hval] at h2
  have hxW_t1 : xW t1 = -1 / 2 := by simp only [xW, ht1_sq]; norm_num
  have hyW_t1 : yW t1 = t1 := by simp only [yW, ht1_sq]; ring
  have hyW'_t1 : yW' t1 = 1 / 2 := by simp only [yW', ht1_sq]; norm_num
  have hW3_eq : ∀ t : ℝ, (ht : 0 < t) →
      (W3 (tauLine t ht) : ℂ) = (xW t : ℂ) + Complex.I * (yW t : ℂ) := by
    intro t ht
    simp only [W3, UpperHalfPlane.modular_S_smul, mul3_coe, tauLine, xW, yW]
    have hne : (3 : ℂ) * (1 / 2 + Complex.I * (t : ℂ)) ≠ 0 := by
      intro h0; have := congrArg Complex.im h0; simp at this; linarith
    have hden : ((t : ℂ) ^ 2 + 1 / 4 : ℂ) ≠ 0 := by
      have hpos : (0 : ℝ) < t ^ 2 + 1 / 4 := by positivity
      have hne' : ((t ^ 2 + 1 / 4 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
      simpa using hne'
    rw [← mul_right_inj' hne, inv_neg, mul_neg, mul_inv_cancel₀ hne]
    push_cast
    set d : ℂ := (t : ℂ) ^ 2 + 1 / 4
    have hd : d ≠ 0 := hden
    have hcalc : (3 : ℂ) * (1 / 2 + Complex.I * (t : ℂ)) * (-1 / (6 * d) + Complex.I * ((t : ℂ) / (3 * d))) =
        (-1 / 4 + Complex.I ^ 2 * (t : ℂ) ^ 2) / d := by
      field_simp [hd]; ring
    rw [hcalc, Complex.I_sq]
    have hnum : (-1 / 4 + (-1 : ℂ) * (t : ℂ) ^ 2) = -d := by simp only [d]; ring
    rw [hnum, neg_div, div_self hd]
  have hδ_pos : 0 < t1 / 2 := by linarith
  have hyW_ge : ∀ t ∈ Set.Ioo (t1 - t1 / 2) (t1 + t1 / 2), t1 / 12 ≤ yW t := by
    intro t ht
    have hlo : t1 / 2 < t := by linarith [ht.1]
    have hhi : t < 3 * t1 / 2 := by linarith [ht.2]
    have ht_sq_le : t ^ 2 ≤ 9 / 48 := by
      have h1 : t ^ 2 ≤ (3 * t1 / 2) ^ 2 := by nlinarith
      nlinarith [ht1_sq]
    have hden_le : 3 * (t ^ 2 + 1 / 4) ≤ 6 := by linarith
    have hden_pos : 0 < 3 * (t ^ 2 + 1 / 4) := by positivity
    simp only [yW]
    rw [le_div_iff₀ hden_pos]
    nlinarith
  have hxW'_bd : ∀ t ∈ Set.Ioo (t1 - t1 / 2) (t1 + t1 / 2), |xW' t| ≤ 100 := by
    intro t ht
    have hlo : t1 / 2 < t := by linarith [ht.1]
    have hhi : t < 3 * t1 / 2 := by linarith [ht.2]
    have ht1_le : t1 ≤ 1 := by
      have : Real.sqrt 3 ≤ 6 := by rw [Real.sqrt_le_iff]; norm_num
      simp only [t1]; linarith
    simp only [xW', abs_div]
    rw [abs_of_pos (by linarith : 0 < t), abs_of_pos (by positivity : 0 < 3 * (t ^ 2 + 1 / 4) ^ 2),
      div_le_iff₀ (by positivity)]
    have h1 : (1 / 16 : ℝ) ≤ (t ^ 2 + 1 / 4) ^ 2 := by nlinarith [sq_nonneg t]
    nlinarith
  have hyW'_bd : ∀ t ∈ Set.Ioo (t1 - t1 / 2) (t1 + t1 / 2), |yW' t| ≤ 100 := by
    intro t ht
    have hlo : t1 / 2 < t := by linarith [ht.1]
    have hhi : t < 3 * t1 / 2 := by linarith [ht.2]
    have ht_sq_le : t ^ 2 ≤ 1 := by
      have : Real.sqrt 3 ≤ 4 := by rw [Real.sqrt_le_iff]; norm_num
      have : t1 ≤ 2 / 3 := by simp only [t1]; linarith
      nlinarith
    simp only [yW', abs_div]
    rw [abs_of_pos (by positivity : 0 < 3 * (t ^ 2 + 1 / 4) ^ 2), div_le_iff₀ (by positivity)]
    have hnum : |1 / 4 - t ^ 2| ≤ 1 := by rw [abs_le]; constructor <;> nlinarith [sq_nonneg t]
    have h1 : (1 / 16 : ℝ) ≤ (t ^ 2 + 1 / 4) ^ 2 := by nlinarith [sq_nonneg t]
    nlinarith
  have hdW1 : HasDerivAt (fun t : ℝ => if h : 0 < yW t then Ereal ⟨(xW t : ℂ) + Complex.I * (yW t : ℂ), by simp [h]⟩ else 0)
      ((1 / 2) * ErealDy (-1 / 2) t1) t1 := by
    have h := hasDerivAt_Ereal_along_curve xW yW xW' yW' t1 (t1 / 2) (t1 / 12) 100
      hδ_pos (by positivity) (by norm_num)
      (fun t _ => hxW_d t) (fun t _ => hyW_d t) hyW_ge hxW'_bd hyW'_bd ⟨-1, by rw [hxW_t1]; norm_num⟩
    rwa [hxW_t1, hyW_t1, hyW'_t1] at h
  have hdW3 : HasDerivAt (fun t : ℝ => if h : 0 < 3 * yW t then Ereal ⟨((3 * xW t : ℝ) : ℂ) + Complex.I * ((3 * yW t : ℝ) : ℂ), by simp [h]⟩ else 0)
      ((3 / 2) * ErealDy (-3 / 2) (3 * t1)) t1 := by
    have h := hasDerivAt_Ereal_along_curve (fun t => 3 * xW t) (fun t => 3 * yW t)
      (fun t => 3 * xW' t) (fun t => 3 * yW' t) t1 (t1 / 2) (t1 / 4) 300
      hδ_pos (by positivity) (by norm_num)
      (fun t _ => (hxW_d t).const_mul 3)
      (fun t _ => (hyW_d t).const_mul 3)
      (fun t ht => by linarith [hyW_ge t ht])
      (fun t ht => by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]; linarith [hxW'_bd t ht])
      (fun t ht => by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]; linarith [hyW'_bd t ht])
      ⟨-3, by rw [hxW_t1]; norm_num⟩
    have h3x : 3 * xW t1 = -3 / 2 := by rw [hxW_t1]; norm_num
    have h3y' : 3 * yW' t1 = 3 / 2 := by rw [hyW'_t1]; norm_num
    rwa [h3x, hyW_t1, h3y'] at h
  have hneg_Phi : (fun t : ℝ => -Phi t) =ᶠ[𝓝 t1] fun t : ℝ => (15 / (2 * π ^ 2)) *
      ((if h : 0 < 3 * yW t then Ereal ⟨((3 * xW t : ℝ) : ℂ) + Complex.I * ((3 * yW t : ℝ) : ℂ), by simp [h]⟩ else 0) -
       (if h : 0 < yW t then Ereal ⟨(xW t : ℂ) + Complex.I * (yW t : ℂ), by simp [h]⟩ else 0)) := by
    filter_upwards [isOpen_Ioo.mem_nhds (show t1 ∈ Set.Ioo (t1 - t1 / 2) (t1 + t1 / 2) by constructor <;> linarith)] with t ht
    have htp : 0 < t := by linarith [ht.1]
    have hywp : 0 < yW t := lt_of_lt_of_le (by positivity) (hyW_ge t ht)
    have h3ywp : 0 < 3 * yW t := by linarith
    simp only [Phi, htp, hywp, h3ywp, ↓reduceDIte]
    have hdiff := Ereal_diff_W3 (tauLine t htp)
    have he1 : W3 (tauLine t htp) = ⟨(xW t : ℂ) + Complex.I * (yW t : ℂ), by simp [hywp]⟩ := by
      ext; exact hW3_eq t htp
    have he3 : mul3 (W3 (tauLine t htp)) = ⟨((3 * xW t : ℝ) : ℂ) + Complex.I * ((3 * yW t : ℝ) : ℂ), by simp [h3ywp]⟩ := by
      ext; simp only [mul3_coe, hW3_eq t htp]; push_cast; ring
    rw [← he1, ← he3, hdiff]; ring
  have hd_neg : HasDerivAt (fun t : ℝ => -Phi t)
      ((15 / (2 * π ^ 2)) * ((3 / 2) * ErealDy (-3 / 2) (3 * t1) - (1 / 2) * ErealDy (-1 / 2) t1)) t1 :=
    ((hdW3.fun_sub hdW1).const_mul (15 / (2 * π ^ 2))).congr_of_eventuallyEq hneg_Phi
  have hDy_neg : ∀ (u y : ℝ), ErealDy (-u) y = ErealDy u y := by
    intro u y; unfold ErealDy
    congr 2; apply tsum_congr; intro N
    have : 2 * π * ((N : ℝ) + 1) * (-u) = -(2 * π * ((N : ℝ) + 1) * u) := by ring
    rw [this, Real.cos_neg]
  have hDy1 : ErealDy (-1 / 2) t1 = ErealDy (1 / 2) t1 := by
    simpa [neg_div] using hDy_neg (1 / 2) t1
  have hDy3 : ErealDy (-3 / 2) (3 * t1) = ErealDy (3 / 2) (3 * t1) := by
    simpa [neg_div] using hDy_neg (3 / 2) (3 * t1)
  rw [hDy1, hDy3] at hd_neg
  have huniq := hdPhi.neg.unique hd_neg
  have hd_zero : (15 / (2 * π ^ 2)) * (3 * ErealDy (3 / 2) (3 * t1) - 1 * ErealDy (1 / 2) t1) = 0 := by
    linarith
  rwa [hd_zero] at hdPhi

theorem Phi2_t1 : Phi2 (Real.sqrt 3 / 6) = 0 := by
  set t1 : ℝ := Real.sqrt 3 / 6
  have ht1_pos : 0 < t1 := by positivity [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)]
  have h1 := hasDerivAt_L_mul_Phi ht1_pos
  have h2 : HasDerivAt (fun s : ℝ => (-2 * π * s) * Phi s) 0 t1 := by
    have hL : HasDerivAt (fun s : ℝ => -2 * π * s) (-2 * π) t1 := by
      simpa using (hasDerivAt_id t1).const_mul (-2 * π)
    have hprod := hL.fun_mul hasDerivAt_Phi_t1
    have hval : (-2 * π) * Phi t1 + (-2 * π * t1) * 0 = 0 := by rw [Phi_t1]; ring
    rwa [hval] at hprod
  have huniq := h1.unique h2
  have hne : (-2 * π) * (-2 * π * t1) ≠ 0 := by
    have : 0 < 2 * π := by positivity [Real.pi_pos]
    have : 0 < 2 * π * t1 := by positivity [Real.pi_pos]
    nlinarith
  have hmul : ((-2 * π) * (-2 * π * t1)) * Phi2 t1 = 0 := by linear_combination huniq
  exact (mul_eq_zero.mp hmul).resolve_left hne

end Sun2506Part4

end Sun2506Part4Sec

section Sun2506Part5Sec

open scoped Real Complex BigOperators

namespace Sun2506Part5

/-! ### Section 5A: Characters chiNeg3, chiNeg11, chi33 and L33(2) = 8π² / (11√33) -/

def chiNeg3 (k : ℕ) : ℤ :=
  if k % 3 = 1 then 1 else if k % 3 = 2 then -1 else 0

def chiNeg11 (k : ℕ) : ℤ :=
  if k % 11 = 0 then 0
  else if k % 11 = 1 ∨ k % 11 = 3 ∨ k % 11 = 4 ∨ k % 11 = 5 ∨ k % 11 = 9 then 1
  else -1

def chi33 (k : ℕ) : ℤ := chiNeg3 k * chiNeg11 k

noncomputable def LNeg3 : ℝ := ∑' k : ℕ, (chiNeg3 (k + 1) : ℝ) / ((k : ℝ) + 1) ^ 2
noncomputable def LNeg11 : ℝ := ∑' k : ℕ, (chiNeg11 (k + 1) : ℝ) / ((k : ℝ) + 1) ^ 2
noncomputable def L33 : ℝ := ∑' k : ℕ, (chi33 (k + 1) : ℝ) / ((k : ℝ) + 1) ^ 2

private lemma chiNeg3_mod (k : ℕ) : chiNeg3 (k % 3) = chiNeg3 k := by
  simp [chiNeg3]

private lemma chiNeg11_mod (k : ℕ) : chiNeg11 (k % 11) = chiNeg11 k := by
  simp [chiNeg11]

private lemma chi33_mod (k : ℕ) : chi33 (k % 33) = chi33 k := by
  simp only [chi33]
  have h3 : k % 33 % 3 = k % 3 := Nat.mod_mod_of_dvd k (by decide)
  have h11 : k % 33 % 11 = k % 11 := Nat.mod_mod_of_dvd k (by decide)
  rw [← chiNeg3_mod (k % 33), ← chiNeg11_mod (k % 33), h3, h11, chiNeg3_mod, chiNeg11_mod]

lemma chiNeg3_mul (a b : ℕ) : chiNeg3 (a * b) = chiNeg3 a * chiNeg3 b := by
  have hfin : ∀ x y : Fin 3, chiNeg3 (x.1 * y.1) = chiNeg3 x.1 * chiNeg3 y.1 := by decide
  rw [← chiNeg3_mod (a * b), Nat.mul_mod, chiNeg3_mod]
  have h := hfin ⟨a % 3, Nat.mod_lt a (by decide)⟩ ⟨b % 3, Nat.mod_lt b (by decide)⟩
  simpa [chiNeg3_mod] using h

lemma chiNeg11_mul (a b : ℕ) : chiNeg11 (a * b) = chiNeg11 a * chiNeg11 b := by
  have hfin : ∀ x y : Fin 11, chiNeg11 (x.1 * y.1) = chiNeg11 x.1 * chiNeg11 y.1 := by decide
  rw [← chiNeg11_mod (a * b), Nat.mul_mod, chiNeg11_mod]
  have h := hfin ⟨a % 11, Nat.mod_lt a (by decide)⟩ ⟨b % 11, Nat.mod_lt b (by decide)⟩
  simpa [chiNeg11_mod] using h

lemma chi33_mul (a b : ℕ) : chi33 (a * b) = chi33 a * chi33 b := by
  simp only [chi33, chiNeg3_mul, chiNeg11_mul]; ring

private noncomputable def zetaN (N : ℕ) : ℂ :=
  Complex.exp (2 * (π : ℂ) * Complex.I / (N : ℂ))

private lemma zetaN_pow (N k : ℕ) :
    zetaN N ^ k = Complex.exp (2 * (π : ℂ) * Complex.I * (k : ℂ) / (N : ℂ)) := by
  rw [zetaN, ← Complex.exp_nat_mul]; congr 1; ring

private lemma zetaN_pow_N {N : ℕ} (hN : N ≠ 0) : zetaN N ^ N = 1 := by
  rw [zetaN_pow]
  have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  have h1 : 2 * (π : ℂ) * Complex.I * (N : ℂ) / (N : ℂ) = 2 * (π : ℂ) * Complex.I := by
    field_simp [hNc]
  rw [h1, Complex.exp_two_pi_mul_I]

private lemma zetaN_pow_mod {N : ℕ} (hN : N ≠ 0) (k : ℕ) :
    zetaN N ^ (k % N) = zetaN N ^ k := by
  conv_rhs => rw [← Nat.div_add_mod k N]
  rw [pow_add, pow_mul, zetaN_pow_N hN, one_pow, one_mul]

private lemma zetaN_ne_one {N : ℕ} (hN : 2 ≤ N) : zetaN N ≠ 1 := by
  intro h1
  have him : (zetaN N).im = Real.sin (2 * π / (N : ℝ)) := by
    rw [zetaN]
    have hexp : 2 * (π : ℂ) * Complex.I / (N : ℂ) = ((2 * π / (N : ℝ) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [hexp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_re, Complex.I_im]
    ring
  have hre : (zetaN N).re = Real.cos (2 * π / (N : ℝ)) := by
    rw [zetaN]
    have hexp : 2 * (π : ℂ) * Complex.I / (N : ℂ) = ((2 * π / (N : ℝ) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [hexp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    ring
  have hc1 : Real.cos (2 * π / (N : ℝ)) = 1 := by
    rw [← hre, h1]; simp
  have hpos : 0 < 2 * π / (N : ℝ) := by positivity [Real.pi_pos]
  have hlt : 2 * π / (N : ℝ) < 2 * π := by
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (N : ℝ))]
    have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    nlinarith [Real.pi_pos]
  have hne : Real.cos (2 * π / (N : ℝ)) < 1 := by
    by_cases hle : 2 * π / (N : ℝ) ≤ π
    · exact (Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hle hpos).trans_eq Real.cos_zero
    · push Not at hle
      have hsub : Real.cos (2 * π / (N : ℝ)) = Real.cos (2 * π - 2 * π / (N : ℝ)) := by
        rw [Real.cos_two_pi_sub]
      rw [hsub]
      exact (Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith) (by linarith)).trans_eq Real.cos_zero
  linarith

private lemma sum_zetaN_eq_zero {N : ℕ} (hN : 2 ≤ N) :
    ∑ k ∈ Finset.range N, zetaN N ^ k = 0 := by
  have hgeom := geom_sum_mul (zetaN N) N
  rw [zetaN_pow_N (by omega), sub_self] at hgeom
  exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr (zetaN_ne_one hN))

private noncomputable def g3 : ℂ :=
  ∑ u ∈ Finset.range 3, (chiNeg3 u : ℂ) * zetaN 3 ^ u

private noncomputable def g11 : ℂ :=
  ∑ v ∈ Finset.range 11, (chiNeg11 v : ℂ) * zetaN 11 ^ v

private noncomputable def g33 : ℂ :=
  ∑ a ∈ Finset.range 33, (chi33 a : ℂ) * zetaN 33 ^ a

private lemma g3_eq : g3 = Complex.I * (Real.sqrt 3 : ℂ) := by
  simp only [g3, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  have hc0 : chiNeg3 0 = 0 := by decide
  have hc1 : chiNeg3 1 = 1 := by decide
  have hc2 : chiNeg3 2 = -1 := by decide
  rw [hc0, hc1, hc2]
  simp only [Int.cast_zero, zero_mul, zero_add, Int.cast_one, one_mul, Int.cast_neg, neg_mul,
    zetaN_pow]
  have h1 : 2 * (π : ℂ) * Complex.I * (1 : ℂ) / (3 : ℂ) = ((2 * π / 3 : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  have h2 : 2 * (π : ℂ) * Complex.I * (2 : ℂ) / (3 : ℂ) = ((4 * π / 3 : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [show ((1 : ℕ) : ℂ) = 1 by norm_num, show ((2 : ℕ) : ℂ) = 2 by norm_num,
    show ((3 : ℕ) : ℂ) = 3 by norm_num, h1, h2,
    Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hc23 : Real.cos (2 * π / 3) = -1 / 2 := by
    rw [show 2 * π / 3 = π - π / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]; ring
  have hs23 : Real.sin (2 * π / 3) = Real.sqrt 3 / 2 := by
    rw [show 2 * π / 3 = π - π / 3 by ring, Real.sin_pi_sub, Real.sin_pi_div_three]
  have hc43 : Real.cos (4 * π / 3) = -1 / 2 := by
    rw [show 4 * π / 3 = π / 3 + π by ring, Real.cos_add_pi, Real.cos_pi_div_three]; ring
  have hs43 : Real.sin (4 * π / 3) = -Real.sqrt 3 / 2 := by
    rw [show 4 * π / 3 = π / 3 + π by ring, Real.sin_add_pi, Real.sin_pi_div_three]; ring
  rw [hc23, hs23, hc43, hs43]; push_cast; ring

private lemma g11_sq : g11 ^ 2 = -11 := by
  rw [sq, g11, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  have hre : ∑ x ∈ Finset.range 11, ∑ y ∈ Finset.range 11,
      ((chiNeg11 x : ℂ) * zetaN 11 ^ x) * ((chiNeg11 y : ℂ) * zetaN 11 ^ y) =
      ∑ s ∈ Finset.range 11, (∑ x ∈ Finset.range 11,
        (chiNeg11 x : ℂ) * (chiNeg11 ((s + 11 - x) % 11) : ℂ)) * zetaN 11 ^ s := by
    -- Reindex inner y ↦ (s + 11 - x) % 11 for fixed x
    have hinner : ∀ x ∈ Finset.range 11,
        ∑ y ∈ Finset.range 11, ((chiNeg11 x : ℂ) * zetaN 11 ^ x) * ((chiNeg11 y : ℂ) * zetaN 11 ^ y) =
        ∑ s ∈ Finset.range 11, (chiNeg11 x : ℂ) * (chiNeg11 ((s + 11 - x) % 11) : ℂ) * zetaN 11 ^ s := by
      intro x hx
      have hx_lt : x < 11 := Finset.mem_range.mp hx
      refine Finset.sum_bij (fun y _ => (x + y) % 11) (fun y _ => Finset.mem_range.mpr (Nat.mod_lt _ (by decide))) ?_ ?_ ?_
      · intro y1 hy1 y2 hy2 heq
        have h1 : y1 < 11 := Finset.mem_range.mp hy1
        have h2 : y2 < 11 := Finset.mem_range.mp hy2
        omega
      · intro s hs
        have hs_lt : s < 11 := Finset.mem_range.mp hs
        refine ⟨(s + 11 - x) % 11, Finset.mem_range.mpr (Nat.mod_lt _ (by decide)), ?_⟩
        omega
      · intro y hy
        have hy_lt : y < 11 := Finset.mem_range.mp hy
        have hy_eq : ((x + y) % 11 + 11 - x) % 11 = y := by omega
        rw [hy_eq, zetaN_pow_mod (by decide : (11 : ℕ) ≠ 0), pow_add]; ring
    rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
    apply Finset.sum_congr rfl; intro s _
    rw [Finset.sum_mul]
  rw [hre]
  have hconv : ∀ s : Fin 11,
      ∑ x ∈ Finset.range 11, chiNeg11 x * chiNeg11 ((s.1 + 11 - x) % 11) =
        if s.1 = 0 then -10 else 1 := by decide
  have hconvC : ∀ s ∈ Finset.range 11,
      (∑ x ∈ Finset.range 11, (chiNeg11 x : ℂ) * (chiNeg11 ((s + 11 - x) % 11) : ℂ)) =
        if s = 0 then (-10 : ℂ) else (1 : ℂ) := by
    intro s hs
    have h := hconv ⟨s, Finset.mem_range.mp hs⟩
    have hc : ((∑ x ∈ Finset.range 11, chiNeg11 x * chiNeg11 ((s + 11 - x) % 11) : ℤ) : ℂ) =
        ((if s = 0 then (-10 : ℤ) else 1 : ℤ) : ℂ) := congrArg (Int.cast : ℤ → ℂ) h
    push_cast at hc
    split_ifs at hc ⊢ <;> simpa using hc
  have hsum_eq : ∑ s ∈ Finset.range 11, (∑ x ∈ Finset.range 11,
      (chiNeg11 x : ℂ) * (chiNeg11 ((s + 11 - x) % 11) : ℂ)) * zetaN 11 ^ s =
      ∑ s ∈ Finset.range 11, ((if s = 0 then (-11 : ℂ) else 0) + 1) * zetaN 11 ^ s := by
    apply Finset.sum_congr rfl; intro s hs
    rw [hconvC s hs]; split_ifs <;> ring
  rw [hsum_eq]
  simp_rw [add_mul, one_mul]
  rw [Finset.sum_add_distrib, sum_zetaN_eq_zero (by decide : 2 ≤ 11), add_zero]
  rw [Finset.sum_eq_single 0]
  · simp
  · intro s _ hs; simp [hs]
  · intro h; exact absurd (Finset.mem_range.mpr (by decide)) h

private lemma g11_eq : g11 = Complex.I * (Real.sqrt 11 : ℂ) := by
  have hsq : g11 ^ 2 = (Complex.I * (Real.sqrt 11 : ℂ)) ^ 2 := by
    rw [g11_sq, mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have him_pos : 0 < g11.im := by
    have hz_im : ∀ v : ℕ, (zetaN 11 ^ v).im = Real.sin (2 * π * (v : ℝ) / 11) := by
      intro v
      rw [zetaN_pow, show ((11 : ℕ) : ℂ) = 11 by norm_num]
      have hexp : 2 * (π : ℂ) * Complex.I * (v : ℂ) / (11 : ℂ) =
          ((2 * π * (v : ℝ) / 11 : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [hexp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        Complex.I_re, Complex.I_im]; ring
    have hre_g11 : g11.im = ∑ v ∈ Finset.range 11, (chiNeg11 v : ℝ) * Real.sin (2 * π * (v : ℝ) / 11) := by
      simp only [g11, Complex.im_sum]
      apply Finset.sum_congr rfl; intro v _
      rw [show (chiNeg11 v : ℂ) = ((chiNeg11 v : ℝ) : ℂ) by norm_cast, Complex.im_ofReal_mul, hz_im]
    rw [hre_g11]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    have hv : chiNeg11 0 = 0 ∧ chiNeg11 1 = 1 ∧ chiNeg11 2 = -1 ∧ chiNeg11 3 = 1 ∧
        chiNeg11 4 = 1 ∧ chiNeg11 5 = 1 ∧ chiNeg11 6 = -1 ∧ chiNeg11 7 = -1 ∧
        chiNeg11 8 = -1 ∧ chiNeg11 9 = 1 ∧ chiNeg11 10 = -1 := by decide
    rcases hv with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]
    push_cast
    have hsym : ∀ k : ℝ, Real.sin (2 * π * (11 - k) / 11) = -Real.sin (2 * π * k / 11) := by
      intro k
      rw [show 2 * π * (11 - k) / 11 = 2 * π - 2 * π * k / 11 by ring, Real.sin_two_pi_sub]
    have hs10 : Real.sin (2 * π * 10 / 11) = -Real.sin (2 * π * 1 / 11) := by
      simpa [show (11 - 1 : ℝ) = 10 by norm_num] using hsym 1
    have hs9 : Real.sin (2 * π * 9 / 11) = -Real.sin (2 * π * 2 / 11) := by
      simpa [show (11 - 2 : ℝ) = 9 by norm_num] using hsym 2
    have hs8 : Real.sin (2 * π * 8 / 11) = -Real.sin (2 * π * 3 / 11) := by
      simpa [show (11 - 3 : ℝ) = 8 by norm_num] using hsym 3
    have hs7 : Real.sin (2 * π * 7 / 11) = -Real.sin (2 * π * 4 / 11) := by
      simpa [show (11 - 4 : ℝ) = 7 by norm_num] using hsym 4
    have hs6 : Real.sin (2 * π * 6 / 11) = -Real.sin (2 * π * 5 / 11) := by
      simpa [show (11 - 5 : ℝ) = 6 by norm_num] using hsym 5
    rw [hs10, hs9, hs8, hs7, hs6]
    -- Now sum = 2 * (sin(2π/11) - sin(4π/11) + sin(6π/11) + sin(8π/11) + sin(10π/11))
    -- Wait: sin(2π*3/11) = sin(6π/11) = sin(5π/11) > sin(4π/11) = sin(2π*2/11)!
    have hpos1 : 0 < Real.sin (2 * π * 1 / 11) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity [Real.pi_pos]) (by linarith [Real.pi_pos])
    have hpos4 : 0 < Real.sin (2 * π * 4 / 11) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity [Real.pi_pos]) (by linarith [Real.pi_pos])
    have hpos5 : 0 < Real.sin (2 * π * 5 / 11) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity [Real.pi_pos]) (by linarith [Real.pi_pos])
    have hgt : Real.sin (2 * π * 2 / 11) < Real.sin (2 * π * 3 / 11) := by
      rw [show 2 * π * 3 / 11 = π - 5 * π / 11 by ring, Real.sin_pi_sub]
      exact Real.sin_lt_sin_of_lt_of_le_pi_div_two
        (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    linarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hp | hn
  · exact hp
  · exfalso
    rw [hn] at him_pos
    simp at him_pos
    linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 11)]

private lemma g33_eq : g33 = (Real.sqrt 33 : ℂ) := by
  have hcrt : g33 = -(g3 * g11) := by
    rw [g3, g11, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_product', g33, ← Finset.sum_neg_distrib]
    symm
    refine Finset.sum_bij (fun p _ => (11 * p.1 + 3 * p.2) % 33)
      (fun _ _ => Finset.mem_range.mpr (Nat.mod_lt _ (by decide))) ?_ ?_ ?_
    · intro ⟨u1, v1⟩ hp1 ⟨u2, v2⟩ hp2 heq
      have hu1 : u1 < 3 := Finset.mem_range.mp (Finset.mem_product.mp hp1).1
      have hv1 : v1 < 11 := Finset.mem_range.mp (Finset.mem_product.mp hp1).2
      have hu2 : u2 < 3 := Finset.mem_range.mp (Finset.mem_product.mp hp2).1
      have hv2 : v2 < 11 := Finset.mem_range.mp (Finset.mem_product.mp hp2).2
      ext <;> dsimp <;> omega
    · intro a ha
      have ha_lt : a < 33 := Finset.mem_range.mp ha
      refine ⟨((2 * a) % 3, (4 * a) % 11),
        Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ (by decide)),
          Finset.mem_range.mpr (Nat.mod_lt _ (by decide))⟩, ?_⟩
      dsimp; omega
    · intro ⟨u, v⟩ _
      dsimp
      have hchi : chi33 ((11 * u + 3 * v) % 33) = -(chiNeg3 u * chiNeg11 v) := by
        rw [chi33_mod, chi33]
        have h3 : chiNeg3 (11 * u + 3 * v) = -chiNeg3 u := by
          rw [← chiNeg3_mod (11 * u + 3 * v), show (11 * u + 3 * v) % 3 = (2 * u) % 3 by omega,
            chiNeg3_mod, chiNeg3_mul, show chiNeg3 2 = -1 by decide]; ring
        have h11 : chiNeg11 (11 * u + 3 * v) = chiNeg11 v := by
          rw [← chiNeg11_mod (11 * u + 3 * v), show (11 * u + 3 * v) % 11 = (3 * v) % 11 by omega,
            chiNeg11_mod, chiNeg11_mul, show chiNeg11 3 = 1 by decide]; ring
        rw [h3, h11]; ring
      have hz : zetaN 33 ^ ((11 * u + 3 * v) % 33) = zetaN 3 ^ u * zetaN 11 ^ v := by
        rw [zetaN_pow_mod (by decide : (33 : ℕ) ≠ 0), pow_add, pow_mul, pow_mul]
        have h11 : zetaN 33 ^ 11 = zetaN 3 := by
          rw [zetaN_pow, zetaN]; congr 1; push_cast; ring
        have h3 : zetaN 33 ^ 3 = zetaN 11 := by
          rw [zetaN_pow, zetaN]; congr 1; push_cast; ring
        rw [h11, h3]
      rw [hchi, hz]; push_cast; ring
  rw [hcrt, g3_eq, g11_eq]
  have hsq : ((Real.sqrt 3 : ℝ) * Real.sqrt 11 : ℝ) = Real.sqrt 33 := by
    rw [← Real.sqrt_mul (by norm_num)]; norm_num
  have h1 : -(Complex.I * (Real.sqrt 3 : ℂ) * (Complex.I * (Real.sqrt 11 : ℂ))) =
      -Complex.I ^ 2 * (((Real.sqrt 3 * Real.sqrt 11 : ℝ) : ℂ)) := by push_cast; ring
  rw [h1, Complex.I_sq, hsq]; ring

private lemma g33_mul_eq (n : ℕ) :
    ∑ a ∈ Finset.range 33, (chi33 a : ℂ) * zetaN 33 ^ (n * a) = (chi33 n : ℂ) * g33 := by
  have hcrt : ∑ a ∈ Finset.range 33, (chi33 a : ℂ) * zetaN 33 ^ (n * a) =
      -((∑ u ∈ Finset.range 3, (chiNeg3 u : ℂ) * zetaN 3 ^ (n * u)) *
        (∑ v ∈ Finset.range 11, (chiNeg11 v : ℂ) * zetaN 11 ^ (n * v))) := by
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_product', ← Finset.sum_neg_distrib]
    symm
    refine Finset.sum_bij (fun p _ => (11 * p.1 + 3 * p.2) % 33)
      (fun _ _ => Finset.mem_range.mpr (Nat.mod_lt _ (by decide))) ?_ ?_ ?_
    · intro ⟨u1, v1⟩ hp1 ⟨u2, v2⟩ hp2 heq
      have hu1 : u1 < 3 := Finset.mem_range.mp (Finset.mem_product.mp hp1).1
      have hv1 : v1 < 11 := Finset.mem_range.mp (Finset.mem_product.mp hp1).2
      have hu2 : u2 < 3 := Finset.mem_range.mp (Finset.mem_product.mp hp2).1
      have hv2 : v2 < 11 := Finset.mem_range.mp (Finset.mem_product.mp hp2).2
      ext <;> dsimp <;> omega
    · intro a ha
      have ha_lt : a < 33 := Finset.mem_range.mp ha
      refine ⟨((2 * a) % 3, (4 * a) % 11),
        Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ (by decide)),
          Finset.mem_range.mpr (Nat.mod_lt _ (by decide))⟩, ?_⟩
      dsimp; omega
    · intro ⟨u, v⟩ _
      dsimp
      have hchi : chi33 ((11 * u + 3 * v) % 33) = -(chiNeg3 u * chiNeg11 v) := by
        rw [chi33_mod, chi33]
        have h3 : chiNeg3 (11 * u + 3 * v) = -chiNeg3 u := by
          rw [← chiNeg3_mod (11 * u + 3 * v), show (11 * u + 3 * v) % 3 = (2 * u) % 3 by omega,
            chiNeg3_mod, chiNeg3_mul, show chiNeg3 2 = -1 by decide]; ring
        have h11 : chiNeg11 (11 * u + 3 * v) = chiNeg11 v := by
          rw [← chiNeg11_mod (11 * u + 3 * v), show (11 * u + 3 * v) % 11 = (3 * v) % 11 by omega,
            chiNeg11_mod, chiNeg11_mul, show chiNeg11 3 = 1 by decide]; ring
        rw [h3, h11]; ring
      have hz : zetaN 33 ^ (n * ((11 * u + 3 * v) % 33)) = zetaN 3 ^ (n * u) * zetaN 11 ^ (n * v) := by
        rw [mul_comm n, pow_mul, zetaN_pow_mod (by decide : (33 : ℕ) ≠ 0), ← pow_mul, mul_comm _ n, mul_add]
        rw [pow_add, show n * (11 * u) = 11 * (n * u) by ring,
          show n * (3 * v) = 3 * (n * v) by ring]
        have h11 : zetaN 33 ^ 11 = zetaN 3 := by rw [zetaN_pow, zetaN]; congr 1; push_cast; ring
        have h3 : zetaN 33 ^ 3 = zetaN 11 := by rw [zetaN_pow, zetaN]; congr 1; push_cast; ring
        rw [pow_mul (zetaN 33) 11, h11, pow_mul (zetaN 33) 3, h3]
      rw [hchi, hz]; push_cast; ring
  have h3_mul : ∑ u ∈ Finset.range 3, (chiNeg3 u : ℂ) * zetaN 3 ^ (n * u) = (chiNeg3 n : ℂ) * g3 := by
    have hm : n % 3 < 3 := Nat.mod_lt n (by decide)
    have hpow : ∀ u : ℕ, zetaN 3 ^ (n * u) = zetaN 3 ^ ((n % 3) * u) := by
      intro u
      have hmod : (n * u) % 3 = ((n % 3) * u) % 3 := by simp [Nat.mul_mod]
      rw [← zetaN_pow_mod (by decide : (3 : ℕ) ≠ 0), hmod, zetaN_pow_mod (by decide : (3 : ℕ) ≠ 0)]
    rw [Finset.sum_congr rfl (fun u _ => by rw [hpow u]), ← chiNeg3_mod n]
    interval_cases h : n % 3
    · simp only [zero_mul, pow_zero, mul_one, show chiNeg3 0 = 0 by decide, Int.cast_zero, zero_mul]
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
      have : chiNeg3 0 = 0 ∧ chiNeg3 1 = 1 ∧ chiNeg3 2 = -1 := by decide
      rw [this.1, this.2.1, this.2.2]; push_cast; ring
    · simp only [one_mul, show chiNeg3 1 = 1 by decide, Int.cast_one, one_mul, g3]
    · simp only [show chiNeg3 2 = -1 by decide, Int.cast_neg, Int.cast_one, neg_one_mul, g3,
        Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
      have : chiNeg3 0 = 0 ∧ chiNeg3 1 = 1 := by decide
      rw [this.1, this.2]
      have h4 : zetaN 3 ^ (2 * 2) = zetaN 3 ^ 1 := by
        rw [← zetaN_pow_mod (by decide : (3 : ℕ) ≠ 0)]
      rw [h4]; push_cast; ring
  have h11_mul : ∑ v ∈ Finset.range 11, (chiNeg11 v : ℂ) * zetaN 11 ^ (n * v) = (chiNeg11 n : ℂ) * g11 := by
    by_cases h0 : n % 11 = 0
    · have hpow : ∀ v : ℕ, zetaN 11 ^ (n * v) = 1 := by
        intro v
        rw [← zetaN_pow_mod (by decide : (11 : ℕ) ≠ 0), Nat.mul_mod, h0, zero_mul, Nat.zero_mod, pow_zero]
      rw [Finset.sum_congr rfl (fun v _ => by rw [hpow v]), ← chiNeg11_mod n, h0,
        show chiNeg11 0 = 0 by decide, Int.cast_zero, zero_mul]
      have hsum0 : ∑ v ∈ Finset.range 11, chiNeg11 v = 0 := by decide
      have hc := congrArg (Int.cast : ℤ → ℂ) hsum0
      simpa using hc
    · have hsq : chiNeg11 n * chiNeg11 n = 1 := by
        rw [← chiNeg11_mod n]
        have hfin : ∀ x : Fin 11, x.1 ≠ 0 → chiNeg11 x.1 * chiNeg11 x.1 = 1 := by decide
        exact hfin ⟨n % 11, Nat.mod_lt n (by decide)⟩ h0
      rw [g11, Finset.mul_sum]
      have hinv_ex : ∃ inv_n : ℕ, inv_n < 11 ∧ (n * inv_n) % 11 = 1 := by
        have hfin : ∀ x : Fin 11, x.1 ≠ 0 → ∃ y : Fin 11, (x.1 * y.1) % 11 = 1 := by decide
        obtain ⟨y, hy⟩ := hfin ⟨n % 11, Nat.mod_lt n (by decide)⟩ h0
        refine ⟨y.1, y.2, ?_⟩
        rw [Nat.mul_mod, Nat.mod_eq_of_lt y.2]
        exact hy
      obtain ⟨inv_n, hinv_lt, hinv_mul⟩ := hinv_ex
      refine Finset.sum_bij (fun v _ => (n * v) % 11)
        (fun _ _ => Finset.mem_range.mpr (Nat.mod_lt _ (by decide))) ?_ ?_ ?_
      · intro v1 hv1 v2 hv2 heq
        have h1 : v1 < 11 := Finset.mem_range.mp hv1
        have h2 : v2 < 11 := Finset.mem_range.mp hv2
        have hmul1 : (inv_n * ((n * v1) % 11)) % 11 = v1 := by
          rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← mul_assoc, mul_comm inv_n n,
            Nat.mul_mod, hinv_mul, one_mul, Nat.mod_mod, Nat.mod_eq_of_lt h1]
        have hmul2 : (inv_n * ((n * v2) % 11)) % 11 = v2 := by
          rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← mul_assoc, mul_comm inv_n n,
            Nat.mul_mod, hinv_mul, one_mul, Nat.mod_mod, Nat.mod_eq_of_lt h2]
        rw [← hmul1, heq, hmul2]
      · intro w hw
        have hw_lt : w < 11 := Finset.mem_range.mp hw
        refine ⟨(inv_n * w) % 11, Finset.mem_range.mpr (Nat.mod_lt _ (by decide)), ?_⟩
        rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← mul_assoc, Nat.mul_mod, hinv_mul,
          one_mul, Nat.mod_mod, Nat.mod_eq_of_lt hw_lt]
      · intro v _
        rw [chiNeg11_mod, chiNeg11_mul, zetaN_pow_mod (by decide : (11 : ℕ) ≠ 0)]
        have hsqC : (chiNeg11 n : ℂ) * (chiNeg11 n : ℂ) = 1 := by exact_mod_cast hsq
        push_cast
        calc
          (chiNeg11 v : ℂ) * zetaN 11 ^ (n * v)
            = ((chiNeg11 n : ℂ) * (chiNeg11 n : ℂ)) * (chiNeg11 v : ℂ) * zetaN 11 ^ (n * v) := by rw [hsqC, one_mul]
          _ = (chiNeg11 n : ℂ) * ((chiNeg11 n : ℂ) * (chiNeg11 v : ℂ) * zetaN 11 ^ (n * v)) := by ring
  rw [hcrt, h3_mul, h11_mul, g33_eq, g3_eq, g11_eq, chi33]
  have hsq : ((Real.sqrt 3 : ℝ) * Real.sqrt 11 : ℝ) = Real.sqrt 33 := by
    rw [← Real.sqrt_mul (by norm_num)]; norm_num
  have h1 : -(((chiNeg3 n : ℂ) * (Complex.I * (Real.sqrt 3 : ℂ))) *
      ((chiNeg11 n : ℂ) * (Complex.I * (Real.sqrt 11 : ℂ)))) =
      (chiNeg3 n : ℂ) * (chiNeg11 n : ℂ) * (-Complex.I ^ 2 * (((Real.sqrt 3 * Real.sqrt 11 : ℝ) : ℂ))) := by
    push_cast; ring
  rw [h1, Complex.I_sq, hsq]; push_cast; ring

lemma gauss33_cos (n : ℕ) :
    ∑ a ∈ Finset.range 33, (chi33 a : ℝ) * Real.cos (2 * π * (n : ℝ) * (a : ℝ) / 33) =
      Real.sqrt 33 * (chi33 n : ℝ) := by
  have h := congrArg Complex.re (g33_mul_eq n)
  rw [g33_eq, Complex.re_sum] at h
  have hlhs : ∑ a ∈ Finset.range 33, ((chi33 a : ℂ) * zetaN 33 ^ (n * a)).re =
      ∑ a ∈ Finset.range 33, (chi33 a : ℝ) * Real.cos (2 * π * (n : ℝ) * (a : ℝ) / 33) := by
    apply Finset.sum_congr rfl; intro a _
    rw [show (chi33 a : ℂ) = ((chi33 a : ℝ) : ℂ) by norm_cast, Complex.re_ofReal_mul, zetaN_pow,
      show ((33 : ℕ) : ℂ) = 33 by norm_num]
    have hexp : 2 * (π : ℂ) * Complex.I * ((n * a : ℕ) : ℂ) / (33 : ℂ) =
        ((2 * π * (n : ℝ) * (a : ℝ) / 33 : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [hexp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    ring
  have hrhs : ((chi33 n : ℂ) * (Real.sqrt 33 : ℂ)).re = Real.sqrt 33 * (chi33 n : ℝ) := by
    rw [show (chi33 n : ℂ) = ((chi33 n : ℝ) : ℂ) by norm_cast, Complex.re_ofReal_mul,
      Complex.ofReal_re, mul_comm]
  rw [hlhs, hrhs] at h
  exact h

theorem L33_eq : L33 = 8 * π ^ 2 / (11 * Real.sqrt 33) := by
  have hcos_sum : ∀ a ∈ Finset.range 33,
      HasSum (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1) ^ 2 * Real.cos (2 * π * ((n : ℝ) + 1) * ((a : ℝ) / 33)))
        (π ^ 2 * (((a : ℝ) / 33) ^ 2 - (a : ℝ) / 33 + 6⁻¹)) := by
    intro a ha
    have ha_lt : a < 33 := Finset.mem_range.mp ha
    have hx : (a : ℝ) / 33 ∈ Set.Icc (0 : ℝ) 1 := by
      constructor
      · positivity
      · rw [div_le_one (by norm_num)]; exact_mod_cast ha_lt.le
    have h := hasSum_one_div_nat_pow_mul_cos (k := 1) (by decide) hx
    have hB2 : (Polynomial.map (algebraMap ℚ ℝ) (Polynomial.bernoulli 2)).eval ((a : ℝ) / 33) =
        ((a : ℝ) / 33) ^ 2 - (a : ℝ) / 33 + 6⁻¹ := by
      simpa [bernoulliFun] using bernoulliFun_two ((a : ℝ) / 33)
    have hcoeff : (-1 : ℝ) ^ (1 + 1) * (2 * π) ^ (2 * 1) / 2 / ((2 * 1).factorial : ℝ) = π ^ 2 := by
      norm_num [Nat.factorial]; ring
    rw [show 2 * 1 = 2 by norm_num] at h
    rw [hB2, show (-1 : ℝ) ^ (1 + 1) * (2 * π) ^ 2 / 2 / ((2 : ℕ).factorial : ℝ) = π ^ 2 by
      norm_num [Nat.factorial]; ring] at h
    have hshift := (hasSum_nat_add_iff' (f := fun n : ℕ => 1 / (n : ℝ) ^ 2 * Real.cos (2 * π * (n : ℝ) * ((a : ℝ) / 33))) 1).mpr h
    simp only [Finset.sum_range_one, Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, div_zero, zero_mul, sub_zero, Nat.cast_add, Nat.cast_one] at hshift
    exact hshift
  have hsum_all : HasSum (fun n : ℕ => ∑ a ∈ Finset.range 33,
      (chi33 a : ℝ) * (1 / ((n : ℝ) + 1) ^ 2 * Real.cos (2 * π * ((n : ℝ) + 1) * ((a : ℝ) / 33))))
      (∑ a ∈ Finset.range 33, (chi33 a : ℝ) * (π ^ 2 * (((a : ℝ) / 33) ^ 2 - (a : ℝ) / 33 + 6⁻¹))) :=
    hasSum_sum fun a ha => (hcos_sum a ha).mul_left (chi33 a : ℝ)
  have hlhs_fn : (fun n : ℕ => ∑ a ∈ Finset.range 33,
      (chi33 a : ℝ) * (1 / ((n : ℝ) + 1) ^ 2 * Real.cos (2 * π * ((n : ℝ) + 1) * ((a : ℝ) / 33)))) =
      fun n : ℕ => Real.sqrt 33 * ((chi33 (n + 1) : ℝ) / ((n : ℝ) + 1) ^ 2) := by
    ext n
    have h1 : ∀ a ∈ Finset.range 33,
        (chi33 a : ℝ) * (1 / ((n : ℝ) + 1) ^ 2 * Real.cos (2 * π * ((n : ℝ) + 1) * ((a : ℝ) / 33))) =
        (1 / ((n : ℝ) + 1) ^ 2) * ((chi33 a : ℝ) * Real.cos (2 * π * ((n + 1 : ℕ) : ℝ) * (a : ℝ) / 33)) := by
      intro a _; push_cast; ring
    rw [Finset.sum_congr rfl h1, ← Finset.mul_sum, gauss33_cos (n + 1)]; ring
  have hrhs_val : ∑ a ∈ Finset.range 33, (chi33 a : ℝ) * (π ^ 2 * (((a : ℝ) / 33) ^ 2 - (a : ℝ) / 33 + 6⁻¹)) =
      (8 / 11 : ℝ) * π ^ 2 := by
    have hz : ∑ a ∈ Finset.range 33, chi33 a * (6 * (a : ℤ) ^ 2 - 198 * (a : ℤ) + 1089) = 4752 := by
      decide
    have hr : ∑ a ∈ Finset.range 33, (chi33 a : ℝ) * (((a : ℝ) / 33) ^ 2 - (a : ℝ) / 33 + 6⁻¹) = 8 / 11 := by
      have hterm : ∀ a ∈ Finset.range 33, (chi33 a : ℝ) * (((a : ℝ) / 33) ^ 2 - (a : ℝ) / 33 + 6⁻¹) =
          (1 / 6534 : ℝ) * ((chi33 a * (6 * (a : ℤ) ^ 2 - 198 * (a : ℤ) + 1089) : ℤ) : ℝ) := by
        intro a _; push_cast; ring
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← Int.cast_sum, hz]
      norm_num
    calc
      ∑ a ∈ Finset.range 33, (chi33 a : ℝ) * (π ^ 2 * (((a : ℝ) / 33) ^ 2 - (a : ℝ) / 33 + 6⁻¹))
        = π ^ 2 * ∑ a ∈ Finset.range 33, (chi33 a : ℝ) * (((a : ℝ) / 33) ^ 2 - (a : ℝ) / 33 + 6⁻¹) := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro a _; ring
      _ = (8 / 11 : ℝ) * π ^ 2 := by rw [hr]; ring
  rw [hlhs_fn, hrhs_val] at hsum_all
  have hts := hsum_all.tsum_eq
  rw [tsum_mul_left] at hts
  change Real.sqrt 33 * L33 = 8 / 11 * π ^ 2 at hts
  have hs33 : Real.sqrt 33 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  rw [eq_div_iff (mul_ne_zero (by norm_num) hs33)]
  linear_combination 11 * hts

/-! ### Section 5B: Ring Z[(1 + √-11)/2], Bezout, and representation count r₀(n) -/

private structure Z11 where
  a : ℤ
  b : ℤ
  deriving DecidableEq

private lemma Z11.ext {x y : Z11} (ha : x.a = y.a) (hb : x.b = y.b) : x = y := by
  cases x; cases y; cases ha; cases hb; rfl

private instance : Zero Z11 := ⟨⟨0, 0⟩⟩
private instance : One Z11 := ⟨⟨1, 0⟩⟩
private instance : Add Z11 := ⟨fun x y => ⟨x.a + y.a, x.b + y.b⟩⟩
private instance : Neg Z11 := ⟨fun x => ⟨-x.a, -x.b⟩⟩
private instance : Sub Z11 := ⟨fun x y => ⟨x.a - y.a, x.b - y.b⟩⟩
private instance : Mul Z11 := ⟨fun x y => ⟨x.a * y.a - 3 * x.b * y.b, x.a * y.b + x.b * y.a + x.b * y.b⟩⟩

@[simp] private lemma Z11.zero_a : (0 : Z11).a = 0 := rfl
@[simp] private lemma Z11.zero_b : (0 : Z11).b = 0 := rfl
@[simp] private lemma Z11.one_a : (1 : Z11).a = 1 := rfl
@[simp] private lemma Z11.one_b : (1 : Z11).b = 0 := rfl
@[simp] private lemma Z11.add_a (x y : Z11) : (x + y).a = x.a + y.a := rfl
@[simp] private lemma Z11.add_b (x y : Z11) : (x + y).b = x.b + y.b := rfl
@[simp] private lemma Z11.neg_a (x : Z11) : (-x).a = -x.a := rfl
@[simp] private lemma Z11.neg_b (x : Z11) : (-x).b = -x.b := rfl
@[simp] private lemma Z11.sub_a (x y : Z11) : (x - y).a = x.a - y.a := rfl
@[simp] private lemma Z11.sub_b (x y : Z11) : (x - y).b = x.b - y.b := rfl
@[simp] private lemma Z11.mul_a (x y : Z11) : (x * y).a = x.a * y.a - 3 * x.b * y.b := rfl
@[simp] private lemma Z11.mul_b (x y : Z11) : (x * y).b = x.a * y.b + x.b * y.a + x.b * y.b := rfl

private instance : CommRing Z11 where
  add_assoc a b c := by apply Z11.ext <;> simp <;> ring
  zero_add a := by apply Z11.ext <;> simp
  add_zero a := by apply Z11.ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by apply Z11.ext <;> simp
  add_comm a b := by apply Z11.ext <;> simp <;> ring
  sub_eq_add_neg a b := by apply Z11.ext <;> simp <;> ring
  mul_assoc a b c := by apply Z11.ext <;> simp <;> ring
  one_mul a := by apply Z11.ext <;> simp
  mul_one a := by apply Z11.ext <;> simp
  left_distrib a b c := by apply Z11.ext <;> simp <;> ring
  right_distrib a b c := by apply Z11.ext <;> simp <;> ring
  zero_mul a := by apply Z11.ext <;> simp
  mul_zero a := by apply Z11.ext <;> simp
  mul_comm a b := by apply Z11.ext <;> simp <;> ring

private lemma Z11.natCast_eq (n : ℕ) : (n : Z11) = ⟨(n : ℤ), 0⟩ := by
  induction n with
  | zero => rfl
  | succ k ih => apply Z11.ext <;> simp [ih]

private lemma Z11.intCast_eq (n : ℤ) : (n : Z11) = ⟨n, 0⟩ := by
  cases n with
  | ofNat k => simpa using Z11.natCast_eq k
  | negSucc k =>
    have h1 : (Int.negSucc k : Z11) = -((k + 1 : ℕ) : Z11) := by
      rw [Int.negSucc_eq, Int.cast_neg]; push_cast; rfl
    rw [h1, Z11.natCast_eq]; apply Z11.ext <;> simp [Int.negSucc_eq]

private def norm11Z (x : Z11) : ℤ := x.a ^ 2 + x.a * x.b + 3 * x.b ^ 2

private lemma norm11Z_nonneg (x : Z11) : 0 ≤ norm11Z x := by
  have h : 4 * norm11Z x = (2 * x.a + x.b) ^ 2 + 11 * x.b ^ 2 := by simp only [norm11Z]; ring
  nlinarith [sq_nonneg (2 * x.a + x.b), sq_nonneg x.b]

private def norm11 (x : Z11) : ℕ := (norm11Z x).toNat

private lemma norm11_coe (x : Z11) : (norm11 x : ℤ) = x.a ^ 2 + x.a * x.b + 3 * x.b ^ 2 :=
  Int.toNat_of_nonneg (norm11Z_nonneg x)

private lemma norm11_mul (x y : Z11) : norm11 (x * y) = norm11 x * norm11 y := by
  have h : (norm11 (x * y) : ℤ) = (norm11 x : ℤ) * (norm11 y : ℤ) := by
    rw [norm11_coe, norm11_coe, norm11_coe]; simp; ring
  exact_mod_cast h

private lemma norm11_eq_zero {x : Z11} : norm11 x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have hz : x.a ^ 2 + x.a * x.b + 3 * x.b ^ 2 = 0 := by
      rw [← norm11_coe, h]; rfl
    have h4 : (2 * x.a + x.b) ^ 2 + 11 * x.b ^ 2 = 0 := by linear_combination 4 * hz
    have hb : x.b = 0 := by nlinarith [sq_nonneg (2 * x.a + x.b), sq_nonneg x.b]
    have ha : x.a = 0 := by nlinarith [sq_nonneg (2 * x.a + x.b)]
    apply Z11.ext <;> simp [ha, hb]
  · intro h; subst h; simp [norm11, norm11Z]

private lemma norm11_eq_one {x : Z11} : norm11 x = 1 ↔ x = 1 ∨ x = -1 := by
  constructor
  · intro h
    have hz : x.a ^ 2 + x.a * x.b + 3 * x.b ^ 2 = 1 := by
      rw [← norm11_coe, h]; rfl
    have h4 : (2 * x.a + x.b) ^ 2 + 11 * x.b ^ 2 = 4 := by linear_combination 4 * hz
    have hb : x.b = 0 := by
      by_contra hne
      have : 1 ≤ x.b ^ 2 := by rcases lt_or_gt_of_ne hne with hlt | hgt <;> nlinarith
      nlinarith [sq_nonneg (2 * x.a + x.b)]
    rw [hb] at hz
    have ha2 : x.a ^ 2 = 1 := by linarith
    rcases sq_eq_one_iff.mp ha2 with ha1 | han1
    · left; apply Z11.ext <;> simp [ha1, hb]
    · right; apply Z11.ext <;> simp [han1, hb]
  · intro h
    rcases h with rfl | rfl <;> decide

private lemma norm11_natCast (n : ℕ) : norm11 (n : Z11) = n ^ 2 := by
  have h : (norm11 (n : Z11) : ℤ) = ((n ^ 2 : ℕ) : ℤ) := by
    rw [norm11_coe, Z11.natCast_eq]; simp
  exact_mod_cast h

private lemma norm11_neg (x : Z11) : norm11 (-x) = norm11 x := by
  have h : (norm11 (-x) : ℤ) = (norm11 x : ℤ) := by rw [norm11_coe, norm11_coe]; simp
  exact_mod_cast h

private def conj11 (x : Z11) : Z11 := ⟨x.a + x.b, -x.b⟩

private lemma conj11_mul (x y : Z11) : conj11 (x * y) = conj11 x * conj11 y := by
  apply Z11.ext <;> simp [conj11] <;> ring

private lemma conj11_conj11 (x : Z11) : conj11 (conj11 x) = x := by
  apply Z11.ext <;> simp [conj11]

private lemma conj11_natCast (n : ℕ) : conj11 (n : Z11) = (n : Z11) := by
  apply Z11.ext <;> simp [conj11, Z11.natCast_eq]

private lemma mul_conj11 (x : Z11) : x * conj11 x = (norm11 x : Z11) := by
  apply Z11.ext
  · simp only [Z11.mul_a, conj11, Z11.natCast_eq, norm11_coe]; ring
  · simp only [Z11.mul_b, conj11, Z11.natCast_eq]; ring

private lemma norm11_conj11 (x : Z11) : norm11 (conj11 x) = norm11 x := by
  have h : (norm11 (conj11 x) : ℤ) = (norm11 x : ℤ) := by
    rw [norm11_coe, norm11_coe]; simp [conj11]; ring
  exact_mod_cast h

private lemma conj11_dvd_iff {x y : Z11} : conj11 x ∣ conj11 y ↔ x ∣ y := by
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨conj11 c, ?_⟩
    have h := congrArg conj11 hc
    rwa [conj11_conj11, conj11_mul, conj11_conj11] at h
  · rintro ⟨c, rfl⟩
    exact ⟨conj11 c, conj11_mul x c⟩

private lemma z11_mul_eq_zero {x y : Z11} (h : x * y = 0) : x = 0 ∨ y = 0 := by
  have hn : norm11 x * norm11 y = 0 := by rw [← norm11_mul, h, norm11_eq_zero.mpr rfl]
  rcases mul_eq_zero.mp hn with hx | hy
  · exact Or.inl (norm11_eq_zero.mp hx)
  · exact Or.inr (norm11_eq_zero.mp hy)

private lemma z11_mul_left_cancel {a b c : Z11} (ha : a ≠ 0) (h : a * b = a * c) : b = c := by
  have h0 : a * (b - c) = 0 := by linear_combination h
  rcases z11_mul_eq_zero h0 with h1 | h2
  · exact absurd h1 ha
  · exact sub_eq_zero.mp h2

private lemma z11_div_mod (x y : Z11) (hy : y ≠ 0) :
    ∃ q r : Z11, x = q * y + r ∧ norm11 r < norm11 y := by
  set d : ℤ := (norm11 y : ℤ)
  have hd_pos : 0 < d := by
    have : 0 < norm11 y := Nat.pos_of_ne_zero (fun h => hy (norm11_eq_zero.mp h))
    simp only [d]; exact_mod_cast this
  set z : Z11 := x * conj11 y
  set q2 : ℤ := (2 * z.b + d) / (2 * d)
  set r2 : ℤ := z.b - q2 * d
  have hr2_bd : |2 * r2| ≤ d := by
    have hdiv := Int.emod_add_mul_ediv (2 * z.b + d) (2 * d)
    set rem := (2 * z.b + d) % (2 * d)
    have hrem0 : 0 ≤ rem := Int.emod_nonneg _ (by linarith)
    have hrem_lt : rem < 2 * d := Int.emod_lt_of_pos _ (by linarith)
    have h2r2 : 2 * r2 = rem - d := by
      simp only [r2, q2]; linarith
    rw [h2r2, abs_le]; constructor <;> linarith
  set q1 : ℤ := (2 * (2 * z.a + r2) + 2 * d) / (4 * d)
  set r1 : ℤ := z.a - q1 * d
  have hr1_bd : |2 * r1 + r2| ≤ d := by
    have hdiv := Int.emod_add_mul_ediv (2 * (2 * z.a + r2) + 2 * d) (4 * d)
    set rem := (2 * (2 * z.a + r2) + 2 * d) % (4 * d)
    have hrem0 : 0 ≤ rem := Int.emod_nonneg _ (by linarith)
    have hrem_lt : rem < 4 * d := Int.emod_lt_of_pos _ (by linarith)
    have h2 : 2 * (2 * r1 + r2) = rem - 2 * d := by
      simp only [r1, q1]; linarith
    rw [abs_le]; constructor <;> linarith
  let q : Z11 := ⟨q1, q2⟩
  let r : Z11 := x - q * y
  refine ⟨q, r, by ring, ?_⟩
  have hrc : r * conj11 y = ⟨r1, r2⟩ := by
    have h1 : r * conj11 y = z - q * (y * conj11 y) := by simp only [r, z]; ring
    rw [h1, mul_conj11]
    apply Z11.ext
    · simp only [Z11.sub_a, Z11.mul_a, Z11.natCast_eq, q, r1, d]; ring
    · simp only [Z11.sub_b, Z11.mul_b, Z11.natCast_eq, q, r2, d]; ring
  have hnorm_prod : (norm11 r : ℤ) * d = r1 ^ 2 + r1 * r2 + 3 * r2 ^ 2 := by
    have h1 : norm11 (r * conj11 y) = norm11 r * norm11 y := by rw [norm11_mul, norm11_conj11]
    have h2 : (norm11 (r * conj11 y) : ℤ) = r1 ^ 2 + r1 * r2 + 3 * r2 ^ 2 := by
      rw [hrc, norm11_coe]
    rw [h1] at h2
    simpa [d] using h2
  have h16 : 16 * (r1 ^ 2 + r1 * r2 + 3 * r2 ^ 2) = 4 * (2 * r1 + r2) ^ 2 + 11 * (2 * r2) ^ 2 := by ring
  have hsq1 : (2 * r1 + r2) ^ 2 ≤ d ^ 2 := by
    have := abs_le.mp hr1_bd; nlinarith
  have hsq2 : (2 * r2) ^ 2 ≤ d ^ 2 := by
    have := abs_le.mp hr2_bd; nlinarith
  have hltZ : (norm11 r : ℤ) * d < d * d := by nlinarith
  have hltZ' : (norm11 r : ℤ) < (norm11 y : ℤ) := by simp only [d] at hltZ hd_pos; nlinarith
  exact_mod_cast hltZ'

private lemma z11_bezout (x y : Z11) :
    ∃ g u v : Z11, g ∣ x ∧ g ∣ y ∧ g = u * x + v * y := by
  induction hn : norm11 y using Nat.strong_induction_on generalizing x y with
  | h k ih =>
    by_cases hy : y = 0
    · subst hy; exact ⟨x, 1, 0, dvd_rfl, dvd_zero x, by ring⟩
    · obtain ⟨q, r, hxy, hlt⟩ := z11_div_mod x y hy
      obtain ⟨g, u, v, hgy, hgr, hcomb⟩ := ih (norm11 r) (hn ▸ hlt) y r rfl
      refine ⟨g, v, u - v * q, ?_, hgy, ?_⟩
      · rw [hxy]; exact dvd_add (dvd_mul_of_dvd_right hgy q) hgr
      · linear_combination hcomb - v * hxy

private lemma z11_dvd_of_coprime {a b c : Z11}
    (hcop : ∀ g : Z11, g ∣ a → g ∣ b → norm11 g = 1) (hdvd : a ∣ b * c) : a ∣ c := by
  obtain ⟨g, u, v, hga, hgb, hcomb⟩ := z11_bezout a b
  have hg1 : norm11 g = 1 := hcop g hga hgb
  obtain ⟨k, hk⟩ := hdvd
  rcases norm11_eq_one.mp hg1 with rfl | rfl
  · refine ⟨u * c + v * k, ?_⟩
    linear_combination c * hcomb + v * hk
  · refine ⟨-(u * c + v * k), ?_⟩
    linear_combination -c * hcomb - v * hk

private lemma z11_prime_of_irreducible {p : Z11} (hp1 : 1 < norm11 p)
    (hirr : ∀ g : Z11, g ∣ p → norm11 g = 1 ∨ norm11 g = norm11 p)
    {a b : Z11} (hdvd : p ∣ a * b) : p ∣ a ∨ p ∣ b := by
  obtain ⟨g, u, v, hgp, hga, hcomb⟩ := z11_bezout p a
  rcases hirr g hgp with hg1 | hgp_eq
  · right
    obtain ⟨k, hk⟩ := hdvd
    rcases norm11_eq_one.mp hg1 with rfl | rfl
    · refine ⟨u * b + v * k, ?_⟩
      linear_combination b * hcomb + v * hk
    · refine ⟨-(u * b + v * k), ?_⟩
      linear_combination -b * hcomb - v * hk
  · left
    obtain ⟨c, hc⟩ := hgp
    have hc1 : norm11 c = 1 := by
      have h1 : norm11 p = norm11 g * norm11 c := by rw [hc, norm11_mul]
      rw [hgp_eq] at h1
      have hp_pos : 0 < norm11 p := by omega
      nlinarith
    rcases norm11_eq_one.mp hc1 with rfl | rfl
    · rw [mul_one] at hc; rwa [hc]
    · obtain ⟨d, hd⟩ := hga
      refine ⟨-d, ?_⟩; rw [hd, hc]; ring

private def isPos11 (x : Z11) : Prop := 0 < x.a ∨ (x.a = 0 ∧ 0 < x.b)

private instance (x : Z11) : Decidable (isPos11 x) := by
  unfold isPos11; infer_instance

private def canonPos (x : Z11) : Z11 := if isPos11 x then x else -x

private lemma isPos11_canonPos {x : Z11} (hx : x ≠ 0) : isPos11 (canonPos x) := by
  unfold canonPos
  split_ifs with h
  · exact h
  · unfold isPos11 at h ⊢
    by_cases ha : x.a = 0
    · have hb : x.b ≠ 0 := fun hb0 => hx (by apply Z11.ext <;> simp [ha, hb0])
      right; constructor <;> simp [ha]; omega
    · left; simp; omega

private lemma norm11_canonPos (x : Z11) : norm11 (canonPos x) = norm11 x := by
  unfold canonPos; split_ifs <;> simp [norm11_neg]

private lemma canonPos_eq_iff {x y : Z11} (hx : x ≠ 0) :
    canonPos x = canonPos y ↔ x = y ∨ x = -y := by
  constructor
  · intro h
    unfold canonPos at h
    split_ifs at h with h1 h2
    · left; exact h
    · right; exact h
    · right; linear_combination -h
    · left; linear_combination -h
  · intro h
    have hy : y ≠ 0 := by rcases h with rfl | rfl <;> [exact hx; exact neg_ne_zero.mp hx]
    have hpx := isPos11_canonPos hx
    have hpy := isPos11_canonPos hy
    unfold canonPos at hpx hpy ⊢
    rcases h with rfl | rfl
    · rfl
    · split_ifs at hpx hpy ⊢ with h1 h2
      · exfalso; unfold isPos11 at h1 h2; rcases h1 with h1 | ⟨h1a, h1b⟩ <;> rcases h2 with h2 | ⟨h2a, h2b⟩ <;> (simp only [Z11.neg_a, Z11.neg_b] at *; omega)
      · ring
      · ring
      · exact absurd hpy h1

private lemma eq_of_isPos11_of_eq_or_neg {x y : Z11} (hx : isPos11 x) (hy : isPos11 y)
    (h : x = y ∨ x = -y) : x = y := by
  rcases h with rfl | rfl
  · rfl
  · exfalso; unfold isPos11 at hx hy; simp at hx; omega

private lemma norm11_bound {x : Z11} {n : ℕ} (h : norm11 x = n) :
    -(2 * (n : ℤ)) ≤ x.a ∧ x.a ≤ 2 * (n : ℤ) ∧ -(2 * (n : ℤ)) ≤ x.b ∧ x.b ≤ 2 * (n : ℤ) := by
  have hz : x.a ^ 2 + x.a * x.b + 3 * x.b ^ 2 = (n : ℤ) := by rw [← norm11_coe, h]
  have h4 : (2 * x.a + x.b) ^ 2 + 11 * x.b ^ 2 = 4 * (n : ℤ) := by linear_combination 4 * hz
  have hn_sq : (n : ℤ) ≤ (n : ℤ) ^ 2 := by
    cases n with
    | zero => norm_num
    | succ k => push_cast; nlinarith [Nat.cast_nonneg (α := ℤ) k]
  have hb2 : x.b ^ 2 ≤ (2 * (n : ℤ)) ^ 2 := by nlinarith [sq_nonneg (2 * x.a + x.b), sq_nonneg x.b]
  have hb : -(2 * (n : ℤ)) ≤ x.b ∧ x.b ≤ 2 * (n : ℤ) := by
    constructor <;> nlinarith [sq_nonneg (x.b + 2 * (n : ℤ)), sq_nonneg (x.b - 2 * (n : ℤ))]
  have h2ab2 : (2 * x.a + x.b) ^ 2 ≤ (2 * (n : ℤ)) ^ 2 := by nlinarith [sq_nonneg x.b]
  have h2ab : -(2 * (n : ℤ)) ≤ 2 * x.a + x.b ∧ 2 * x.a + x.b ≤ 2 * (n : ℤ) := by
    constructor <;> nlinarith [sq_nonneg (2 * x.a + x.b + 2 * (n : ℤ)), sq_nonneg (2 * x.a + x.b - 2 * (n : ℤ))]
  refine ⟨by omega, by omega, hb.1, hb.2⟩

private noncomputable def S11 (n : ℕ) : Finset Z11 :=
  ((Finset.Icc (-(2 * (n : ℤ))) (2 * (n : ℤ)) ×ˢ Finset.Icc (-(2 * (n : ℤ))) (2 * (n : ℤ))).image
    (fun p => ⟨p.1, p.2⟩)).filter (fun x => norm11 x = n)

private lemma mem_S11 {n : ℕ} {x : Z11} : x ∈ S11 n ↔ norm11 x = n := by
  simp only [S11, Finset.mem_filter, Finset.mem_image, Finset.mem_product, Finset.mem_Icc]
  constructor
  · exact fun h => h.2
  · intro h
    obtain ⟨ha1, ha2, hb1, hb2⟩ := norm11_bound h
    exact ⟨⟨(x.a, x.b), ⟨⟨ha1, ha2⟩, ⟨hb1, hb2⟩⟩, rfl⟩, h⟩

private noncomputable def S11Pos (n : ℕ) : Finset Z11 := (S11 n).filter isPos11

private lemma mem_S11Pos {n : ℕ} {x : Z11} : x ∈ S11Pos n ↔ norm11 x = n ∧ isPos11 x := by
  simp [S11Pos, mem_S11]

private lemma S11_card_eq_two_mul_S11Pos {n : ℕ} (hn : 1 ≤ n) :
    (S11 n).card = 2 * (S11Pos n).card := by
  have hdisj : Disjoint (S11Pos n) ((S11Pos n).image Neg.neg) := by
    rw [Finset.disjoint_left]
    intro x hx hnx
    rw [Finset.mem_image] at hnx
    obtain ⟨y, hy, rfl⟩ := hnx
    have h1 := (mem_S11Pos.mp hx).2
    have h2 := (mem_S11Pos.mp hy).2
    unfold isPos11 at h1 h2; simp at h1; omega
  have hunion : S11 n = S11Pos n ∪ (S11Pos n).image Neg.neg := by
    ext x
    simp only [Finset.mem_union, Finset.mem_image, mem_S11, mem_S11Pos]
    constructor
    · intro h
      have hx0 : x ≠ 0 := fun h0 => by subst h0; simp [norm11, norm11Z] at h; omega
      by_cases hp : isPos11 x
      · exact Or.inl ⟨h, hp⟩
      · right; refine ⟨-x, ⟨by rw [norm11_neg, h], ?_⟩, neg_neg x⟩
        unfold isPos11 at hp ⊢
        by_cases ha : x.a = 0
        · have hb : x.b ≠ 0 := fun hb0 => hx0 (by apply Z11.ext <;> simp [ha, hb0])
          right; constructor <;> simp [ha]; omega
        · left; simp; omega
    · rintro (⟨h, _⟩ | ⟨y, ⟨hy, _⟩, rfl⟩)
      · exact h
      · rw [norm11_neg, hy]
  rw [hunion, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ neg_injective]
  ring

private lemma S11Pos_card_mul {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hcop : Nat.Coprime m n) :
    (S11Pos (m * n)).card = (S11Pos m).card * (S11Pos n).card := by
  rw [← Finset.card_product]
  symm
  refine Finset.card_bij (fun p _ => canonPos (p.1 * p.2)) ?_ ?_ ?_
  · intro ⟨u, v⟩ hp
    rw [Finset.mem_product, mem_S11Pos, mem_S11Pos] at hp
    rw [mem_S11Pos]
    have hmn : norm11 (u * v) = m * n := by rw [norm11_mul, hp.1.1, hp.2.1]
    have huv0 : u * v ≠ 0 := fun h0 => by
      rw [h0, norm11_eq_zero.mpr rfl] at hmn; nlinarith
    exact ⟨by rw [norm11_canonPos, hmn], isPos11_canonPos huv0⟩
  · intro ⟨u1, v1⟩ hp1 ⟨u2, v2⟩ hp2 heq
    rw [Finset.mem_product, mem_S11Pos, mem_S11Pos] at hp1 hp2
    have h10 : u1 * v1 ≠ 0 := fun h0 => by
      have : norm11 (u1 * v1) = 0 := norm11_eq_zero.mpr h0
      rw [norm11_mul, hp1.1.1, hp1.2.1] at this; nlinarith
    have heq_pm : u1 * v1 = u2 * v2 ∨ u1 * v1 = -(u2 * v2) := (canonPos_eq_iff h10).mp heq
    have hu1_dvd : u1 ∣ v2 * u2 := by
      rcases heq_pm with h | h
      · exact ⟨v1, by linear_combination -h⟩
      · exact ⟨-v1, by linear_combination h⟩
    have hcop_u1_v2 : ∀ g : Z11, g ∣ u1 → g ∣ v2 → norm11 g = 1 := by
      intro g ⟨c1, hc1⟩ ⟨c2, hc2⟩
      have hd1 : norm11 g ∣ m := ⟨norm11 c1, by rw [← norm11_mul, ← hc1, hp1.1.1]⟩
      have hd2 : norm11 g ∣ n := ⟨norm11 c2, by rw [← norm11_mul, ← hc2, hp2.2.1]⟩
      exact Nat.dvd_one.mp (hcop.gcd_eq_one ▸ Nat.dvd_gcd hd1 hd2)
    have hu1_dvd_u2 : u1 ∣ u2 := z11_dvd_of_coprime hcop_u1_v2 hu1_dvd
    obtain ⟨c, hc⟩ := hu1_dvd_u2
    have hc1 : norm11 c = 1 := by
      have h : norm11 u2 = norm11 u1 * norm11 c := by rw [hc, norm11_mul]
      rw [hp1.1.1, hp2.1.1] at h; nlinarith
    have hu_eq : u1 = u2 := eq_of_isPos11_of_eq_or_neg hp1.1.2 hp2.1.2 (by
      rcases norm11_eq_one.mp hc1 with rfl | rfl
      · left; rw [hc, mul_one]
      · right; rw [hc]; ring)
    subst hu_eq
    have hu1_ne : u1 ≠ 0 := fun h0 => by rw [h0, norm11_eq_zero.mpr rfl] at hp1; omega
    have hv_pm : v1 = v2 ∨ v1 = -v2 := by
      rcases heq_pm with h | h
      · left; exact z11_mul_left_cancel hu1_ne h
      · right; exact z11_mul_left_cancel hu1_ne (by linear_combination h)
    have hv_eq : v1 = v2 := eq_of_isPos11_of_eq_or_neg hp1.2.2 hp2.2.2 hv_pm
    exact Prod.ext rfl hv_eq
  · intro x hx
    rw [mem_S11Pos] at hx
    obtain ⟨g, a, b, hgx, hgm, hcomb⟩ := z11_bezout x (m : Z11)
    obtain ⟨w, hw⟩ := hgx
    obtain ⟨m', hm'⟩ := hgm
    have hg_ne : g ≠ 0 := fun h0 => by
      subst h0; rw [zero_mul] at hw; rw [hw, norm11_eq_zero.mpr rfl] at hx; nlinarith
    have hng_dvd_m : norm11 g ∣ m := by
      have hd1 : norm11 g ∣ m * n := ⟨norm11 w, by rw [← norm11_mul, ← hw, hx.1]⟩
      have hd2 : norm11 g ∣ m * m := ⟨norm11 m', by rw [← norm11_mul, ← hm', norm11_natCast, sq]⟩
      have hgcd : Nat.gcd (m * n) (m * m) = m := by
        rw [Nat.gcd_mul_left, hcop.symm.gcd_eq_one, mul_one]
      exact hgcd ▸ Nat.dvd_gcd hd1 hd2
    have hm'_cop_w : ∀ d : Z11, d ∣ m' → d ∣ w → norm11 d = 1 := by
      intro d ⟨c1, hc1⟩ ⟨c2, hc2⟩
      have hd_dvd : g * d ∣ g := by
        refine ⟨a * c2 + b * c1, ?_⟩
        conv_lhs => rw [hcomb]
        rw [hw, hm', hc1, hc2]; ring
      obtain ⟨e, he⟩ := hd_dvd
      have h1 : norm11 g = norm11 g * (norm11 d * norm11 e) := by
        have := congrArg norm11 he; simp only [norm11_mul] at this; linarith
      have hg_pos : 0 < norm11 g := Nat.pos_of_ne_zero (fun h0 => hg_ne (norm11_eq_zero.mp h0))
      have hde : norm11 d * norm11 e = 1 := Nat.eq_of_mul_eq_mul_left hg_pos (by linarith)
      exact Nat.eq_one_of_mul_eq_one_right hde
    have hm'_dvd_wcx : m' ∣ w * conj11 x := by
      have hmn : (m : Z11) * (n : Z11) = x * conj11 x := by
        rw [mul_conj11, hx.1]; push_cast; rfl
      refine ⟨(n : Z11), ?_⟩
      have h1 : g * (w * conj11 x) = g * (m' * (n : Z11)) := by
        calc
          g * (w * conj11 x) = x * conj11 x := by rw [← mul_assoc, ← hw]
          _ = (m : Z11) * (n : Z11) := hmn.symm
          _ = g * (m' * (n : Z11)) := by rw [hm', mul_assoc]
      exact z11_mul_left_cancel hg_ne h1
    have hm'_dvd_cx : m' ∣ conj11 x := z11_dvd_of_coprime hm'_cop_w hm'_dvd_wcx
    have hcm'_dvd_x : conj11 m' ∣ x := by
      rw [← conj11_dvd_iff, conj11_conj11]; exact hm'_dvd_cx
    have hcm'_dvd_m : conj11 m' ∣ (m : Z11) := by
      rw [← conj11_dvd_iff, conj11_conj11, conj11_natCast]; exact ⟨g, by rw [hm', mul_comm]⟩
    have hcm'_dvd_g : conj11 m' ∣ g := by
      rw [hcomb]; exact dvd_add (dvd_mul_of_dvd_right hcm'_dvd_x a) (dvd_mul_of_dvd_right hcm'_dvd_m b)
    have hnm'_dvd_ng : norm11 m' ∣ norm11 g := by
      obtain ⟨e, he⟩ := hcm'_dvd_g
      exact ⟨norm11 e, by rw [← norm11_conj11 m', ← norm11_mul, ← he]⟩
    have hprod_m : norm11 g * norm11 m' = m * m := by
      rw [← norm11_mul, ← hm', norm11_natCast, sq]
    have hng_pos : 0 < norm11 g := Nat.pos_of_ne_zero (fun h0 => hg_ne (norm11_eq_zero.mp h0))
    have hng_le : norm11 g ≤ m := Nat.le_of_dvd (by omega) hng_dvd_m
    have hnm'_le : norm11 m' ≤ norm11 g := Nat.le_of_dvd hng_pos hnm'_dvd_ng
    have hng_eq : norm11 g = m := by nlinarith
    have hnw_eq : norm11 w = n := by
      have h1 : norm11 g * norm11 w = m * n := by rw [← norm11_mul, ← hw, hx.1]
      rw [hng_eq] at h1; nlinarith
    have hw_ne : w ≠ 0 := fun h0 => by rw [h0, norm11_eq_zero.mpr rfl] at hnw_eq; omega
    refine ⟨(canonPos g, canonPos w), ?_, ?_⟩
    · rw [Finset.mem_product, mem_S11Pos, mem_S11Pos]
      exact ⟨⟨by rw [norm11_canonPos, hng_eq], isPos11_canonPos hg_ne⟩,
        ⟨by rw [norm11_canonPos, hnw_eq], isPos11_canonPos hw_ne⟩⟩
    · have hx0 : x ≠ 0 := fun h0 => by rw [h0, norm11_eq_zero.mpr rfl] at hx; nlinarith
      have hpm : canonPos g * canonPos w = x ∨ canonPos g * canonPos w = -x := by
        rw [hw]; unfold canonPos; split_ifs <;> [left; right; right; left] <;> ring
      have hcp_eq := (canonPos_eq_iff (fun h0 => by
        rcases hpm with h | h <;> [exact hx0 (h0 ▸ h).symm; exact neg_ne_zero.mpr hx0 (h0 ▸ h).symm])).mpr hpm
      rw [hcp_eq]; simp [canonPos, hx.2]

private lemma chiNeg11_eq_legendreSym11 :
    ∀ r : Fin 11, chiNeg11 r.1 = @legendreSym 11 ⟨by decide⟩ (r.1 : ℤ) := by decide

private lemma chiNeg11_eq_legendreSym {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hp11 : p ≠ 11) :
    chiNeg11 p = legendreSym p (-11 : ℤ) := by
  have h11_prime : Fact (Nat.Prime 11) := ⟨by decide⟩
  have h11_2 : (11 : ℕ) ≠ 2 := by decide
  have hqr := legendreSym.quadratic_reciprocity hp2 h11_2 hp11
  simp only [Nat.cast_ofNat] at hqr
  have hneg1 : legendreSym p (-1 : ℤ) = (-1 : ℤ) ^ (p / 2) := by
    rw [legendreSym.at_neg_one hp2, ZMod.χ₄_nat_mod_four]
    have hp_odd : p % 2 = 1 := (Nat.Prime.eq_two_or_odd (Fact.out : p.Prime)).resolve_left hp2
    have h4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
    rcases h4 with h | h
    · rw [h]
      have hev : Even (p / 2) := ⟨p / 4, by omega⟩
      rw [hev.neg_one_pow]; decide
    · rw [h]
      have hodd : Odd (p / 2) := ⟨p / 4, by omega⟩
      rw [hodd.neg_one_pow]; decide
  have hmul : legendreSym p (-11 : ℤ) = legendreSym p (-1) * legendreSym p 11 := by
    rw [show (-11 : ℤ) = (-1) * (11 : ℤ) by norm_num, legendreSym.mul]
  have hpow5 : (-1 : ℤ) ^ ((p / 2) * (11 / 2)) = (-1 : ℤ) ^ (p / 2) := by
    rw [show 11 / 2 = 5 by norm_num, mul_comm, pow_mul, show (-1 : ℤ) ^ 5 = -1 by norm_num]
  have hp11_sq : legendreSym p (11 : ℤ) * legendreSym p (11 : ℤ) = 1 := by
    have hne : ((11 : ℤ) : ZMod p) ≠ 0 := by
      intro h0
      have hd : (p : ℤ) ∣ 11 := (ZMod.intCast_zmod_eq_zero_iff_dvd 11 p).mp h0
      have hd' : p ∣ 11 := by exact_mod_cast hd
      rcases (Nat.dvd_prime (by decide : Nat.Prime 11)).mp hd' with h1 | h11
      · exact (Fact.out : p.Prime).ne_one h1
      · exact hp11 h11
    rcases legendreSym.eq_one_or_neg_one p hne with h | h <;> rw [h] <;> norm_num
  have hleg11 : legendreSym p (-11 : ℤ) = legendreSym 11 (p : ℤ) := by
    rw [hmul, hneg1]
    have h1 : legendreSym 11 (p : ℤ) * (legendreSym p (11 : ℤ) * legendreSym p (11 : ℤ)) =
        (-1 : ℤ) ^ (p / 2) * legendreSym p (11 : ℤ) := by
      rw [← mul_assoc, hqr, hpow5]
    rw [hp11_sq, mul_one] at h1
    exact h1.symm
  rw [hleg11, legendreSym.mod 11 (p : ℤ)]
  rw [← chiNeg11_mod p]
  have hrem : (p : ℤ) % ((11 : ℕ) : ℤ) = ((p % 11 : ℕ) : ℤ) := by omega
  rw [hrem]
  exact chiNeg11_eq_legendreSym11 ⟨p % 11, Nat.mod_lt p (by decide)⟩

private lemma S11Pos_card_prime_pow {p : ℕ} (hp : p.Prime) (k : ℕ) :
    ((S11Pos (p ^ k)).card : ℤ) = ∑ j ∈ Finset.range (k + 1), chiNeg11 (p ^ j) := by
  have : Fact p.Prime := ⟨hp⟩
  -- Helper for inert primes (no element of norm p)
  have hinert : (∀ x : Z11, norm11 x ≠ p) →
      (S11Pos (p ^ k)).card = if Even k then 1 else 0 := by
    intro hno
    have hp_irr : ∀ g : Z11, g ∣ (p : Z11) → norm11 g = 1 ∨ norm11 g = norm11 (p : Z11) := by
      intro g ⟨c, hc⟩
      have hmul : norm11 g * norm11 c = p * p := by
        rw [← norm11_mul, ← hc, norm11_natCast, sq]
      have hd : norm11 g ∣ p ^ 2 := ⟨norm11 c, by linarith [sq p]⟩
      rw [Nat.dvd_prime_pow hp] at hd
      obtain ⟨j, hj2, hgj⟩ := hd
      interval_cases j
      · left; exact hgj
      · exfalso; exact hno g (by simpa using hgj)
      · right; rw [hgj, norm11_natCast]
    have hp_gt1 : 1 < norm11 (p : Z11) := by
      rw [norm11_natCast]; nlinarith [hp.two_le]
    induction k using Nat.strong_induction_on with
    | h m ih =>
      match m with
      | 0 =>
        have h1 : S11Pos 1 = {1} := by
          ext x; simp only [mem_S11Pos, Finset.mem_singleton]
          constructor
          · rintro ⟨hn, hpos⟩
            rcases norm11_eq_one.mp hn with rfl | rfl
            · rfl
            · exfalso; unfold isPos11 at hpos; simp at hpos
          · rintro rfl; exact ⟨by decide, Or.inl (by norm_num)⟩
        rw [pow_zero, h1]; simp
      | 1 =>
        have h0 : S11Pos p = ∅ := by
          ext x; simp only [mem_S11Pos, Finset.notMem_empty, iff_false, not_and]
          intro hn; exact absurd hn (hno x)
        rw [pow_one, h0]; simp
      | m + 2 =>
        have hbij : (S11Pos (p ^ (m + 2))).card = (S11Pos (p ^ m)).card := by
          symm
          refine Finset.card_bij (fun x _ => (p : Z11) * x) ?_ ?_ ?_
          · intro x hx
            rw [mem_S11Pos] at hx ⊢
            refine ⟨by rw [norm11_mul, norm11_natCast, hx.1, pow_add]; ring, ?_⟩
            unfold isPos11 at hx ⊢
            have hp0 : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp.pos
            rcases hx.2 with ha | ⟨ha, hb⟩
            · left; simp [Z11.natCast_eq]; nlinarith
            · right; simp [Z11.natCast_eq, ha]; nlinarith
          · intro x1 _ x2 _ heq
            have hp_ne : (p : Z11) ≠ 0 := fun h0 => by
              have := congrArg Z11.a h0; simp [Z11.natCast_eq] at this; exact hp.ne_zero this
            exact z11_mul_left_cancel hp_ne heq
          · intro y hy
            rw [mem_S11Pos] at hy
            have hdvd_prod : (p : Z11) ∣ y * conj11 y := by
              rw [mul_conj11, hy.1]
              refine ⟨(p ^ (m + 1) : ℕ), ?_⟩
              push_cast; rw [pow_succ']
            have hp_dvd : (p : Z11) ∣ y := by
              rcases z11_prime_of_irreducible hp_gt1 hp_irr hdvd_prod with h1 | h2
              · exact h1
              · rw [← conj11_dvd_iff, conj11_conj11, conj11_natCast] at h2; exact h2
            obtain ⟨x, rfl⟩ := hp_dvd
            have hnx : norm11 x = p ^ m := by
              have h1 := hy.1
              rw [norm11_mul, norm11_natCast, pow_add] at h1
              have hp2 : 0 < p ^ 2 := by positivity [hp.pos]
              nlinarith
            have hxpos : isPos11 x := by
              have hpos := hy.2
              unfold isPos11 at hpos ⊢
              have hp0 : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp.pos
              simp only [Z11.mul_a, Z11.mul_b, Z11.natCast_eq, zero_mul] at hpos
              rcases hpos with ha | ⟨ha, hb⟩
              · left; nlinarith
              · right; exact ⟨by nlinarith, by nlinarith⟩
            exact ⟨x, mem_S11Pos.mpr ⟨hnx, hxpos⟩, rfl⟩
        rw [hbij, ih m (by omega)]
        simp [Nat.even_add]
  -- Case split on p = 2, p = 11, chiNeg11 p = -1, chiNeg11 p = 1
  by_cases hp2 : p = 2
  · subst hp2
    have hno2 : ∀ x : Z11, norm11 x ≠ 2 := by
      intro x h2
      have hz : x.a ^ 2 + x.a * x.b + 3 * x.b ^ 2 = 2 := by rw [← norm11_coe, h2]; rfl
      have h4 : (2 * x.a + x.b) ^ 2 + 11 * x.b ^ 2 = 8 := by linear_combination 4 * hz
      have hb : x.b = 0 := by
        by_contra hne
        have : 1 ≤ x.b ^ 2 := by rcases lt_or_gt_of_ne hne with hlt | hgt <;> nlinarith
        nlinarith [sq_nonneg (2 * x.a + x.b)]
      rw [hb] at hz
      have ha2 : x.a ^ 2 = 2 := by linarith
      have hle1 : x.a ≤ 1 := by nlinarith [sq_nonneg (x.a - 2)]
      have hge1 : -1 ≤ x.a := by nlinarith [sq_nonneg (x.a + 2)]
      interval_cases x.a <;> norm_num at ha2
    rw [hinert hno2]
    clear hinert
    have hsum : ∑ j ∈ Finset.range (k + 1), chiNeg11 (2 ^ j) = if Even k then 1 else 0 := by
      induction k with
      | zero => decide
      | succ k ih =>
        rw [Finset.sum_range_succ, ih]
        have hpow : chiNeg11 (2 ^ (k + 1)) = (-1 : ℤ) ^ (k + 1) := by
          clear ih
          induction (k + 1) with
          | zero => decide
          | succ r ihr => rw [pow_succ, chiNeg11_mul, ihr, show chiNeg11 2 = -1 by decide, pow_succ]
        rw [hpow]
        by_cases he : Even k
        · have hne : ¬ Even (k + 1) := by rw [Nat.even_add_one]; exact not_not.mpr he
          simp [he, hne, pow_succ, he.neg_one_pow]
        · have he' : Even (k + 1) := by rwa [Nat.even_add_one]
          have hodd : Odd k := Nat.not_even_iff_odd.mp he
          simp [he, he', pow_succ, hodd.neg_one_pow]
    rw [hsum]; split_ifs <;> rfl
  · by_cases hp11 : p = 11
    · subst hp11
      let pi11 : Z11 := ⟨-1, 2⟩
      have hπ_norm : norm11 pi11 = 11 := by decide
      have hπ_conj : conj11 pi11 = -pi11 := by apply Z11.ext <;> decide
      have hπ_sq : pi11 * pi11 = -(11 : Z11) := by apply Z11.ext <;> decide
      have hπ_irr : ∀ g : Z11, g ∣ pi11 → norm11 g = 1 ∨ norm11 g = norm11 pi11 := by
        intro g ⟨c, hc⟩
        have hmul : norm11 g * norm11 c = 11 := by rw [← norm11_mul, ← hc, hπ_norm]
        have hd : norm11 g ∣ 11 := ⟨norm11 c, hmul.symm⟩
        rcases (Nat.dvd_prime (by decide : Nat.Prime 11)).mp hd with h1 | h11
        · exact Or.inl h1
        · exact Or.inr (h11.trans hπ_norm.symm)
      have hcard11 : ∀ m : ℕ, (S11Pos (11 ^ m)).card = 1 := by
        intro m
        induction m with
        | zero =>
          have h1 : S11Pos 1 = {1} := by
            ext x; simp only [mem_S11Pos, Finset.mem_singleton]
            constructor
            · rintro ⟨hn, hpos⟩
              rcases norm11_eq_one.mp hn with rfl | rfl
              · rfl
              · exfalso; unfold isPos11 at hpos; simp at hpos
            · rintro rfl; exact ⟨by decide, Or.inl (by norm_num)⟩
          rw [pow_zero, h1]; simp
        | succ m ih =>
          trans (S11Pos (11 ^ m)).card
          swap; exact ih
          symm
          refine Finset.card_bij (fun x _ => canonPos (pi11 * x)) ?_ ?_ ?_
          · intro x hx
            rw [mem_S11Pos] at hx ⊢
            have hnm : norm11 (pi11 * x) = 11 ^ (m + 1) := by
              rw [norm11_mul, hπ_norm, hx.1, pow_succ']
            have hne0 : pi11 * x ≠ 0 := fun h0 => by
              rw [h0, norm11_eq_zero.mpr rfl] at hnm
              exact pow_ne_zero (m + 1) (by decide) hnm.symm
            exact ⟨by rw [norm11_canonPos, hnm], isPos11_canonPos hne0⟩
          · intro x1 hx1 x2 hx2 heq
            rw [mem_S11Pos] at hx1 hx2
            have hne0 : pi11 * x1 ≠ 0 := fun h0 => by
              have h := congrArg norm11 h0
              rw [norm11_mul, hπ_norm, hx1.1, norm11_eq_zero.mpr rfl] at h
              exact mul_ne_zero (by decide : 11 ≠ 0) (pow_ne_zero m (by decide : 11 ≠ 0)) h
            have hπ_ne : pi11 ≠ 0 := by intro h0; have := congrArg Z11.b h0; simp [pi11] at this
            have hpm := (canonPos_eq_iff hne0).mp heq
            have hx_pm : x1 = x2 ∨ x1 = -x2 := by
              rcases hpm with h | h
              · exact Or.inl (z11_mul_left_cancel hπ_ne h)
              · exact Or.inr (z11_mul_left_cancel hπ_ne (by linear_combination h))
            exact eq_of_isPos11_of_eq_or_neg hx1.2 hx2.2 hx_pm
          · intro y hy
            rw [mem_S11Pos] at hy
            have hdvd : pi11 ∣ y * conj11 y := by
              rw [mul_conj11, hy.1]
              refine ⟨-(pi11 * (11 ^ m : ℕ)), ?_⟩
              have h1 : ((11 ^ (m + 1) : ℕ) : Z11) = (11 : Z11) * ((11 ^ m : ℕ) : Z11) := by
                rw [pow_succ', Nat.cast_mul]; norm_num
              rw [h1]; linear_combination ((11 ^ m : ℕ) : Z11) * hπ_sq
            have hπ_dvd : pi11 ∣ y := by
              rcases z11_prime_of_irreducible (by omega : 1 < norm11 pi11) hπ_irr hdvd with h1 | h2
              · exact h1
              · rw [← conj11_dvd_iff, conj11_conj11, hπ_conj] at h2
                exact neg_dvd.mp h2
            obtain ⟨x, rfl⟩ := hπ_dvd
            have hnx : norm11 x = 11 ^ m := by
              have h1 := hy.1; rw [norm11_mul, hπ_norm, pow_succ'] at h1; omega
            have hx0 : x ≠ 0 := fun h0 => by
              rw [h0, norm11_eq_zero.mpr rfl] at hnx
              exact pow_ne_zero m (by decide) hnx.symm
            refine ⟨canonPos x, mem_S11Pos.mpr ⟨by rw [norm11_canonPos, hnx], isPos11_canonPos hx0⟩, ?_⟩
            have hpm : pi11 * canonPos x = pi11 * x ∨ pi11 * canonPos x = -(pi11 * x) := by
              unfold canonPos; split_ifs <;> [left; right] <;> ring
            have hne0 : pi11 * canonPos x ≠ 0 := fun h0 => by
              have := congrArg norm11 h0
              rw [norm11_mul, hπ_norm, norm11_canonPos, hnx, norm11_eq_zero.mpr rfl] at this
              exact mul_ne_zero (by decide : 11 ≠ 0) (pow_ne_zero m (by decide : 11 ≠ 0)) this
            rw [(canonPos_eq_iff hne0).mpr hpm]
            simp [canonPos, hy.2]
      rw [hcard11 k]
      have hsum : ∑ j ∈ Finset.range (k + 1), chiNeg11 (11 ^ j) = 1 := by
        rw [Finset.sum_eq_single 0]
        · decide
        · intro j _ hj0
          have h11 : (11 ^ j) % 11 = 0 := Nat.mod_eq_zero_of_dvd (dvd_pow_self 11 hj0)
          simp [chiNeg11, h11]
        · intro h; exact absurd (Finset.mem_range.mpr (Nat.succ_pos k)) h
      rw [hsum]; rfl
    · -- Odd prime p ≠ 11: compare chiNeg11 p with legendreSym p (-11)
      have hleg := chiNeg11_eq_legendreSym hp2 hp11
      have hnot11 : ¬ (p ∣ 11) := fun hd => by
        rcases (Nat.dvd_prime (by decide : Nat.Prime 11)).mp hd with h1 | h11
        · exact hp.ne_one h1
        · exact hp11 h11
      have hne0_mod : ((-11 : ℤ) : ZMod p) ≠ 0 := by
        intro h0
        have hd : (p : ℤ) ∣ (-11 : ℤ) := (ZMod.intCast_zmod_eq_zero_iff_dvd (-11) p).mp h0
        have hd' : p ∣ 11 := by
          have : (p : ℤ) ∣ (11 : ℤ) := dvd_neg.mp hd
          exact_mod_cast this
        exact hnot11 hd'
      have hchi_pm : chiNeg11 p = 1 ∨ chiNeg11 p = -1 := by
        have h0 : p % 11 ≠ 0 := fun h0 => by
          have hd : 11 ∣ p := Nat.dvd_of_mod_eq_zero h0
          rcases (Nat.dvd_prime hp).mp hd with h1 | h11
          · omega
          · exact hp11 h11.symm
        simp only [chiNeg11, h0, ↓reduceIte]; split_ifs <;> [left; right] <;> rfl
      rcases hchi_pm with hsplit | hnsplit
      · -- Split prime: chiNeg11 p = 1, so -11 is a square mod p
        have hsq_mod : IsSquare ((-11 : ℤ) : ZMod p) :=
          (legendreSym.eq_one_iff p hne0_mod).mp (hleg.symm.trans hsplit)
        obtain ⟨s, hs⟩ := hsq_mod
        -- Find t : ℤ with p ∣ t^2 + t + 3
        have hp_odd : p % 2 = 1 := (Nat.Prime.eq_two_or_odd hp).resolve_left hp2
        have h2ne : (2 : ZMod p) ≠ 0 := by
          intro h0; have : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h0
          have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) this
          have hge := hp.two_le; omega
        let tZ : ZMod p := (s - 1) * (2 : ZMod p)⁻¹
        have htZ : tZ ^ 2 + tZ + 3 = 0 := by
          have h4 : (2 * tZ + 1) ^ 2 = -11 := by
            have h1 : 2 * tZ + 1 = s := by
              simp only [tZ]; rw [mul_comm (s - 1), ← mul_assoc, mul_inv_cancel₀ h2ne]; ring
            rw [h1, sq, ← hs]; push_cast; rfl
          have h4' : (4 : ZMod p) * (tZ ^ 2 + tZ + 3) = 0 := by linear_combination h4
          have h4ne : (4 : ZMod p) ≠ 0 := by
            have : (4 : ZMod p) = 2 * 2 := by norm_num
            rw [this]; exact mul_ne_zero h2ne h2ne
          exact (mul_eq_zero.mp h4').resolve_left h4ne
        let t : ℤ := (ZMod.val tZ : ℤ)
        have ht_dvd : (p : ℤ) ∣ t ^ 2 + t + 3 := by
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
          simpa [t, ZMod.natCast_zmod_val] using htZ
        obtain ⟨piP, u, v, hπt, hπp, hπcomb⟩ := z11_bezout ⟨t, 1⟩ (p : Z11)
        have hπ_norm : norm11 piP = p := by
          obtain ⟨c, hc⟩ := hπp
          have hd : norm11 piP ∣ p ^ 2 := ⟨norm11 c, by rw [← norm11_mul, ← hc, norm11_natCast]⟩
          rw [Nat.dvd_prime_pow hp] at hd
          obtain ⟨j, hj2, hnj⟩ := hd
          interval_cases j
          · exfalso
            have hcop_tp : ∀ g : Z11, g ∣ (p : Z11) → g ∣ ⟨t, 1⟩ → norm11 g = 1 := by
              intro g hgp hgt
              have hgd : g ∣ piP := by
                rw [hπcomb]; exact dvd_add (dvd_mul_of_dvd_right hgt u) (dvd_mul_of_dvd_right hgp v)
              obtain ⟨e, he⟩ := hgd
              have h1 : norm11 g * norm11 e = 1 := by rw [← norm11_mul, ← he, hnj]; rfl
              exact Nat.eq_one_of_mul_eq_one_right h1
            have hp_dvd_prod : (p : Z11) ∣ ⟨t, 1⟩ * conj11 ⟨t, 1⟩ := by
              rw [mul_conj11]
              obtain ⟨q, hq⟩ := ht_dvd
              have hnq : (norm11 ⟨t, 1⟩ : ℤ) = (p : ℤ) * q := by
                rw [norm11_coe]; simpa using hq
              refine ⟨(q : Z11), ?_⟩
              apply Z11.ext
              · simp [Z11.natCast_eq, Z11.intCast_eq, hnq]
              · simp [Z11.natCast_eq, Z11.intCast_eq]
            have hp_dvd_c : (p : Z11) ∣ conj11 ⟨t, 1⟩ := z11_dvd_of_coprime hcop_tp hp_dvd_prod
            obtain ⟨d, hd⟩ := hp_dvd_c
            have hb := congrArg Z11.b hd
            simp [conj11, Z11.natCast_eq] at hb
            have hpd1 : (p : ℤ) ∣ 1 := ⟨-d.b, by linarith⟩
            have : p ∣ 1 := by exact_mod_cast hpd1
            exact hp.ne_one (Nat.dvd_one.mp this)
          · simpa using hnj
          · exfalso
            have hc1 : norm11 c = 1 := by
              have h1 : norm11 piP * norm11 c = p ^ 2 := by rw [← norm11_mul, ← hc, norm11_natCast]
              rw [hnj] at h1
              have hp2pos : 0 < p ^ 2 := by positivity [hp.pos]
              nlinarith
            have hp_dvd_t : (p : Z11) ∣ ⟨t, 1⟩ := by
              obtain ⟨d, hd⟩ := hπt
              rcases norm11_eq_one.mp hc1 with rfl | rfl
              · exact ⟨d, by rw [hd, hc, mul_one]⟩
              · exact ⟨-d, by rw [hd, hc]; ring⟩
            obtain ⟨d, hd⟩ := hp_dvd_t
            have hb := congrArg Z11.b hd
            simp [Z11.natCast_eq] at hb
            have hpd1 : (p : ℤ) ∣ 1 := ⟨d.b, by linarith⟩
            have : p ∣ 1 := by exact_mod_cast hpd1
            exact hp.ne_one (Nat.dvd_one.mp this)
        have hπ_irr : ∀ g : Z11, g ∣ piP → norm11 g = 1 ∨ norm11 g = norm11 piP := by
          intro g ⟨c, hc⟩
          have hd : norm11 g ∣ p := ⟨norm11 c, by rw [← norm11_mul, ← hc, hπ_norm]⟩
          rcases (Nat.dvd_prime hp).mp hd with h1 | hp'
          · exact Or.inl h1
          · exact Or.inr (hp'.trans hπ_norm.symm)
        have hπ_cop_cπ : ∀ g : Z11, g ∣ piP → g ∣ conj11 piP → norm11 g = 1 := by
          intro g hgp hgcp
          rcases hπ_irr g hgp with h1 | hpeq
          · exact h1
          · exfalso
            obtain ⟨c1, hc1⟩ := hgp
            obtain ⟨c2, hc2⟩ := hgcp
            have hnc1 : norm11 c1 = 1 := by
              have := congrArg norm11 hc1; rw [norm11_mul, hpeq, hπ_norm] at this; have := hp.pos; nlinarith
            have hnc2 : norm11 c2 = 1 := by
              have := congrArg norm11 hc2; rw [norm11_mul, norm11_conj11, hpeq, hπ_norm] at this; have := hp.pos; nlinarith
            have hpm : conj11 piP = piP ∨ conj11 piP = -piP := by
              rcases norm11_eq_one.mp hnc1 with rfl | rfl <;>
              rcases norm11_eq_one.mp hnc2 with rfl | rfl
              · left; rw [hc2, hc1]
              · right; rw [hc2, hc1]; ring
              · right; rw [hc2, hc1]; ring
              · left; rw [hc2, hc1]
            rcases hpm with h | h
            · have hb := congrArg Z11.b h; simp [conj11] at hb
              have hb0 : piP.b = 0 := by omega
              have hsq : norm11 piP = piP.a.natAbs ^ 2 := by
                have hz : (norm11 piP : ℤ) = piP.a ^ 2 := by rw [norm11_coe, hb0]; ring
                have hz2 : (piP.a ^ 2 : ℤ) = ((piP.a.natAbs ^ 2 : ℕ) : ℤ) := by simp [sq]
                exact_mod_cast hz.trans hz2
              rw [hπ_norm] at hsq
              exact hp.not_isSquare ⟨piP.a.natAbs, by rw [← sq]; exact hsq⟩
            · have ha := congrArg Z11.a h; simp [conj11] at ha
              have h11 : 4 * (p : ℤ) = 11 * piP.b ^ 2 := by
                have hz : (p : ℤ) = piP.a ^ 2 + piP.a * piP.b + 3 * piP.b ^ 2 := by rw [← norm11_coe, hπ_norm]
                have h2ab : 2 * piP.a + piP.b = 0 := by linarith
                linear_combination 4 * hz + (2 * piP.a + piP.b) * h2ab
              have hd11 : (11 : ℤ) ∣ 4 * (p : ℤ) := ⟨piP.b ^ 2, h11⟩
              have hd11' : 11 ∣ 4 * p := by exact_mod_cast hd11
              have hd11p : 11 ∣ p := (Nat.Prime.dvd_mul (by decide : Nat.Prime 11)).mp hd11' |>.resolve_left (by decide)
              rcases (Nat.dvd_prime hp).mp hd11p with h1 | h11'
              · omega
              · exact hp11 h11'.symm
        have hp1 : ∀ m : ℕ, norm11 (piP ^ m) = p ^ m := fun m => by
          induction m with
          | zero => rw [pow_zero, pow_zero]; decide
          | succ r ihr => rw [pow_succ, norm11_mul, ihr, hπ_norm, pow_succ]
        have hp2' : ∀ m : ℕ, norm11 (conj11 piP ^ m) = p ^ m := fun m => by
          induction m with
          | zero => rw [pow_zero, pow_zero]; decide
          | succ r ihr => rw [pow_succ, norm11_mul, ihr, norm11_conj11, hπ_norm, pow_succ]
        have hcard_pk : (S11Pos (p ^ k)).card = k + 1 := by
          rw [← Finset.card_range (k + 1)]
          symm
          refine Finset.card_bij (fun j _ => canonPos (piP ^ j * conj11 piP ^ (k - j))) ?_ ?_ ?_
          · intro j hj
            have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
            rw [mem_S11Pos]
            have hnm : norm11 (piP ^ j * conj11 piP ^ (k - j)) = p ^ k := by
              rw [norm11_mul, hp1, hp2', ← pow_add, Nat.add_sub_cancel' hjk]
            have hne0 : piP ^ j * conj11 piP ^ (k - j) ≠ 0 := fun h0 => by
              rw [h0, norm11_eq_zero.mpr rfl] at hnm; exact pow_ne_zero k hp.ne_zero hnm.symm
            exact ⟨by rw [norm11_canonPos, hnm], isPos11_canonPos hne0⟩
          · intro j1 hj1 j2 hj2 heq
            have h1 : j1 ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj1)
            have h2 : j2 ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj2)
            have hne0 : piP ^ j1 * conj11 piP ^ (k - j1) ≠ 0 := by
              intro h0
              have := congrArg norm11 h0
              rw [norm11_eq_zero.mpr rfl] at this
              rw [norm11_mul, hp1, hp2', ← pow_add, Nat.add_sub_cancel' h1] at this
              exact pow_ne_zero k hp.ne_zero this
            have hpm := (canonPos_eq_iff hne0).mp heq
            by_contra hne
            have hpow_dvd : ∀ m : ℕ, piP ∣ conj11 piP ^ m → False := by
              intro m hm
              induction m with
              | zero =>
                rw [pow_zero] at hm
                obtain ⟨c, hc⟩ := hm
                have hpc : norm11 piP * norm11 c = 1 := by rw [← norm11_mul, ← hc]; decide
                rw [hπ_norm] at hpc
                exact hp.ne_one (Nat.eq_one_of_mul_eq_one_right hpc)
              | succ r ihr =>
                rw [pow_succ] at hm
                rcases z11_prime_of_irreducible (by rw [hπ_norm]; exact hp.one_lt) hπ_irr hm with hA | hB
                · exact ihr hA
                · have := hπ_cop_cπ piP dvd_rfl hB; rw [hπ_norm] at this; exact hp.ne_one this
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · have hdvd : piP ∣ conj11 piP ^ (k - j1) := by
                have hpow : piP ^ j2 = piP ^ j1 * piP ^ (j2 - j1) := by
                  rw [← pow_add, Nat.add_sub_cancel' hlt.le]
                have hcancel : ∀ a b : Z11, piP ^ j1 * a = piP ^ j1 * b → a = b := by
                  intro a b hab
                  have hne_pow : piP ^ j1 ≠ 0 := by
                    intro h0; have := congrArg norm11 h0; rw [norm11_eq_zero.mpr rfl, hp1] at this
                    exact pow_ne_zero j1 hp.ne_zero this
                  exact z11_mul_left_cancel hne_pow hab
                have hpm' : conj11 piP ^ (k - j1) = piP ^ (j2 - j1) * conj11 piP ^ (k - j2) ∨
                    conj11 piP ^ (k - j1) = -(piP ^ (j2 - j1) * conj11 piP ^ (k - j2)) := by
                  rcases hpm with h | h
                  · left; exact hcancel _ _ (by rw [h, hpow, mul_assoc])
                  · right; exact hcancel _ _ (by rw [h, hpow]; ring)
                have hpos_d : 1 ≤ j2 - j1 := by omega
                rcases hpm' with h | h
                · exact ⟨piP ^ (j2 - j1 - 1) * conj11 piP ^ (k - j2), by
                    rw [h, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel hpos_d]⟩
                · exact ⟨-(piP ^ (j2 - j1 - 1) * conj11 piP ^ (k - j2)), by
                    rw [h]; have : piP ^ (j2 - j1) = piP * piP ^ (j2 - j1 - 1) := by
                      rw [← pow_succ', Nat.sub_add_cancel hpos_d]
                    rw [this]; ring⟩
              exact hpow_dvd (k - j1) hdvd
            · have hdvd : piP ∣ conj11 piP ^ (k - j2) := by
                have hpow : piP ^ j1 = piP ^ j2 * piP ^ (j1 - j2) := by
                  rw [← pow_add, Nat.add_sub_cancel' hgt.le]
                have hcancel : ∀ a b : Z11, piP ^ j2 * a = piP ^ j2 * b → a = b := by
                  intro a b hab
                  have hne_pow : piP ^ j2 ≠ 0 := by
                    intro h0; have := congrArg norm11 h0; rw [norm11_eq_zero.mpr rfl, hp1] at this
                    exact pow_ne_zero j2 hp.ne_zero this
                  exact z11_mul_left_cancel hne_pow hab
                have hpm' : conj11 piP ^ (k - j2) = piP ^ (j1 - j2) * conj11 piP ^ (k - j1) ∨
                    conj11 piP ^ (k - j2) = -(piP ^ (j1 - j2) * conj11 piP ^ (k - j1)) := by
                  rcases hpm with h | h
                  · left; exact (hcancel _ _ (by rw [← h, hpow, mul_assoc])).symm
                  · right; exact (hcancel _ _ (by rw [hpow] at h; linear_combination -h)).symm
                have hpos_d : 1 ≤ j1 - j2 := by omega
                rcases hpm' with h | h
                · exact ⟨piP ^ (j1 - j2 - 1) * conj11 piP ^ (k - j1), by
                    rw [h, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel hpos_d]⟩
                · exact ⟨-(piP ^ (j1 - j2 - 1) * conj11 piP ^ (k - j1)), by
                    rw [h]; have : piP ^ (j1 - j2) = piP * piP ^ (j1 - j2 - 1) := by
                      rw [← pow_succ', Nat.sub_add_cancel hpos_d]
                    rw [this]; ring⟩
              exact hpow_dvd (k - j2) hdvd
          · intro y hy
            rw [mem_S11Pos] at hy
            have hfac : ∀ m : ℕ, ∀ z : Z11, norm11 z = p ^ m →
                ∃ j ≤ m, z = piP ^ j * conj11 piP ^ (m - j) ∨ z = -(piP ^ j * conj11 piP ^ (m - j)) := by
              intro m
              induction m with
              | zero =>
                intro z hz
                rw [pow_zero] at hz
                refine ⟨0, le_rfl, ?_⟩
                simpa using norm11_eq_one.mp hz
              | succ m ihm =>
                intro z hz
                have hdvd_p : (p : Z11) ∣ z * conj11 z := by
                  rw [mul_conj11, hz]
                  refine ⟨(p ^ m : ℕ), ?_⟩; push_cast; rw [pow_succ']
                have hπ_dvd_prod : piP ∣ z * conj11 z :=
                  dvd_trans ⟨conj11 piP, by rw [mul_conj11, hπ_norm]⟩ hdvd_p
                rcases z11_prime_of_irreducible (by rw [hπ_norm]; exact hp.one_lt) hπ_irr hπ_dvd_prod with h1 | h2
                · obtain ⟨w, rfl⟩ := h1
                  have hnw : norm11 w = p ^ m := by
                    rw [norm11_mul, hπ_norm, pow_succ'] at hz; exact Nat.eq_of_mul_eq_mul_left hp.pos hz
                  obtain ⟨j, hjm, hpm⟩ := ihm w hnw
                  refine ⟨j + 1, by omega, ?_⟩
                  have hsub : m + 1 - (j + 1) = m - j := by omega
                  rw [hsub, pow_succ']
                  rcases hpm with h | h
                  · left; rw [h, mul_assoc]
                  · right; rw [h]; ring
                · rw [← conj11_dvd_iff, conj11_conj11] at h2
                  obtain ⟨w, rfl⟩ := h2
                  have hnw : norm11 w = p ^ m := by
                    rw [norm11_mul, norm11_conj11, hπ_norm, pow_succ'] at hz
                    exact Nat.eq_of_mul_eq_mul_left hp.pos hz
                  obtain ⟨j, hjm, hpm⟩ := ihm w hnw
                  refine ⟨j, by omega, ?_⟩
                  have hsub : m + 1 - j = (m - j) + 1 := by omega
                  rw [hsub, pow_succ']
                  rcases hpm with h | h
                  · left; rw [h]; ring
                  · right; rw [h]; ring
            obtain ⟨j, hjk, hpm⟩ := hfac k y hy.1
            refine ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_le hjk), ?_⟩
            have hy0 : y ≠ 0 := fun h0 => by
              rw [h0, norm11_eq_zero.mpr rfl] at hy; exact pow_ne_zero k hp.ne_zero hy.1.symm
            have hpm_symm : piP ^ j * conj11 piP ^ (k - j) = y ∨ piP ^ j * conj11 piP ^ (k - j) = -y := by
              rcases hpm with h | h
              · exact Or.inl h.symm
              · exact Or.inr (by linear_combination h)
            have hne0 : piP ^ j * conj11 piP ^ (k - j) ≠ 0 := fun h0 => by
              rcases hpm_symm with h | h <;> [exact hy0 (h0 ▸ h).symm; exact neg_ne_zero.mpr hy0 (h0 ▸ h).symm]
            rw [(canonPos_eq_iff hne0).mpr hpm_symm]
            simp [canonPos, hy.2]
        rw [hcard_pk]
        have hsum : ∑ j ∈ Finset.range (k + 1), chiNeg11 (p ^ j) = ((k + 1 : ℕ) : ℤ) := by
          have h1 : ∀ j : ℕ, chiNeg11 (p ^ j) = 1 := by
            intro j
            induction j with
            | zero => simp [chiNeg11]
            | succ r ihr => rw [pow_succ, chiNeg11_mul, ihr, hsplit, mul_one]
          rw [Finset.sum_congr rfl (fun j _ => h1 j), Finset.sum_const, Finset.card_range,
            nsmul_eq_mul, mul_one]
        exact hsum.symm
      · -- Inert odd prime p ≠ 11: chiNeg11 p = -1, so -11 is NOT a square mod p
        have hnsq : ¬ IsSquare ((-11 : ℤ) : ZMod p) :=
          (legendreSym.eq_neg_one_iff p).mp (hleg.symm.trans hnsplit)
        have hno : ∀ x : Z11, norm11 x ≠ p := by
          intro x hnp
          have h4 : (2 * x.a + x.b) ^ 2 + 11 * x.b ^ 2 = 4 * (p : ℤ) := by
            have hz : x.a ^ 2 + x.a * x.b + 3 * x.b ^ 2 = (p : ℤ) := by rw [← norm11_coe, hnp]
            linear_combination 4 * hz
          have hmod : ((2 * x.a + x.b : ℤ) : ZMod p) ^ 2 = ((-11 : ℤ) : ZMod p) * ((x.b : ℤ) : ZMod p) ^ 2 := by
            have hc := congrArg (Int.cast : ℤ → ZMod p) h4
            push_cast at hc ⊢
            rw [ZMod.natCast_self] at hc
            linear_combination hc
          by_cases hb0 : ((x.b : ℤ) : ZMod p) = 0
          · rw [hb0, zero_pow (by norm_num), mul_zero] at hmod
            have ha0 : ((2 * x.a + x.b : ℤ) : ZMod p) = 0 := eq_zero_of_pow_eq_zero hmod
            have hpb : (p : ℤ) ∣ x.b := (ZMod.intCast_zmod_eq_zero_iff_dvd x.b p).mp hb0
            have hp2ab : (p : ℤ) ∣ 2 * x.a + x.b := (ZMod.intCast_zmod_eq_zero_iff_dvd (2 * x.a + x.b) p).mp ha0
            have h2a : (p : ℤ) ∣ 2 * x.a := by
              obtain ⟨k1, hk1⟩ := hpb; obtain ⟨k2, hk2⟩ := hp2ab
              exact ⟨k2 - k1, by linarith⟩
            have hp_cop2 : IsCoprime (p : ℤ) 2 := by
              have : Nat.Coprime p 2 := (Nat.Prime.coprime_iff_not_dvd hp).mpr (fun hd => hp2 (le_antisymm (Nat.le_of_dvd (by norm_num) hd) hp.two_le))
              exact_mod_cast this.isCoprime
            have hpa : (p : ℤ) ∣ x.a := hp_cop2.dvd_of_dvd_mul_left h2a
            obtain ⟨qa, hqa⟩ := hpa; obtain ⟨qb, hqb⟩ := hpb
            have hp2_dvd : (p : ℤ) ^ 2 ∣ (p : ℤ) := by
              refine ⟨qa ^ 2 + qa * qb + 3 * qb ^ 2, ?_⟩
              have hz : (p : ℤ) = x.a ^ 2 + x.a * x.b + 3 * x.b ^ 2 := by rw [← norm11_coe, hnp]
              conv_lhs => rw [hz]
              rw [hqa, hqb]; ring
            have : p ^ 2 ≤ p := Nat.le_of_dvd hp.pos (by exact_mod_cast hp2_dvd)
            nlinarith [hp.two_le]
          · exact hnsq ⟨((2 * x.a + x.b : ℤ) : ZMod p) * ((x.b : ℤ) : ZMod p)⁻¹, by
              rw [← sq, mul_pow, inv_pow, hmod]; field_simp [hb0]⟩
        rw [hinert hno]
        clear hinert
        have hsum : ∑ j ∈ Finset.range (k + 1), chiNeg11 (p ^ j) = if Even k then 1 else 0 := by
          induction k with
          | zero => simp [chiNeg11]
          | succ k ih =>
            rw [Finset.sum_range_succ, ih]
            have hpow : chiNeg11 (p ^ (k + 1)) = (-1 : ℤ) ^ (k + 1) := by
              clear ih
              induction (k + 1) with
              | zero => simp [chiNeg11]
              | succ r ihr => rw [pow_succ, chiNeg11_mul, ihr, hnsplit, pow_succ]
            rw [hpow]
            by_cases he : Even k
            · have hne : ¬ Even (k + 1) := by rw [Nat.even_add_one]; exact not_not.mpr he
              simp [he, hne, pow_succ, he.neg_one_pow]
            · have he' : Even (k + 1) := by rwa [Nat.even_add_one]
              have hodd : Odd k := Nat.not_even_iff_odd.mp he
              simp [he, he', pow_succ, hodd.neg_one_pow]
        rw [hsum]; split_ifs <;> rfl

private lemma S11Pos_card_eq (n : ℕ) (hn : 1 ≤ n) :
    ((S11Pos n).card : ℤ) = ∑ d ∈ n.divisors, chiNeg11 d := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn1 : n = 1
    · subst hn1
      have h1 : S11Pos 1 = {1} := by
        ext x; simp only [mem_S11Pos, Finset.mem_singleton]
        constructor
        · rintro ⟨h, hpos⟩
          rcases norm11_eq_one.mp h with rfl | rfl
          · rfl
          · exfalso; unfold isPos11 at hpos; simp at hpos
        · rintro rfl; exact ⟨by decide, Or.inl (by norm_num)⟩
      rw [h1]; decide
    · set p := n.minFac
      have hp : p.Prime := Nat.minFac_prime hn1
      set k := n.factorization p
      have hk : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp
        ((Nat.support_factorization n).symm ▸ Nat.mem_primeFactors.mpr ⟨hp, Nat.minFac_dvd n, by omega⟩))
      set m := n / p ^ k
      have hpk_dvd : p ^ k ∣ n := Nat.ordProj_dvd n p
      have hn_eq : n = p ^ k * m := (Nat.mul_div_cancel' hpk_dvd).symm
      have hm_pos : 1 ≤ m := Nat.div_pos (Nat.le_of_dvd (by omega) hpk_dvd) (pow_pos hp.pos k)
      have hpk_pos : 1 ≤ p ^ k := Nat.one_le_pow k p hp.pos
      have hcop : Nat.Coprime (p ^ k) m := by
        have hp_not_dvd_m : ¬ (p ∣ m) := by
          intro hpm
          have h1 : p ^ (k + 1) ∣ n := by
            rw [hn_eq, pow_succ]; exact mul_dvd_mul_left (p ^ k) hpm
          have hle : k + 1 ≤ k := by
            have := (Nat.Prime.pow_dvd_iff_le_factorization hp (by omega : n ≠ 0)).mp h1
            exact this
          omega
        exact (hp.coprime_iff_not_dvd.mpr hp_not_dvd_m).pow_left k
      have hm_lt : m < n := by
        have hpk_gt1 : 1 < p ^ k := one_lt_pow₀ hp.one_lt (by omega)
        calc m = 1 * m := (one_mul m).symm
          _ < p ^ k * m := Nat.mul_lt_mul_of_pos_right hpk_gt1 (by omega)
          _ = n := hn_eq.symm
      rw [hn_eq, S11Pos_card_mul hpk_pos hm_pos hcop, Nat.cast_mul,
        S11Pos_card_prime_pow hp k, ih m hm_lt hm_pos]
      -- Show (∑ j ∈ range (k+1), chiNeg11 (p^j)) * (∑ d ∈ m.divisors, chiNeg11 d) = ∑ d ∈ (p^k * m).divisors, chiNeg11 d
      rw [Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      rw [← Finset.sum_product']
      refine Finset.sum_bij (fun x _ => p ^ x.1 * x.2) ?_ ?_ ?_ ?_
      · intro ⟨j, d⟩ hx
        rw [Finset.mem_product, Finset.mem_range, Nat.mem_divisors] at hx
        rw [Nat.mem_divisors]
        exact ⟨mul_dvd_mul (Nat.pow_dvd_pow p (Nat.lt_succ_iff.mp hx.1)) hx.2.1,
          mul_ne_zero (pow_ne_zero k hp.ne_zero) (by omega)⟩
      · intro ⟨j1, d1⟩ hx1 ⟨j2, d2⟩ hx2 heq
        rw [Finset.mem_product, Finset.mem_range, Nat.mem_divisors] at hx1 hx2
        dsimp at heq
        have hp_ndvd_m : ¬ (p ∣ m) := fun hpm => by
          have : p ∣ Nat.gcd (p ^ k) m := Nat.dvd_gcd (dvd_pow_self p (by omega)) hpm
          rw [hcop.gcd_eq_one] at this; exact hp.ne_one (Nat.dvd_one.mp this)
        have hnd1 : ¬ (p ∣ d1) := fun h => hp_ndvd_m (dvd_trans h hx1.2.1)
        have hnd2 : ¬ (p ∣ d2) := fun h => hp_ndvd_m (dvd_trans h hx2.2.1)
        have hj : j1 = j2 := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have hsub : p ^ j2 = p ^ j1 * p ^ (j2 - j1) := by rw [← pow_add, Nat.add_sub_cancel' hlt.le]
            rw [hsub, mul_assoc] at heq
            have hd1_eq := Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos j1) heq
            exact hnd1 (hd1_eq ▸ dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) d2)
          · have hsub : p ^ j1 = p ^ j2 * p ^ (j1 - j2) := by rw [← pow_add, Nat.add_sub_cancel' hgt.le]
            rw [hsub, mul_assoc] at heq
            have hd2_eq := Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos j2) heq.symm
            exact hnd2 (hd2_eq ▸ dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) d1)
        subst hj
        exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos j1) heq)
      · intro d hd
        rw [Nat.mem_divisors] at hd
        have hd_ne : d ≠ 0 := fun h0 => by rw [h0, zero_dvd_iff] at hd; exact hd.2 hd.1
        set j := d.factorization p
        have hpj_dvd : p ^ j ∣ d := Nat.ordProj_dvd d p
        set d' := d / p ^ j
        have hd_eq : d = p ^ j * d' := (Nat.mul_div_cancel' hpj_dvd).symm
        have hj_le : j ≤ k := by
          have h1 : p ^ j ∣ p ^ k * m := dvd_trans hpj_dvd hd.1
          have hcop_pm : Nat.Coprime (p ^ j) m := by
            have hp_ndvd_m : ¬ (p ∣ m) := fun hpm => by
              have : p ∣ Nat.gcd (p ^ k) m := Nat.dvd_gcd (dvd_pow_self p (by omega)) hpm
              rw [hcop.gcd_eq_one] at this; exact hp.ne_one (Nat.dvd_one.mp this)
            exact (hp.coprime_iff_not_dvd.mpr hp_ndvd_m).pow_left j
          have h2 : p ^ j ∣ p ^ k := hcop_pm.dvd_of_dvd_mul_right h1
          exact (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp h2
        have hd'_dvd_m : d' ∣ m := by
          have h1 : d' ∣ p ^ k * m := dvd_trans ⟨p ^ j, by rw [hd_eq, mul_comm]⟩ hd.1
          have hp_ndvd_d' : ¬ (p ∣ d') := fun h => by
            have : p ^ (j + 1) ∣ d := by rw [hd_eq, pow_succ]; exact mul_dvd_mul_left (p ^ j) h
            have hle := (Nat.Prime.pow_dvd_iff_le_factorization hp hd_ne).mp this
            omega
          have hcop_pk_d' : Nat.Coprime d' (p ^ k) := (hp.coprime_iff_not_dvd.mpr hp_ndvd_d').symm.pow_right k
          exact hcop_pk_d'.dvd_of_dvd_mul_left h1
        refine ⟨(j, d'), Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hj_le),
          Nat.mem_divisors.mpr ⟨hd'_dvd_m, by omega⟩⟩, hd_eq.symm⟩
      · intro ⟨j, d⟩ _; dsimp; exact (chiNeg11_mul (p ^ j) d).symm

theorem S11_card_eq (n : ℕ) (hn : 1 ≤ n) :
    ((S11 n).card : ℤ) = 2 * ∑ d ∈ n.divisors, chiNeg11 d := by
  rw [S11_card_eq_two_mul_S11Pos hn, Nat.cast_mul, S11Pos_card_eq n hn]
  norm_num

/-! ### Section 5C: Epstein zeta evaluations `Z0`, `Zsub`, and `Ereal_diff_tau0_formula` -/

private lemma summable_inv_succ_sq : Summable (fun n : ℕ => ((n + 1 : ℝ) ^ 2)⁻¹) := by
  have h0 : Summable (fun n : ℕ => ((n : ℝ) ^ 2)⁻¹) :=
    Real.summable_nat_pow_inv.mpr (by norm_num)
  simpa [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr h0

private lemma tsum_inv_succ_sq : ∑' n : ℕ, ((n + 1 : ℝ) ^ 2)⁻¹ = π ^ 2 / 6 := by
  have h := hasSum_zeta_two
  have h0 : ∑' n : ℕ, ((n : ℝ) ^ 2)⁻¹ = π ^ 2 / 6 := by
    simpa [one_div] using h.tsum_eq
  rw [← h0]
  have hs : Summable (fun n : ℕ => ((n : ℝ) ^ 2)⁻¹) :=
    Real.summable_nat_pow_inv.mpr (by norm_num)
  rw [hs.tsum_eq_zero_add]
  simp [Nat.cast_add, Nat.cast_one]

private lemma summable_bounded_div_sq {f : ℕ → ℝ} (hf : ∀ n, |f n| ≤ 1) :
    Summable (fun n : ℕ => f (n + 1) / ((n + 1 : ℝ) ^ 2)) := by
  refine Summable.of_norm_bounded (g := fun n : ℕ => ((n + 1 : ℝ) ^ 2)⁻¹) summable_inv_succ_sq ?_
  intro n
  rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (sq_nonneg ((n : ℝ) + 1)), div_eq_mul_inv]
  exact mul_le_of_le_one_left (inv_nonneg.mpr (sq_nonneg _)) (hf (n + 1))

private lemma dirichlet_mul_tsum {g f : ℕ → ℝ} (hg : ∀ n, |g n| ≤ 1) (hf : ∀ n, |f n| ≤ 1) :
    Summable (fun n : ℕ => (∑ d ∈ n.divisors, g (n / d) * f d) / ((n : ℝ) ^ 2)) ∧
    ∑' n : ℕ, (∑ d ∈ n.divisors, g (n / d) * f d) / ((n : ℝ) ^ 2) =
      (∑' a : ℕ, g (a + 1) / ((a + 1 : ℝ) ^ 2)) * (∑' b : ℕ, f (b + 1) / ((b + 1 : ℝ) ^ 2)) := by
  have hsg : Summable (fun a : ℕ => g (a + 1) / ((a + 1 : ℝ) ^ 2)) := summable_bounded_div_sq hg
  have hsf : Summable (fun b : ℕ => f (b + 1) / ((b + 1 : ℝ) ^ 2)) := summable_bounded_div_sq hf
  let F : ℕ × ℕ → ℝ := fun p =>
    (g (p.1 + 1) / ((p.1 + 1 : ℝ) ^ 2)) * (f (p.2 + 1) / ((p.2 + 1 : ℝ) ^ 2))
  have hF_sum : Summable F := by
    refine Summable.of_norm ?_
    have hmul := Summable.mul_of_nonneg hsg.norm hsf.norm
      (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
    simpa [F, norm_mul] using hmul
  have hF_tsum : ∑' p : ℕ × ℕ, F p =
      (∑' a : ℕ, g (a + 1) / ((a + 1 : ℝ) ^ 2)) * (∑' b : ℕ, f (b + 1) / ((b + 1 : ℝ) ^ 2)) := by
    rw [hF_sum.tsum_prod]
    simp_rw [F, tsum_mul_left, tsum_mul_right]
  let φ : ℕ × ℕ → ℕ := fun p => (p.1 + 1) * (p.2 + 1)
  have hF_eq : ∀ p : ℕ × ℕ, F p = (g (p.1 + 1) * f (p.2 + 1)) / ((φ p : ℝ) ^ 2) := by
    intro p
    simp only [F, φ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    rw [div_mul_div_comm, ← mul_pow]
  let e := Equiv.sigmaFiberEquiv φ
  have hsig_has : HasSum (fun x : Σ n : ℕ, {p : ℕ × ℕ // φ p = n} => F (e x)) (∑' p : ℕ × ℕ, F p) :=
    e.hasSum_iff.mpr hF_sum.hasSum
  have hfiber : ∀ n : ℕ,
      HasSum (fun x : {p : ℕ × ℕ // φ p = n} => F (e ⟨n, x⟩))
        ((∑ d ∈ n.divisors, g (n / d) * f d) / ((n : ℝ) ^ 2)) := by
    intro n
    by_cases hn : n = 0
    · subst hn
      have hemp : IsEmpty {p : ℕ × ℕ // φ p = 0} := ⟨fun ⟨p, hp⟩ => by
        simp only [φ] at hp; exact Nat.mul_ne_zero (Nat.succ_ne_zero _) (Nat.succ_ne_zero _) hp⟩
      simp only [Nat.divisors_zero, Finset.sum_empty, zero_div]
      exact hasSum_empty
    · have hfin : Finite {p : ℕ × ℕ // φ p = n} := by
        refine Finite.of_injective (fun x : {p : ℕ × ℕ // φ p = n} =>
          (⟨x.1.2 + 1, Nat.mem_divisors.mpr ⟨⟨x.1.1 + 1, by rw [mul_comm]; exact x.2.symm⟩, hn⟩⟩ :
            {d : ℕ // d ∈ n.divisors})) ?_
        intro x1 x2 h
        have hb : x1.1.2 = x2.1.2 := by
          have := congrArg Subtype.val h; dsimp at this; omega
        have ha : x1.1.1 = x2.1.1 := by
          have h1 := x1.2; have h2 := x2.2; simp only [φ] at h1 h2
          rw [hb] at h1
          have := Nat.eq_of_mul_eq_mul_right (Nat.succ_pos x2.1.2) (h1.trans h2.symm)
          omega
        exact Subtype.ext (Prod.ext ha hb)
      have : Fintype {p : ℕ × ℕ // φ p = n} := Fintype.ofFinite _
      have hsum_eq : ∑ x : {p : ℕ × ℕ // φ p = n}, F (e ⟨n, x⟩) =
          (∑ d ∈ n.divisors, g (n / d) * f d) / ((n : ℝ) ^ 2) := by
        rw [Finset.sum_div]
        refine Finset.sum_bij (fun x _ => x.1.2 + 1) ?_ ?_ ?_ ?_
        · intro x _; exact Nat.mem_divisors.mpr ⟨⟨x.1.1 + 1, by rw [mul_comm]; exact x.2.symm⟩, hn⟩
        · intro x1 _ x2 _ hb
          have hb' : x1.1.2 = x2.1.2 := by omega
          have ha' : x1.1.1 = x2.1.1 := by
            have h1 := x1.2; have h2 := x2.2; simp only [φ] at h1 h2
            rw [hb'] at h1
            have := Nat.eq_of_mul_eq_mul_right (Nat.succ_pos x2.1.2) (h1.trans h2.symm)
            omega
          exact Subtype.ext (Prod.ext ha' hb')
        · intro d hd
          rw [Nat.mem_divisors] at hd
          have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd.1 (Nat.pos_of_ne_zero hn)
          have hq_pos : 0 < n / d := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd.1) hd_pos
          have hphi : φ (n / d - 1, d - 1) = n := by
            simp only [φ]
            rw [Nat.sub_add_cancel hq_pos, Nat.sub_add_cancel hd_pos, Nat.div_mul_cancel hd.1]
          exact ⟨⟨(n / d - 1, d - 1), hphi⟩, Finset.mem_univ _, Nat.sub_add_cancel hd_pos⟩
        · intro x _
          change F x.1 = _
          rw [hF_eq, x.2]
          have hq : n / (x.1.2 + 1) = x.1.1 + 1 := by
            have hx : (x.1.1 + 1) * (x.1.2 + 1) = n := x.2
            have := congrArg (· / (x.1.2 + 1)) hx.symm
            simpa [Nat.mul_div_cancel _ (Nat.succ_pos _)] using this
          rw [hq]
      rw [← hsum_eq]
      exact hasSum_fintype _
  have houter := hsig_has.sigma hfiber
  exact ⟨houter.summable, houter.tsum_eq.trans hF_tsum⟩

private lemma tsum_div3_split {h : ℕ → ℝ} (hh : ∀ n, |h n| ≤ 1)
    (hmul : ∀ m, h (3 * m) = h 3 * h m) :
    ∑' n : ℕ, (if 3 ∣ (n + 1) then (0 : ℝ) else h (n + 1) / ((n + 1 : ℝ) ^ 2)) =
      (1 - h 3 / 9) * ∑' n : ℕ, h (n + 1) / ((n + 1 : ℝ) ^ 2) := by
  have hs := summable_bounded_div_sq hh
  let f1 : ℕ → ℝ := fun n => if 3 ∣ (n + 1) then 0 else h (n + 1) / ((n + 1 : ℝ) ^ 2)
  let f2 : ℕ → ℝ := fun n => if 3 ∣ (n + 1) then h (n + 1) / ((n + 1 : ℝ) ^ 2) else 0
  have hs1 : Summable f1 := by
    refine Summable.of_norm_bounded (g := fun n => ‖h (n + 1) / ((n + 1 : ℝ) ^ 2)‖) hs.norm ?_
    intro n; dsimp [f1]; split_ifs <;> [simp; exact le_rfl]
  have hs2 : Summable f2 := by
    refine Summable.of_norm_bounded (g := fun n => ‖h (n + 1) / ((n + 1 : ℝ) ^ 2)‖) hs.norm ?_
    intro n; dsimp [f2]; split_ifs <;> [exact le_rfl; simp]
  have hadd : (∑' n, f1 n) + (∑' n, f2 n) = ∑' n, h (n + 1) / ((n + 1 : ℝ) ^ 2) := by
    rw [← hs1.tsum_add hs2]
    refine tsum_congr fun n => ?_
    dsimp [f1, f2]; split_ifs <;> ring
  have hf2 : ∑' n, f2 n = (h 3 / 9) * ∑' k, h (k + 1) / ((k + 1 : ℝ) ^ 2) := by
    rw [← tsum_mul_left]
    refine tsum_eq_tsum_of_ne_zero_bij (fun k => 3 * k.1 + 2) ?_ ?_ ?_
    · intro k1 k2 heq; dsimp at heq; exact Subtype.ext (by omega)
    · intro n hn
      simp only [Function.mem_support, f2] at hn
      have hdvd : 3 ∣ (n + 1) := by by_contra hnd; rw [if_neg hnd] at hn; exact hn rfl
      obtain ⟨q, hq⟩ := hdvd
      have hq1 : 1 ≤ q := by omega
      have hmem : q - 1 ∈ Function.support (fun k : ℕ => (h 3 / 9) * (h (k + 1) / ((k + 1 : ℝ) ^ 2))) := by
        simp only [Function.mem_support]
        intro h0
        apply hn
        rw [if_pos ⟨q, hq⟩]
        have h3q : n + 1 = 3 * ((q - 1) + 1) := by omega
        rw [h3q, hmul]
        have hn' : (n : ℝ) + 1 = 3 * (((q - 1 : ℕ) : ℝ) + 1) := by
          have : (n + 1 : ℕ) = 3 * (q - 1 + 1) := h3q
          exact_mod_cast this
        have hpos : (((q - 1 : ℕ) : ℝ) + 1) ≠ 0 := by positivity
        have : (h 3 * h (q - 1 + 1)) / ((n + 1 : ℝ) ^ 2) =
            (h 3 / 9) * (h (q - 1 + 1) / (((q - 1 : ℕ) : ℝ) + 1) ^ 2) := by
          rw [hn']; field_simp [hpos]; ring
        rw [this]; exact h0
      exact ⟨⟨q - 1, hmem⟩, by dsimp; omega⟩
    · intro k
      dsimp [f2]
      have h3k : 3 * k.1 + 2 + 1 = 3 * (k.1 + 1) := by omega
      rw [if_pos ⟨k.1 + 1, by omega⟩, h3k, hmul]
      have hpos : ((k.1 : ℝ) + 1) ≠ 0 := by positivity
      push_cast
      have h3 : (3 * (k.1 : ℝ) + 2 + 1) = 3 * ((k.1 : ℝ) + 1) := by ring
      rw [h3]; field_simp [hpos]; ring
  linarith

noncomputable def r0 (n : ℕ) : ℝ := ((S11 n).card : ℝ)

private lemma r0_eq_sum_chiNeg11_of_pos {n : ℕ} (hn : 1 ≤ n) :
    r0 n = 2 * ∑ d ∈ n.divisors, (chiNeg11 d : ℝ) := by
  have h := S11_card_eq n hn
  have h' : r0 n = ((2 * ∑ d ∈ n.divisors, chiNeg11 d : ℤ) : ℝ) := by
    unfold r0; exact_mod_cast h
  rw [h']; push_cast; rfl

private lemma abs_chiNeg11_le_one (n : ℕ) : |(chiNeg11 n : ℝ)| ≤ 1 := by
  have h : chiNeg11 n = 0 ∨ chiNeg11 n = 1 ∨ chiNeg11 n = -1 := by
    unfold chiNeg11; split_ifs <;> simp
  rcases h with h | h | h <;> rw [h] <;> norm_num

private lemma abs_chiNeg3_le_one (n : ℕ) : |(chiNeg3 n : ℝ)| ≤ 1 := by
  have h : chiNeg3 n = 0 ∨ chiNeg3 n = 1 ∨ chiNeg3 n = -1 := by
    unfold chiNeg3; split_ifs <;> simp
  rcases h with h | h | h <;> rw [h] <;> norm_num

private lemma abs_chi33_le_one (n : ℕ) : |(chi33 n : ℝ)| ≤ 1 := by
  unfold chi33
  rw [Int.cast_mul, abs_mul]
  exact mul_le_one₀ (abs_chiNeg3_le_one n) (abs_nonneg _) (abs_chiNeg11_le_one n)

private lemma summable_r0_div_sq_and_tsum :
    Summable (fun n : ℕ => r0 n / ((n : ℝ) ^ 2)) ∧
    ∑' n : ℕ, r0 n / ((n : ℝ) ^ 2) = (π ^ 2 / 3) * LNeg11 := by
  have ⟨hs, ht⟩ := dirichlet_mul_tsum (g := fun _ => (1 : ℝ)) (f := fun d => (chiNeg11 d : ℝ))
    (fun _ => by norm_num) abs_chiNeg11_le_one
  have hcongr : ∀ n : ℕ, r0 n / ((n : ℝ) ^ 2) =
      2 * ((∑ d ∈ n.divisors, (1 : ℝ) * (chiNeg11 d : ℝ)) / ((n : ℝ) ^ 2)) := by
    intro n
    by_cases hn : n = 0
    · subst hn; simp
    · rw [r0_eq_sum_chiNeg11_of_pos (Nat.one_le_iff_ne_zero.mpr hn)]; simp only [one_mul]; ring
  refine ⟨(hs.mul_left 2).congr (fun n => (hcongr n).symm), ?_⟩
  rw [tsum_congr hcongr, tsum_mul_left, ht]
  have h1 : (∑' a : ℕ, (1 : ℝ) / ((a + 1 : ℝ) ^ 2)) = π ^ 2 / 6 := by
    simpa [one_div] using tsum_inv_succ_sq
  have h2 : (∑' b : ℕ, (chiNeg11 (b + 1) : ℝ) / ((b + 1 : ℝ) ^ 2)) = LNeg11 := rfl
  rw [h1, h2]; ring

private lemma summable_r0_not3_and_tsum :
    Summable (fun n : ℕ => if 3 ∣ n then (0 : ℝ) else r0 n / ((n : ℝ) ^ 2)) ∧
    ∑' n : ℕ, (if 3 ∣ n then (0 : ℝ) else r0 n / ((n : ℝ) ^ 2)) =
      (64 / 81 : ℝ) * ((π ^ 2 / 3) * LNeg11) := by
  let g : ℕ → ℝ := fun n => if 3 ∣ n then 0 else 1
  let f : ℕ → ℝ := fun n => if 3 ∣ n then 0 else (chiNeg11 n : ℝ)
  have hg : ∀ n, |g n| ≤ 1 := fun n => by dsimp [g]; split_ifs <;> norm_num
  have hf : ∀ n, |f n| ≤ 1 := fun n => by
    dsimp [f]; split_ifs <;> [norm_num; exact abs_chiNeg11_le_one n]
  have ⟨hs, ht⟩ := dirichlet_mul_tsum hg hf
  have hcongr : ∀ n : ℕ, (if 3 ∣ n then (0 : ℝ) else r0 n / ((n : ℝ) ^ 2)) =
      2 * ((∑ d ∈ n.divisors, g (n / d) * f d) / ((n : ℝ) ^ 2)) := by
    intro n
    by_cases h3 : 3 ∣ n
    · rw [if_pos h3]
      have hsum0 : ∑ d ∈ n.divisors, g (n / d) * f d = 0 := by
        refine Finset.sum_eq_zero fun d hd => ?_
        have hdvd := (Nat.mem_divisors.mp hd).1
        have hmul_eq : n / d * d = n := Nat.div_mul_cancel hdvd
        have h3or : 3 ∣ (n / d) ∨ 3 ∣ d :=
          (Nat.Prime.dvd_mul (by decide : Nat.Prime 3)).mp (hmul_eq.symm ▸ h3)
        rcases h3or with hA | hB
        · simp [g, hA]
        · simp [f, hB]
      rw [hsum0]; ring
    · have hn : 1 ≤ n := by
        by_contra h0
        have hn0 : n = 0 := by omega
        subst hn0; exact h3 (dvd_zero 3)
      rw [if_neg h3, r0_eq_sum_chiNeg11_of_pos hn]
      have hsum_eq : ∑ d ∈ n.divisors, g (n / d) * f d = ∑ d ∈ n.divisors, (chiNeg11 d : ℝ) := by
        refine Finset.sum_congr rfl fun d hd => ?_
        have hdvd := (Nat.mem_divisors.mp hd).1
        have hmul_eq : n / d * d = n := Nat.div_mul_cancel hdvd
        have hnd1 : ¬ 3 ∣ (n / d) := fun h => h3 (hmul_eq ▸ dvd_mul_of_dvd_left h d)
        have hnd2 : ¬ 3 ∣ d := fun h => h3 (dvd_trans h hdvd)
        simp [g, f, hnd1, hnd2]
      rw [hsum_eq]; ring
  refine ⟨(hs.mul_left 2).congr (fun n => (hcongr n).symm), ?_⟩
  rw [tsum_congr hcongr, tsum_mul_left, ht]
  have hA : ∑' a : ℕ, g (a + 1) / ((a + 1 : ℝ) ^ 2) = (8 / 9 : ℝ) * (π ^ 2 / 6) := by
    have hsp := tsum_div3_split (h := fun _ => (1 : ℝ)) (fun _ => by norm_num) (fun _ => by ring)
    have h1 : (∑' a : ℕ, (1 : ℝ) / ((a + 1 : ℝ) ^ 2)) = π ^ 2 / 6 := by
      simpa [one_div] using tsum_inv_succ_sq
    have hL : (∑' a : ℕ, g (a + 1) / ((a + 1 : ℝ) ^ 2)) =
        ∑' a : ℕ, (if 3 ∣ (a + 1) then (0 : ℝ) else (1 : ℝ) / ((a + 1 : ℝ) ^ 2)) := by
      refine tsum_congr fun a => ?_; dsimp [g]; split_ifs <;> simp
    rw [hL, hsp, h1]; ring
  have hB : ∑' b : ℕ, f (b + 1) / ((b + 1 : ℝ) ^ 2) = (8 / 9 : ℝ) * LNeg11 := by
    have hsp := tsum_div3_split (h := fun n => (chiNeg11 n : ℝ)) abs_chiNeg11_le_one
      (fun m => by rw [chiNeg11_mul, Int.cast_mul])
    have hc3 : (chiNeg11 3 : ℝ) = 1 := by norm_num [chiNeg11]
    have hL : (∑' b : ℕ, f (b + 1) / ((b + 1 : ℝ) ^ 2)) =
        ∑' b : ℕ, (if 3 ∣ (b + 1) then (0 : ℝ) else (chiNeg11 (b + 1) : ℝ) / ((b + 1 : ℝ) ^ 2)) := by
      refine tsum_congr fun b => ?_; dsimp [f]; split_ifs <;> simp
    have h2 : (∑' b : ℕ, (chiNeg11 (b + 1) : ℝ) / ((b + 1 : ℝ) ^ 2)) = LNeg11 := rfl
    rw [hL, hsp, hc3, h2]; ring
  rw [hA, hB]; ring

private lemma summable_r0_chiNeg3_and_tsum :
    Summable (fun n : ℕ => (chiNeg3 n : ℝ) * r0 n / ((n : ℝ) ^ 2)) ∧
    ∑' n : ℕ, (chiNeg3 n : ℝ) * r0 n / ((n : ℝ) ^ 2) = 2 * LNeg3 * L33 := by
  have ⟨hs, ht⟩ := dirichlet_mul_tsum (g := fun n => (chiNeg3 n : ℝ)) (f := fun n => (chi33 n : ℝ))
    abs_chiNeg3_le_one abs_chi33_le_one
  have hcongr : ∀ n : ℕ, (chiNeg3 n : ℝ) * r0 n / ((n : ℝ) ^ 2) =
      2 * ((∑ d ∈ n.divisors, (chiNeg3 (n / d) : ℝ) * (chi33 d : ℝ)) / ((n : ℝ) ^ 2)) := by
    intro n
    by_cases hn : n = 0
    · subst hn; simp
    · rw [r0_eq_sum_chiNeg11_of_pos (Nat.one_le_iff_ne_zero.mpr hn)]
      have hsum_eq : ∑ d ∈ n.divisors, (chiNeg3 (n / d) : ℝ) * (chi33 d : ℝ) =
          (chiNeg3 n : ℝ) * ∑ d ∈ n.divisors, (chiNeg11 d : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun d hd => ?_
        have hdvd := (Nat.mem_divisors.mp hd).1
        simp only [chi33]
        rw [Int.cast_mul, ← mul_assoc, ← Int.cast_mul, ← chiNeg3_mul, Nat.div_mul_cancel hdvd]
      rw [hsum_eq]; ring
  refine ⟨(hs.mul_left 2).congr (fun n => (hcongr n).symm), ?_⟩
  rw [tsum_congr hcongr, tsum_mul_left, ht]
  have h1 : (∑' a : ℕ, (chiNeg3 (a + 1) : ℝ) / ((a + 1 : ℝ) ^ 2)) = LNeg3 := rfl
  have h2 : (∑' b : ℕ, (chi33 (b + 1) : ℝ) / ((b + 1 : ℝ) ^ 2)) = L33 := rfl
  rw [h1, h2]; ring

noncomputable def Z0 : ℝ :=
  ∑' p : ℤ × ℤ, if p = (0, 0) then (0 : ℝ) else ((p.1 ^ 2 + p.1 * p.2 + 3 * p.2 ^ 2 : ℝ) ^ 2)⁻¹

noncomputable def Zsub : ℝ :=
  ∑' p : ℤ × ℤ, if p = (0, 0) then (0 : ℝ) else ((5 * p.1 ^ 2 + 9 * p.1 * p.2 + 9 * p.2 ^ 2 : ℝ) ^ 2)⁻¹

private lemma Z0_term_eq (x : Z11) :
    (if x = 0 then (0 : ℝ) else (((x.a : ℝ) ^ 2 + (x.a : ℝ) * (x.b : ℝ) + 3 * (x.b : ℝ) ^ 2) ^ 2)⁻¹) =
      if x = 0 then (0 : ℝ) else ((norm11 x : ℝ) ^ 2)⁻¹ := by
  split_ifs with h
  · rfl
  · congr 2
    have hcoe : (norm11 x : ℝ) = (x.a : ℝ) ^ 2 + (x.a : ℝ) * (x.b : ℝ) + 3 * (x.b : ℝ) ^ 2 := by
      exact_mod_cast norm11_coe x
    rw [hcoe]

private noncomputable def z11Term (x : Z11) : ℝ :=
  if x = 0 then (0 : ℝ) else ((norm11 x : ℝ) ^ 2)⁻¹

private lemma summable_z11_inv_norm_sq : Summable z11Term := by
  have hr0 := summable_r0_div_sq_and_tsum.1
  refine summable_of_sum_le (c := ∑' n : ℕ, r0 n / ((n : ℝ) ^ 2))
    (fun x => by dsimp [z11Term]; split_ifs <;> [exact le_rfl; exact inv_nonneg.mpr (sq_nonneg _)]) ?_
  intro s
  let M : ℕ := s.sup norm11 + 1
  let U : Finset Z11 := (Finset.range M).biUnion S11
  have hsub : s.filter (fun x => x ≠ 0) ⊆ U := by
    intro x hx
    rw [Finset.mem_filter] at hx
    refine Finset.mem_biUnion.mpr ⟨norm11 x, Finset.mem_range.mpr ?_, mem_S11.mpr rfl⟩
    exact Nat.lt_succ_of_le (Finset.le_sup (f := norm11) hx.1)
  have h1 : ∑ x ∈ s, z11Term x = ∑ x ∈ s.filter (fun x => x ≠ 0), ((norm11 x : ℝ) ^ 2)⁻¹ := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => by dsimp [z11Term]; by_cases hx : x = 0 <;> simp [hx]
  rw [h1]
  have hle_U : ∑ x ∈ s.filter (fun x => x ≠ 0), ((norm11 x : ℝ) ^ 2)⁻¹ ≤ ∑ x ∈ U, z11Term x := by
    calc ∑ x ∈ s.filter (fun x => x ≠ 0), ((norm11 x : ℝ) ^ 2)⁻¹
        = ∑ x ∈ s.filter (fun x => x ≠ 0), z11Term x := by
          refine Finset.sum_congr rfl fun x hx => ?_; dsimp [z11Term]; rw [if_neg (Finset.mem_filter.mp hx).2]
      _ ≤ ∑ x ∈ U, z11Term x :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub
            (fun x _ _ => by dsimp [z11Term]; split_ifs <;> [exact le_rfl; exact inv_nonneg.mpr (sq_nonneg _)])
  calc ∑ x ∈ s.filter (fun x => x ≠ 0), ((norm11 x : ℝ) ^ 2)⁻¹
      ≤ ∑ x ∈ U, z11Term x := hle_U
    _ = ∑ n ∈ Finset.range M, ∑ x ∈ S11 n, z11Term x := by
        refine Finset.sum_biUnion fun n1 _ n2 _ hne => ?_
        dsimp [Function.onFun]
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        exact hne ((mem_S11.mp hx1).symm.trans (mem_S11.mp hx2))
    _ = ∑ n ∈ Finset.range M, r0 n / ((n : ℝ) ^ 2) := by
        refine Finset.sum_congr rfl fun n _ => ?_
        by_cases hn : n = 0
        · subst hn
          have h0 : ∀ x ∈ S11 0, z11Term x = 0 := fun x hx => by
            dsimp [z11Term]; rw [if_pos (norm11_eq_zero.mp (mem_S11.mp hx))]
          rw [Finset.sum_eq_zero h0]; simp
        · have hconst : ∀ x ∈ S11 n, z11Term x = ((n : ℝ) ^ 2)⁻¹ := fun x hx => by
            have hnm : norm11 x = n := mem_S11.mp hx
            have hx0 : x ≠ 0 := fun h0 => hn (by rw [← hnm, h0]; decide)
            dsimp [z11Term]; rw [if_neg hx0, hnm]
          rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, r0, div_eq_mul_inv]
    _ ≤ ∑' n : ℕ, r0 n / ((n : ℝ) ^ 2) :=
        hr0.sum_le_tsum (Finset.range M) (fun n _ => div_nonneg (Nat.cast_nonneg _) (sq_nonneg _))

theorem Z0_eq : Z0 = (π ^ 2 / 3) * LNeg11 := by
  let e1 : ℤ × ℤ ≃ Z11 :=
    { toFun := fun p => ⟨p.1, p.2⟩
      invFun := fun x => (x.a, x.b)
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  have hZ0 : Z0 = ∑' x : Z11, z11Term x := by
    rw [← e1.tsum_eq z11Term]
    refine tsum_congr fun p => ?_
    have h0 : e1 p = 0 ↔ p = (0, 0) := by
      rcases p with ⟨a, b⟩
      constructor
      · intro h; exact Prod.ext (congrArg Z11.a h) (congrArg Z11.b h)
      · rintro ⟨rfl, rfl⟩; rfl
    dsimp [z11Term]
    rw [← Z0_term_eq (e1 p)]
    by_cases hp : p = (0, 0)
    · rw [if_pos hp, if_pos (h0.mpr hp)]
    · rw [if_neg hp, if_neg (fun h => hp (h0.mp h))]; rfl
  rw [hZ0]
  let e2 := Equiv.sigmaFiberEquiv norm11
  have hsig : HasSum (z11Term ∘ e2) (∑' x : Z11, z11Term x) :=
    e2.hasSum_iff.mpr summable_z11_inv_norm_sq.hasSum
  have hfib : ∀ n : ℕ, HasSum (fun x : {x : Z11 // norm11 x = n} => (z11Term ∘ e2) ⟨n, x⟩)
      (r0 n / ((n : ℝ) ^ 2)) := by
    intro n
    by_cases hn : n = 0
    · subst hn
      have h0 : (fun x : {x : Z11 // norm11 x = 0} => (z11Term ∘ e2) ⟨0, x⟩) = fun _ => 0 := by
        ext x; change z11Term x.1 = 0; dsimp [z11Term]; rw [if_pos (norm11_eq_zero.mp x.2)]
      rw [h0]; simp [hasSum_zero]
    · have hfin : Finite {x : Z11 // norm11 x = n} :=
        Finite.of_injective (fun x : {x : Z11 // norm11 x = n} =>
          (⟨x.1, mem_S11.mpr x.2⟩ : {x : Z11 // x ∈ S11 n}))
          (fun _ _ h => Subtype.ext (by simpa using congrArg Subtype.val h))
      have : Fintype {x : Z11 // norm11 x = n} := Fintype.ofFinite _
      have hbij : ∑ x : {x : Z11 // norm11 x = n}, (z11Term ∘ e2) ⟨n, x⟩ = r0 n / ((n : ℝ) ^ 2) := by
        have hs1 : ∑ x : {x : Z11 // norm11 x = n}, (z11Term ∘ e2) ⟨n, x⟩ =
            ∑ x ∈ S11 n, ((n : ℝ) ^ 2)⁻¹ := by
          refine Finset.sum_bij (fun x _ => x.1) ?_ ?_ ?_ ?_
          · intro x _; exact mem_S11.mpr x.2
          · intro _ _ _ _ h; exact Subtype.ext h
          · intro x hx; exact ⟨⟨x, mem_S11.mp hx⟩, Finset.mem_univ _, rfl⟩
          · intro x _
            have hx0 : x.1 ≠ 0 := fun h0 => hn (by rw [← x.2, h0]; decide)
            change z11Term x.1 = _
            dsimp [z11Term]; rw [if_neg hx0, x.2]
        rw [hs1, Finset.sum_const, nsmul_eq_mul, r0, div_eq_mul_inv]
      rw [← hbij]
      exact hasSum_fintype _
  have houter := hsig.sigma hfib
  rw [← houter.tsum_eq]
  exact summable_r0_div_sq_and_tsum.2

private noncomputable def S11Sub (n : ℕ) : Finset Z11 :=
  (S11 n).filter (fun x => x.a % 3 = x.b % 3)

private lemma norm11_mod3_of_eq (x : Z11) (hmod : x.a % 3 = x.b % 3) :
    (x.a ^ 2 + x.a * x.b + 3 * x.b ^ 2) % 3 = (2 * ((x.a % 3) * (x.a % 3))) % 3 := by
  have h1 : (x.a ^ 2 + x.a * x.b + 3 * x.b ^ 2) % 3 = (x.a * x.a + x.a * x.b) % 3 := by
    rw [sq, Int.add_mul_emod_self_left]
  rw [h1, Int.add_emod, Int.mul_emod x.a x.a, Int.mul_emod x.a x.b, ← hmod]
  have h2 : (x.a % 3 * (x.a % 3) % 3 + x.a % 3 * (x.a % 3) % 3) % 3 =
      (x.a % 3 * (x.a % 3) + x.a % 3 * (x.a % 3)) % 3 := by
    rw [← Int.add_emod]
  rw [h2]; congr 1; ring

private lemma S11Sub_card_cases (n : ℕ) (_hn : 1 ≤ n) :
    ((S11Sub n).card : ℝ) =
      if n % 3 = 1 then 0
      else if n % 3 = 2 then r0 n
      else if 9 ∣ n then r0 (n / 9)
      else 0 := by
  by_cases h1 : n % 3 = 1
  · rw [if_pos h1]
    have hemp : S11Sub n = ∅ := by
      ext x; simp only [S11Sub, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro hx hmod
      have hnorm : (n : ℤ) = x.a ^ 2 + x.a * x.b + 3 * x.b ^ 2 := by
        rw [← mem_S11.mp hx, norm11_coe]
      have hmod1 : (n : ℤ) % 3 = 1 := by omega
      have h2 := norm11_mod3_of_eq x hmod
      have hr : x.a % 3 = 0 ∨ x.a % 3 = 1 ∨ x.a % 3 = 2 := by omega
      rcases hr with hr | hr | hr <;> rw [hnorm, h2, hr] at hmod1 <;> norm_num at hmod1
    simp [hemp]
  · rw [if_neg h1]
    by_cases h2 : n % 3 = 2
    · rw [if_pos h2]
      have heq : S11Sub n = S11 n := by
        refine Finset.filter_true_of_mem fun x hx => ?_
        have hnorm : (n : ℤ) = x.a ^ 2 + x.a * x.b + 3 * x.b ^ 2 := by
          rw [← mem_S11.mp hx, norm11_coe]
        have hmod2 : (n : ℤ) % 3 = 2 := by omega
        have hmod_rhs : (x.a ^ 2 + x.a * x.b + 3 * x.b ^ 2) % 3 =
            ((x.a % 3) * (x.a % 3) + (x.a % 3) * (x.b % 3)) % 3 := by
          have hA : (x.a ^ 2 + x.a * x.b + 3 * x.b ^ 2) % 3 = (x.a * x.a + x.a * x.b) % 3 := by
            rw [sq, Int.add_mul_emod_self_left]
          rw [hA, Int.add_emod, Int.mul_emod x.a x.a, Int.mul_emod x.a x.b, ← Int.add_emod]
        rw [hnorm, hmod_rhs] at hmod2
        have ha : x.a % 3 = 0 ∨ x.a % 3 = 1 ∨ x.a % 3 = 2 := by omega
        have hb : x.b % 3 = 0 ∨ x.b % 3 = 1 ∨ x.b % 3 = 2 := by omega
        rcases ha with ha | ha | ha <;> rcases hb with hb | hb | hb <;>
          rw [ha, hb] at hmod2 ⊢ <;> first | rfl | norm_num at hmod2
      rw [heq]; rfl
    · rw [if_neg h2]
      have h0 : n % 3 = 0 := by omega
      have hdiv3 : ∀ x ∈ S11Sub n, (3 : ℤ) ∣ x.a ∧ (3 : ℤ) ∣ x.b := by
        intro x hx
        rw [S11Sub, Finset.mem_filter] at hx
        have hnorm : (n : ℤ) = x.a ^ 2 + x.a * x.b + 3 * x.b ^ 2 := by
          rw [← mem_S11.mp hx.1, norm11_coe]
        have hmod0 : (n : ℤ) % 3 = 0 := by omega
        have h2' := norm11_mod3_of_eq x hx.2
        have hr : x.a % 3 = 0 ∨ x.a % 3 = 1 ∨ x.a % 3 = 2 := by omega
        have ha0 : x.a % 3 = 0 := by
          rcases hr with hr | hr | hr
          · exact hr
          · rw [hnorm, h2', hr] at hmod0; norm_num at hmod0
          · rw [hnorm, h2', hr] at hmod0; norm_num at hmod0
        have hb0 : x.b % 3 = 0 := by omega
        exact ⟨Int.dvd_of_emod_eq_zero ha0, Int.dvd_of_emod_eq_zero hb0⟩
      by_cases h9 : 9 ∣ n
      · rw [if_pos h9]
        have hcard : (S11Sub n).card = (S11 (n / 9)).card := by
          symm
          refine Finset.card_bij (fun y _ => (⟨3 * y.a, 3 * y.b⟩ : Z11)) ?_ ?_ ?_
          · intro y hy
            rw [mem_S11] at hy
            rw [S11Sub, Finset.mem_filter, mem_S11]
            have hnm : norm11 ⟨3 * y.a, 3 * y.b⟩ = n := by
              have hz : (norm11 ⟨3 * y.a, 3 * y.b⟩ : ℤ) = 9 * (norm11 y : ℤ) := by
                rw [norm11_coe, norm11_coe]; ring
              have hz' : norm11 ⟨3 * y.a, 3 * y.b⟩ = 9 * norm11 y := by exact_mod_cast hz
              rw [hz', hy, Nat.mul_div_cancel' h9]
            exact ⟨hnm, by dsimp; omega⟩
          · intro y1 _ y2 _ heq
            apply Z11.ext
            · have := congrArg Z11.a heq; dsimp at this; omega
            · have := congrArg Z11.b heq; dsimp at this; omega
          · intro x hx
            obtain ⟨⟨a', ha'⟩, ⟨b', hb'⟩⟩ := hdiv3 x hx
            rw [S11Sub, Finset.mem_filter, mem_S11] at hx
            refine ⟨⟨a', b'⟩, mem_S11.mpr ?_, by apply Z11.ext <;> [exact ha'.symm; exact hb'.symm]⟩
            have hz : (norm11 x : ℤ) = 9 * (norm11 ⟨a', b'⟩ : ℤ) := by
              rw [norm11_coe, norm11_coe, ha', hb']; ring
            have hz' : norm11 x = 9 * norm11 ⟨a', b'⟩ := by exact_mod_cast hz
            rw [hx.1] at hz'; omega
        rw [hcard]; rfl
      · rw [if_neg h9]
        have hemp : S11Sub n = ∅ := by
          ext x; simp only [Finset.notMem_empty, iff_false]
          intro hx
          obtain ⟨⟨a', ha'⟩, ⟨b', hb'⟩⟩ := hdiv3 x hx
          rw [S11Sub, Finset.mem_filter, mem_S11] at hx
          have hz : (n : ℤ) = 9 * (a' ^ 2 + a' * b' + 3 * b' ^ 2) := by
            rw [← hx.1, norm11_coe, ha', hb']; ring
          have h9z : (9 : ℤ) ∣ (n : ℤ) := ⟨a' ^ 2 + a' * b' + 3 * b' ^ 2, hz⟩
          exact h9 (by exact_mod_cast h9z)
        simp [hemp]

private noncomputable def z11SubTerm (x : Z11) : ℝ :=
  if x = 0 ∨ x.a % 3 ≠ x.b % 3 then (0 : ℝ) else ((norm11 x : ℝ) ^ 2)⁻¹

theorem Zsub_eq : Zsub = (11 / 27 : ℝ) * Z0 - LNeg3 * L33 := by
  have hgSub_sum : Summable z11SubTerm := by
    refine Summable.of_nonneg_of_le
      (fun x => by dsimp [z11SubTerm]; split_ifs <;> [exact le_rfl; exact inv_nonneg.mpr (sq_nonneg _)])
      (fun x => by
        dsimp [z11SubTerm, z11Term]
        by_cases hx0 : x = 0
        · simp [hx0]
        · split_ifs <;> [exact inv_nonneg.mpr (sq_nonneg _); exact le_rfl])
      summable_z11_inv_norm_sq
  have hZsub : Zsub = ∑' x : Z11, z11SubTerm x := by
    symm
    refine tsum_eq_tsum_of_ne_zero_bij (fun p => (⟨3 * p.1.2 + p.1.1, p.1.1⟩ : Z11)) ?_ ?_ ?_
    · intro p1 p2 heq
      have hb : p1.1.1 = p2.1.1 := congrArg Z11.b heq
      have ha : 3 * p1.1.2 + p1.1.1 = 3 * p2.1.2 + p2.1.1 := congrArg Z11.a heq
      exact Subtype.ext (Prod.ext hb (by omega))
    · intro x hx
      simp only [Function.mem_support, z11SubTerm] at hx
      have hx_ne : ¬ (x = 0 ∨ x.a % 3 ≠ x.b % 3) := fun hc => by rw [if_pos hc] at hx; exact hx rfl
      have hx0 : x ≠ 0 := fun h => hx_ne (Or.inl h)
      have hmod : x.a % 3 = x.b % 3 := by by_contra h; exact hx_ne (Or.inr h)
      have hdvd : (3 : ℤ) ∣ (x.a - x.b) := Int.dvd_of_emod_eq_zero (by omega)
      obtain ⟨k, hk⟩ := hdvd
      have hmem : (x.b, k) ∈ Function.support (fun p : ℤ × ℤ =>
          if p = (0, 0) then (0 : ℝ) else ((5 * p.1 ^ 2 + 9 * p.1 * p.2 + 9 * p.2 ^ 2 : ℝ) ^ 2)⁻¹) := by
        simp only [Function.mem_support]
        intro h0
        have hne_p : (x.b, k) ≠ (0, 0) := fun hp => by
          have hb0 : x.b = 0 := congrArg Prod.fst hp
          have hk0 : k = 0 := congrArg Prod.snd hp
          apply hx0; apply Z11.ext <;> (change _ = (0 : ℤ); omega)
        rw [if_neg hne_p] at h0
        have hnm_eq : (5 * (x.b : ℝ) ^ 2 + 9 * (x.b : ℝ) * (k : ℝ) + 9 * (k : ℝ) ^ 2) =
            (norm11 x : ℝ) := by
          have hcoe : (norm11 x : ℝ) = (x.a : ℝ) ^ 2 + (x.a : ℝ) * (x.b : ℝ) + 3 * (x.b : ℝ) ^ 2 := by
            exact_mod_cast norm11_coe x
          have ha : (x.a : ℝ) = 3 * (k : ℝ) + (x.b : ℝ) := by exact_mod_cast (show x.a = 3 * k + x.b by omega)
          rw [hcoe, ha]; ring
        rw [hnm_eq] at h0
        rw [if_neg hx_ne] at hx
        exact hx h0
      refine ⟨⟨(x.b, k), hmem⟩, ?_⟩
      apply Z11.ext <;> [dsimp; rfl]; omega
    · intro p
      have hp0 : p.1 ≠ (0, 0) := fun h => by
        have hp := p.2
        simp only [Function.mem_support, h, ↓reduceIte] at hp
        exact hp rfl
      have hx0 : (⟨3 * p.1.2 + p.1.1, p.1.1⟩ : Z11) ≠ 0 := fun h => by
        apply hp0
        have hb : p.1.1 = 0 := congrArg Z11.b h
        have ha : 3 * p.1.2 + p.1.1 = 0 := congrArg Z11.a h
        exact Prod.ext hb (by omega)
      have hmod : (3 * p.1.2 + p.1.1) % 3 = p.1.1 % 3 := by omega
      have hcond : ¬ ((⟨3 * p.1.2 + p.1.1, p.1.1⟩ : Z11) = 0 ∨
          (3 * p.1.2 + p.1.1) % 3 ≠ p.1.1 % 3) := fun hc =>
        hc.elim hx0 (fun h => h hmod)
      dsimp [z11SubTerm]
      rw [if_neg hp0, if_neg hcond]
      congr 2
      have hcoe : (norm11 ⟨3 * p.1.2 + p.1.1, p.1.1⟩ : ℝ) =
          (3 * (p.1.2 : ℝ) + (p.1.1 : ℝ)) ^ 2 + (3 * (p.1.2 : ℝ) + (p.1.1 : ℝ)) * (p.1.1 : ℝ) + 3 * (p.1.1 : ℝ) ^ 2 := by
        have := norm11_coe ⟨3 * p.1.2 + p.1.1, p.1.1⟩
        exact_mod_cast this
      rw [hcoe]; ring
  rw [hZsub]
  let e2 := Equiv.sigmaFiberEquiv norm11
  have hsig : HasSum (z11SubTerm ∘ e2) (∑' x : Z11, z11SubTerm x) :=
    e2.hasSum_iff.mpr hgSub_sum.hasSum
  have hfib : ∀ n : ℕ, HasSum (fun x : {x : Z11 // norm11 x = n} => (z11SubTerm ∘ e2) ⟨n, x⟩)
      (((S11Sub n).card : ℝ) / ((n : ℝ) ^ 2)) := by
    intro n
    by_cases hn : n = 0
    · subst hn
      have h0 : (fun x : {x : Z11 // norm11 x = 0} => (z11SubTerm ∘ e2) ⟨0, x⟩) = fun _ => 0 := by
        ext x; change z11SubTerm x.1 = 0; dsimp [z11SubTerm]; rw [if_pos (Or.inl (norm11_eq_zero.mp x.2))]
      rw [h0]; simp [hasSum_zero]
    · have hfin : Finite {x : Z11 // norm11 x = n} :=
        Finite.of_injective (fun x : {x : Z11 // norm11 x = n} =>
          (⟨x.1, mem_S11.mpr x.2⟩ : {x : Z11 // x ∈ S11 n}))
          (fun _ _ h => Subtype.ext (by simpa using congrArg Subtype.val h))
      have : Fintype {x : Z11 // norm11 x = n} := Fintype.ofFinite _
      have hbij : ∑ x : {x : Z11 // norm11 x = n}, (z11SubTerm ∘ e2) ⟨n, x⟩ =
          ((S11Sub n).card : ℝ) / ((n : ℝ) ^ 2) := by
        have hs1 : ∑ x : {x : Z11 // norm11 x = n}, (z11SubTerm ∘ e2) ⟨n, x⟩ =
            ∑ x ∈ S11 n, if x.a % 3 = x.b % 3 then ((n : ℝ) ^ 2)⁻¹ else 0 := by
          refine Finset.sum_bij (fun x _ => x.1) ?_ ?_ ?_ ?_
          · intro x _; exact mem_S11.mpr x.2
          · intro _ _ _ _ h; exact Subtype.ext h
          · intro x hx; exact ⟨⟨x, mem_S11.mp hx⟩, Finset.mem_univ _, rfl⟩
          · intro x _
            have hx0 : x.1 ≠ 0 := fun h0 => hn (by rw [← x.2, h0]; decide)
            change z11SubTerm x.1 = _
            dsimp [z11SubTerm]
            by_cases hm : x.1.a % 3 = x.1.b % 3
            · rw [if_pos hm, if_neg (fun hc => hc.elim hx0 (fun h => h hm)), x.2]
            · rw [if_neg hm, if_pos (Or.inr hm)]
        rw [hs1, ← Finset.sum_filter, ← S11Sub, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
      rw [← hbij]
      exact hasSum_fintype _
  have houter := hsig.sigma hfib
  rw [← houter.tsum_eq]
  let tA : ℕ → ℝ := fun n => if 3 ∣ n then 0 else r0 n / ((n : ℝ) ^ 2)
  let tB : ℕ → ℝ := fun n => (chiNeg3 n : ℝ) * r0 n / ((n : ℝ) ^ 2)
  let tC : ℕ → ℝ := fun n => if 9 ∣ n then r0 (n / 9) / ((n : ℝ) ^ 2) else 0
  have hsplit : ∀ n : ℕ, ((S11Sub n).card : ℝ) / ((n : ℝ) ^ 2) =
      (1 / 2 : ℝ) * tA n - (1 / 2 : ℝ) * tB n + tC n := by
    intro n
    by_cases hn : n = 0
    · subst hn; simp [tA, tB, tC]
    · rw [S11Sub_card_cases n (Nat.one_le_iff_ne_zero.mpr hn)]
      dsimp [tA, tB, tC]
      by_cases h1 : n % 3 = 1
      · have hnd3 : ¬ (3 ∣ n) := by omega
        have hnd9 : ¬ (9 ∣ n) := by omega
        have hc : (chiNeg3 n : ℝ) = 1 := by simp [chiNeg3, h1]
        rw [if_pos h1, if_neg hnd3, if_neg hnd9, hc]; ring
      · rw [if_neg h1]
        by_cases h2 : n % 3 = 2
        · have hnd3 : ¬ (3 ∣ n) := by omega
          have hnd9 : ¬ (9 ∣ n) := by omega
          have hc : (chiNeg3 n : ℝ) = -1 := by simp [chiNeg3, h2]
          rw [if_pos h2, if_neg hnd3, if_neg hnd9, hc]; ring
        · have hd3 : 3 ∣ n := by omega
          have hc : (chiNeg3 n : ℝ) = 0 := by
            have h0 : n % 3 = 0 := by omega
            simp [chiNeg3, h0]
          rw [if_neg h2, if_pos hd3, hc]
          split_ifs <;> ring
  have hsA := summable_r0_not3_and_tsum.1
  have hsB := summable_r0_chiNeg3_and_tsum.1
  have hsC : Summable tC ∧ ∑' n : ℕ, tC n = (1 / 81 : ℝ) * ((π ^ 2 / 3) * LNeg11) := by
    have hr0 := summable_r0_div_sq_and_tsum
    have hbij : ∑' n : ℕ, tC n = (1 / 81 : ℝ) * ∑' k : ℕ, r0 k / ((k : ℝ) ^ 2) := by
      rw [← tsum_mul_left]
      refine tsum_eq_tsum_of_ne_zero_bij (fun k => 9 * k.1) ?_ ?_ ?_
      · intro k1 k2 heq; dsimp at heq; exact Subtype.ext (by omega)
      · intro n hn
        simp only [Function.mem_support, tC] at hn
        have h9 : 9 ∣ n := by by_contra h; rw [if_neg h] at hn; exact hn rfl
        have hmem : n / 9 ∈ Function.support (fun k : ℕ => (1 / 81 : ℝ) * (r0 k / ((k : ℝ) ^ 2))) := by
          simp only [Function.mem_support]
          intro h0
          apply hn
          rw [if_pos h9]
          have : (n : ℝ) = 9 * ((n / 9 : ℕ) : ℝ) := by exact_mod_cast (Nat.mul_div_cancel' h9).symm
          rw [this]
          have : r0 (n / 9) / ((9 * ((n / 9 : ℕ) : ℝ)) ^ 2) =
              (1 / 81 : ℝ) * (r0 (n / 9) / (((n / 9 : ℕ) : ℝ) ^ 2)) := by ring
          rw [this, h0]
        exact ⟨⟨n / 9, hmem⟩, Nat.mul_div_cancel' h9⟩
      · intro k
        dsimp [tC]
        rw [if_pos ⟨k.1, rfl⟩, Nat.mul_div_cancel_left k.1 (by decide : 0 < 9)]
        push_cast; ring
    have hsumC : Summable tC := by
      refine summable_of_sum_le (c := (1 / 81 : ℝ) * ∑' k : ℕ, r0 k / ((k : ℝ) ^ 2))
        (fun n => by dsimp [tC]; split_ifs <;> [exact div_nonneg (Nat.cast_nonneg _) (sq_nonneg _); exact le_rfl]) ?_
      intro s
      let M : ℕ := s.sup id + 1
      have hle : ∑ n ∈ s, tC n ≤ ∑ k ∈ Finset.range M, (1 / 81 : ℝ) * (r0 k / ((k : ℝ) ^ 2)) := by
        have h1 : ∑ n ∈ s, tC n = ∑ n ∈ s.filter (fun n => 9 ∣ n), tC n := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun n _ => by dsimp [tC]; split_ifs <;> rfl
        rw [h1]
        have h2 : ∑ n ∈ s.filter (fun n => 9 ∣ n), tC n =
            ∑ k ∈ (s.filter (fun n => 9 ∣ n)).image (fun n => n / 9),
              (1 / 81 : ℝ) * (r0 k / ((k : ℝ) ^ 2)) := by
          rw [Finset.sum_image]
          · refine Finset.sum_congr rfl fun n hn => ?_
            have h9 := (Finset.mem_filter.mp hn).2
            dsimp [tC]; rw [if_pos h9]
            have : (n : ℝ) = 9 * ((n / 9 : ℕ) : ℝ) := by exact_mod_cast (Nat.mul_div_cancel' h9).symm
            rw [this]; ring
          · intro n1 hn1 n2 hn2 heq
            have h91 := (Finset.mem_filter.mp hn1).2
            have h92 := (Finset.mem_filter.mp hn2).2
            dsimp at heq
            rw [← Nat.mul_div_cancel' h91, ← Nat.mul_div_cancel' h92, heq]
        rw [h2]
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ =>
          mul_nonneg (by norm_num) (div_nonneg (Nat.cast_nonneg _) (sq_nonneg _)))
        intro k hk
        obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hk
        exact Finset.mem_range.mpr (Nat.lt_succ_of_le (le_trans (Nat.div_le_self n 9)
          (Finset.le_sup (f := id) (Finset.mem_filter.mp hn).1)))
      exact hle.trans ((hr0.1.mul_left (1 / 81 : ℝ)).sum_le_tsum (Finset.range M)
        (fun k _ => mul_nonneg (by norm_num) (div_nonneg (Nat.cast_nonneg _) (sq_nonneg _))) |>.trans_eq
        (tsum_mul_left))
    exact ⟨hsumC, hbij.trans (by rw [hr0.2])⟩
  rw [tsum_congr hsplit]
  rw [((hsA.mul_left (1 / 2 : ℝ)).sub (hsB.mul_left (1 / 2 : ℝ))).tsum_add hsC.1]
  rw [(hsA.mul_left (1 / 2 : ℝ)).tsum_sub (hsB.mul_left (1 / 2 : ℝ))]
  rw [tsum_mul_left, tsum_mul_left, summable_r0_not3_and_tsum.2, summable_r0_chiNeg3_and_tsum.2,
    hsC.2, Z0_eq]
  ring

theorem Ereal_diff_tau0_formula :
    (11 / 4 : ℝ) * Z0 - (99 / 4 : ℝ) * Zsub =
      -(22 * π ^ 2 / 9) * LNeg11 + (18 * π ^ 2 / Real.sqrt 33) * LNeg3 := by
  rw [Zsub_eq, Z0_eq, L33_eq]
  have hsq : Real.sqrt 33 ≠ 0 := by positivity
  field_simp [hsq]
  ring

end Sun2506Part5

end Sun2506Part5Sec

section Sun2506FinalBridge

open Filter Topology

namespace Sun2506Bridge

private lemma eq_of_hasDerivAt_zero_Ioc {g : ℝ → ℝ} {a b : ℝ}
    (hg : ∀ u ∈ Set.Ioc a b, HasDerivAt g 0 u)
    {s t : ℝ} (hs : s ∈ Set.Ioc a b) (ht : t ∈ Set.Ioc a b) : g s = g t := by
  have hlt : ∀ x y : ℝ, x ∈ Set.Ioc a b → y ∈ Set.Ioc a b → x < y → g x = g y := by
    intro x y hx hy hxy
    have hcont : ContinuousOn g (Set.Icc x y) := fun u hu =>
      (hg u ⟨lt_of_lt_of_le hx.1 hu.1, le_trans hu.2 hy.2⟩).continuousAt.continuousWithinAt
    have hdiff : ∀ u ∈ Set.Ioo x y, HasDerivAt g 0 u := fun u hu =>
      hg u ⟨lt_trans hx.1 hu.1, le_trans hu.2.le hy.2⟩
    obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope g (fun _ => 0) hxy hcont hdiff
    have hne : y - x ≠ 0 := (sub_pos.mpr hxy).ne'
    have h0 : g y - g x = 0 := by
      have := (div_eq_zero_iff.mp hc.symm).resolve_right hne
      exact this
    linarith
  rcases lt_trichotomy s t with h | rfl | h
  · exact hlt s t hs ht h
  · rfl
  · exact (hlt t s ht hs h).symm

private lemma E4Real_eq_series {t : ℝ} (ht : 0 < t) :
    Sun2506.E4Real t = 1 + 240 * ∑' N : ℕ, (ArithmeticFunction.sigma 3 (N + 1) : ℝ) *
      (-Real.exp (-2 * Real.pi * t)) ^ (N + 1) := by
  have hq : Function.Periodic.qParam (1 : ℝ) (Sun2506.tauLine3 t ht) =
      ((-Real.exp (-2 * Real.pi * t) : ℝ) : ℂ) := by
    simp only [Function.Periodic.qParam, Complex.ofReal_one, div_one, Sun2506.tauLine3]
    have hexp : 2 * Real.pi * Complex.I * (1 / 2 + Complex.I * (t : ℂ)) =
        (Real.pi * Complex.I) + ((-2 * Real.pi * t : ℝ) : ℂ) := by
      push_cast; linear_combination 2 * (Real.pi : ℂ) * (t : ℂ) * Complex.I_sq
    rw [hexp, Complex.exp_add, Complex.exp_pi_mul_I, ← Complex.ofReal_exp]
    push_cast; ring
  have h4 := Sun2506.E4_qSeries_eq (Sun2506.tauLine3 t ht)
  rw [hq] at h4
  have hre : Sun2506.E4Real t = ((ModularForm.E₄ : UpperHalfPlane → ℂ) (Sun2506.tauLine3 t ht)).re := by
    simp [Sun2506.E4Real, ht]
  rw [hre, h4]
  have hmap : (∑' N : ℕ, (ArithmeticFunction.sigma 3 (N + 1) : ℂ) *
      ((-Real.exp (-2 * Real.pi * t) : ℝ) : ℂ) ^ (N + 1)) =
      ((∑' N : ℕ, (ArithmeticFunction.sigma 3 (N + 1) : ℝ) *
        (-Real.exp (-2 * Real.pi * t)) ^ (N + 1) : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]
    refine tsum_congr fun N => by push_cast; rfl
  rw [hmap]
  simp

private lemma calE4Real_eq {t : ℝ} (ht : 0 < t) :
    Sun2506Part4.calE4Real t = (9 * Sun2506.E4m3Real t - Sun2506.E4Real t) / 8 := by
  rw [Sun2506Part4.calE4Real, Sun2506.E4m3Real_eq_series ht, E4Real_eq_series ht]
  have h3 : (∑' N : ℕ, (ArithmeticFunction.sigma 3 (N + 1) : ℝ) *
      (-Real.exp (-6 * Real.pi * t)) ^ (N + 1)) =
      ∑' N : ℕ, (ArithmeticFunction.sigma 3 (N + 1) : ℝ) *
        (-Real.exp (-2 * Real.pi * t)) ^ (3 * (N + 1)) := by
    refine tsum_congr fun N => ?_
    congr 1
    rw [pow_mul]
    congr 1
    have hcube : (-Real.exp (-2 * Real.pi * t)) ^ 3 = -Real.exp (-6 * Real.pi * t) := by
      have h1 : (-Real.exp (-2 * Real.pi * t)) ^ 3 = -(Real.exp (-2 * Real.pi * t) ^ 3) := by ring
      rw [h1, ← Real.exp_nat_mul]
      congr 2; ring
    exact hcube.symm
  rw [h3]; ring

private lemma D2F_eq_Phi2 {t : ℝ} (ht1 : Sun2506.t1Val < t) (ht0 : t ≤ Sun2506.t0Val) :
    Sun2506.D2F_fn t = Sun2506Part4.Phi2 t := by
  let g2 : ℝ → ℝ := fun s => Sun2506.D2F_fn s - Sun2506Part4.Phi2 s
  have hderiv : ∀ s ∈ Set.Ioc Sun2506.t1Val Sun2506.t0Val, HasDerivAt g2 0 s := by
    intro s hs
    have hs_pos : 0 < s := lt_trans Sun2506.t1Val_pos hs.1
    have h1 := Sun2506.hasDerivAt_D2F_fn hs.1 hs.2
    have h2 := Sun2506Part4.hasDerivAt_Phi2 hs_pos
    rw [calE4Real_eq hs_pos] at h2
    exact (h1.fun_sub h2).congr_deriv (sub_self _)
  have hconst : ∀ s ∈ Set.Ioc Sun2506.t1Val Sun2506.t0Val, g2 s = g2 t :=
    fun s hs => eq_of_hasDerivAt_zero_Ioc hderiv hs ⟨ht1, ht0⟩
  have htend0 : Tendsto g2 (𝓝[>] Sun2506.t1Val) (𝓝 0) := by
    have h1 := Sun2506.tendsto_F_DF_D2F_t1.2.2
    have h2 : Tendsto Sun2506Part4.Phi2 (𝓝[>] Sun2506.t1Val) (𝓝 0) := by
      have h0 : Sun2506Part4.Phi2 Sun2506.t1Val = 0 := Sun2506Part4.Phi2_t1
      rw [← h0]
      exact (Sun2506Part4.hasDerivAt_Phi2 Sun2506.t1Val_pos).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds
    simpa [g2] using h1.sub h2
  have htend_c : Tendsto g2 (𝓝[>] Sun2506.t1Val) (𝓝 (g2 t)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT Sun2506.t1Val_lt_t0Val] with s hs
    exact (hconst s ⟨hs.1, hs.2.le⟩).symm
  have h0 : g2 t = 0 := tendsto_nhds_unique htend_c htend0
  exact sub_eq_zero.mp h0

private lemma H_t0_eq_Phi_t0 :
    Sun2506.H_fn Sun2506.t0Val = Sun2506Part4.Phi Sun2506.t0Val := by
  let g1 : ℝ → ℝ := fun s => (-2 * Real.pi * s) * Sun2506.H_fn s - (-2 * Real.pi * s) * Sun2506Part4.Phi s
  have hderiv : ∀ s ∈ Set.Ioc Sun2506.t1Val Sun2506.t0Val, HasDerivAt g1 0 s := by
    intro s hs
    have hs_pos : 0 < s := lt_trans Sun2506.t1Val_pos hs.1
    have h1 := Sun2506.hasDerivAt_L_mul_H_fn hs.1 hs.2
    have h2 := Sun2506Part4.hasDerivAt_L_mul_Phi hs_pos
    rw [D2F_eq_Phi2 hs.1 hs.2] at h1
    exact (h1.fun_sub h2).congr_deriv (sub_self _)
  have hconst : ∀ s ∈ Set.Ioc Sun2506.t1Val Sun2506.t0Val, g1 s = g1 Sun2506.t0Val :=
    fun s hs => eq_of_hasDerivAt_zero_Ioc hderiv hs ⟨Sun2506.t1Val_lt_t0Val, le_rfl⟩
  have htend0 : Tendsto g1 (𝓝[>] Sun2506.t1Val) (𝓝 0) := by
    have hL : Tendsto (fun s : ℝ => -2 * Real.pi * s) (𝓝[>] Sun2506.t1Val) (𝓝 (-2 * Real.pi * Sun2506.t1Val)) :=
      ((continuous_const.mul continuous_id).tendsto Sun2506.t1Val).mono_left nhdsWithin_le_nhds
    have hH := Sun2506.tendsto_F_DF_D2F_t1.2.1
    have hPhi : Tendsto Sun2506Part4.Phi (𝓝[>] Sun2506.t1Val) (𝓝 0) := by
      have h0 : Sun2506Part4.Phi Sun2506.t1Val = 0 := Sun2506Part4.Phi_t1
      rw [← h0]
      exact Sun2506Part4.hasDerivAt_Phi_t1.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hsub := (hL.mul hH).sub (hL.mul hPhi)
    simpa [g1] using hsub
  have htend_c : Tendsto g1 (𝓝[>] Sun2506.t1Val) (𝓝 (g1 Sun2506.t0Val)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT Sun2506.t1Val_lt_t0Val] with s hs
    exact (hconst s ⟨hs.1, hs.2.le⟩).symm
  have h0 : g1 Sun2506.t0Val = 0 := tendsto_nhds_unique htend_c htend0
  have hL0 : -2 * Real.pi * Sun2506.t0Val ≠ 0 := by
    have : 0 < 2 * Real.pi * Sun2506.t0Val := by positivity [Real.pi_pos, Sun2506.t0Val_pos]
    linarith
  have hmul : (-2 * Real.pi * Sun2506.t0Val) * (Sun2506.H_fn Sun2506.t0Val - Sun2506Part4.Phi Sun2506.t0Val) = 0 := by
    dsimp [g1] at h0; linarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hL0)

private lemma Ereal_mul3_tau0_eq :
    Sun2506Part4.Ereal (Sun2506Part4.mul3 (Sun2506Part4.tauLine Sun2506.t0Val Sun2506.t0Val_pos)) =
      (11 / 4 : ℝ) * Sun2506Part5.Z0 := by
  unfold Sun2506Part4.Ereal Sun2506Part5.Z0
  rw [← tsum_mul_left]
  let e : ℤ × ℤ ≃ ℤ × ℤ :=
    { toFun := fun p => (p.2 + p.1, p.1)
      invFun := fun q => (q.2, q.1 - q.2)
      left_inv := fun ⟨m, n⟩ => by ext <;> [rfl; ring]
      right_inv := fun ⟨a, b⟩ => by ext <;> [ring; rfl] }
  symm
  rw [← e.tsum_eq]
  refine tsum_congr fun ⟨m, n⟩ => ?_
  have h0 : e (m, n) = (0, 0) ↔ (m, n) = (0, 0) := by
    constructor
    · intro h
      have h1 : n + m = 0 := congrArg Prod.fst h
      have h2 : m = 0 := congrArg Prod.snd h
      exact Prod.ext h2 (by omega)
    · rintro ⟨rfl, rfl⟩; rfl
  unfold Sun2506Part4.ErealTerm
  by_cases hp : (m, n) = (0, 0)
  · rw [if_pos hp, if_pos (h0.mpr hp), mul_zero]
  · rw [if_neg hp, if_neg (fun h => hp (h0.mp h))]
    have him : (Sun2506Part4.mul3 (Sun2506Part4.tauLine Sun2506.t0Val Sun2506.t0Val_pos)).im ^ 2 = 11 / 4 := by
      have hs11 : Real.sqrt 11 ^ 2 = 11 := Real.sq_sqrt (by norm_num)
      have h1 : (Sun2506Part4.tauLine Sun2506.t0Val Sun2506.t0Val_pos).im = Real.sqrt 11 / 6 := by
        simp [Sun2506Part4.tauLine, Sun2506.t0Val]
      rw [Sun2506Part4.mul3_im, h1]
      linear_combination (1 / 4 : ℝ) * hs11
    have hnorm : ‖(m : ℂ) * (Sun2506Part4.mul3 (Sun2506Part4.tauLine Sun2506.t0Val Sun2506.t0Val_pos) : ℂ) + (n : ℂ)‖ ^ 4 =
        (((n + m : ℤ) : ℝ) ^ 2 + ((n + m : ℤ) : ℝ) * (m : ℝ) + 3 * (m : ℝ) ^ 2) ^ 2 := by
      have hsq : ‖(m : ℂ) * (Sun2506Part4.mul3 (Sun2506Part4.tauLine Sun2506.t0Val Sun2506.t0Val_pos) : ℂ) + (n : ℂ)‖ ^ 2 =
          ((n + m : ℤ) : ℝ) ^ 2 + ((n + m : ℤ) : ℝ) * (m : ℝ) + 3 * (m : ℝ) ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        have hs11 : Real.sqrt 11 ^ 2 = 11 := Real.sq_sqrt (by norm_num)
        simp [Sun2506Part4.mul3_coe, Sun2506Part4.tauLine, Sun2506.t0Val]
        linear_combination (1 / 4 : ℝ) * (m : ℝ) ^ 2 * hs11
      calc ‖(m : ℂ) * (Sun2506Part4.mul3 (Sun2506Part4.tauLine Sun2506.t0Val Sun2506.t0Val_pos) : ℂ) + (n : ℂ)‖ ^ 4
          = (‖(m : ℂ) * (Sun2506Part4.mul3 (Sun2506Part4.tauLine Sun2506.t0Val Sun2506.t0Val_pos) : ℂ) + (n : ℂ)‖ ^ 2) ^ 2 := by ring
        _ = _ := by rw [hsq]
    rw [him, hnorm]
    dsimp [e]
    simp only [div_eq_mul_inv]

private lemma Ereal_tau0_eq :
    Sun2506Part4.Ereal (Sun2506Part4.tauLine Sun2506.t0Val Sun2506.t0Val_pos) =
      (99 / 4 : ℝ) * Sun2506Part5.Zsub := by
  unfold Sun2506Part4.Ereal Sun2506Part5.Zsub
  rw [← tsum_mul_left]
  refine tsum_congr fun ⟨m, n⟩ => ?_
  unfold Sun2506Part4.ErealTerm
  by_cases hp : (m, n) = (0, 0)
  · rw [if_pos hp, if_pos hp, mul_zero]
  · rw [if_neg hp, if_neg hp]
    have him : (Sun2506Part4.tauLine Sun2506.t0Val Sun2506.t0Val_pos).im ^ 2 = 11 / 36 := by
      have hs11 : Real.sqrt 11 ^ 2 = 11 := Real.sq_sqrt (by norm_num)
      have h1 : (Sun2506Part4.tauLine Sun2506.t0Val Sun2506.t0Val_pos).im = Real.sqrt 11 / 6 := by
        simp [Sun2506Part4.tauLine, Sun2506.t0Val]
      rw [h1]; linear_combination (1 / 36 : ℝ) * hs11
    have hnorm : ‖(m : ℂ) * (Sun2506Part4.tauLine Sun2506.t0Val Sun2506.t0Val_pos : ℂ) + (n : ℂ)‖ ^ 4 =
        ((5 * (m : ℝ) ^ 2 + 9 * (m : ℝ) * (n : ℝ) + 9 * (n : ℝ) ^ 2) ^ 2) / 81 := by
      have hsq : ‖(m : ℂ) * (Sun2506Part4.tauLine Sun2506.t0Val Sun2506.t0Val_pos : ℂ) + (n : ℂ)‖ ^ 2 =
          (5 * (m : ℝ) ^ 2 + 9 * (m : ℝ) * (n : ℝ) + 9 * (n : ℝ) ^ 2) / 9 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        have hs11 : Real.sqrt 11 ^ 2 = 11 := Real.sq_sqrt (by norm_num)
        simp [Sun2506Part4.tauLine, Sun2506.t0Val]
        linear_combination (1 / 36 : ℝ) * (m : ℝ) ^ 2 * hs11
      calc ‖(m : ℂ) * (Sun2506Part4.tauLine Sun2506.t0Val Sun2506.t0Val_pos : ℂ) + (n : ℂ)‖ ^ 4
          = (‖(m : ℂ) * (Sun2506Part4.tauLine Sun2506.t0Val Sun2506.t0Val_pos : ℂ) + (n : ℂ)‖ ^ 2) ^ 2 := by ring
        _ = ((5 * (m : ℝ) ^ 2 + 9 * (m : ℝ) * (n : ℝ) + 9 * (n : ℝ) ^ 2) / 9) ^ 2 := by rw [hsq]
        _ = _ := by ring
    rw [him, hnorm, div_div_eq_mul_div, div_eq_mul_inv]
    ring

theorem sun_main :
    HasSum (fun k : ℕ => OMA.S_arxiv_2506_01870.term (k + 1))
      (320 * (11 / 3 * Real.sqrt 33 * OMA.S_arxiv_2506_01870.LNeg11 -
        27 * OMA.S_arxiv_2506_01870.LNeg3)) := by
  have h1 := Sun2506.sun_hasSum_eq_H_t0
  have hL3 : Sun2506Part5.LNeg3 = OMA.S_arxiv_2506_01870.LNeg3 := rfl
  have hL11 : Sun2506Part5.LNeg11 = OMA.S_arxiv_2506_01870.LNeg11 := rfl
  have hval : -64 * Real.sqrt 33 * Sun2506.H_fn Sun2506.t0Val =
      320 * (11 / 3 * Real.sqrt 33 * OMA.S_arxiv_2506_01870.LNeg11 -
        27 * OMA.S_arxiv_2506_01870.LNeg3) := by
    rw [H_t0_eq_Phi_t0, Sun2506Part4.Phi, dif_pos Sun2506.t0Val_pos,
      Ereal_mul3_tau0_eq, Ereal_tau0_eq, Sun2506Part5.Ereal_diff_tau0_formula, hL3, hL11]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hs33 : Real.sqrt 33 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp [hpi, hs33]
    ring
  rw [hval] at h1
  exact h1

end Sun2506Bridge

end Sun2506FinalBridge

theorem OMA.solution : type_of% @OMA.S_arxiv_2506_01870.main := by
  exact Sun2506Bridge.sun_main
