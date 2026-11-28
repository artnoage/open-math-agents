import OMAStatements.S_mo_197896

open MeasureTheory Set Filter
open scoped Topology Interval

namespace Sonnet197896

open OMA.S_mo_197896

noncomputable def hh (k : ℕ) (a : ℝ) : ℝ := ∫ b in a..1, ((b ^ (k+1))⁻¹)

noncomputable def qq (k : ℕ) (a : ℝ) : ℝ := (1 - a) * ((k:ℝ) + 2 - ((k:ℝ) + 1) * a)

noncomputable def ker (k : ℕ) (F f : ℝ → ℝ) (s : ℝ) : ℝ :=
  ((k:ℝ)+1) * ((k:ℝ)+2) * s * F s ^ (2*k+1) * f s * (qq k (F s) - hh k (F s))

lemma F_strict {T : ℝ} {F f : ℝ → ℝ} (hD : Distribution T F f) : StrictMonoOn F (Icc 0 T) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc 0 T) hD.cdf_cont.continuousOn
  intro x hx
  rw [interior_Icc] at hx
  rw [(hD.hasDeriv x hx).deriv]
  exact hD.density_pos x (Ioo_subset_Icc_self hx)

lemma F_pos {T : ℝ} {F f : ℝ → ℝ} (hT : 0 < T) (hD : Distribution T F f) :
    ∀ x ∈ Ioc 0 T, 0 < F x := by
  intro x hx
  have := F_strict hD ⟨le_rfl, hT.le⟩ ⟨hx.1.le, hx.2⟩ hx.1
  rwa [hD.left] at this

lemma F_lt_one {T : ℝ} {F f : ℝ → ℝ} (hT : 0 < T) (hD : Distribution T F f) :
    ∀ x ∈ Ico 0 T, F x < 1 := by
  intro x hx
  have := F_strict hD ⟨hx.1, hx.2.le⟩ ⟨hT.le, le_rfl⟩ hx.2
  rwa [hD.right] at this

lemma hh_one (k : ℕ) : hh k 1 = 0 := by simp [hh]

lemma hh_int (k : ℕ) {a : ℝ} (ha : 0 < a) :
    IntervalIntegrable (fun b : ℝ => (b ^ (k+1))⁻¹) volume a 1 := by
  apply ContinuousOn.intervalIntegrable
  intro b hb
  have hb0 : 0 < b := by
    rcases Set.mem_uIcc.mp hb with h | h
    · exact ha.trans_le h.1
    · exact h.1.trans_lt' zero_lt_one |>.trans_le le_rfl
  exact (ContinuousAt.inv₀ (f := fun b : ℝ => b ^ (k+1)) (by fun_prop) (pow_ne_zero _ hb0.ne')).continuousWithinAt

lemma hh_deriv (k : ℕ) {a : ℝ} (ha : 0 < a) :
    HasDerivAt (hh k) (-((a ^ (k+1))⁻¹)) a := by
  have hc : ContinuousOn (fun b : ℝ => (b ^ (k+1))⁻¹) (Ioi 0) := by
    intro b hb
    exact (ContinuousAt.inv₀ (f := fun b : ℝ => b ^ (k+1)) (by fun_prop) (pow_ne_zero _ (ne_of_gt (Set.mem_Ioi.mp hb)))).continuousWithinAt
  exact intervalIntegral.integral_hasDerivAt_left (hh_int k ha)
    (hc.stronglyMeasurableAtFilter isOpen_Ioi a ha)
    (hc.continuousAt (isOpen_Ioi.mem_nhds ha))

lemma hh_bounds (k : ℕ) {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) :
    0 ≤ hh k a ∧ hh k a ≤ (a ^ (k+1))⁻¹ := by
  constructor
  · apply intervalIntegral.integral_nonneg ha1
    intro b hb
    have : 0 < b := ha.trans_le hb.1
    positivity
  · have h1 : hh k a ≤ ∫ b in a..1, (a ^ (k+1))⁻¹ := by
      apply intervalIntegral.integral_mono_on ha1 (hh_int k ha) intervalIntegrable_const
      intro b hb
      have hb0 : 0 < b := ha.trans_le hb.1
      apply inv_anti₀ (by positivity)
      exact pow_le_pow_left₀ ha.le hb.1 _
    rw [intervalIntegral.integral_const] at h1
    simp only [smul_eq_mul] at h1
    have : (1 - a) * (a ^ (k+1))⁻¹ ≤ (a ^ (k+1))⁻¹ := by
      have : 0 < (a ^ (k+1))⁻¹ := by positivity
      nlinarith
    linarith

lemma hh_large (k : ℕ) {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) : -Real.log a ≤ hh k a := by
  have h1 : ∫ b in a..1, b⁻¹ ≤ hh k a := by
    apply intervalIntegral.integral_mono_on ha1
    · apply ContinuousOn.intervalIntegrable
      intro b hb
      have hb0 : 0 < b := ha.trans_le (by rcases Set.mem_uIcc.mp hb with h | h; exact h.1; linarith [h.1, h.2])
      exact (continuousAt_inv₀ hb0.ne').continuousWithinAt
    · exact hh_int k ha
    · intro b hb
      have hb0 : 0 < b := ha.trans_le hb.1
      have : b ^ (k+1) ≤ b := by
        calc b ^ (k+1) ≤ b ^ 1 := pow_le_pow_of_le_one hb0.le hb.2 (by omega)
          _ = b := pow_one b
      exact inv_anti₀ (by positivity) this
  rw [integral_inv (by
    rw [Set.uIcc_of_le ha1]; intro h; exact absurd h.1 (not_le.mpr ha))] at h1
  simpa using h1

noncomputable def phiF (k : ℕ) (c : ℝ) : ℝ :=
  -(c ^ (2*k+2) * hh k c) / (2*((k:ℝ)+1)) - c ^ (k+2) / (2*((k:ℝ)+1)*((k:ℝ)+2))
    + ((k:ℝ)+2) * c ^ (2*k+2) / (2*((k:ℝ)+1)) - c ^ (2*k+3)
    + ((k:ℝ)+1) * c ^ (2*k+4) / (2*(k:ℝ)+4)

noncomputable def EE (k : ℕ) (c : ℝ) : ℝ :=
  hh k c + c * (c ^ (k+1))⁻¹ / ((k:ℝ)+2) - ((k:ℝ)+2) + 2*((k:ℝ)+1)*c
    - ((k:ℝ)+1)^2 * c^2 / ((k:ℝ)+2)

lemma phiF_deriv (k : ℕ) {c : ℝ} (hc : 0 < c) :
    HasDerivAt (phiF k) (c ^ (2*k+1) * (qq k c - hh k c)) c := by
  have h1 := ((hasDerivAt_pow (2*k+2) c).mul (hh_deriv k hc)).neg.div_const (2*((k:ℝ)+1))
  have h2 := (hasDerivAt_pow (k+2) c).div_const (2*((k:ℝ)+1)*((k:ℝ)+2))
  have h3 := ((hasDerivAt_pow (2*k+2) c).const_mul ((k:ℝ)+2)).div_const (2*((k:ℝ)+1))
  have h4 := hasDerivAt_pow (2*k+3) c
  have h5 := ((hasDerivAt_pow (2*k+4) c).const_mul ((k:ℝ)+1)).div_const (2*(k:ℝ)+4)
  have h := (((h1.sub h2).add h3).sub h4).add h5
  refine HasDerivAt.congr_deriv (f := phiF k) h ?_
  have hk : (0:ℝ) < (k:ℝ) + 1 := by positivity
  have hk2 : (0:ℝ) < (k:ℝ) + 2 := by positivity
  simp only [qq]
  push_cast
  field_simp
  ring

lemma EE_deriv (k : ℕ) {c : ℝ} (hc : 0 < c) :
    HasDerivAt (EE k)
      (2*((k:ℝ)+1)/((k:ℝ)+2) * (((k:ℝ)+2) - ((k:ℝ)+1)*c - (c ^ (k+1))⁻¹)) c := by
  have hp : c ^ (k+1) ≠ 0 := pow_ne_zero _ hc.ne'
  have h1 := (((hasDerivAt_id c).mul ((hasDerivAt_pow (k+1) c).inv hp)).div_const ((k:ℝ)+2))
  have h2 := (hh_deriv k hc).add h1
  have h3 := (h2.sub_const ((k:ℝ)+2)).add ((hasDerivAt_id c).const_mul (2*((k:ℝ)+1)))
  have h4 := h3.sub (((hasDerivAt_pow 2 c).const_mul (((k:ℝ)+1)^2)).div_const ((k:ℝ)+2))
  refine HasDerivAt.congr_deriv (f := EE k) h4 ?_
  have hk2 : (0:ℝ) < (k:ℝ) + 2 := by positivity
  simp only [id_eq, Pi.inv_apply, Nat.add_sub_cancel]
  push_cast
  field_simp
  ring

lemma phiF_eq (k : ℕ) {c : ℝ} (hc : 0 < c) :
    phiF k c = -(c ^ (2*k+2) / (2*((k:ℝ)+1))) * EE k c := by
  have hk : (0:ℝ) < (k:ℝ) + 1 := by positivity
  have hk2 : (0:ℝ) < (k:ℝ) + 2 := by positivity
  simp only [phiF, EE]
  field_simp
  ring

lemma e_neg (k : ℕ) {c : ℝ} (hc : 0 < c) (hc1 : c < 1) :
    ((k:ℝ)+2) - ((k:ℝ)+1)*c - (c ^ (k+1))⁻¹ < 0 := by
  have hb := one_add_mul_le_pow (a := 1/c - 1) (by
    have : 1 ≤ 1/c := by rw [le_div_iff₀ hc]; linarith
    linarith) (k+1)
  have heq : (1 + (1/c - 1)) ^ (k+1) = (c ^ (k+1))⁻¹ := by
    rw [show (1 + (1/c - 1)) = c⁻¹ by ring, inv_pow]
  rw [heq] at hb
  push_cast at hb
  have h2 : 2 < c + 1/c := by
    have : 1/c + c - 2 = (1-c)^2/c := by field_simp; ring
    have : 0 < (1-c)^2/c := by apply div_pos; nlinarith; exact hc
    linarith
  have hk : (0:ℝ) < (k:ℝ) + 1 := by positivity
  nlinarith

lemma EE_one (k : ℕ) : EE k 1 = 0 := by
  have hk2 : (0:ℝ) < (k:ℝ) + 2 := by positivity
  simp only [EE, hh_one]
  field_simp
  ring

lemma EE_pos (k : ℕ) {c : ℝ} (hc : 0 < c) (hc1 : c < 1) : 0 < EE k c := by
  have hanti : StrictAntiOn (EE k) (Ioc 0 1) := by
    apply strictAntiOn_of_deriv_neg (convex_Ioc 0 1)
    · intro x hx
      exact (EE_deriv k hx.1).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ioc] at hx
      rw [(EE_deriv k hx.1).deriv]
      have := e_neg k hx.1 hx.2
      have hk : (0:ℝ) < (k:ℝ) + 1 := by positivity
      have hk2 : (0:ℝ) < (k:ℝ) + 2 := by positivity
      have : 0 < 2*((k:ℝ)+1)/((k:ℝ)+2) := by positivity
      nlinarith
  have := hanti ⟨hc, hc1.le⟩ ⟨zero_lt_one, le_rfl⟩ hc1
  rwa [EE_one] at this

lemma phiF_neg (k : ℕ) {c : ℝ} (hc : 0 < c) (hc1 : c < 1) : phiF k c < 0 := by
  rw [phiF_eq k hc]
  have := EE_pos k hc hc1
  have hk : (0:ℝ) < (k:ℝ) + 1 := by positivity
  have : 0 < c ^ (2*k+2) / (2*((k:ℝ)+1)) := by positivity
  nlinarith

lemma ker2_int (k : ℕ) {T : ℝ} {F f : ℝ → ℝ} (hT : 0 < T) (hD : Distribution T F f) :
    IntervalIntegrable (fun s => ((k:ℝ)+1) * ((k:ℝ)+2) * s * F s ^ (2*k+1) * f s * hh k (F s))
      volume 0 T := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le]
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0:ℝ)) (b := T)).exists_bound_of_continuousOn hD.density_cont
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 ⟨le_rfl, hT.le⟩)
  have hcont : ContinuousOn (fun s => ((k:ℝ)+1) * ((k:ℝ)+2) * s * F s ^ (2*k+1) * f s * hh k (F s))
      (Ioc 0 T) := by
    have h1 : ContinuousOn (fun s => ((k:ℝ)+1) * ((k:ℝ)+2) * s * F s ^ (2*k+1) * f s) (Ioc 0 T) :=
      ((by fun_prop : Continuous (fun s : ℝ => ((k:ℝ)+1) * ((k:ℝ)+2) * s)).continuousOn.mul
        ((hD.cdf_cont.pow _).continuousOn)).mul (hD.density_cont.mono Ioc_subset_Icc_self)
    have h2 : ContinuousOn (fun s => hh k (F s)) (Ioc 0 T) := fun s hs =>
      ((hh_deriv k (F_pos hT hD s hs)).continuousAt.comp hD.cdf_cont.continuousAt).continuousWithinAt
    exact h1.mul h2
  refine Integrable.mono' (g := fun _ => ((k:ℝ)+1) * ((k:ℝ)+2) * T * M) (integrable_const _)
    (hcont.aestronglyMeasurable measurableSet_Ioc) ?_
  refine ae_restrict_of_forall_mem measurableSet_Ioc (fun s hs => ?_)
  have hFs := F_pos hT hD s hs
  have hF1 := hD.cdf_le_one s
  obtain ⟨hh0, hh1⟩ := hh_bounds k hFs hF1
  have hfs : ‖f s‖ ≤ M := hM s ⟨hs.1.le, hs.2⟩
  have hfs' : 0 < f s := hD.density_pos s ⟨hs.1.le, hs.2⟩
  have hs0 := hs.1
  have hsT := hs.2
  rw [Real.norm_of_nonneg (by positivity)]
  rw [Real.norm_of_nonneg hfs'.le] at hfs
  have hkey : F s ^ (2*k+1) * hh k (F s) ≤ 1 := by
    calc F s ^ (2*k+1) * hh k (F s) ≤ F s ^ (2*k+1) * (F s ^ (k+1))⁻¹ :=
          mul_le_mul_of_nonneg_left hh1 (by positivity)
      _ = F s ^ k := by
          have : F s ^ (k+1) ≠ 0 := by positivity
          field_simp
          ring
      _ ≤ 1 := pow_le_one₀ hFs.le hF1
  have hC : 0 ≤ ((k:ℝ)+1) * ((k:ℝ)+2) := by positivity
  calc ((k:ℝ)+1) * ((k:ℝ)+2) * s * F s ^ (2*k+1) * f s * hh k (F s)
      = (((k:ℝ)+1) * ((k:ℝ)+2)) * s * f s * (F s ^ (2*k+1) * hh k (F s)) := by ring
    _ ≤ (((k:ℝ)+1) * ((k:ℝ)+2)) * T * M * 1 := by
        apply mul_le_mul _ hkey (by positivity) (by positivity)
        apply mul_le_mul _ hfs hfs'.le (by positivity)
        exact mul_le_mul_of_nonneg_left hsT hC
    _ = _ := by ring

lemma ker1_int (k : ℕ) {T : ℝ} {F f : ℝ → ℝ} (hD : Distribution T F f) :
    ContinuousOn (fun s => ((k:ℝ)+1) * ((k:ℝ)+2) * s * F s ^ (2*k+1) * f s * qq k (F s)) (Icc 0 T) := by
  have h1 : ContinuousOn (fun s => ((k:ℝ)+1) * ((k:ℝ)+2) * s * F s ^ (2*k+1) * f s) (Icc 0 T) :=
    ((by fun_prop : Continuous (fun s : ℝ => ((k:ℝ)+1) * ((k:ℝ)+2) * s)).continuousOn.mul
      ((hD.cdf_cont.pow _).continuousOn)).mul hD.density_cont
  have h2 : Continuous (fun s => qq k (F s)) := by
    unfold qq; have := hD.cdf_cont; fun_prop
  exact h1.mul h2.continuousOn

lemma hh_ftc (k : ℕ) {T : ℝ} {F f : ℝ → ℝ} (hT : 0 < T) (hD : Distribution T F f) {s : ℝ}
    (hs : s ∈ Ioc 0 T) : ∫ x in s..T, f x * (F x ^ (k+1))⁻¹ = hh k (F s) := by
  have hFpos : ∀ x ∈ Icc s T, 0 < F x := fun x hx => F_pos hT hD x ⟨hs.1.trans_le hx.1, hx.2⟩
  have hcont : ContinuousOn (fun x => hh k (F x)) (Icc s T) := fun x hx =>
    ((hh_deriv k (hFpos x hx)).continuousAt.comp hD.cdf_cont.continuousAt).continuousWithinAt
  have hder : ∀ x ∈ Ioo s T, HasDerivAt (fun x => hh k (F x)) (-(f x * (F x ^ (k+1))⁻¹)) x := by
    intro x hx
    have hx' : x ∈ Ioo 0 T := ⟨hs.1.trans hx.1, hx.2⟩
    have := (hh_deriv k (hFpos x (Ioo_subset_Icc_self hx))).comp x (hD.hasDeriv x hx')
    refine HasDerivAt.congr_deriv this ?_
    ring
  have hint : IntervalIntegrable (fun x => -(f x * (F x ^ (k+1))⁻¹)) volume s T := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hs.2]
    exact ((hD.density_cont.mono (Icc_subset_Icc hs.1.le le_rfl)).mul
      (ContinuousOn.inv₀ ((hD.cdf_cont.continuousOn).pow _)
        (fun x hx => pow_ne_zero _ (hFpos x hx).ne'))).neg
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.2 hcont hder hint
  rw [intervalIntegral.integral_neg, hD.right, hh_one] at this
  linarith

lemma HG_eq (k : ℕ) {F f : ℝ → ℝ} {x s : ℝ} (hx : F x ≠ 0) :
    maxDensity k F f x * (givenCDF k F x s * s * givenDensity k F f x s)
      = ((k:ℝ)+1) * ((k:ℝ)+2) * s * f s * f x * (F s ^ (2*k+1) / F x ^ (k+1)) := by
  unfold maxDensity givenCDF givenDensity
  have : F x ^ (k+1) ≠ 0 := pow_ne_zero _ hx
  field_simp
  ring

noncomputable def Hfun (k : ℕ) (F f : ℝ → ℝ) (t x s : ℝ) : ℝ :=
  if s ≤ min t x then maxDensity k F f x * (givenCDF k F x s * s * givenDensity k F f x s) else 0

lemma Hfun_int (k : ℕ) {T : ℝ} {F f : ℝ → ℝ} (hT : 0 < T) (hD : Distribution T F f) (t : ℝ) :
    Integrable (Function.uncurry (Hfun k F f t))
      ((volume.restrict (Ioc 0 T)).prod (volume.restrict (Ioc 0 T))) := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0:ℝ)) (b := T)).exists_bound_of_continuousOn hD.density_cont
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 ⟨le_rfl, hT.le⟩)
  have hFm : Measurable F := hD.cdf_cont.measurable
  have hfm : Measurable f := hD.density_meas
  refine Integrable.mono' (g := fun _ => ((k:ℝ)+1) * ((k:ℝ)+2) * T * M * M) (integrable_const _)
    ?_ ?_
  · apply Measurable.aestronglyMeasurable
    unfold Function.uncurry Hfun maxDensity givenCDF givenDensity
    refine Measurable.ite (measurableSet_le measurable_snd (measurable_const.min measurable_fst))
      ?_ measurable_const
    fun_prop
  · rw [Measure.prod_restrict]
    refine ae_restrict_of_forall_mem (measurableSet_Ioc.prod measurableSet_Ioc) ?_
    rintro ⟨x, s⟩ ⟨hx, hs⟩
    change ‖Hfun k F f t x s‖ ≤ ((k:ℝ)+1) * ((k:ℝ)+2) * T * M * M
    have hC : 0 ≤ ((k:ℝ)+1) * ((k:ℝ)+2) * T * M * M := by positivity
    by_cases hc : s ≤ min t x
    · have hsx : s ≤ x := hc.trans (min_le_right _ _)
      unfold Hfun
      rw [if_pos hc]
      have hFx := F_pos hT hD x hx
      have hFs := F_pos hT hD s hs
      rw [HG_eq k hFx.ne']
      have hfs : ‖f s‖ ≤ M := hM s ⟨hs.1.le, hs.2⟩
      have hfx : ‖f x‖ ≤ M := hM x ⟨hx.1.le, hx.2⟩
      have hfs' := hD.density_pos s ⟨hs.1.le, hs.2⟩
      have hfx' := hD.density_pos x ⟨hx.1.le, hx.2⟩
      rw [Real.norm_of_nonneg hfs'.le] at hfs
      rw [Real.norm_of_nonneg hfx'.le] at hfx
      have hs0 := hs.1
      have hsT := hs.2
      have hratio : F s ^ (2*k+1) / F x ^ (k+1) ≤ 1 := by
        rw [div_le_one (pow_pos hFx _)]
        have h1 : F s ≤ F x := hD.cdf_mono hsx
        calc F s ^ (2*k+1) ≤ F s ^ (k+1) := pow_le_pow_of_le_one hFs.le (hD.cdf_le_one s) (by omega)
          _ ≤ F x ^ (k+1) := pow_le_pow_left₀ hFs.le h1 _
      have hr0 : 0 ≤ F s ^ (2*k+1) / F x ^ (k+1) := by positivity
      rw [Real.norm_of_nonneg (by positivity)]
      calc ((k:ℝ)+1) * ((k:ℝ)+2) * s * f s * f x * (F s ^ (2*k+1) / F x ^ (k+1))
          ≤ ((k:ℝ)+1) * ((k:ℝ)+2) * T * M * M * 1 := by
            apply mul_le_mul _ hratio hr0 (by positivity)
            apply mul_le_mul _ hfx hfx'.le (by positivity)
            apply mul_le_mul _ hfs hfs'.le (by positivity)
            exact mul_le_mul_of_nonneg_left hsT (by positivity)
        _ = _ := by ring
    · unfold Hfun
      rw [if_neg hc]
      simpa using hC

lemma B_formula (k : ℕ) {T : ℝ} {F f : ℝ → ℝ} (hT : 0 < T) (hD : Distribution T F f)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    ∫ x in 0..T, maxDensity k F f x *
        ∫ s in 0..min t x, givenCDF k F x s * s * givenDensity k F f x s
      = ∫ s in 0..t, ((k:ℝ)+1) * ((k:ℝ)+2) * s * F s ^ (2*k+1) * f s * hh k (F s) := by
  have step1 : ∀ x ∈ Ioc 0 T, maxDensity k F f x *
        ∫ s in 0..min t x, givenCDF k F x s * s * givenDensity k F f x s
      = ∫ s in Ioc 0 T, Hfun k F f t x s := by
    intro x hx
    have hu : 0 ≤ min t x := le_min ht.1 hx.1.le
    have huT : min t x ≤ T := (min_le_left _ _).trans ht.2
    rw [intervalIntegral.integral_of_le hu, ← integral_const_mul]
    have hH : ∀ s, Hfun k F f t x s = (Iic (min t x)).indicator
        (fun s => maxDensity k F f x * (givenCDF k F x s * s * givenDensity k F f x s)) s := by
      intro s
      unfold Hfun
      by_cases h : s ≤ min t x
      · simp [Set.indicator, h]
      · simp [Set.indicator, h]
    simp_rw [hH]
    rw [setIntegral_indicator measurableSet_Iic]
    have hset : Ioc 0 T ∩ Iic (min t x) = Ioc 0 (min t x) := by
      ext s
      simp only [mem_inter_iff, mem_Ioc, mem_Iic]
      constructor
      · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
      · rintro ⟨h1, h3⟩; exact ⟨⟨h1, h3.trans huT⟩, h3⟩
    rw [hset]
  rw [intervalIntegral.integral_of_le hT.le, setIntegral_congr_fun measurableSet_Ioc step1,
    integral_integral_swap (Hfun_int k hT hD t)]
  have step3 : ∀ s ∈ Ioc 0 T, ∫ x in Ioc 0 T, Hfun k F f t x s =
      (Iic t).indicator (fun s => ((k:ℝ)+1) * ((k:ℝ)+2) * s * F s ^ (2*k+1) * f s * hh k (F s)) s := by
    intro s hs
    by_cases hst : s ≤ t
    · rw [Set.indicator_of_mem (show s ∈ Iic t from hst)]
      have hpt : ∀ x ∈ Ioc 0 T, Hfun k F f t x s =
          (Ici s).indicator (fun x => ((k:ℝ)+1) * ((k:ℝ)+2) * s * F s ^ (2*k+1) * f s *
            (f x * (F x ^ (k+1))⁻¹)) x := by
        intro x hx
        unfold Hfun
        by_cases hsx : s ≤ x
        · rw [if_pos (le_min hst hsx), Set.indicator_of_mem (show x ∈ Ici s from hsx),
            HG_eq k (F_pos hT hD x hx).ne']
          rw [div_eq_mul_inv]; ring
        · rw [if_neg (fun h => hsx (h.trans (min_le_right _ _))),
            Set.indicator_of_notMem (show x ∉ Ici s from hsx)]
      rw [setIntegral_congr_fun measurableSet_Ioc hpt, setIntegral_indicator measurableSet_Ici]
      have hset : Ioc 0 T ∩ Ici s = Icc s T := by
        ext x
        simp only [mem_inter_iff, mem_Ioc, mem_Ici, mem_Icc]
        constructor
        · rintro ⟨⟨_, h2⟩, h3⟩; exact ⟨h3, h2⟩
        · rintro ⟨h1, h2⟩; exact ⟨⟨hs.1.trans_le h1, h2⟩, h1⟩
      rw [hset, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hs.2,
        intervalIntegral.integral_const_mul, hh_ftc k hT hD hs]
    · rw [Set.indicator_of_notMem (show s ∉ Iic t from hst)]
      have : ∀ x ∈ Ioc 0 T, Hfun k F f t x s = 0 := by
        intro x hx
        unfold Hfun
        rw [if_neg]
        intro h
        exact hst (h.trans (min_le_left _ _))
      rw [setIntegral_congr_fun measurableSet_Ioc this]
      simp
  rw [setIntegral_congr_fun measurableSet_Ioc step3, setIntegral_indicator measurableSet_Iic,
    intervalIntegral.integral_of_le ht.1]
  have hset : Ioc 0 T ∩ Iic t = Ioc 0 t := by
    ext s
    simp only [mem_inter_iff, mem_Ioc, mem_Iic]
    constructor
    · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
    · rintro ⟨h1, h3⟩; exact ⟨⟨h1, h3.trans ht.2⟩, h3⟩
  rw [hset]

lemma gap_closed (k : ℕ) {T : ℝ} {F f : ℝ → ℝ} (hT : 0 < T) (hD : Distribution T F f) :
    ∀ t ∈ Icc 0 T, gap k F f T t = ∫ s in 0..t, ker k F f s := by
  intro t ht
  have hsub : uIcc (0:ℝ) t ⊆ Icc 0 T := by
    rw [Set.uIcc_of_le ht.1]; exact Icc_subset_Icc le_rfl ht.2
  have hA : (∫ s in 0..t, secondCDF k F s * s * secondDensity k F f s) =
      ∫ s in 0..t, ((k:ℝ)+1) * ((k:ℝ)+2) * s * F s ^ (2*k+1) * f s * qq k (F s) := by
    congr 1
    funext s
    unfold secondCDF secondDensity qq
    ring
  have h1 : IntervalIntegrable
      (fun s => ((k:ℝ)+1) * ((k:ℝ)+2) * s * F s ^ (2*k+1) * f s * qq k (F s)) volume 0 t :=
    ContinuousOn.intervalIntegrable ((ker1_int k hD).mono hsub)
  have h2 := (ker2_int k hT hD).mono_set (by
    rw [Set.uIcc_of_le ht.1, Set.uIcc_of_le hT.le]; exact Icc_subset_Icc le_rfl ht.2)
  unfold gap
  rw [hA, B_formula k hT hD ht, ← intervalIntegral.integral_sub h1 h2]
  congr 1
  funext s
  unfold ker
  ring

lemma ker_integrable (k : ℕ) {T : ℝ} {F f : ℝ → ℝ} (hT : 0 < T) (hD : Distribution T F f) :
    IntervalIntegrable (ker k F f) volume 0 T := by
  have h1 : IntervalIntegrable (fun s => ((k:ℝ)+1) * ((k:ℝ)+2) * s * F s ^ (2*k+1) * f s * qq k (F s))
      volume 0 T := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hT.le]
    exact ker1_int k hD
  have := h1.sub (ker2_int k hT hD)
  convert this using 1
  funext s
  unfold ker
  ring

lemma gap_cont (k : ℕ) {T : ℝ} {F f : ℝ → ℝ} (hT : 0 < T) (hD : Distribution T F f) :
    ContinuousOn (gap k F f T) (Icc 0 T) := by
  have := intervalIntegral.continuousOn_primitive_interval' (ker_integrable k hT hD)
    (Set.left_mem_uIcc (a := (0:ℝ)) (b := T))
  rw [Set.uIcc_of_le hT.le] at this
  exact this.congr (fun t ht => gap_closed k hT hD t ht)

lemma phiF_one (k : ℕ) : phiF k 1 = 0 := by
  have hk : (0:ℝ) < (k:ℝ) + 1 := by positivity
  have hk2 : (0:ℝ) < (k:ℝ) + 2 := by positivity
  have hk4 : (0:ℝ) < 2*(k:ℝ) + 4 := by positivity
  simp only [phiF, hh_one]
  field_simp
  ring

lemma phiF_cont (k : ℕ) : ContinuousOn (phiF k) (Icc 0 1) := by
  intro c hc
  rcases hc.1.eq_or_lt with h0 | hpos
  · subst h0
    have hP : ContinuousWithinAt (fun c : ℝ => c ^ (2*k+2) * hh k c) (Icc 0 1) 0 := by
      have : Tendsto (fun c : ℝ => c ^ (2*k+2) * hh k c) (𝓝[Icc 0 1] 0) (𝓝 0) := by
        apply squeeze_zero' (g := fun c : ℝ => c ^ (k+1))
        · filter_upwards [self_mem_nhdsWithin] with c hc
          rcases hc.1.eq_or_lt with h | h
          · subst h; simp
          · exact mul_nonneg (by positivity) (hh_bounds k h hc.2).1
        · filter_upwards [self_mem_nhdsWithin] with c hc
          rcases hc.1.eq_or_lt with h | h
          · subst h; simp
          · have hb := (hh_bounds k h hc.2).2
            calc c ^ (2*k+2) * hh k c ≤ c ^ (2*k+2) * (c ^ (k+1))⁻¹ :=
                  mul_le_mul_of_nonneg_left hb (by positivity)
              _ = c ^ (k+1) := by
                  have : c ^ (k+1) ≠ 0 := by positivity
                  field_simp
                  ring
        · have := ((continuous_pow (k+1)).tendsto (0:ℝ)).mono_left (nhdsWithin_le_nhds (s := Icc (0:ℝ) 1))
          simpa using this
      simpa [ContinuousWithinAt, hh] using this
    have hE : phiF k = fun c => -(c ^ (2*k+2) * hh k c) / (2*((k:ℝ)+1)) +
        (-(c ^ (k+2) / (2*((k:ℝ)+1)*((k:ℝ)+2))) + ((k:ℝ)+2) * c ^ (2*k+2) / (2*((k:ℝ)+1))
          - c ^ (2*k+3) + ((k:ℝ)+1) * c ^ (2*k+4) / (2*(k:ℝ)+4)) := by
      funext c; simp only [phiF]; ring
    rw [hE]
    exact (hP.neg.div_const _).add (Continuous.continuousWithinAt (by fun_prop))
  · exact (phiF_deriv k hpos).continuousAt.continuousWithinAt

lemma Psi_cont (k : ℕ) {T : ℝ} {F f : ℝ → ℝ} (hD : Distribution T F f) :
    ContinuousOn (fun s => phiF k (F s)) (Icc 0 T) :=
  (phiF_cont k).comp hD.cdf_cont.continuousOn (fun s _ => ⟨hD.cdf_nonneg s, hD.cdf_le_one s⟩)

lemma gap_neg (k : ℕ) {T : ℝ} {F f : ℝ → ℝ} (hT : 0 < T) (hD : Distribution T F f) :
    ∃ t0 ∈ Ioo 0 T, gap k F f T t0 < 0 := by
  set a0 : ℝ := Real.exp (-((k:ℝ)+3)) with ha0
  have ha0pos : 0 < a0 := Real.exp_pos _
  have hev : ∀ᶠ x in 𝓝 (0:ℝ), F x < a0 :=
    hD.cdf_cont.continuousAt.eventually_lt continuousAt_const (by rw [hD.left]; exact ha0pos)
  obtain ⟨ε, hε, hεF⟩ := Metric.eventually_nhds_iff.mp hev
  set t0 := min (ε/2) (T/2) with ht0
  have ht0pos : 0 < t0 := lt_min (by linarith) (by linarith)
  have ht0T : t0 < T := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  refine ⟨t0, ⟨ht0pos, ht0T⟩, ?_⟩
  rw [gap_closed k hT hD t0 ⟨ht0pos.le, ht0T.le⟩]
  have hint : IntervalIntegrable (ker k F f) volume 0 t0 :=
    (ker_integrable k hT hD).mono_set (by
      rw [Set.uIcc_of_le ht0pos.le, Set.uIcc_of_le hT.le]
      exact Icc_subset_Icc le_rfl ht0T.le)
  have := intervalIntegral.intervalIntegral_pos_of_pos_on (f := fun s => - ker k F f s) hint.neg ?_ ht0pos
  · rw [intervalIntegral.integral_neg] at this
    linarith
  · intro s hs
    have hFs : 0 < F s := F_pos hT hD s ⟨hs.1, hs.2.le.trans ht0T.le⟩
    have hFlt : F s < a0 := by
      apply hεF
      rw [Real.dist_eq, sub_zero, abs_of_pos hs.1]
      have : t0 ≤ ε/2 := min_le_left _ _
      linarith [hs.2]
    have hF1 : F s ≤ 1 := hD.cdf_le_one s
    have hlog : Real.log (F s) < -((k:ℝ)+3) := by
      rw [Real.log_lt_iff_lt_exp hFs]; exact hFlt
    have hhh := hh_large k hFs hF1
    have hq : qq k (F s) ≤ (k:ℝ) + 2 := by
      unfold qq
      have hk : (0:ℝ) ≤ k := Nat.cast_nonneg k
      nlinarith [mul_nonneg (hD.cdf_nonneg s) (show 0 ≤ 2*(k:ℝ)+3-((k:ℝ)+1)*F s by nlinarith)]
    have hneg : qq k (F s) - hh k (F s) < 0 := by linarith
    have hfpos := hD.density_pos s ⟨hs.1.le, hs.2.le.trans ht0T.le⟩
    have hs0 : 0 < s := hs.1
    have : ker k F f s < 0 := by
      unfold ker
      exact mul_neg_of_pos_of_neg (by positivity) hneg
    linarith

lemma gap_pos (k : ℕ) {T : ℝ} {F f : ℝ → ℝ} (hT : 0 < T) (hD : Distribution T F f) :
    0 < gap k F f T T := by
  have hC : 0 < ((k:ℝ)+1)*((k:ℝ)+2) := by positivity
  rw [gap_closed k hT hD T ⟨hT.le, le_rfl⟩]
  have hΨc := Psi_cont k hD
  have hΨint : ∀ b ∈ Icc 0 T, IntervalIntegrable (fun s => phiF k (F s)) volume 0 b := by
    intro b hb
    apply ContinuousOn.intervalIntegrable
    apply hΨc.mono
    rw [Set.uIcc_of_le hb.1]
    exact Icc_subset_Icc le_rfl hb.2
  set u : ℝ → ℝ := fun s => s * phiF k (F s) - ∫ x in 0..s, phiF k (F x) with hu
  have hu_cont : ContinuousOn u (Icc 0 T) := by
    apply ContinuousOn.sub
    · exact continuousOn_id.mul hΨc
    · have := intervalIntegral.continuousOn_primitive_interval' (hΨint T ⟨hT.le, le_rfl⟩) Set.left_mem_uIcc
      rwa [Set.uIcc_of_le hT.le] at this
  have hu_der : ∀ s ∈ Ioo 0 T, HasDerivAt u (ker k F f s / (((k:ℝ)+1)*((k:ℝ)+2))) s := by
    intro s hs
    have hsI : s ∈ Icc 0 T := Ioo_subset_Icc_self hs
    have hFs : 0 < F s := F_pos hT hD s ⟨hs.1, hs.2.le⟩
    have h1 : HasDerivAt (fun s => phiF k (F s))
        (F s ^ (2*k+1) * (qq k (F s) - hh k (F s)) * f s) s :=
      (phiF_deriv k hFs).comp s (hD.hasDeriv s hs)
    have hnhds : Icc 0 T ∈ 𝓝 s := Icc_mem_nhds hs.1 hs.2
    have h2 : HasDerivAt (fun s => ∫ x in 0..s, phiF k (F x)) (phiF k (F s)) s :=
      intervalIntegral.integral_hasDerivAt_right (hΨint s hsI)
        ((hΨc.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo s hs)
        (hΨc.continuousAt hnhds)
    have h3 := ((hasDerivAt_id s).mul h1).sub h2
    refine HasDerivAt.congr_deriv h3 ?_
    unfold ker
    field_simp
    simp only [id_eq]
    ring
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT.le hu_cont hu_der
    ((ker_integrable k hT hD).div_const _)
  have hneg : ∫ x in 0..T, phiF k (F x) < 0 := by
    have := intervalIntegral.intervalIntegral_pos_of_pos_on (f := fun s => - phiF k (F s))
      (hΨint T ⟨hT.le, le_rfl⟩).neg (fun s hs =>
        neg_pos.mpr (phiF_neg k (F_pos hT hD s ⟨hs.1, hs.2.le⟩) (F_lt_one hT hD s ⟨hs.1.le, hs.2⟩))) hT
    rw [intervalIntegral.integral_neg] at this
    linarith
  rw [intervalIntegral.integral_div] at hFTC
  have hu0 : u 0 = 0 := by simp [hu]
  have huT : u T = - ∫ x in 0..T, phiF k (F x) := by
    simp only [hu, hD.right, phiF_one]; ring
  rw [hu0, huT] at hFTC
  have : (∫ x in 0..T, ker k F f x) = (((k:ℝ)+1)*((k:ℝ)+2)) * (-∫ x in 0..T, phiF k (F x)) := by
    field_simp at hFTC ⊢
    linarith
  rw [this]
  nlinarith

theorem sonnet_197896 : ∀ (k : ℕ) (T : ℝ) (F f : ℝ → ℝ), 0 < T → Distribution T F f →
    ∃ t ∈ Ioo 0 T, gap k F f T t = 0 := by
  intro k T F f hT hD
  obtain ⟨t0, ht0, hneg⟩ := gap_neg k hT hD
  have hpos := gap_pos k hT hD
  have hc : ContinuousOn (gap k F f T) (Icc t0 T) :=
    (gap_cont k hT hD).mono (Icc_subset_Icc ht0.1.le le_rfl)
  obtain ⟨t, ht, h0⟩ := intermediate_value_Ioo ht0.2.le hc ⟨hneg, hpos⟩
  exact ⟨t, ⟨ht0.1.trans ht.1, ht.2⟩, h0⟩


end Sonnet197896

theorem OMA.solution : type_of% @OMA.S_mo_197896.main := Sonnet197896.sonnet_197896
