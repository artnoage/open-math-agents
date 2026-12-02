import OMAStatements.S_arxiv_2611_17706
import Mathlib

open Filter
open MeasureTheory hiding average
open scoped BigOperators Topology

namespace OMA.R_arxiv_2611_17706_R1

open OMA.S_arxiv_2611_17706

noncomputable section

local instance (p : ℕ) [Fact p.Prime] : MeasurableSpace (Distinguished p) := borel _
local instance (p : ℕ) [Fact p.Prime] : BorelSpace (Distinguished p) := ⟨rfl⟩

private abbrev Coeff (p : ℕ) [Fact p.Prime] (d : ℕ) :=
  Fin d → {a : ℤ_[p] // ‖a‖ < 1}

private def precisionResidues {p : ℕ} [Fact p.Prime] {d : ℕ} (m : ℕ)
    (x : Fin d → {a : ℤ_[p] // ‖a‖ < 1}) : Fin d → ZMod (p ^ m) :=
  fun i ↦ PadicInt.toZModPow m (x i).val

private def precisionTest {p : ℕ} [Fact p.Prime] (K m : ℕ)
    (f : ∀ d : ℕ, (Fin d → ZMod (p ^ m)) → ℝ) (P : Distinguished p) : ℝ :=
  if P.1 ≤ K then f P.1 (precisionResidues m P.2) else 0

private def characterFamily {p : ℕ} [Fact p.Prime] (i : ℕ)
    (F : ℕ → Finset QuadraticDatum) (P : QuadraticDatum → Distinguished p) : Prop :=
  (∀ D θ, θ ∈ F D ↔ InFamily p i θ ∧ θ.1 ≤ D) ∧
  ∀ θ, InFamily p i θ → IsCharacterPolynomial i θ (P θ)

/-- The additive Haar matrix factors and their probability limit. -/
def H1 : Prop :=
  ∀ (p : ℕ) (hp : Fact p.Prime), letI := hp
    2 < p → Nonempty (MatrixLimit p)

/-- Finite conductor families and distinguished factors of their character series. -/
def H2 : Prop :=
  ∀ (p : ℕ) (hp : Fact p.Prime), letI := hp
    2 < p → ∀ i : ℕ, i < p - 1 →
      ∃ (F : ℕ → Finset QuadraticDatum) (P : QuadraticDatum → Distinguished p),
        characterFamily i F P

/-- Finite-precision coefficient frequencies, tested on finitely many exact degrees. -/
def H3 : Prop :=
  ∀ (p : ℕ) (hp : Fact p.Prime), letI := hp
    2 < p → ∀ (M : MatrixLimit p) (i : ℕ), i < p - 1 →
      ∀ (F : ℕ → Finset QuadraticDatum) (P : QuadraticDatum → Distinguished p),
        characterFamily i F P →
        ∀ (K m : ℕ) (f : ∀ d : ℕ, (Fin d → ZMod (p ^ m)) → ℝ),
          Tendsto (fun D ↦ average (F D) (fun θ ↦ precisionTest K m f (P θ)))
            atTop (𝓝 (∫ Q, precisionTest K m f Q ∂M.law))

/-- Uniform moments of the degree, indexed by conductor cutoff. -/
def H4 : Prop :=
  ∀ (p : ℕ) (hp : Fact p.Prime), letI := hp
    2 < p → ∀ (i : ℕ), i < p - 1 →
      ∀ (F : ℕ → Finset QuadraticDatum) (P : QuadraticDatum → Distinguished p),
        characterFamily i F P →
        ∀ k : ℕ, ∃ C : ℝ, ∀ D, average (F D) (fun θ ↦ ((P θ).1 : ℝ)^k) ≤ C

theorem average_error (F : Finset QuadraticDatum) (f g χ : QuadraticDatum → ℝ)
    (δ B : ℝ) (hδ : 0 ≤ δ) (hB : 0 ≤ B)
    (hp : ∀ x, |f x - g x| ≤ δ + B * (1 - χ x)) :
    |average F f - average F g| ≤ δ + B * (1 - average F χ) := by
  by_cases hempty : F = ∅
  · subst F
    simp [average]
    linarith
  have hn : 0 < (F.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hempty)
  unfold average
  rw [← sub_div, ← Finset.sum_sub_distrib, abs_div, abs_of_pos hn]
  apply (div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) hn.le).trans
  apply (div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ ↦ hp x) hn.le).trans
  have hs : (∑ x ∈ F, (δ + B * (1 - χ x))) =
      (F.card : ℝ) * δ + B * ((F.card : ℝ) - ∑ x ∈ F, χ x) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
    simp
  rw [hs]
  apply le_of_eq
  field_simp

theorem integral_error {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] (f g χ : X → ℝ)
    (hf : Integrable f μ) (hg : Integrable g μ) (hχ : Integrable χ μ)
    (δ B : ℝ) (hp : ∀ x, |f x - g x| ≤ δ + B * (1 - χ x)) :
    |(∫ x, f x ∂μ) - (∫ x, g x ∂μ)| ≤ δ + B * (1 - ∫ x, χ x ∂μ) := by
  rw [← integral_sub hf hg]
  have hnorm := norm_integral_le_integral_norm (μ := μ) (fun x ↦ f x - g x)
  simp only [Real.norm_eq_abs] at hnorm
  refine hnorm.trans ?_
  have hconst (c : ℝ) : ∫ _x : X, c ∂μ = c := by simp
  calc
    _ ≤ ∫ x, δ + B * (1 - χ x) ∂μ :=
      integral_mono ((hf.sub hg).abs)
        ((integrable_const δ).add (((integrable_const (1 : ℝ)).sub hχ).const_mul B)) hp
    _ = _ := by
      have hsub : Integrable (fun x ↦ 1 - χ x) μ := (integrable_const _).sub hχ
      have hmul : Integrable (fun x ↦ B * (1 - χ x)) μ := hsub.const_mul B
      rw [integral_add (integrable_const δ) hmul, integral_const_mul,
        integral_sub (integrable_const (1 : ℝ)) hχ, hconst, hconst]

theorem precision_continuous {p : ℕ} [Fact p.Prime]
    (loc : ∀ (d m : ℕ) (x : Fin d → {a : ℤ_[p] // ‖a‖ < 1}),
      ∀ᶠ y in 𝓝 x, precisionResidues m y = precisionResidues m x)
    (K m : ℕ) (f : ∀ d : ℕ, (Fin d → ZMod (p ^ m)) → ℝ) :
    Continuous (precisionTest K m f) := by
  apply continuous_sigma
  intro d
  by_cases hd : d ≤ K
  · simp only [precisionTest, hd, if_true]
    refine continuous_iff_continuousAt.2 fun x ↦ ContinuousAt.congr
      (continuousAt_const (y := f d (precisionResidues m x))) ?_
    filter_upwards [loc d m x] with y hy
    exact congrArg (f d) hy.symm
  · simpa only [precisionTest, hd, if_false] using continuous_const

theorem integrable_precision {p : ℕ} [Fact p.Prime] (μ : Measure (Distinguished p))
    [IsProbabilityMeasure μ]
    (loc : ∀ (d m : ℕ) (x : Fin d → {a : ℤ_[p] // ‖a‖ < 1}),
      ∀ᶠ y in 𝓝 x, precisionResidues m y = precisionResidues m x)
    (K m : ℕ) (f : ∀ d : ℕ, (Fin d → ZMod (p ^ m)) → ℝ) (B : ℝ)
    (hb : ∀ Q : Distinguished p, |precisionTest K m f Q| ≤ B) :
    Integrable (precisionTest K m f) μ := by
  let ψ := BoundedContinuousFunction.mkOfBound
    ⟨precisionTest K m f, precision_continuous loc K m f⟩ (B + B) (fun x y ↦ by
      change dist (precisionTest K m f x) (precisionTest K m f y) ≤ _
      rw [Real.dist_eq]
      exact (abs_sub _ _).trans (add_le_add (hb x) (hb y)))
  exact ψ.integrable μ

theorem cutoff_tendsto {p : ℕ} [Fact p.Prime] (μ : Measure (Distinguished p))
    [IsProbabilityMeasure μ] :
    Tendsto (fun K : ℕ ↦ ∫ Q, precisionTest K 0 (fun _ _ ↦ 1) Q ∂μ) atTop (𝓝 1) := by
  let s (K : ℕ) : Set (Distinguished p) := {Q | Q.1 ≤ K}
  have hmeas (K : ℕ) : MeasurableSet (s K) := by
    have hc : Continuous (Sigma.fst : Distinguished p → ℕ) :=
      continuous_sigma fun _ ↦ continuous_const
    exact measurableSet_Iic.preimage hc.measurable
  have hs (K : ℕ) : (∫ Q, precisionTest K 0 (fun _ _ ↦ 1) Q ∂μ) = (μ (s K)).toReal := by
    have heq : precisionTest K 0 (fun _ _ ↦ 1) = (s K).indicator 1 := by
      funext Q
      classical
      simp only [precisionTest, Set.indicator_apply, Pi.one_apply, s, Set.mem_ofPred_eq]
    rw [heq, integral_indicator_one (hmeas K)]
    rfl
  simp_rw [hs]
  have hmono : Monotone s := fun _ _ hab _ ha ↦ le_trans ha hab
  have hu : (⋃ K, s K) = Set.univ := by
    ext Q
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    exact ⟨Q.1, show Q.1 ≤ Q.1 from le_rfl⟩
  have ht := tendsto_measure_iUnion_atTop (μ := μ) hmono
  rw [hu, IsProbabilityMeasure.measure_univ] at ht
  have ht' := (ENNReal.continuousAt_toReal ENNReal.one_ne_top).tendsto.comp ht
  rw [ENNReal.toReal_one] at ht'
  exact ht'


section

open Metric

variable (p : ℕ) [Fact p.Prime]

local instance : CompactSpace {a : ℤ_[p] // ‖a‖ < 1} := by
  have h : IsClosed {a : ℤ_[p] | ‖a‖ < 1} := by
    simpa [Metric.ball, dist_zero_right] using
      (IsUltrametricDist.isClosed_ball (0 : ℤ_[p]) 1)
  exact isCompact_iff_compactSpace.mp h.isCompact

theorem residue_eq_iff_dist_le (m : ℕ) (x y : ℤ_[p]) :
    PadicInt.toZModPow m x = PadicInt.toZModPow m y ↔
      dist x y ≤ (p : ℝ) ^ (-(m : ℤ)) := by
  rw [dist_eq_norm, PadicInt.norm_le_pow_iff_mem_span_pow, ← PadicInt.ker_toZModPow,
    RingHom.mem_ker, map_sub, sub_eq_zero]

theorem residue_refines {d m n : ℕ} (hmn : m ≤ n) (P Q : Coeff p d)
    (h : precisionResidues (p := p) n P = precisionResidues (p := p) n Q) : precisionResidues (p := p) m P = precisionResidues (p := p) m Q := by
  ext i
  have h' := congrFun h i
  change PadicInt.toZModPow n (P i).val = PadicInt.toZModPow n (Q i).val at h'
  change PadicInt.toZModPow m (P i).val = PadicInt.toZModPow m (Q i).val
  rw [← PadicInt.cast_toZModPow m n hmn (P i).val,
    ← PadicInt.cast_toZModPow m n hmn (Q i).val, h']

theorem residue_locally_constant {d : ℕ} (m : ℕ) (P : Coeff p d) :
    ∃ δ > 0, ∀ Q : Coeff p d, dist P Q < δ → precisionResidues (p := p) m P = precisionResidues (p := p) m Q := by
  refine ⟨(p : ℝ) ^ (-(m : ℤ)), zpow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _, ?_⟩
  intro Q h
  ext i
  apply (residue_eq_iff_dist_le p m _ _).mpr
  exact le_of_lt ((dist_pi_lt_iff (zpow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _)).mp h i)

theorem finite_precision {d : ℕ} (Φ : Distinguished p → ℝ) (hΦ : Continuous Φ)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ m : ℕ, ∀ P Q : Coeff p d, precisionResidues (p := p) m P = precisionResidues (p := p) m Q →
      |Φ ⟨d, P⟩ - Φ ⟨d, Q⟩| < ε := by
  have hu : UniformContinuous (fun P : Coeff p d ↦ Φ ⟨d, P⟩) :=
    CompactSpace.uniformContinuous_of_continuous (hΦ.comp continuous_sigmaMk)
  obtain ⟨δ, hδ, hδ'⟩ := Metric.uniformContinuous_iff.mp hu ε hε
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr (le_of_lt (by linarith : 0 < (p : ℝ))))
    (inv_lt_one_of_one_lt₀ hp)
  obtain ⟨m, hm⟩ := Filter.eventually_atTop.mp ((tendsto_order.1 ht).2 δ hδ)
  refine ⟨m, fun P Q h ↦ ?_⟩
  have hm' : (p : ℝ) ^ (-(m : ℤ)) < δ := by
    simpa [zpow_neg, zpow_natCast, inv_pow] using hm m le_rfl
  have hdist : dist P Q < δ := by
    apply (dist_pi_lt_iff hδ).2
    intro i
    have he := congrFun h i
    exact ((residue_eq_iff_dist_le p m _ _).mp he).trans_lt hm'
  simpa [Real.dist_eq] using hδ' hdist

end

theorem precision_approximation {p : ℕ} [Fact p.Prime] (K : ℕ)
    (Φ : BoundedContinuousFunction (Distinguished p) ℝ) (δ : ℝ) (hδ : 0 < δ)
    (unif : ∀ d : ℕ, ∃ m₀ : ℕ, ∀ m ≥ m₀,
      ∀ x y : Fin d → {a : ℤ_[p] // ‖a‖ < 1},
        precisionResidues m x = precisionResidues m y →
        |Φ ⟨d, x⟩ - Φ ⟨d, y⟩| < δ) :
    ∃ (m : ℕ) (f : ∀ d : ℕ, (Fin d → ZMod (p ^ m)) → ℝ),
      (∀ Q, |precisionTest K m f Q| ≤ ‖Φ‖) ∧
      ∀ Q, |Φ Q - precisionTest K m f Q| ≤
        δ + ‖Φ‖ * (1 - precisionTest K 0 (fun _ _ ↦ 1) Q) := by
  classical
  choose m₀ hm₀ using unif
  let m := (Finset.range (K + 1)).sup m₀
  let f (d : ℕ) (r : Fin d → ZMod (p ^ m)) : ℝ :=
    if h : ∃ x : Fin d → {a : ℤ_[p] // ‖a‖ < 1}, precisionResidues m x = r
      then Φ ⟨d, h.choose⟩ else 0
  have hb (d : ℕ) (r : Fin d → ZMod (p ^ m)) : |f d r| ≤ ‖Φ‖ := by
    unfold f
    split
    · exact (Real.norm_eq_abs _ ▸ Φ.norm_coe_le_norm _)
    · simp
  refine ⟨m, f, ?_, ?_⟩
  · intro Q
    unfold precisionTest
    split
    · exact hb _ _
    · simp
  · rintro ⟨d, x⟩
    by_cases hd : d ≤ K
    · have hdm : m₀ d ≤ m := Finset.le_sup (f := m₀) (Finset.mem_range.mpr (by omega))
      have hx : ∃ y : Fin d → {a : ℤ_[p] // ‖a‖ < 1},
          precisionResidues m y = precisionResidues m x := ⟨x, rfl⟩
      have h := hm₀ d m hdm x hx.choose hx.choose_spec.symm
      simpa only [precisionTest, hd, if_true, f, dif_pos hx, sub_self, mul_zero, add_zero]
        using h.le
    · simp only [precisionTest, hd, if_false, sub_zero, mul_one]
      have h := Φ.norm_coe_le_norm ⟨d, x⟩
      rw [Real.norm_eq_abs] at h
      linarith

theorem limit_of_precision {p : ℕ} [Fact p.Prime] (μ : Measure (Distinguished p))
    [IsProbabilityMeasure μ] (F : ℕ → Finset QuadraticDatum) (P : QuadraticDatum → Distinguished p)
    (loc : ∀ (d m : ℕ) (x : Fin d → {a : ℤ_[p] // ‖a‖ < 1}),
      ∀ᶠ y in 𝓝 x, precisionResidues m y = precisionResidues m x)
    (hprec : ∀ (K m : ℕ) (f : ∀ d : ℕ, (Fin d → ZMod (p ^ m)) → ℝ),
      Tendsto (fun D ↦ average (F D) (fun θ ↦ precisionTest K m f (P θ)))
        atTop (𝓝 (∫ Q, precisionTest K m f Q ∂μ)))
    (Φ : BoundedContinuousFunction (Distinguished p) ℝ)
    (unif : ∀ ε > 0, ∀ d : ℕ, ∃ m₀ : ℕ, ∀ m ≥ m₀,
      ∀ x y : Fin d → {a : ℤ_[p] // ‖a‖ < 1},
        precisionResidues m x = precisionResidues m y →
        |Φ ⟨d, x⟩ - Φ ⟨d, y⟩| < ε) :
    Tendsto (fun D ↦ average (F D) (fun θ ↦ Φ (P θ)))
      atTop (𝓝 (∫ Q, Φ Q ∂μ)) := by
  refine Metric.tendsto_atTop.2 fun ε hε ↦ ?_
  let B := ‖Φ‖
  let δ := ε / (10 * (B + 1))
  have hB : 0 ≤ B := norm_nonneg _
  have hdenom : 0 < 10 * (B + 1) := by positivity
  have hδ : 0 < δ := div_pos hε hdenom
  have hscale : 10 * (B + 1) * δ = ε := by
    dsimp only [δ]
    field_simp
  have hcut := (tendsto_order.1 (cutoff_tendsto μ)).1 (1 - δ) (by linarith)
  obtain ⟨K, hK⟩ := hcut.exists
  obtain ⟨m, f, hbf, hpoint⟩ := precision_approximation K Φ δ hδ (unif δ hδ)
  let χ := precisionTest (p := p) K 0 (fun _ _ ↦ 1)
  let ψ := precisionTest K m f
  have hχ : Integrable χ μ :=
    integrable_precision μ loc K 0 (fun _ _ ↦ 1) 1 (by
      intro Q
      simp only [precisionTest]
      split <;> norm_num)
  have hψ : Integrable ψ μ := integrable_precision μ loc K m f B hbf
  have hbound := integral_error μ Φ ψ χ (Φ.integrable μ) hψ hχ δ B hpoint
  obtain ⟨D₁, hD₁⟩ := Metric.tendsto_atTop.1 (hprec K 0 (fun _ _ ↦ 1)) δ hδ
  obtain ⟨D₂, hD₂⟩ := Metric.tendsto_atTop.1 (hprec K m f) δ hδ
  refine ⟨max D₁ D₂, fun D hD ↦ ?_⟩
  have e₁ : |average (F D) (fun θ ↦ χ (P θ)) - (∫ Q, χ Q ∂μ)| < δ := by
    simpa only [Real.dist_eq] using hD₁ D ((le_max_left _ _).trans hD)
  have e₂ : |average (F D) (fun θ ↦ ψ (P θ)) - (∫ Q, ψ Q ∂μ)| < δ := by
    simpa only [Real.dist_eq] using hD₂ D ((le_max_right _ _).trans hD)
  have hK' : 1 - δ < ∫ Q, χ Q ∂μ := hK
  have hev : 1 - average (F D) (fun θ ↦ χ (P θ)) ≤ 2 * δ := by
    linarith [(abs_lt.mp e₁).1]
  have hev' : 1 - (∫ Q, χ Q ∂μ) ≤ δ := by linarith
  have ea := (average_error (F D) (fun θ ↦ Φ (P θ)) (fun θ ↦ ψ (P θ))
    (fun θ ↦ χ (P θ)) δ B hδ.le hB (fun θ ↦ hpoint (P θ))).trans
      (add_le_add (le_refl δ) (mul_le_mul_of_nonneg_left hev hB))
  have ei := hbound.trans (add_le_add (le_refl δ) (mul_le_mul_of_nonneg_left hev' hB))
  rw [Real.dist_eq]
  obtain ⟨la, ua⟩ := abs_le.mp ea
  obtain ⟨li, ui⟩ := abs_le.mp ei
  obtain ⟨l₂, u₂⟩ := abs_lt.mp e₂
  have hsmall : 3 * δ + 3 * B * δ < ε := by
    linarith [show 10 * (B + 1) * δ = 10 * δ + 10 * B * δ by ring]
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

private theorem average_nonneg (F : Finset QuadraticDatum) (f : QuadraticDatum → ℝ)
    (hf : ∀ x ∈ F, 0 ≤ f x) : 0 ≤ average F f := by
  unfold average
  exact div_nonneg (Finset.sum_nonneg hf) (Nat.cast_nonneg _)

private theorem average_mono (F : Finset QuadraticDatum) (f g : QuadraticDatum → ℝ)
    (h : ∀ x ∈ F, f x ≤ g x) : average F f ≤ average F g := by
  unfold average
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum h) (Nat.cast_nonneg _)

private theorem average_add (F : Finset QuadraticDatum) (f g : QuadraticDatum → ℝ) :
    average F (fun x ↦ f x + g x) = average F f + average F g := by
  simp [average, Finset.sum_add_distrib, add_div]

private theorem average_mul (F : Finset QuadraticDatum) (c : ℝ) (f : QuadraticDatum → ℝ) :
    average F (fun x ↦ c * f x) = c * average F f := by
  simp [average, ← Finset.mul_sum, mul_div_assoc]

theorem negligible_of_bounded_moments {p : ℕ} [Fact p.Prime]
    (A : Set QuadraticDatum) (F : ℕ → Finset QuadraticDatum)
    (P : QuadraticDatum → Distinguished p)
    (hmom : ∀ k : ℕ, ∃ C : ℝ, ∀ D, average (F D) (fun θ ↦ ((P θ).1 : ℝ)^k) ≤ C) :
    HasNegligibleTail A F P := by
  classical
  intro B hB hdensity k
  obtain ⟨C, hC⟩ := hmom (k+1)
  have hC0 : 0 ≤ C := le_trans (average_nonneg (F 0) _ (by intro x hx; positivity)) (hC 0)
  apply tendsto_order.2
  constructor
  · intro a ha
    exact Filter.Eventually.of_forall fun D ↦ lt_of_lt_of_le ha
      (average_nonneg (F D) _ (by intro θ hθ; by_cases h : θ ∈ B <;> simp [h];))
  · intro ε hε
    let R : ℝ := 2 * (C + 1) / ε + 1
    have hR : 0 < R := by dsimp [R]; positivity
    have hsmall : C / R < ε / 2 := by
      dsimp [R]
      apply (div_lt_iff₀ (by positivity)).2
      have := mul_div_cancel₀ (2 * (C + 1)) hε.ne'
      nlinarith [mul_pos hε hε]
    have hden0 : Tendsto (fun D ↦ R^k * average (F D) (B.indicator (fun _ ↦ (1 : ℝ)))) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds.mul hdensity : Tendsto (fun D ↦ R^k * average (F D) (B.indicator (fun _ ↦ (1 : ℝ)))) atTop (𝓝 (R^k * 0)))
    have hden := hden0.eventually_lt_const (show (0 : ℝ) < ε / 2 by positivity)
    filter_upwards [hden] with D hD
    have hpoint (θ : QuadraticDatum) :
        B.indicator (fun θ ↦ ((P θ).1 : ℝ)^k) θ ≤
          R^k * B.indicator (fun _ ↦ (1 : ℝ)) θ + ((P θ).1 : ℝ)^(k+1) / R := by
      by_cases hθ : θ ∈ B
      · simp only [Set.indicator_of_mem hθ, mul_one]
        have hx : 0 ≤ ((P θ).1 : ℝ) := Nat.cast_nonneg _
        by_cases hxr : ((P θ).1 : ℝ) ≤ R
        · have hh := pow_le_pow_left₀ hx hxr k
          have hp : 0 ≤ ((P θ).1 : ℝ)^(k+1) / R := by positivity
          linarith
        · have hxr' : R ≤ ((P θ).1 : ℝ) := le_of_not_ge hxr
          have hp : 0 ≤ ((P θ).1 : ℝ)^k := by positivity
          have hm := mul_le_mul_of_nonneg_right hxr' hp
          have hh : ((P θ).1 : ℝ)^k ≤ ((P θ).1 : ℝ)^(k+1) / R := by
            apply (le_div_iff₀ hR).2
            rw [pow_succ]
            nlinarith
          have : 0 ≤ R^k := by positivity
          linarith
      · simp only [Set.indicator_of_notMem hθ, mul_zero, zero_add]
        positivity
    have havg := average_mono (F D) _ _ (by intro θ hθ; exact hpoint θ)
    rw [average_add, average_mul] at havg
    have hlast : average (F D) (fun θ ↦ ((P θ).1 : ℝ)^(k+1) / R) ≤ C / R := by
      unfold average
      simp only [← Finset.sum_div]
      have heq : (∑ θ ∈ F D, ((P θ).1 : ℝ)^(k+1)) / R / (F D).card =
          ((∑ θ ∈ F D, ((P θ).1 : ℝ)^(k+1)) / (F D).card) / R := by ring
      rw [heq]
      exact div_le_div_of_nonneg_right (hC D) hR.le
    linarith


theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_arxiv_2611_17706.main := by
  intro h1 h2 h3 h4 p hp hodd
  let _ := hp
  obtain ⟨M⟩ := h1 p hp hodd
  refine ⟨M, fun i hi ↦ ?_⟩
  obtain ⟨F, P, hfam⟩ := h2 p hp hodd i hi
  refine ⟨F, P, hfam.1, hfam.2, ?_, ?_⟩
  · intro Φ
    have hprob := M.law_probability
    refine limit_of_precision M.law F P ?_ (h3 p hp hodd M i hi F P hfam) Φ ?_
    · intro d m x
      obtain ⟨δ, hδ, he⟩ := residue_locally_constant p m x
      filter_upwards [Metric.ball_mem_nhds x hδ] with y hy
      exact (he y (by simpa [Metric.mem_ball, dist_comm] using hy)).symm
    · intro ε hε d
      obtain ⟨m₀, hm₀⟩ := finite_precision p (d := d) Φ Φ.continuous ε hε
      exact ⟨m₀, fun _ hm x y h ↦ hm₀ x y (residue_refines p hm x y h)⟩
  · exact negligible_of_bounded_moments _ F P (h4 p hp hodd i hi F P hfam)

end

end OMA.R_arxiv_2611_17706_R1
