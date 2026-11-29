import OMAStatements.S_mo_181878

open MeasureTheory ProbabilityTheory

namespace Helper_mo_181878

open OMA.S_mo_181878




theorem hasSum_mgf (r : NNReal) (s : ℝ) :
    HasSum (fun n : ℕ => Real.exp (-(r:ℝ)) * (r:ℝ)^n / (n.factorial : ℝ) * Real.exp (s * n))
      (Real.exp ((r:ℝ) * (Real.exp s - 1))) := by
  have h := NormedSpace.expSeries_div_hasSum_exp ((r:ℝ) * Real.exp s)
  rw [← Real.exp_eq_exp_ℝ] at h
  have h2 := h.mul_left (Real.exp (-(r:ℝ)))
  have e1 : Real.exp ((r:ℝ) * (Real.exp s - 1)) =
      Real.exp (-(r:ℝ)) * Real.exp ((r:ℝ) * Real.exp s) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [e1]
  have hfun : (fun n : ℕ => Real.exp (-(r:ℝ)) * (r:ℝ)^n / (n.factorial : ℝ) * Real.exp (s * n))
      = fun n : ℕ => Real.exp (-(r:ℝ)) * (((r:ℝ) * Real.exp s) ^ n / (n.factorial : ℝ)) := by
    funext n
    have : Real.exp (s * (n:ℝ)) = Real.exp s ^ n := by
      rw [mul_comm]; exact Real.exp_nat_mul s n
    rw [this, mul_pow]; ring
  rw [hfun]
  exact h2

theorem mgf_poisson (r : NNReal) (s : ℝ) :
    Integrable (fun n : ℕ => Real.exp (s * n)) (poissonMeasure r) ∧
      ∫ n, Real.exp (s * n) ∂(poissonMeasure r) = Real.exp ((r:ℝ) * (Real.exp s - 1)) := by
  have h := hasSum_mgf r s
  have hint : Integrable (fun n : ℕ => Real.exp (s * n)) (poissonMeasure r) := by
    rw [integrable_poissonMeasure_iff]
    have := h.summable
    refine this.congr fun n => ?_
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  refine ⟨hint, ?_⟩
  rw [integral_poissonMeasure' hint]
  simpa [smul_eq_mul] using h.tsum_eq

theorem mgf_law {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (Nn : Ω → ℕ)
    (hm : Measurable Nn) (r : NNReal) (hl : P.map Nn = poissonMeasure r) (s : ℝ) :
    Integrable (fun ω => Real.exp (s * (Nn ω : ℝ))) P ∧
      ∫ ω, Real.exp (s * (Nn ω : ℝ)) ∂P = Real.exp ((r:ℝ) * (Real.exp s - 1)) := by
  obtain ⟨h1, h2⟩ := mgf_poisson r s
  rw [← hl] at h1 h2
  have hg : AEStronglyMeasurable (fun n : ℕ => Real.exp (s * n)) (P.map Nn) :=
    Measurable.of_discrete.aestronglyMeasurable
  refine ⟨(integrable_map_measure hg hm.aemeasurable).1 h1, ?_⟩
  rw [integral_map hm.aemeasurable hg] at h2
  exact h2


theorem EX {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (lam : NNReal) (N : NNReal → Ω → ℕ)
    (hm : ∀ t, Measurable (N t)) (hlaw : ∀ t, P.map (N t) = poissonMeasure (lam * t))
    (t : NNReal) :
    Integrable (fun ω => Real.exp ((N t ω : ℝ) - (lam : ℝ) * (t : ℝ) * (Real.exp 1 - 1))) P ∧
      ∫ ω, Real.exp ((N t ω : ℝ) - (lam : ℝ) * (t : ℝ) * (Real.exp 1 - 1)) ∂P = 1 := by
  have hX : (fun ω => Real.exp ((N t ω : ℝ) - (lam : ℝ) * (t : ℝ) * (Real.exp 1 - 1))) =
      fun ω => Real.exp (-((lam : ℝ) * (t : ℝ) * (Real.exp 1 - 1))) *
        Real.exp (1 * (N t ω : ℝ)) := by
    funext ω; rw [← Real.exp_add]; congr 1; ring
  obtain ⟨h1, h2⟩ := mgf_law P (N t) (hm t) (lam * t) (hlaw t) 1
  push_cast at h2
  rw [hX]
  refine ⟨h1.const_mul _, ?_⟩
  rw [integral_const_mul, h2, ← Real.exp_add]
  have : -((lam : ℝ) * (t : ℝ) * (Real.exp 1 - 1)) +
      (lam : ℝ) * (t : ℝ) * (Real.exp (1:ℝ) - 1) = 0 := by ring
  rw [this, Real.exp_zero]

theorem EY {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (lam : NNReal) (N : NNReal → Ω → ℕ)
    (hm : ∀ t, Measurable (N t)) (hlaw : ∀ t, P.map (N t) = poissonMeasure (lam * t))
    (t : NNReal) :
    Integrable (fun ω => Real.exp (((N t ω : ℝ) - (lam : ℝ) * (t : ℝ) * (Real.exp 1 - 1)) / 2))
        P ∧
      ∫ ω, Real.exp (((N t ω : ℝ) - (lam : ℝ) * (t : ℝ) * (Real.exp 1 - 1)) / 2) ∂P =
        Real.exp (-((lam : ℝ) * (t : ℝ) * ((Real.exp (1/2) - 1) ^ 2 / 2))) := by
  have hX : (fun ω => Real.exp (((N t ω : ℝ) - (lam : ℝ) * (t : ℝ) * (Real.exp 1 - 1)) / 2)) =
      fun ω => Real.exp (-((lam : ℝ) * (t : ℝ) * (Real.exp 1 - 1)) / 2) *
        Real.exp ((1/2) * (N t ω : ℝ)) := by
    funext ω; rw [← Real.exp_add]; congr 1; ring
  obtain ⟨h1, h2⟩ := mgf_law P (N t) (hm t) (lam * t) (hlaw t) (1/2)
  push_cast at h2
  rw [hX]
  refine ⟨h1.const_mul _, ?_⟩
  rw [integral_const_mul, h2, ← Real.exp_add]
  have he : Real.exp 1 = Real.exp (1/2) ^ 2 := by
    rw [sq, ← Real.exp_add]; norm_num
  congr 1
  rw [he]; ring

theorem key {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (lam : NNReal) (hlam : 0 < lam) (N : NNReal → Ω → ℕ)
    (hm : ∀ t, Measurable (N t)) (hlaw : ∀ t, P.map (N t) = poissonMeasure (lam * t)) :
    ¬ UniformIntegrable (fun (t : NNReal) (ω : Ω) =>
      Real.exp ((N t ω : ℝ) - (lam : ℝ) * (t : ℝ) * (Real.exp 1 - 1))) 1 P := by
  intro hUI
  set f : ℕ → Ω → ℝ := fun n ω =>
    Real.exp ((N (n : NNReal) ω : ℝ) - (lam : ℝ) * ((n : NNReal) : ℝ) * (Real.exp 1 - 1)) with hf
  have hq : 1 < Real.exp (1/2) := Real.one_lt_exp_iff.2 (by norm_num)
  have hκ : 0 < (lam : ℝ) * ((Real.exp (1/2) - 1) ^ 2 / 2) := by
    have : (0:ℝ) < lam := by exact_mod_cast hlam
    have : 0 < (Real.exp (1/2) - 1) ^ 2 := by nlinarith
    positivity
  have hui : UnifIntegrable f 1 P := by
    intro ε hε
    obtain ⟨δ, hδ, H⟩ := hUI.2.1 hε
    exact ⟨δ, hδ, fun i s hs hμ => H (i : NNReal) s hs hμ⟩
  have hut : UnifTight f 1 P := by
    intro ε hε
    refine ⟨Set.univ, by simp, fun i => ?_⟩
    simp
  have hmeas : ∀ n, AEStronglyMeasurable (f n) P := fun n => hUI.1 (n : NNReal)
  have hnorm : ∀ n : ℕ, eLpNorm (f n) 1 P = 1 := by
    intro n
    obtain ⟨hi, hv⟩ := EX P lam N hm hlaw (n : NNReal)
    have h3 : ∫ x, ‖f n x‖ ∂P = 1 := by
      simp_rw [hf, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact hv
    rw [eLpNorm_one_eq_lintegral_enorm, ← ofReal_integral_norm_eq_lintegral_enorm hi, h3]
    simp
  have hmeasure : TendstoInMeasure P f Filter.atTop (fun _ => (0:ℝ)) := by
    intro ε hε
    by_cases htop : ε = ⊤
    · have h0 : ∀ n, {x | ε ≤ edist (f n x) ((fun _ => (0:ℝ)) x)} = ∅ := by
        intro n; ext x; simp [htop]
      simp only [h0]
      simp
    · set e0 := ε.toReal with he0
      have he0pos : 0 < e0 := ENNReal.toReal_pos hε.ne' htop
      set η := Real.sqrt e0 with hηdef
      have hη : 0 < η := Real.sqrt_pos.2 he0pos
      set κ : ℝ := (lam : ℝ) * ((Real.exp (1/2) - 1) ^ 2 / 2) with hκdef
      set b : ℕ → ℝ := fun n => Real.exp (-((lam : ℝ) * ((n : NNReal) : ℝ) *
        ((Real.exp (1/2) - 1) ^ 2 / 2))) with hbdef
      have hb : Filter.Tendsto b Filter.atTop (nhds 0) := by
        have hbeq : b = fun n : ℕ => Real.exp (-(κ * (n : ℝ))) := by
          funext n; simp only [hbdef, NNReal.coe_natCast, hκdef]; congr 2; ring
        rw [hbeq]
        exact Real.tendsto_exp_neg_atTop_nhds_zero.comp
          (Filter.Tendsto.const_mul_atTop hκ tendsto_natCast_atTop_atTop)
      have hbound : ∀ n : ℕ, P {x | ε ≤ edist (f n x) ((fun _ => (0:ℝ)) x)} ≤
          ENNReal.ofReal (b n / η) := by
        intro n
        obtain ⟨hYi, hYv⟩ := EY P lam N hm hlaw (n : NNReal)
        set Y : Ω → ℝ := fun ω => Real.exp (((N (n : NNReal) ω : ℝ) -
          (lam : ℝ) * ((n : NNReal) : ℝ) * (Real.exp 1 - 1)) / 2) with hYdef
        have hsub : {x | ε ≤ edist (f n x) ((fun _ => (0:ℝ)) x)} ⊆ {x | η ≤ Y x} := by
          intro x hx
          simp only [Set.mem_setOf_eq] at hx ⊢
          rw [edist_dist, Real.dist_eq] at hx
          have h1 : e0 ≤ |f n x - 0| := ENNReal.toReal_le_of_le_ofReal (abs_nonneg _) hx
          have hfY : f n x = Y x ^ 2 := by
            simp only [hf, hYdef]
            rw [sq, ← Real.exp_add]; congr 1; ring
          rw [sub_zero, abs_of_pos (Real.exp_pos _)] at h1
          have h1' : e0 ≤ Y x ^ 2 := by rw [← hfY]; exact h1
          have := Real.sqrt_le_sqrt h1'

          rwa [Real.sqrt_sq (Real.exp_pos _).le] at this
        have hmark := mul_meas_ge_le_integral_of_nonneg (μ := P) (f := Y)
          (Filter.Eventually.of_forall fun ω => (Real.exp_pos _).le) hYi η
        rw [hYv] at hmark
        have hreal : P.real {x | η ≤ Y x} ≤ b n / η := by
          rw [le_div_iff₀ hη, mul_comm]
          exact hmark
        have hmark' : P {x | η ≤ Y x} ≤ ENNReal.ofReal (b n / η) := by
          rw [← ENNReal.ofReal_toReal (measure_ne_top P {x | η ≤ Y x})]
          exact ENNReal.ofReal_le_ofReal hreal
        exact (measure_mono hsub).trans hmark'
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
        (fun _ => bot_le) hbound
      simpa using ENNReal.tendsto_ofReal (hb.div_const η)
  have hv := tendsto_Lp_of_tendstoInMeasure (p := 1) le_rfl ENNReal.one_ne_top hmeas
    (MemLp.zero) hui hut hmeasure
  have h1 : ∀ n, eLpNorm (f n - fun _ => (0:ℝ)) 1 P = 1 := by
    intro n
    have : (f n - fun _ => (0:ℝ)) = f n := by funext x; simp
    rw [this]; exact hnorm n
  have := tendsto_nhds_unique (tendsto_const_nhds.congr (fun n => (h1 n).symm)) hv
  exact one_ne_zero this


theorem sonnet_result : ¬ (∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (lam : NNReal), 0 < lam → ∀ N : NNReal → Ω → ℕ, (∀ t, Measurable (N t)) →
    (∀ t, μ.map (N t) = poissonMeasure (lam * t)) →
    UniformIntegrable (fun (t : NNReal) (ω : Ω) =>
      Real.exp ((N t ω : ℝ) - (lam : ℝ) * (t : ℝ) * (Real.exp 1 - 1))) 1 μ) := by
  intro h
  obtain ⟨Ω, _, P, N, hm, hlaw, -, hP⟩ := ProbabilityTheory.exists_hasLaw_indepFun
    (fun _ : NNReal => ℕ) (fun t => poissonMeasure (1 * t))
  exact key P 1 one_pos N hm (fun t => (hlaw t).map_eq)
    (h Ω P 1 one_pos N hm (fun t => (hlaw t).map_eq))


end Helper_mo_181878

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_181878.main) := Helper_mo_181878.sonnet_result
