import OMAStatements.S_mo_231237

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace Helper_mo_231237

open OMA.S_mo_231237




theorem sonnet_result : ¬ (∀ F G : Measure ℝ, SigmaFinite F → SigmaFinite G → F ≪ G →
    ∀ᵐ x ∂G, Tendsto (fun h : ℝ => F (Set.Ico x (x + h)) / G (Set.Ico x (x + h)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (F.rnDeriv G x))) := by
  intro H
  set R : Set ℝ := Set.range ((↑) : ℚ → ℝ) with hR
  have hm : MeasurableSet R := (Set.countable_range _).measurableSet
  set G : Measure ℝ := Measure.count.restrict R with hG
  have hGs : SigmaFinite G := by
    refine Measure.sigmaFinite_of_countable (S := insert Rᶜ (Set.range fun q : ℚ => ({(q:ℝ)} : Set ℝ))) ?_ ?_ ?_
    · exact (Set.countable_range _).insert _
    · rintro s (rfl | ⟨q, rfl⟩)
      · simp [hG, Measure.restrict_apply hm.compl]
      · simp [hG, Measure.restrict_apply (measurableSet_singleton _)]
        exact (Set.finite_singleton _).inter_of_left _
    · apply Set.eq_univ_of_forall
      intro x
      by_cases hx : x ∈ R
      · obtain ⟨q, rfl⟩ := hx
        exact ⟨_, Or.inr ⟨q, rfl⟩, rfl⟩
      · exact ⟨_, Or.inl rfl, hx⟩
  have hinf : ∀ x h : ℝ, 0 < h → G (Set.Ico x (x + h)) = ⊤ := by
    intro x h hh
    have hI : (Set.Ico x (x+h) ∩ R).Infinite := by
      obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn (show x < x + h by linarith)
      obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn ha2
      have hab : a < b := by exact_mod_cast hb1
      have : (Set.Ioo a b).Infinite := Set.Ioo_infinite hab
      have h2 := this.image (Rat.cast_injective (α := ℝ)).injOn
      refine h2.mono ?_
      rintro _ ⟨q, hq, rfl⟩
      refine ⟨⟨?_, ?_⟩, q, rfl⟩
      · have : (a:ℝ) < q := by exact_mod_cast hq.1
        linarith
      · have : (q:ℝ) < b := by exact_mod_cast hq.2
        linarith
    simp [hG, Measure.restrict_apply measurableSet_Ico, Measure.count_apply_infinite hI]
  set f : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal (Real.exp (-|x|)) with hf
  have hfm : Measurable f := by
    simp only [hf]; fun_prop
  set F : Measure ℝ := G.withDensity f with hF
  have hFs : SigmaFinite F :=
    SigmaFinite.withDensity_ofReal (μ := G) (fun x : ℝ => Real.exp (-|x|))
  have hFG : F ≪ G := withDensity_absolutelyContinuous _ _
  have h1 := H F G hFs hGs hFG
  have h2 : ∀ᵐ x ∂G, F.rnDeriv G x = f x := Measure.rnDeriv_withDensity G hfm
  have h3 : ∀ᵐ x ∂G, False := by
    filter_upwards [h1, h2] with x hx1 hx2
    have hz : Tendsto (fun h : ℝ => F (Set.Ico x (x + h)) / G (Set.Ico x (x + h)))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with h hh
      rw [hinf x h hh]; simp
    have := tendsto_nhds_unique hx1 hz
    rw [hx2] at this
    simp [hf] at this
    exact absurd this (not_le.mpr (Real.exp_pos _))
  have h4 : G Set.univ = 0 := by
    have := ae_iff.mp h3
    simpa using this
  have h5 : G {(0:ℝ)} = 1 := by
    simp [hG, Measure.restrict_apply (measurableSet_singleton _), hR]
  have : G {(0:ℝ)} = 0 := measure_mono_null (subset_univ _) h4
  rw [h5] at this
  exact one_ne_zero this


end Helper_mo_231237

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_231237.main) := Helper_mo_231237.sonnet_result
