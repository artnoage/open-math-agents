import OMAReductions.R_arxiv_2307_10325_R1_H1_R1

namespace OMA.R_arxiv_2307_10325_R1_H1_R1_H1_R1

open Filter MeasureTheory OMA.S_arxiv_2307_10325
open scoped Topology

/-- Only one realization of the probability space is involved in this estimate. -/
def H1 : Prop :=
  ∀ (d : ℕ) (p : ℝ), 0 < p →
    (((d = 3 ∨ d = 4) ∧ p < ((d : ℝ) - 2) / 2) ∨ 5 ≤ d) →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (W : Motion d Ω) (Y : ℕ → Ω → Vec d),
      BrownianSample P W Y (ballInitial d) →
      CauchySeq (fun n : ℕ =>
        (∫ ω, uniformCost p (fun x y => euclideanNorm (x - y)) (unitBall d)
          (ballOccupation W Y n ω) ∂P) /
          (((n : ℝ) / ballCapacity d) ^ exponent d p * (volume (unitBall d)).toReal))

/-- The expected transport cost at each finite n is independent of the sample space. -/
def H2 : Prop :=
  ∀ (d : ℕ) (p : ℝ), 0 < p → 3 ≤ d →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (W : Motion d Ω) (Y : ℕ → Ω → Vec d),
      BrownianSample P W Y (ballInitial d) →
      ∀ (Ξ : Type) [MeasurableSpace Ξ] (Q : Measure Ξ) [IsProbabilityMeasure Q]
        (V : Motion d Ξ) (X : ℕ → Ξ → Vec d),
        BrownianSample Q V X (ballInitial d) →
        ∀ n : ℕ,
          (∫ ω, uniformCost p (fun x y => euclideanNorm (x - y)) (unitBall d)
            (ballOccupation W Y n ω) ∂P) =
          (∫ ω, uniformCost p (fun x y => euclideanNorm (x - y)) (unitBall d)
            (ballOccupation V X n ω) ∂Q)

theorem main : H1 → H2 → OMA.R_arxiv_2307_10325_R1_H1_R1.H1 := by
  intro cauchy transfer d p hp hd
  have hd3 : 3 ≤ d := by
    rcases hd with ⟨h, _⟩ | h
    · omega
    · exact le_trans (by decide : 3 ≤ 5) h
  by_cases h : ∃ (Ω : Type) (_m : MeasurableSpace Ω) (P : Measure Ω)
      (W : Motion d Ω) (Y : ℕ → Ω → Vec d),
      IsProbabilityMeasure P ∧ BrownianSample P W Y (ballInitial d)
  · obtain ⟨Ω, m, P, W, Y, hP, hs⟩ := h
    obtain ⟨c, hc⟩ := cauchySeq_tendsto_of_complete (cauchy d p hp hd Ω P W Y hs)
    refine ⟨c, ?_⟩
    intro Ξ _ Q _ V X ht
    simp_rw [← transfer d p hp hd3 Ω P W Y hs Ξ Q V X ht]
    exact hc
  · refine ⟨0, ?_⟩
    intro Ω m P hP W Y hs
    exact (h ⟨Ω, m, P, W, Y, hP, hs⟩).elim

end OMA.R_arxiv_2307_10325_R1_H1_R1_H1_R1
