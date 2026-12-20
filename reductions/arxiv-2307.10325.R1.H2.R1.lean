import OMAReductions.R_arxiv_2307_10325_R1
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith

namespace OMA.R_arxiv_2307_10325_R1_H2_R1

open Filter MeasureTheory OMA.S_arxiv_2307_10325
open scoped Topology ENNReal

/-- Ball lower bound against the mean cost per volume on a large local cube at the origin. -/
def H1 : Prop :=
  ∀ (d : ℕ) (p : ℝ), 0 < p →
    (((d = 3 ∨ d = 4) ∧ p < ((d : ℝ) - 2) / 2) ∨ 5 ≤ d) →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (W : Motion d Ω) (Y : ℕ → Ω → Vec d),
      BrownianSample P W Y (ballInitial d) →
      let D := fun x y : Vec d => euclideanNorm (x - y)
      let L := fun n : ℕ => ((n : ℝ) / ballCapacity d) ^ (1 / ((d : ℝ) - 2))
      let F := fun n : ℕ =>
        (∫ ω, uniformCost p D (unitBall d) (ballOccupation W Y n ω) ∂P) /
          (((n : ℝ) / ballCapacity d) ^ exponent d p * (volume (unitBall d)).toReal)
      let G := fun r : ℝ =>
        (limUnder atTop (fun m : ℕ =>
          ∫ ω, uniformCost p D (Set.univ.pi fun _ : Fin d => Set.Ico 0 r)
            (ENNReal.ofReal (L m ^ 2) • (ballOccupation W Y m ω).map (L m • ·)) ∂P)) / r ^ d
      ∀ ε : ℝ, 0 < ε → ∀ᶠ r : ℝ in atTop, ∀ᶠ n : ℕ in atTop, G r < F n + ε

/-- Common uniform local cube-cost limit for both rescaled ball and real-time torus occupations. -/
def H2 : Prop :=
  ∀ (d : ℕ) (p r : ℝ), 3 ≤ d → 0 < p → 0 < r →
    ∃ g : ℝ, ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (W : Motion d Ω) (Y : ℕ → Ω → Vec d),
      let B := fun (c : Vec d) (s : ℝ) => Set.univ.pi fun i : Fin d => Set.Ico (c i) (c i + s)
      let D := fun x y : Vec d => euclideanNorm (x - y)
      let LB := fun n : ℕ => ((n : ℝ) / ballCapacity d) ^ (1 / ((d : ℝ) - 2))
      let LT := fun T : ℝ => T ^ (1 / ((d : ℝ) - 2))
      (BrownianSample P W Y (ballInitial d) → ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ a : Vec d,
        (∀ x ∈ B a r, euclideanNorm x < LB n) →
        |(∫ ω, uniformCost p D (B a r)
          (ENNReal.ofReal (LB n ^ 2) • (ballOccupation W Y n ω).map (LB n • ·)) ∂P) / r ^ d - g| < ε) ∧
      (BrownianSample P W Y (volume.restrict (fundamentalCube d)) → ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop, ∀ a : Vec d,
        B a r ⊆ B 0 (LT T) →
        |(∫ ω, uniformCost p D (B a r)
          (ENNReal.ofReal (LT T ^ 2) • (torusOccupation W Y T ω).map (LT T • ·)) ∂P) / r ^ d - g| < ε)

/-- Torus upper bound against the common local cube cost per volume, given the torus local limit. -/
def H3 : Prop :=
  ∀ (d : ℕ) (p : ℝ), 0 < p →
    (((d = 3 ∨ d = 4) ∧ p < ((d : ℝ) - 2) / 2) ∨ 5 ≤ d) →
    ∀ g : ℝ → ℝ,
      (∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (W : Motion d Ω) (Y : ℕ → Ω → Vec d),
        BrownianSample P W Y (volume.restrict (fundamentalCube d)) →
        let B := fun (c : Vec d) (s : ℝ) => Set.univ.pi fun i : Fin d => Set.Ico (c i) (c i + s)
        let D := fun x y : Vec d => euclideanNorm (x - y)
        let LT := fun T : ℝ => T ^ (1 / ((d : ℝ) - 2))
        ∀ r : ℝ, 0 < r → ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop, ∀ a : Vec d, B a r ⊆ B 0 (LT T) →
          |(∫ ω, uniformCost p D (B a r)
            (ENNReal.ofReal (LT T ^ 2) • (torusOccupation W Y T ω).map (LT T • ·)) ∂P) / r ^ d - g r| < ε) →
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (W : Motion d Ω) (Y : ℕ → Ω → Vec d),
        BrownianSample P W Y (volume.restrict (fundamentalCube d)) →
        ∀ ε : ℝ, 0 < ε → ∃ᶠ r : ℝ in atTop, ∀ᶠ T : ℝ in atTop,
          (∫ ω, uniformCost p flatDistance (fundamentalCube d)
            (torusOccupation W Y T ω) ∂P) / (T ^ exponent d p) < g r + ε

lemma ballCapacity_pos_aux {d : ℕ} (hd : 3 ≤ d) : 0 < ballCapacity d := by
  unfold ballCapacity
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have h1 : 0 < (d : ℝ) / 2 - 1 := by linarith
  exact div_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos Real.pi_pos _))
    (Real.Gamma_pos_of_pos h1)

lemma tendsto_ballLength_aux {d : ℕ} (hd : 3 ≤ d) :
    Tendsto (fun m : ℕ => ((m : ℝ) / ballCapacity d) ^ (1 / ((d : ℝ) - 2))) atTop atTop := by
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hc : 0 < ballCapacity d := ballCapacity_pos_aux hd
  have he : 0 < 1 / ((d : ℝ) - 2) := div_pos one_pos (by linarith)
  exact (tendsto_rpow_atTop he).comp (tendsto_natCast_atTop_atTop.atTop_div_const hc)

lemma box_zero_norm_le_aux {d : ℕ} {r : ℝ} (hr : 0 < r) {x : Vec d}
    (hx : x ∈ Set.univ.pi fun i : Fin d => Set.Ico ((0 : Vec d) i) ((0 : Vec d) i + r)) :
    euclideanNorm x ≤ Real.sqrt d * r := by
  unfold euclideanNorm
  have hterm : ∀ j : Fin d, (x j) ^ 2 ≤ r ^ 2 := fun j => by
    have hj := hx j (Set.mem_univ j)
    simp only [Pi.zero_apply, zero_add] at hj
    nlinarith [hj.1, hj.2]
  calc
    Real.sqrt (∑ j : Fin d, (x j) ^ 2)
        ≤ Real.sqrt (∑ _j : Fin d, r ^ 2) :=
          Real.sqrt_le_sqrt (Finset.sum_le_sum fun j _ => hterm j)
    _ = Real.sqrt ((d : ℝ) * r ^ 2) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ = Real.sqrt d * r := by
          rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq hr.le]

theorem main : H1 → H2 → H3 → OMA.R_arxiv_2307_10325_R1.H2 := by
  intro hlow hbox htup d p hp hd Ω _ P _ W₁ W₂ Y₁ Y₂ h₁ h₂ a b hab hball
  have hd3 : 3 ≤ d := by
    rcases hd with ⟨rfl | rfl, _⟩ | h <;> omega
  let g : ℝ → ℝ := fun r => if hr : 0 < r then (hbox d p r hd3 hp hr).choose else 0
  have htor_loc :
      ∀ (Ξ : Type) [MeasurableSpace Ξ] (Q : Measure Ξ) [IsProbabilityMeasure Q]
        (W : Motion d Ξ) (Y : ℕ → Ξ → Vec d),
        BrownianSample Q W Y (volume.restrict (fundamentalCube d)) →
        let B := fun (c : Vec d) (s : ℝ) => Set.univ.pi fun i : Fin d => Set.Ico (c i) (c i + s)
        let D := fun x y : Vec d => euclideanNorm (x - y)
        let LT := fun T : ℝ => T ^ (1 / ((d : ℝ) - 2))
        ∀ r : ℝ, 0 < r → ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop, ∀ c : Vec d, B c r ⊆ B 0 (LT T) →
          |(∫ ω, uniformCost p D (B c r)
            (ENNReal.ofReal (LT T ^ 2) • (torusOccupation W Y T ω).map (LT T • ·)) ∂Q) / r ^ d - g r| < ε := by
    intro Ξ _ Q _ W Y hW
    dsimp only
    intro r hr ε hε
    simpa only [g, dif_pos hr] using ((hbox d p r hd3 hp hr).choose_spec Ξ Q W Y).2 hW ε hε
  have hG_eq : ∀ r : ℝ, 0 < r →
      (limUnder atTop (fun m : ℕ =>
        ∫ ω, uniformCost p (fun x y : Vec d => euclideanNorm (x - y))
          (Set.univ.pi fun _ : Fin d => Set.Ico 0 r)
          (ENNReal.ofReal ((((m : ℝ) / ballCapacity d) ^ (1 / ((d : ℝ) - 2))) ^ 2) •
            (ballOccupation W₁ Y₁ m ω).map
              ((((m : ℝ) / ballCapacity d) ^ (1 / ((d : ℝ) - 2))) • ·)) ∂P)) / r ^ d = g r := by
    intro r hr
    have hrpow : 0 < r ^ d := pow_pos hr d
    have hspec := ((hbox d p r hd3 hp hr).choose_spec Ω P W₁ Y₁).1 h₁
    have hlim : Tendsto (fun m : ℕ =>
        ∫ ω, uniformCost p (fun x y : Vec d => euclideanNorm (x - y))
          (Set.univ.pi fun _ : Fin d => Set.Ico 0 r)
          (ENNReal.ofReal ((((m : ℝ) / ballCapacity d) ^ (1 / ((d : ℝ) - 2))) ^ 2) •
            (ballOccupation W₁ Y₁ m ω).map
              ((((m : ℝ) / ballCapacity d) ^ (1 / ((d : ℝ) - 2))) • ·)) ∂P)
        atTop (𝓝 (g r * r ^ d)) := by
      rw [Metric.tendsto_nhds]
      intro η hη
      have hη' : 0 < η / r ^ d := div_pos hη hrpow
      have hbig := (tendsto_ballLength_aux hd3).eventually (eventually_gt_atTop (Real.sqrt d * r))
      filter_upwards [hspec (η / r ^ d) hη', hbig] with m hm hLm
      have h0in : ∀ x ∈ Set.univ.pi (fun i : Fin d => Set.Ico ((0 : Vec d) i) ((0 : Vec d) i + r)),
          euclideanNorm x < ((m : ℝ) / ballCapacity d) ^ (1 / ((d : ℝ) - 2)) :=
        fun x hx => (box_zero_norm_le_aux hr hx).trans_lt hLm
      have hstep := hm 0 h0in
      have hset : (Set.univ.pi fun i : Fin d => Set.Ico ((0 : Vec d) i) ((0 : Vec d) i + r)) =
          Set.univ.pi fun _ : Fin d => Set.Ico 0 r := by
        ext x; simp
      rw [hset] at hstep
      have hge : (hbox d p r hd3 hp hr).choose = g r := by simp [g, dif_pos hr]
      rw [hge] at hstep
      rw [Real.dist_eq]
      have hmul : |(∫ ω, uniformCost p (fun x y : Vec d => euclideanNorm (x - y))
            (Set.univ.pi fun _ : Fin d => Set.Ico 0 r)
            (ENNReal.ofReal ((((m : ℝ) / ballCapacity d) ^ (1 / ((d : ℝ) - 2))) ^ 2) •
              (ballOccupation W₁ Y₁ m ω).map
                ((((m : ℝ) / ballCapacity d) ^ (1 / ((d : ℝ) - 2))) • ·)) ∂P) / r ^ d - g r| * |r ^ d| <
          (η / r ^ d) * r ^ d := by
        rw [abs_of_pos hrpow]
        exact mul_lt_mul_of_pos_right hstep hrpow
      rw [← abs_mul, sub_mul, div_mul_cancel₀ _ hrpow.ne', div_mul_cancel₀ _ hrpow.ne'] at hmul
      exact hmul
    rw [hlim.limUnder_eq, mul_div_cancel_right₀ _ hrpow.ne']
  have hε : 0 < (b - a) / 2 := by linarith
  have h1 := hlow d p hp hd Ω P W₁ Y₁ h₁ ((b - a) / 2) hε
  have h3 := htup d p hp hd g htor_loc Ω P W₂ Y₂ h₂ ((b - a) / 2) hε
  obtain ⟨r, htr, hr0, hbr⟩ := (h3.and_eventually ((eventually_gt_atTop (0 : ℝ)).and h1)).exists
  obtain ⟨n, hbn, hgn⟩ := (hball.and hbr).exists
  have hgr_lt : g r < a + (b - a) / 2 := by
    rw [← hG_eq r hr0]
    linarith
  filter_upwards [htr] with T hT
  linarith

end OMA.R_arxiv_2307_10325_R1_H2_R1
