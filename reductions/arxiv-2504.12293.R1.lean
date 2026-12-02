import OMAStatements.S_arxiv_2504_12293
import Mathlib

open Filter MeasureTheory
open scoped BigOperators ENNReal NNReal Topology

namespace TerraDyadicCover

theorem dimH_zero_of_vanishing_cover {X : Type*} [EMetricSpace X]
    (S : Set X) (ι : ℕ → Type*) [∀ n, Fintype (ι n)]
    (r : ℕ → ℝ≥0∞) (T : ∀ n, ι n → Set X)
    (hr : Tendsto r atTop (𝓝 0))
    (hdiam : ∀ᶠ n in atTop, ∀ i, Metric.ediam (T n i) ≤ r n)
    (hcover : ∀ᶠ n in atTop, S ⊆ ⋃ i, T n i)
    (hsum : ∀ d : ℝ≥0, 0 < d →
      Tendsto (fun n ↦ ∑ i, Metric.ediam (T n i) ^ (d : ℝ)) atTop (𝓝 0)) :
    dimH S = 0 := by
  borelize X
  apply le_antisymm
  · apply dimH_le
    intro d hd
    by_contra hn
    have hdpos : 0 < d := by
      by_contra h
      have : d = 0 := le_antisymm (le_of_not_gt h) bot_le
      subst d
      simp at hn
    have hlim := hsum d hdpos
    have hbound := Measure.hausdorffMeasure_le_liminf_sum (d : ℝ) S r hr T hdiam hcover
    rw [hlim.liminf_eq] at hbound
    rw [hd] at hbound
    exact (by simp at hbound)
  · exact bot_le

theorem dimH_zero_of_dyadic_counts (S : Set ℝ) (U : ℕ → Finset ℤ)
    (hcover : ∀ᶠ n in atTop, S ⊆ ⋃ j ∈ U n,
      Set.Icc ((j : ℝ) / (2 : ℝ) ^ n) (((j + 1 : ℤ) : ℝ) / (2 : ℝ) ^ n))
    (hcount : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      ((U n).card : ℝ≥0∞) ≤ ((2 : ℝ≥0∞) ^ n) ^ ε) : dimH S = 0 := by
  let C (n : ℕ) (j : ↥(U n)) : Set ℝ :=
    Set.Icc ((j.val : ℝ) / (2 : ℝ) ^ n) (((j.val + 1 : ℤ) : ℝ) / (2 : ℝ) ^ n)
  let radius (n : ℕ) : ℝ≥0∞ := ((2 : ℝ≥0∞)⁻¹) ^ n
  have hdiam (n : ℕ) (j : ↥(U n)) : Metric.ediam (C n j) = radius n := by
    dsimp [C]
    rw [Real.ediam_Icc]
    have heq : (((j.val + 1 : ℤ) : ℝ) / (2 : ℝ) ^ n) -
        (j.val : ℝ) / (2 : ℝ) ^ n = ((2 : ℝ) ^ n)⁻¹ := by
      push_cast
      rw [← sub_div, add_sub_cancel_left, one_div]
    rw [heq, ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num),
      ENNReal.inv_pow]
    norm_num [radius]
  have hr : Tendsto radius atTop (𝓝 0) :=
    ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
  apply dimH_zero_of_vanishing_cover S (fun n ↦ ↥(U n)) radius C hr
  · exact Eventually.of_forall fun n j ↦ (hdiam n j).le
  · filter_upwards [hcover] with n hn
    intro x hx
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hn hx)
    obtain ⟨hjU, hjx⟩ := Set.mem_iUnion.mp hj
    exact Set.mem_iUnion.mpr ⟨⟨j, hjU⟩, hjx⟩
  · intro d hd
    let e : ℝ := d
    have he : 0 < e := by exact_mod_cast hd
    have hpow (x : ℝ≥0∞) (n : ℕ) (a : ℝ) : (x ^ n) ^ a = (x ^ a) ^ n := by
      rw [← ENNReal.rpow_natCast_mul, ← ENNReal.rpow_natCast (x ^ a), ← ENNReal.rpow_mul, mul_comm]
    have hinv : ((2 : ℝ≥0∞)⁻¹) ^ e = (2 : ℝ≥0∞) ^ (-e) := by
      rw [← ENNReal.rpow_neg_one, ← ENNReal.rpow_mul]
      congr 1
      ring
    have hlim : Tendsto (fun n : ℕ ↦ ((2 : ℝ≥0∞) ^ (-(e / 2))) ^ n) atTop (𝓝 0) :=
      ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
        (ENNReal.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    · exact Eventually.of_forall fun _ ↦ bot_le
    · filter_upwards [hcount (e / 2) (by linarith)] with n hn
      simp only [hdiam, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_coe]
      calc
        ((U n).card : ℝ≥0∞) * radius n ^ e ≤
            ((2 : ℝ≥0∞) ^ n) ^ (e / 2) * radius n ^ e := by gcongr
        _ = ((2 : ℝ≥0∞) ^ (-(e / 2))) ^ n := by
          dsimp [radius]
          rw [hpow, hpow, hinv, ← mul_pow,
            ← ENNReal.rpow_add _ _ (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by simp),
            show e / 2 + -e = -(e / 2) by ring]

end TerraDyadicCover

namespace TerraLPPGeometry

open OMA.S_arxiv_2504_12293

private def interior (K N : ℕ) (a b c : Site) : Prop :=
  (N : ℤ) ≤ K * (b.1 - a.1) ∧ (N : ℤ) ≤ K * (b.2 - a.2) ∧
  (N : ℤ) ≤ K * (c.1 - b.1) ∧ (N : ℤ) ≤ K * (c.2 - b.2)

private def staysInterior (path : ℤ → Site) : Prop :=
  ∃ K M : ℕ, ∀ k ≥ M,
    let N := 8 ^ k
    interior K N (path (-(N : ℤ))) (path 0) (path N)

private def boundaryTimes (input : Sample) : Set ℝ :=
  {t | ∃ path, NontrivialBigeodesic (weights input t) path ∧ ¬ staysInterior path}

private def throughAtScale (input : Sample) (z : Site) (K N : ℕ) (t : ℝ) : Prop :=
  ∃ p : ℕ → Site, p N = z ∧ interior K N (p 0) (p N) (p (2 * N)) ∧
    (∀ i < 2 * N, Step (p i) (p (i + 1))) ∧
    ∀ q : ℕ → Site, q 0 = p 0 → q (2 * N) = p (2 * N) →
      (∀ i < 2 * N, Step (q i) (q (i + 1))) →
      weightSum (weights input t) q (2 * N) ≤ weightSum (weights input t) p (2 * N)

theorem through_of_bigeodesic {input : Sample} {t : ℝ} {path : ℤ → Site}
    (hpath : NontrivialBigeodesic (weights input t) path) (K N : ℕ)
    (h : interior K N (path (-(N : ℤ))) (path 0) (path N)) :
    throughAtScale input (path 0) K N t := by
  let p (i : ℕ) := path (-(N : ℤ) + (i : ℤ))
  have hN : -(N : ℤ) + (N : ℤ) = 0 := by omega
  have h2N : -(N : ℤ) + 2 * (N : ℤ) = (N : ℤ) := by omega
  refine ⟨p, by simp [p, hN], ?_, ?_, ?_⟩
  · simpa [p, hN, h2N] using h
  · intro i _
    have hs := hpath.1 (-(N : ℤ) + (i : ℤ))
    simpa [p, Nat.cast_add, add_assoc] using hs
  · intro q hq0 hqN hqStep
    apply hpath.2.2.2 (-(N : ℤ)) (2 * N) q
    · simpa [p] using hq0
    · exact hqN
    · exact hqStep

private def cell (k : ℕ) (j : ℤ) : Set ℝ :=
  Set.Icc ((j : ℝ) / (2 : ℝ) ^ k) (((j + 1 : ℤ) : ℝ) / (2 : ℝ) ^ k)

private noncomputable def grid (T k : ℕ) : Finset ℤ :=
  Finset.Icc (-(T : ℤ) * 2 ^ k) ((T : ℤ) * 2 ^ k)

private noncomputable def hitCells (input : Sample) (z : Site) (K T k : ℕ) : Finset ℤ := by
  classical
  exact (grid T k).filter fun j ↦ ∃ t ∈ cell k j, throughAtScale input z K (8 ^ k) t

theorem grid_cover (T k : ℕ) {t : ℝ} (ht : t ∈ Set.Icc (-(T : ℝ)) T) :
    ∃ j ∈ grid T k, t ∈ cell k j := by
  let a := (2 : ℝ) ^ k
  let j := ⌊t * a⌋
  have ha : 0 < a := by positivity
  have hLo : (-(T : ℝ)) * a ≤ t * a := mul_le_mul_of_nonneg_right ht.1 ha.le
  have hHi : t * a ≤ (T : ℝ) * a := mul_le_mul_of_nonneg_right ht.2 ha.le
  refine ⟨j, ?_, ?_⟩
  · rw [grid, Finset.mem_Icc]
    constructor
    · apply Int.le_floor.mpr
      push_cast
      exact hLo
    · apply Int.floor_le_iff.mpr
      push_cast
      linarith
  · refine ⟨(div_le_iff₀ ha).mpr (Int.floor_le _),
      (le_div_iff₀ ha).mpr ?_⟩
    push_cast
    exact (Int.lt_floor_add_one _).le

private def interiorTimes (input : Sample) (z : Site) (K T M : ℕ) : Set ℝ :=
  {t | t ∈ Set.Icc (-(T : ℝ)) T ∧ ∀ k ≥ M, throughAtScale input z K (8 ^ k) t}

theorem interiorTimes_cover (input : Sample) (z : Site) (K T M k : ℕ) (hkm : M ≤ k) :
    interiorTimes input z K T M ⊆ ⋃ j ∈ hitCells input z K T k, cell k j := by
  classical
  intro t ht
  obtain ⟨j, hj, hjt⟩ := grid_cover T k ht.1
  have hj' : j ∈ hitCells input z K T k := Finset.mem_filter.mpr
    ⟨hj, ⟨t, hjt, ht.2 k hkm⟩⟩
  exact Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨hj', hjt⟩⟩

theorem exceptional_cover (input : Sample) :
    exceptionalTimes input ⊆ boundaryTimes input ∪
      ⋃ i : Site × ℕ × ℕ × ℕ, interiorTimes input i.1 i.2.1 i.2.2.1 i.2.2.2 := by
  intro t ht
  obtain ⟨path, hpath⟩ := ht
  by_cases h : staysInterior path
  · obtain ⟨K, M, h⟩ := h
    have hT : ∃ T : ℕ, |t| < T := exists_nat_gt _
    obtain ⟨T, hT⟩ := hT
    apply Or.inr
    refine Set.mem_iUnion.mpr ⟨(path 0, K, T, M), ?_⟩
    exact ⟨abs_le.mp hT.le, fun k hk ↦ through_of_bigeodesic hpath K (8 ^ k) (h k hk)⟩
  · exact Or.inl ⟨path, hpath, h⟩

end TerraLPPGeometry


namespace OMA.R_arxiv_2504_12293_R1

open OMA.S_arxiv_2504_12293 TerraLPPGeometry TerraDyadicCover

/-- Exceptional times supporting a path whose two ends lack an eventual interior slope bound. -/
def H1 : Prop :=
  ∀ᵐ input ∂law, dimH (boundaryTimes input) = 0

/-- The subpower bound for time cells hit by a finite interior geodesic through a fixed site. -/
def H2 : Prop :=
  ∀ (z : Site) (K T : ℕ), ∀ᵐ input ∂law,
    ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop,
      ((hitCells input z K T k).card : ℝ≥0∞) ≤ ((2 : ℝ≥0∞) ^ k) ^ ε

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2504_12293.main := by
  intro h₁ h₂
  have hinterior (i : Site × ℕ × ℕ × ℕ) :
      ∀ᵐ input ∂law, dimH (interiorTimes input i.1 i.2.1 i.2.2.1 i.2.2.2) = 0 := by
    filter_upwards [h₂ i.1 i.2.1 i.2.2.1] with input hcounts
    apply dimH_zero_of_dyadic_counts _ (hitCells input i.1 i.2.1 i.2.2.1) _ hcounts
    filter_upwards [eventually_ge_atTop i.2.2.2] with k hk
    exact interiorTimes_cover input i.1 i.2.1 i.2.2.1 i.2.2.2 k hk
  have hall := ae_all_iff.mpr hinterior
  filter_upwards [h₁, hall] with input hboundary hint
  apply le_antisymm _ bot_le
  calc
    dimH (exceptionalTimes input) ≤ dimH (boundaryTimes input ∪
        ⋃ i : Site × ℕ × ℕ × ℕ, interiorTimes input i.1 i.2.1 i.2.2.1 i.2.2.2) :=
      dimH_mono (exceptional_cover input)
    _ = 0 := by simp [dimH_union, dimH_iUnion, hboundary, hint]

end OMA.R_arxiv_2504_12293_R1
