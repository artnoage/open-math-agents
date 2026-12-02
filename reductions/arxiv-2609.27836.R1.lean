import OMAStatements.S_arxiv_2609_27836
import Mathlib

namespace OMA.R_arxiv_2609_27836_R1

open OMA.S_arxiv_2609_27836

private theorem projectedGap_le_trial {m n : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) {f : Counts m → ℝ} (hf : 0 < windowVariance n P π f) :
    projectedGap n P π ≤ windowEnergy n P π f / windowVariance n P π f := by
  classical
  have nonneg (g : Counts m → ℝ) : 0 ≤ windowEnergy n P π g := by
    unfold windowEnergy
    refine div_nonneg (Finset.sum_nonneg fun w _ => mul_nonneg ?_ (sq_nonneg _)) (by norm_num)
    exact mul_nonneg (hP.1 _).le (Finset.prod_nonneg fun i _ => hP.2.2.1 _ _)
  unfold projectedGap
  rw [if_pos ⟨f, hf⟩]
  refine csInf_le ⟨0, ?_⟩ ⟨f, hf, rfl⟩
  rintro _ ⟨g, hg, rfl⟩
  exact div_nonneg (nonneg g) hg.le

private theorem threshold_le_one (m : ℕ) (hm : 2 ≤ m) :
    (if m = 2 then (1 / 4 : ℝ) else 1 / (1080 * (m : ℝ))) ≤ 1 := by
  split_ifs
  · norm_num
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  rw [div_le_one (by positivity)]
  linarith

/-- Quantitative estimates for the upper-bound recursion in Section 9. -/
def H1 : Prop :=
  ∀ m : ℕ, 2 ≤ m →
    upperBound (m - 2) ≤ 1 / ((m : ℝ) + 2) ∧
    0 ≤ (upperBound (m - 2))⁻¹ - (m : ℝ) - Real.log (m : ℝ) ∧
    (upperBound (m - 2))⁻¹ - (m : ℝ) - Real.log (m : ℝ) ≤ 5 / 2

/-- Exact gaps in every positive independent kernel. -/
def H2 : Prop :=
  ∀ (m n : ℕ), 2 ≤ m → 2 ≤ n →
    ∀ π : Fin m → ℝ, (∀ i, 0 < π i) → (∑ i, π i) = 1 →
      ReversibleKernel ((fun _ j => π j)) π ∧
      baseGap ((fun _ j => π j)) π = 1 ∧
      projectedGap n ((fun _ j => π j)) π = 1 / (n : ℝ)

/-- The Poincaré lower bounds for the kernels with dependent transitions. -/
def H3 : Prop :=
  ∀ (m n : ℕ), 2 ≤ m → 2 ≤ n →
    ∀ (P : StateKernel m) (π : Fin m → ℝ), ReversibleKernel P π →
      P ≠ (fun _ j => π j) →
      (if m = 2 then (1 / 4 : ℝ) else 1 / (1080 * (m : ℝ))) ≤
        (n : ℝ) * projectedGap n P π / baseGap P π

/-- Trial functions for the nested rare-state construction from Section 9. -/
def H4 : Prop :=
  ∀ m : ℕ, 2 ≤ m → ∀ b : ℝ, upperBound (m - 2) < b →
    ∃ (n : ℕ) (P : StateKernel m) (π : Fin m → ℝ), 2 ≤ n ∧
      ReversibleKernel P π ∧ 0 < baseGap P π ∧
      ∃ f : Counts m → ℝ, 0 < windowVariance n P π f ∧
        (n : ℝ) * (windowEnergy n P π f / windowVariance n P π f) / baseGap P π < b

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_arxiv_2609_27836.main := by
  intro scalar iid dependent witnesses
  have lower (m : ℕ) (hm : 2 ≤ m) :
      (if m = 2 then (1 / 4 : ℝ) else 1 / (1080 * (m : ℝ))) ∈
        lowerBounds (normalizedRatios m) := by
    rintro a ⟨n, P, π, hn, hP, rfl⟩
    by_cases h : P = (fun _ j => π j)
    · subst P
      obtain ⟨_, hb, hp⟩ := iid m n hm hn π hP.1 hP.2.1
      have hn' : (n : ℝ) ≠ 0 := by positivity
      rw [hb, hp, div_one, mul_div_cancel₀ _ hn']
      exact threshold_le_one m hm
    · exact dependent m n hm hn P π hP h
  have nonempty (m : ℕ) (hm : 2 ≤ m) : (normalizedRatios m).Nonempty := by
    let π : Fin m → ℝ := fun _ => 1 / (m : ℝ)
    have hm' : (m : ℝ) ≠ 0 := by positivity
    have hπ : ∀ i, 0 < π i := fun _ => by dsimp [π]; positivity
    have hsum : ∑ i, π i = 1 := by
      simp [π, Finset.sum_const, nsmul_eq_mul, hm']
    exact ⟨_, 2, (fun _ j => π j), π, by decide, (iid m 2 hm (by decide) π hπ hsum).1, rfl⟩
  have every (m : ℕ) (hm : 2 ≤ m) :
      IsGLB (normalizedRatios m) (sInf (normalizedRatios m)) :=
    isGLB_csInf (nonempty m hm) ⟨_, lower m hm⟩
  have upper (m : ℕ) (hm : 2 ≤ m) :
      sInf (normalizedRatios m) ≤ upperBound (m - 2) := by
    by_contra! h
    obtain ⟨n, P, π, hn, hP, hb, f, hf, ht⟩ := witnesses m hm _ h
    have hmem : (n : ℝ) * projectedGap n P π / baseGap P π ∈ normalizedRatios m :=
      ⟨n, P, π, hn, hP, rfl⟩
    have htrial : (n : ℝ) * projectedGap n P π / baseGap P π <
        sInf (normalizedRatios m) :=
      lt_of_le_of_lt (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (projectedGap_le_trial hP hf) (Nat.cast_nonneg n)) hb.le) ht
    exact (not_lt_of_ge ((every m hm).1 hmem)) htrial
  refine ⟨?_, ⟨5 / 2, by norm_num, ?_⟩, ?_⟩
  · intro m hm
    refine ⟨_, every m hm, (every m hm).2 ?_, upper m hm, (scalar m hm).1⟩
    intro a ha
    apply le_trans ?_ (lower m hm ha)
    split_ifs with h
    · subst m
      norm_num
    · exact le_rfl
  · intro m hm
    obtain ⟨_, h0, h1⟩ := scalar m hm
    rwa [abs_of_nonneg h0]
  · have hb := (every 2 (by decide)).2 (lower 2 (by decide))
    have ht := upper 2 (by decide)
    have he : sInf (normalizedRatios 2) = 1 / 4 := le_antisymm ht hb
    simpa only [he] using every 2 (by decide)

end OMA.R_arxiv_2609_27836_R1
