import OMAStatements.S_arxiv_2101_09718
import Mathlib

open Filter
open scoped Topology

namespace OMA.R_arxiv_2101_09718_R1

private abbrev σ := ArithmeticFunction.sigma 1

/-- Turn the reciprocal condition into a positive integral divisor test. -/
def H1 : Prop :=
  ∀ n : ℕ, OMA.S_arxiv_2101_09718.InS n ↔
    Odd n ∧ σ n < 2 * n ∧ (2 * n - σ n) ∣ σ n

/-- A fixed bound on the number of distinct prime factors gives finitely many solutions. -/
def H2 : Prop :=
  ∀ b : ℕ, {n : ℕ | OMA.S_arxiv_2101_09718.InS n ∧ n.primeFactors.card ≤ b}.Finite

/-- The logarithmic count for the integral sieve with more than four distinct primes. -/
def H3 : Prop :=
  Tendsto
    (fun k : ℕ ↦
      (Nat.card {n : ℕ // n ≤ k ∧ Odd n ∧ σ n < 2 * n ∧ (2 * n - σ n) ∣ σ n ∧
        4 < n.primeFactors.card} : ℝ) / (10 * Real.log k)) atTop (𝓝 1)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_arxiv_2101_09718.main := by
  classical
  intro h1 h2 h3
  let small (k : ℕ) := (Finset.range (k + 1)).filter
    (fun n ↦ OMA.S_arxiv_2101_09718.InS n ∧ n.primeFactors.card ≤ 4)
  let large (k : ℕ) := (Finset.range (k + 1)).filter
    (fun n ↦ OMA.S_arxiv_2101_09718.InS n ∧ 4 < n.primeFactors.card)
  let all (k : ℕ) := (Finset.range (k + 1)).filter OMA.S_arxiv_2101_09718.InS
  have hadd (k : ℕ) : (small k).card + (large k).card = (all k).card := by
    have hu : small k ∪ large k = all k := by
      ext n
      simp only [small, large, all, Finset.mem_union, Finset.mem_filter]
      by_cases hw : n.primeFactors.card ≤ 4
      · simp [hw]
      · simp [Nat.lt_of_not_ge hw]
    rw [← hu, Finset.card_union_of_disjoint]
    apply Finset.disjoint_left.mpr
    intro n hs hl
    have hsn := (Finset.mem_filter.mp hs).2.2
    have hln := (Finset.mem_filter.mp hl).2.2
    omega
  have hcard (k : ℕ) :
      OMA.S_arxiv_2101_09718.count k = (all k).card := by
    unfold OMA.S_arxiv_2101_09718.count
    let e : {n : ℕ // n ≤ k ∧ OMA.S_arxiv_2101_09718.InS n} ≃ (all k) :=
      Equiv.subtypeEquivRight fun n ↦ by
        simp [all]
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]
  have hlarge (k : ℕ) :
      Nat.card {n : ℕ // n ≤ k ∧ Odd n ∧ σ n < 2 * n ∧ (2 * n - σ n) ∣ σ n ∧
        4 < n.primeFactors.card} = (large k).card := by
    let e : {n : ℕ // n ≤ k ∧ Odd n ∧ σ n < 2 * n ∧ (2 * n - σ n) ∣ σ n ∧
        4 < n.primeFactors.card} ≃ (large k) :=
      Equiv.subtypeEquivRight fun n ↦ by
        have h := h1 n
        simp [large, h, and_assoc]
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]
  have hlargeLim : Tendsto (fun k ↦ ((large k).card : ℝ) / (10 * Real.log k))
      atTop (𝓝 1) := by
    unfold H3 at h3
    simpa only [hlarge] using h3
  have hsmallLim : Tendsto (fun k ↦ ((small k).card : ℝ) / (10 * Real.log k))
      atTop (𝓝 0) := by
    let S := (h2 4).toFinset
    have hb (k : ℕ) : (small k).card ≤ S.card := by
      refine Finset.card_le_card ?_
      intro n hn
      simpa [S] using (Finset.mem_filter.mp hn).2
    have hlog : Tendsto (fun k : ℕ ↦ 10 * Real.log k) atTop atTop :=
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop (by norm_num)
    have hupper : Tendsto (fun k : ℕ ↦ (S.card : ℝ) / (10 * Real.log k)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hlog
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
    · filter_upwards [eventually_ge_atTop (2 : ℕ)] with k hk
      positivity
    · filter_upwards [eventually_ge_atTop (2 : ℕ)] with k hk
      apply div_le_div_of_nonneg_right (by exact_mod_cast hb k)
      positivity
  convert hsmallLim.add hlargeLim using 1
  · ext k
    rw [hcard, ← hadd, Nat.cast_add, add_div]
  · simp

end OMA.R_arxiv_2101_09718_R1
