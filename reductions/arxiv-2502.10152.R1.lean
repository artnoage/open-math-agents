import OMAStatements.S_arxiv_2502_10152
import Mathlib

namespace OMA.R_arxiv_2502_10152_R1

open OMA.S_arxiv_2502_10152
open scoped BigOperators InnerProductSpace

private noncomputable def offDiag (x : Configuration) (i j : Fin 7) : ℝ :=
  if i = j then 1 else dist (x i) (x j) ^ 2

/-- The order-independent product over ordered pairs is the square of the objective. -/
theorem objective_sq (x : Configuration) :
    objective x ^ 2 = ∏ i : Fin 7, ∏ j : Fin 7, (if i = j then 1 else dist (x i) (x j) ^ 2) := by
  change objective x ^ 2 = ∏ i : Fin 7, ∏ j : Fin 7, offDiag x i j
  classical
  let p (i j : Fin 7) := if i < j then dist (x i) (x j) ^ 2 else 1
  have hp : objective x = ∏ i : Fin 7, ∏ j : Fin 7, p i j := by
    unfold objective
    simp only [p, Finset.prod_filter]
  have hs : (∏ i : Fin 7, ∏ j : Fin 7, p i j) = ∏ i : Fin 7, ∏ j : Fin 7, p j i :=
    Finset.prod_comm
  rw [hp, pow_two]
  nth_rw 2 [hs]
  simp only [← Finset.prod_mul_distrib]
  congr 1
  funext i
  congr 1
  funext j
  rcases lt_trichotomy i j with hij | rfl | hij
  · simp [p, offDiag, hij, hij.ne, not_lt_of_ge hij.le]
  · simp [p, offDiag]
  · simp [p, offDiag, hij, hij.ne', not_lt_of_ge hij.le, dist_comm]

private theorem objective_congruent (σ : Equiv.Perm (Fin 7)) (T : Space ≃ₗᵢ[ℝ] Space) :
    objective (fun i => T (bipyramid (σ i))) = objective bipyramid := by
  have hs : ∀ i j, offDiag (fun r => T (bipyramid (σ r))) i j =
      offDiag bipyramid (σ i) (σ j) := by
    intro i j
    simp [offDiag, T.isometry.dist_eq, σ.injective.eq_iff]
  have hp : objective (fun i => T (bipyramid (σ i))) ^ 2 = objective bipyramid ^ 2 := by
    rw [objective_sq, objective_sq]
    change (∏ i : Fin 7, ∏ j : Fin 7, offDiag (fun r => T (bipyramid (σ r))) i j) =
      ∏ i : Fin 7, ∏ j : Fin 7, offDiag bipyramid i j
    simp_rw [hs, Equiv.prod_comp σ]
    exact Equiv.prod_comp σ (fun k => ∏ j, offDiag bipyramid k j)
  have hnon (x : Configuration) : 0 ≤ objective x :=
    Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => sq_nonneg _
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hp with he | he
  · exact he
  · linarith [hnon (fun i => T (bipyramid (σ i))), hnon bipyramid]

/-- An admissible bipyramid and existence of a global maximizer. -/
def H1 : Prop :=
  OnSphere bipyramid ∧ ∃ x : Configuration, Maximizes x

/-- Criticality, zero centroid, and nonplanarity of all global maximizers. -/
def H2 : Prop :=
  ∀ x : Configuration, Maximizes x →
    (∀ i : Fin 7, (∑ j ∈ Finset.univ.erase i,
      (1 - ⟪x i, x j⟫_ℝ)⁻¹ • (x i - x j)) = (6 : ℝ) • x i) ∧
    (∑ i, x i) = 0 ∧
    (∀ u : Space, ‖u‖ = 1 → ∃ i : Fin 7, ⟪u, x i⟫_ℝ ≠ 0)

/-- The published classification of critical configurations with a dipole. -/
def H3 : Prop :=
  ∀ x : Configuration, OnSphere x →
    (∀ i : Fin 7, (∑ j ∈ Finset.univ.erase i,
      (1 - ⟪x i, x j⟫_ℝ)⁻¹ • (x i - x j)) = (6 : ℝ) • x i) →
    (∃ i j : Fin 7, i ≠ j ∧ x i = -x j) →
    ∃ (σ : Equiv.Perm (Fin 7)) (T : Space ≃ₗᵢ[ℝ] Space),
      ∀ i : Fin 7, x i = T (bipyramid (σ i))

/-- The existence of a dipole in every centered, spanning global maximizer. -/
def H4 : Prop :=
  ∀ x : Configuration, Maximizes x → (∑ i, x i) = 0 →
    (∀ u : Space, ‖u‖ = 1 → ∃ k : Fin 7, ⟪u, x k⟫_ℝ ≠ 0) →
    ∃ i j : Fin 7, i ≠ j ∧ x i = -x j

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_arxiv_2502_10152.main := by
  intro hExist hCritical hDipole hAntipodal
  have hclass (x : Configuration) (hx : Maximizes x) :
      ∃ (σ : Equiv.Perm (Fin 7)) (T : Space ≃ₗᵢ[ℝ] Space),
        ∀ i : Fin 7, x i = T (bipyramid (σ i)) := by
    obtain ⟨hc, hz, hs⟩ := hCritical x hx
    exact hDipole x hx.1 hc (hAntipodal x hx hz hs)
  refine ⟨⟨hExist.1, ?_⟩, hclass⟩
  obtain ⟨x, hx⟩ := hExist.2
  obtain ⟨σ, T, he⟩ := hclass x hx
  have ho : objective x = objective bipyramid := by
    rw [funext he, objective_congruent]
  intro y hy
  rw [← ho]
  exact hx.2 y hy

end OMA.R_arxiv_2502_10152_R1
