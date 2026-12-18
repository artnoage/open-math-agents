import Mathlib

/-!
# The Strong Elton partition problem (Bourgain P371)

Source: J. Bourgain and M. Lewko, *Sidonicity and variants of Kaczmarz's problem*,
Ann. Inst. Fourier 67 (2017) 1321--1352, Problem 10.5, arXiv:1504.05290.

Let `x₁,...,xₙ` be unit vectors in a Banach space `X`, and suppose that for all
scalar sequences `λ` and some `γ > 0`,
`γ ∑ |λᵢ| ≤ ∫ ‖∑ λᵢ rᵢ(ω) xᵢ‖ dω`.
The Strong Elton problem asks whether `{1,...,n}` can be partitioned into
`M(γ)` sets so that on each set the vectors satisfy an ordinary lower bound
`β(γ) ∑ |λᵢ| ≤ ‖∑ λᵢ xᵢ‖`.

Conventions:
* Rademacher signs are averaged over `σ : Fin n → Bool`.
* `p : Fin n → Fin M` encodes the partition into `M` labelled parts; for small
  `n` some labels may be empty, which is harmless for the lower bound.
-/

namespace OMA.S_bourgain_p371

/-- The Rademacher average of a finite tuple of vectors, averaged over all sign
choices `σ : Fin n → Bool`. -/
noncomputable def rademacherAverage {n : ℕ} {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] (x : Fin n → X) : ℝ :=
  (∑ σ : Fin n → Bool, ‖∑ i, (if σ i then (1 : ℂ) else -1) • x i‖) / (2 : ℝ) ^ n

/-- Strong Elton partition problem (Problem 10.5): a uniform Rademacher lower
bound yields, depending only on `γ`, a fixed number of parts and a uniform
ordinary lower bound on each part. -/
def StrongEltonConjecture : Prop :=
  ∀ γ : ℝ, 0 < γ → ∃ M : ℕ, 0 < M ∧ ∃ β : ℝ, 0 < β ∧
    ∀ n : ℕ, 1 ≤ n →
      ∀ (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
        (x : Fin n → X),
        (∀ i, ‖x i‖ = 1) →
        (∀ c : Fin n → ℂ, γ * (∑ i, ‖c i‖) ≤ rademacherAverage
          (fun i ↦ c i • x i)) →
        ∃ p : Fin n → Fin M, ∀ j : Fin M, ∀ c : Fin n → ℂ,
          β * (∑ i : Fin n, if p i = j then ‖c i‖ else 0) ≤
            ‖∑ i : Fin n, if p i = j then c i • x i else 0‖

theorem main : StrongEltonConjecture := by
  sorry

end OMA.S_bourgain_p371
