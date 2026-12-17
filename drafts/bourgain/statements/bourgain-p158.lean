import Mathlib

/-!
# Squares are Λ(p) for p < 4 (Rudin; Bourgain P158)

Source: J. Bourgain, *Λ_p-sets in analysis: results, problems and related aspects*,
Handbook of the Geometry of Banach Spaces, Vol. I (2001), 195–232, §2d (as quoted in the
Bourgain-problems P158 sheet); original question of W. Rudin, *Trigonometric series with
gaps*, J. Math. Mech. 9 (1960), 203–227, §4.6.

For `N ≥ 1` and coefficients `aₙ`, let `F(t) = ∑_{n=1}^N aₙ e(n² t)`, where
`e(u) = exp(2π i u)`. Rudin's question asks whether the squares are a Λ(p) set for every
`2 < p < 4`, i.e. whether the sharp constant in
`‖F‖_{L^p(T)} ≤ K_p(N) (∑ |aₙ|²)^{1/2}`
is bounded independently of `N` for each fixed `p ∈ (2,4)`.
For the logarithmic endpoint
growth at p = 4, see arXiv:2612.12411 and arXiv:2612.14403.
-/

namespace OMA.S_bourgain_p158

open intervalIntegral

/-- The trigonometric polynomial with frequencies the first `N` positive squares:
`t ↦ ∑_{n : Fin N} a n * exp(2π i (n+1)^2 t)`. -/
noncomputable def squarePolynomial (N : ℕ) (a : Fin N → ℂ) (t : ℝ) : ℂ :=
  ∑ n : Fin N,
    a n * Complex.exp (Complex.I * Complex.ofReal (2 * Real.pi * (((n.1 + 1) ^ 2 : ℕ) : ℝ) * t))

/-- The `L^p` norm on one period of a complex-valued function on the circle,
normalized so that the measure of the period is `1`. -/
noncomputable def lpNorm (p : ℝ) (f : ℝ → ℂ) : ℝ :=
  (∫ t in (0 : ℝ)..1, (‖f t‖) ^ p) ^ (1 / p)

/-- The `ℓ²` norm of the coefficient vector `a`. -/
noncomputable def coeffL2Norm {N : ℕ} (a : Fin N → ℂ) : ℝ :=
  Real.sqrt (∑ n : Fin N, Complex.normSq (a n))

/-- The squares form a `Λ(p)` set: the `L^p` norm of every finite trigonometric polynomial
with frequencies among the squares is controlled by its `L²` norm with a constant independent
of the number of terms. -/
def SquaresLambdaP (p : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (N : ℕ) (a : Fin N → ℂ),
      lpNorm p (squarePolynomial N a) ≤ C * coeffL2Norm a

/-- Rudin's Λ(p) question for the squares: for every `p` with `2 < p < 4`, the squares
form a `Λ(p)` set. -/
theorem main :
    ∀ p : ℝ, 2 < p → p < 4 → SquaresLambdaP p := by
  sorry

end OMA.S_bourgain_p158
