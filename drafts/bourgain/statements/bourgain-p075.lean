import Mathlib

/-!
# Existence of true `Λ(2)`-sets (Bourgain P075)

Source: H. Queffélec, *Existence de vrais Λ(p) d'après J. Bourgain*, Publ. Math. Orsay 89-02
(1989), exposé of J. Bourgain, *Bounded orthogonal systems and the Λ(p)-set problem*,
Acta Math. 162 (1989), 227–245; see also H. Queffélec and M. Queffélec,
*Diophantine approximation and coboundary equations*, HAL hal-04431858 (2024), §3.2.1;
and the Bourgain P075 sheet ("True Λ(2) sets").

For a real `p > 0`, a set `S ⊆ ℤ` is a `Λ(p)`-set when there is `q < p` and `C > 0` such
that every trigonometric polynomial with finite spectrum in `S` satisfies
`‖P‖_{L^p} ≤ C ‖P‖_{L^q}` on the unit circle (with normalized measure). A true `Λ(p)`-set
is a `Λ(p)`-set which is not a `Λ(q)`-set for any `q > p`. Bourgain proved that true
`Λ(p)`-sets exist for every `p > 2`; the question recorded in P075 is whether true `Λ(2)`
sets exist.

This file states the question in Mathlib-only form using the standard real-variable
definition of `Λ(p)` (which is equivalent to the `L^2` formulation for `p > 2`).
-/

open intervalIntegral

namespace OMA.S_bourgain_p075

/-- The trigonometric polynomial on the unit circle with finite spectrum `t` and coefficients
`a : ℤ → ℂ`. -/
noncomputable def trigPoly (t : Finset ℤ) (a : ℤ → ℂ) (θ : ℝ) : ℂ :=
  ∑ n ∈ t, a n * Complex.exp
    (Complex.I * Complex.ofReal (2 * Real.pi * (n : ℝ) * θ))

/-- The `L^p` norm over one period of the unit circle, normalized to measure `1`. -/
noncomputable def lpNorm (p : ℝ) (f : ℝ → ℂ) : ℝ :=
  (∫ θ in (0 : ℝ)..1, ‖f θ‖ ^ p) ^ (1 / p)

/-- A subset `S ⊆ ℤ` is a `Λ(p)`-set when there is a smaller exponent `q < p` and a constant
`C` controlling all trigonometric polynomials with spectrum in `S`:
`‖P‖_{L^p} ≤ C ‖P‖_{L^q}`. -/
def IsLambdaSet (p : ℝ) (S : Set ℤ) : Prop :=
  ∃ q : ℝ, 0 < q ∧ q < p ∧
    ∃ C : ℝ, 0 < C ∧
      ∀ (t : Finset ℤ) (a : ℤ → ℂ),
        (↑t : Set ℤ) ⊆ S →
          lpNorm p (trigPoly t a) ≤ C * lpNorm q (trigPoly t a)

/-- A `true Λ(p)`-set is a `Λ(p)`-set which is not a `Λ(q)`-set for any `q > p`. -/
def TrueLambdaSet (p : ℝ) (S : Set ℤ) : Prop :=
  IsLambdaSet p S ∧ ∀ q : ℝ, p < q → ¬ IsLambdaSet q S

/-- Bourgain P075 (Queffélec's question): do true `Λ(2)`-sets exist? -/
theorem main :
    ∃ S : Set ℤ, TrueLambdaSet 2 S := by
  sorry

end OMA.S_bourgain_p075
