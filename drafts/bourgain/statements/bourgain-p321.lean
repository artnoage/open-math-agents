import Mathlib

/-!
# Legendre sums of quadratic polynomials over short intervals (Bourgain P321)

Source: J. Bourgain, S. V. Konyagin and I. E. Shparlinski, *Character sums and
deterministic polynomial root finding in finite fields*, arXiv:1308.4803v2 (2014),
§4 "Comments", p. 10. They ask for nontrivial bounds
`|∑_{x=1}^H ((x+s₁)(x+s₂)/p)| ≤ H p^{-η}`
for intervals of length `H ≥ p^α` with some fixed `α < 1/2`, uniformly over
`s₁, s₂ ∈ F_p`, `s₁ ≠ s₂`.

Conventions:
* The paper's bound is asymptotic in `p` (its implied constants are absolute).
  We allow an absolute constant `C`. Without it the statement is false for a small
  prime: at `p = 7`, `H = 3 ≥ 7^α`, `s₁ = 1`, `s₂ = 2` all three terms equal `-1`.
* The sum is over `x = 1, ..., H`; `s₁, s₂` enter through `ZMod.val`, and the
  symbol is Mathlib's `legendreSym p`.
* We take `p^α ≤ H < p`. Longer intervals add complete periods, each summing to
  `-1`, so they follow from this range after shrinking `η`.
-/

namespace OMA.S_bourgain_p321

/-- The quadratic-polynomial Legendre-sum question of BKS §4: a power saving
for intervals of length at least `p^α` with some `α < 1/2`. -/
def QuadraticLegendreSumConjecture : Prop :=
  ∃ α η C : ℝ, 0 < α ∧ α < 1 / 2 ∧ 0 < η ∧ 0 < C ∧
    ∀ (p : ℕ) [Fact p.Prime] (H : ℕ),
      (p : ℝ) ^ α ≤ (H : ℝ) → (H : ℝ) < (p : ℝ) →
      ∀ s₁ s₂ : ZMod p, s₁ ≠ s₂ →
        |(∑ x ∈ Finset.Icc 1 H,
            ((legendreSym p (((x : ℤ) + (s₁.val : ℤ)) *
              ((x : ℤ) + (s₂.val : ℤ))) : ℤ) : ℝ))| ≤
          C * (H : ℝ) * (p : ℝ) ^ (-η)

theorem main : QuadraticLegendreSumConjecture := by
  sorry

end OMA.S_bourgain_p321
