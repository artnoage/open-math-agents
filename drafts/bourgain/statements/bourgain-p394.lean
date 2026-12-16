import Mathlib

/-!
# Bourgain catalog P394: gaps between sums of two squares

Bourgain, Rudnick, and Sarnak, *Spatial statistics for lattice points on the sphere I:
Individual results*, final section, "Gaps between sums of two squares".
https://arxiv.org/abs/1606.05880
-/

namespace OMA.S_bourgain_p394

/-- The positive natural numbers representable as a sum of two squares. -/
def positiveSumsOfTwoSquares : Set ℕ := {n | 0 < n ∧ ∃ a b : ℕ, n = a ^ 2 + b ^ 2}

/-- For each positive exponent, the gap following a positive sum of two squares is
bounded by a constant times that number raised to the exponent. -/
theorem main :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ n m : ℕ, n ∈ positiveSumsOfTwoSquares → m ∈ positiveSumsOfTwoSquares → n < m →
        (∀ k : ℕ, n < k → k < m → k ∉ positiveSumsOfTwoSquares) →
        (m : ℝ) - (n : ℝ) ≤ C * (n : ℝ) ^ ε := by
  sorry

end OMA.S_bourgain_p394
