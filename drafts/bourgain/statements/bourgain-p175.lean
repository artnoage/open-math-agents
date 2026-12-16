import Mathlib

/-!
# Bourgain catalog P175: the k-fold integer sum–product conjecture

Bourgain and Chang, *On the size of k-fold sum and product sets of integers*,
Section 1, conjecture (ii). https://arxiv.org/abs/math/0309055
-/

open scoped Pointwise

namespace OMA.S_bourgain_p175

/-- For each $k \ge 2$ and $\varepsilon > 0$, the sum of the cardinalities of the
$k$-fold sumset and product set of a finite nonempty integer set $A$ exceeds
$c_{k,\varepsilon}|A|^{k-\varepsilon}$ for some uniform positive constant.
Pointwise scalar multiplication and power allow repetitions of elements of $A$. -/
theorem main :
    ∀ k : ℕ, 2 ≤ k → ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ A : Finset ℤ, A.Nonempty →
        C * (A.card : ℝ) ^ ((k : ℝ) - ε) < ((k • A).card : ℝ) + ((A ^ k).card : ℝ) := by
  sorry

end OMA.S_bourgain_p175
