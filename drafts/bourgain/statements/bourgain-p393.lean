import Mathlib

/-!
# Linnik's sums of two squares and a mini-square (Bourgain P393)

Source: J. Bourgain, Z. Rudnick and P. Sarnak, *Spatial statistics for lattice points
on the sphere I: individual results*, Bull. Iranian Math. Soc. 43 (2017) 361--386,
§1, arXiv:1606.05880. The quoted consequence of Linnik's conjecture says that every
integer `n` with `n % 8 ∉ {0, 4, 7}` can be written
`n = x² + y² + z²` with `z = O(n^ε)` for every `ε > 0`.

Conventions:
* `n` is a natural number; the residue condition excludes `n = 0` and is the
  admissible condition `4 ∤ n`, `n ≠ 7 (mod 8)`.
* `x, y, z : ℕ`; signs of an integer solution are absorbed by squaring.
* `z = O(n^ε)` is encoded by `∀ ε > 0, ∃ C ≥ 0, ∀ n ... , z ≤ C n^ε`.
-/

namespace OMA.S_bourgain_p393

/-- Linnik's mini-square consequence of the shrinking-target conjecture: every
admissible `n` is a sum of two squares and a square of size `O(n^ε)`. -/
def MiniSquareConjecture : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧
    ∀ n : ℕ, n % 8 ≠ 0 → n % 8 ≠ 4 → n % 8 ≠ 7 →
      ∃ x y z : ℕ, x ^ 2 + y ^ 2 + z ^ 2 = n ∧ (z : ℝ) ≤ C * (n : ℝ) ^ ε

theorem main : MiniSquareConjecture := by
  sorry

end OMA.S_bourgain_p393
