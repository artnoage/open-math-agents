import Mathlib

/-!
# Additive triples in large multiplicative subgroups of prime fields (Bourgain P335)

Source: Noga Alon and Jean Bourgain, "Additive patterns in multiplicative subgroups",
Geom. Funct. Anal. 24 (2014), Section 4, page 12.
https://web.math.princeton.edu/~nalon/PDFS/multip3.pdf#page=12
-/

namespace OMA.S_bourgain_p335

/-- For every real `ε > 0` there is an integer threshold `P₀(ε)` such that every subgroup `H`
of `F_p^×` with `|H| ≥ p^(2/3 + ε)` contains `x, y, z ∈ H` with `x + y = z` in `F_p`,
for every prime `p ≥ P₀(ε)`. Repetitions are allowed. -/
theorem main :
    ∀ ε : ℝ, 0 < ε → ∃ P₀ : ℕ, ∀ p : ℕ, Nat.Prime p → P₀ ≤ p →
      ∀ H : Subgroup (ZMod p)ˣ,
        (p : ℝ) ^ ((2 : ℝ) / 3 + ε) ≤ (Nat.card H : ℝ) →
          ∃ x y z : H,
            ((x : (ZMod p)ˣ) : ZMod p) + ((y : (ZMod p)ˣ) : ZMod p) =
              ((z : (ZMod p)ˣ) : ZMod p) := by
  sorry

end OMA.S_bourgain_p335
