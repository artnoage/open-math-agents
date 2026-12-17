import Mathlib

/-!
# Ripley's point-pair statistic for spherical lattice points (Bourgain P286)

Source: J. Bourgain, P. Sarnak and Z. Rudnick, *Local statistics of lattice points on the
sphere*, Contemp. Math. 661 (2016), §1.2, equation (1.10),
arXiv:1204.0134v3; and J. Bourgain, Z. Rudnick and P. Sarnak, *Spatial statistics for
lattice points on the sphere I: individual results*, Conjecture 1.2 and §1.2,
arXiv:1606.05880v2.

Conventions:
* `E(n) = {x ∈ ℤ³ : x₁² + x₂² + x₃² = n}` counts all ordered signed triples,
  `N = N_n = #E(n)`, and `\hat E(n) = {x/√n : x ∈ E(n)} ⊂ S²`.
* `K_r(\hat E(n))` counts ordered pairs of distinct points of `\hat E(n)` whose Euclidean
  chord distance is `< r` (matching the displayed definition in the source).
* The conjecture is stated for square-free `n` with `n % 8 ≠ 7` (square-freeness already
  excludes `n % 8 = 0,4`).
* For each fixed `ε > 0`, it asserts a uniform relative asymptotic over all real
  `r` with `N_n^(-1+ε) ≤ r ≤ 2`, as `n → ∞` through the eligible integers.
-/

namespace OMA.S_bourgain_p286

/-- An integer vector in `ℤ³`, with the usual ordering of signed coordinates. -/
abbrev Point := ℤ × ℤ × ℤ

/-- Integer solutions of `x₁² + x₂² + x₃² = n`, including all signs and permutations.
The box `[-n,n]³` is sufficient because every coordinate has absolute value at most `√n`. -/
noncomputable def latticePoints (n : ℕ) : Finset Point :=
  let I : Finset ℤ := Finset.Icc (-(n : ℤ)) (n : ℤ)
  (I ×ˢ (I ×ˢ I)).filter fun x ↦
    x.1 ^ 2 + x.2.1 ^ 2 + x.2.2 ^ 2 = (n : ℤ)

/-- The normalized Euclidean chord distance between the points on `S²` corresponding to
`x,y ∈ E(n)`: `√(((x₁-y₁)² + (x₂-y₂)² + (x₃-y₃)²) / n)`. -/
noncomputable def chord (n : ℕ) (x y : Point) : ℝ :=
  Real.sqrt ((((x.1 - y.1 : ℤ) : ℝ) ^ 2 +
    ((x.2.1 - y.2.1 : ℤ) : ℝ) ^ 2 +
    ((x.2.2 - y.2.2 : ℤ) : ℝ) ^ 2) / (n : ℝ))

/-- Ripley's point-pair count `K_r(\hat E(n))`: ordered pairs of distinct solutions
whose normalized Euclidean chord distance is `< r`. -/
noncomputable def ripleyCount (n : ℕ) (r : ℝ) : ℕ := by
  classical
  exact ((latticePoints n) ×ˢ (latticePoints n)).filter
    (fun p ↦ p.1 ≠ p.2 ∧ chord n p.1 p.2 < r) |>.card

/-- The range of `n` in Conjecture 1.2 of arXiv:1606.05880: square-free `n ≠ 7 (mod 8)`.
Square-freeness implies `4 ∤ n`, hence also rules out `0` and `4` modulo `8`. -/
def Eligible (n : ℕ) : Prop :=
  Squarefree n ∧ n % 8 ≠ 7

/-- BRS equation (1.10): for every fixed `ε > 0`, uniformly for
`N_n^(-1+ε) ≤ r ≤ 2`,
`K_r(\hat E(n)) ~ N_n² r² / 4` as `n → ∞` through square-free `n ≠ 7 (mod 8)`. -/
def RipleyConjecture : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ δ : ℝ, 0 < δ → ∃ n₀ : ℕ,
    ∀ n : ℕ, n₀ ≤ n → Eligible n →
      let S := latticePoints n
      let N : ℝ := (S.card : ℝ)
      ∀ r : ℝ, N ^ (-1 + ε) ≤ r → r ≤ 2 →
        |(ripleyCount n r : ℝ) / (N ^ 2 * r ^ 2 / 4) - 1| < δ

theorem main : RipleyConjecture := by
  sorry

end OMA.S_bourgain_p286
