import Mathlib

/-!
# Nearest-neighbour spacing on the sphere (Bourgain P287)

Source: J. Bourgain, P. Sarnak and Z. Rudnick, *Local statistics of lattice points on the
sphere*, Contemp. Math. 661 (2016), §1.3, Conjecture 1.4,
arXiv:1204.0134v3; and J. Bourgain, Z. Rudnick and P. Sarnak, *Spatial statistics for
lattice points on the sphere I: individual results*, Conjecture 1.4,
arXiv:1606.05880v2.

Conventions:
* `E(n) = {x ∈ ℤ³ : x₁² + x₂² + x₃² = n}` counts all ordered signed triples,
  `N = N_n = #E(n)`, and `\hat E(n) = {x/√n : x ∈ E(n)} ⊂ S²`.
* For each `x ∈ E(n)`, let `d_x` be its nearest-neighbour chord distance among distinct
  points of `\hat E(n)`. The spacing measure is
  `μ_n = (1/N) ∑_x δ_{(N/4) d_x²}` on `[0,∞)`.
* The conjecture states that `μ_n → e^{-t} dt` weakly as `n → ∞` through square-free
  `n ≠ 7 (mod 8)`.
* Because the exponential CDF `1 - e^{-t}` (and `0` for `t < 0`) is continuous, weak
  convergence of these probability measures on the line is equivalently convergence of
  their cumulative distribution functions at every `t : ℝ`. The definition below counts
  points whose nearest neighbour satisfies `(N/4) d_x² ≤ t`, expressed without a minimum
  by quantifying over a distinct neighbour.
-/

namespace OMA.S_bourgain_p287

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

/-- The range in Conjecture 1.4 of arXiv:1606.05880: square-free `n ≠ 7 (mod 8)`.
Square-freeness excludes `n ≡ 0,4 (mod 8)`. -/
def Eligible (n : ℕ) : Prop :=
  Squarefree n ∧ n % 8 ≠ 7

/-- Empirical cumulative distribution function at `t` of the rescaled nearest-neighbour
squared-distance measure `μ_n`: the fraction of `x ∈ E(n)` having a distinct neighbour
`y ∈ E(n)` with `(N_n/4) * chord(x,y)² ≤ t`. -/
noncomputable def spacingCDF (n : ℕ) (t : ℝ) : ℝ := by
  classical
  let S := latticePoints n
  let N : ℝ := (S.card : ℝ)
  let counted := S.filter fun x ↦
    ∃ y ∈ S, y ≠ x ∧ (N / 4) * (chord n x y) ^ 2 ≤ t
  exact (counted.card : ℝ) / N

/-- CDF of the unit exponential distribution on `[0,∞)`, extended by `0` to negative `t`. -/
noncomputable def exponentialCDF (t : ℝ) : ℝ :=
  if 0 ≤ t then 1 - Real.exp (-t) else 0

/-- BRS nearest-neighbour conjecture: the measures `μ(\hat E(n))` converge weakly to the
unit exponential law `e^{-x} dx` along square-free `n ≠ 7 (mod 8)`. -/
def NearestNeighbourExponentialConjecture : Prop :=
  ∀ t : ℝ, ∀ δ : ℝ, 0 < δ → ∃ n₀ : ℕ,
    ∀ n : ℕ, n₀ ≤ n → Eligible n →
      |spacingCDF n t - exponentialCDF t| < δ

theorem main :
    NearestNeighbourExponentialConjecture := by
  sorry

end OMA.S_bourgain_p287
