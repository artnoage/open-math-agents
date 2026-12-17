import Mathlib

/-!
# Covering radius of lattice points on the sphere (Bourgain P289)

Source: J. Bourgain, P. Sarnak and Z. Rudnick, *Local statistics of lattice points on the
sphere*, Contemp. Math. 661 (2016), 269–282; arXiv:1204.0134v3, §1.4, Conjecture 1.8:
"`M(\hat E(n)) = N^{-1/2+o(1)}` as `n → ∞`", where
`E(n) = {x ∈ ℤ³ : x₁²+x₂²+x₃² = n}`, `N = N_n = #E(n)`,
`\hat E(n) = E(n)/√n ⊂ S²`, and the covering radius `M(P₁,…,P_N)` is the least `r>0` such
that every point of `S²` is within Euclidean distance at most `r` of some `P_j`.

We take n tending to infinity through n ≢ 0, 4, 7 (mod 8), as in the discussion of
(1.2)–(1.4) on page 2. These levels admit a primitive representation. We count all
representations on those levels, including the imprimitive ones. To express the
exponent, we give both inequalities for each positive ε.
-/

open Filter

namespace OMA.S_bourgain_p289

/-- The integer lattice point `(m₁,m₂,m₃)` as a vector in Euclidean `ℝ³`. -/
noncomputable def latticeVec (m : Fin 3 → ℤ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (fun i : Fin 3 => (m i : ℝ))

/-- The number `N_n` of lattice points on the sphere `|m|² = n`. -/
noncomputable def pointCount (n : ℕ) : ℕ :=
  Nat.card {m : Fin 3 → ℤ // (∑ i : Fin 3, (m i : ℤ) ^ 2) = (n : ℤ)}

/-- The normalized set `\hat E(n) = E(n)/√n` on the unit sphere `S²`. -/
noncomputable def normalizedSphere (n : ℕ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {y | ∃ m : Fin 3 → ℤ,
    (∑ i : Fin 3, (m i : ℤ) ^ 2) = (n : ℤ) ∧
    y = (1 / Real.sqrt (n : ℝ)) • latticeVec m}

/-- Covering radius of a subset `A` of `S²`: least `r ≥ 0` such that every unit vector
is within Euclidean distance at most `r` of some point of `A`. -/
noncomputable def coveringRadius (A : Set (EuclideanSpace ℝ (Fin 3))) : ℝ :=
  sInf {r : ℝ | 0 ≤ r ∧
    ∀ y : EuclideanSpace ℝ (Fin 3), ‖y‖ = 1 → ∃ x ∈ A, ‖y - x‖ ≤ r}

/-- Bourgain–Sarnak–Rudnick P289, Conjecture 1.8: the covering radius of the normalized
lattice points on the sphere `|m|² = n` is `N_n^{-1/2+o(1)}`. -/
theorem main :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      n % 8 ≠ 0 → n % 8 ≠ 4 → n % 8 ≠ 7 →
        (pointCount n : ℝ) ^ (-(1 / 2 : ℝ) - ε) ≤ coveringRadius (normalizedSphere n) ∧
          coveringRadius (normalizedSphere n) ≤ (pointCount n : ℝ) ^ (-(1 / 2 : ℝ) + ε) := by
  sorry

end OMA.S_bourgain_p289
