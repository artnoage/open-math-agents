import Mathlib

/-!
# Closest pairs of lattice points projected onto the unit sphere (P288)

J. Bourgain, P. Sarnak and Z. Rudnick, *Local statistics of lattice points on the sphere*,
Conjecture 1.6 and equations (1.2)–(1.4), (1.15). https://arxiv.org/abs/1204.0134
-/

namespace OMA.S_bourgain_p288

abbrev Point := ℤ × ℤ × ℤ

/-- All integral representations of n by three squares, including signs and order.
The box is sufficient because every coordinate has absolute value at most √n. -/
noncomputable def latticePoints (n : ℕ) : Finset Point :=
  let I := Finset.Icc (-(n : ℤ)) (n : ℤ)
  (I ×ˢ (I ×ˢ I)).filter fun x ↦ x.1 ^ 2 + x.2.1 ^ 2 + x.2.2 ^ 2 = (n : ℤ)

/-- Euclidean distance after dividing both vectors by √n. -/
noncomputable def chord (n : ℕ) (x y : Point) : ℝ :=
  Real.sqrt ((((x.1 - y.1 : ℤ) : ℝ) ^ 2 +
    ((x.2.1 - y.2.1 : ℤ) : ℝ) ^ 2 + ((x.2.2 - y.2.2 : ℤ) : ℝ) ^ 2) / (n : ℝ))

/-- The minimum chord length is N^(-1+o(1)) along integers admitting a primitive
representation. All points contribute to N, including nonprimitive ones. -/
theorem main :
    ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      n % 8 ≠ 0 → n % 8 ≠ 4 → n % 8 ≠ 7 →
      let S := latticePoints n
      let N : ℝ := S.card
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → N ^ (-1 - ε) ≤ chord n x y) ∧
        ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ chord n x y ≤ N ^ (-1 + ε) := by
  sorry

end OMA.S_bourgain_p288
