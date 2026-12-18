import Mathlib

/-!
# Optimal density without influential coalitions (Bourgain P358, Question 2.1)

Source: J. Bourgain, J. Kahn and G. Kalai, *Influential coalitions for Boolean
Functions*, arXiv:1409.3033v1 (2014), §2, Question `prop4` (p. 7); journal version
*Influential Coalitions for Boolean Functions I: Constructions*, Theory of Computing
20 (2024), Question 2.1.

For a Boolean function `f : {0,1}^n → {0,1}` and `S ⊆ [n]`, `E f` is the uniform
probability that `f = 1`, and
`I^+_S(f) = μ_{[n]\S}({u : ∃ v ∈ Ω(S), f(u,v)=1}) - E f`.
For fixed `α, δ > 0`, the question asks for the largest `t ∈ (0,1/2)` for which
there are Boolean functions with `E f = t` and `I^+_S(f) < α` for every coalition
`S` of size at most `(1/2-δ)n`. The authors write that as far as they know
`t > n^{-β}` (with `β` depending on `α,δ`) is possible; the theorem below states
that open polynomial-density possibility.

Conventions:
* `Fin n → Bool` is `{0,1}^n`; probability is normalized counting measure.
* `S.card` is compared with `(1/2-δ)n` in real arithmetic, matching "size at most".
* The source omits floor signs; `(1/2-δ)n` is naturally real and cardinalities
  are integers.
* The density is required to lie in `(n^{-β}, 1/2)`, matching `t ∈ (0,1/2)` in the
  source. Without the upper bound the constant function `1` (density `1`, all
  `I^+_S = 0`) would satisfy the statement trivially.
* This is a yes/no reformulation of a question that asks for a value: it states the
  possibility the authors leave open, that the largest admissible `t` is at least
  polynomial in `1/n`.
-/

namespace OMA.S_bourgain_p358_density

/-- Uniform probability of a predicate on the Boolean cube `{0,1}^n`. -/
noncomputable def cubeProb {n : ℕ} (P : (Fin n → Bool) → Prop) : ℝ := by
  classical
  exact ((Finset.univ.filter P).card : ℝ) / (2 : ℝ) ^ n

/-- `E f = μ{f = 1}` for a Boolean function on `{0,1}^n`. -/
noncomputable def expectation {n : ℕ} (f : (Fin n → Bool) → Bool) : ℝ :=
  cubeProb (fun x ↦ f x = true)

/-- `I^+_S(f)`: influence of the coalition `S` toward one. The probability of
`u` on `[n] \ S` extends to a `1` by varying the coordinates in `S`, minus `E f`. -/
noncomputable def Iplus {n : ℕ} (f : (Fin n → Bool) → Bool)
    (S : Finset (Fin n)) : ℝ :=
  cubeProb (fun x : Fin n → Bool ↦
    ∃ y : Fin n → Bool, f y = true ∧ ∀ i : Fin n, i ∉ S → x i = y i) -
    expectation f

/-- The property that every coalition of size at most `(1/2-δ)n` has
`I^+_S(f) < α`. -/
def NoInfluentialCoalition {n : ℕ} (f : (Fin n → Bool) → Bool)
    (α δ : ℝ) : Prop :=
  ∀ S : Finset (Fin n), (S.card : ℝ) ≤ (1 / 2 - δ) * (n : ℝ) →
    Iplus f S < α

/-- The polynomial-density lower-bound question behind Question 2.1: there are
`β > 0` and Boolean functions with `E f > n^{-β}` and `I^+_S(f) < α` for every
coalition of size at most `(1/2-δ)n`. -/
def OptimalDensityPolynomialPossibility : Prop :=
  ∀ α δ : ℝ, 0 < α → 0 < δ → δ < 1 / 2 →
    ∃ β : ℝ, 0 < β ∧ ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      ∃ f : (Fin n → Bool) → Bool,
        (n : ℝ) ^ (-β) < expectation f ∧ expectation f < 1 / 2 ∧
          NoInfluentialCoalition f α δ

theorem main : OptimalDensityPolynomialPossibility := by
  sorry

end OMA.S_bourgain_p358_density
