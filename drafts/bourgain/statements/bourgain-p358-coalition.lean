import Mathlib

/-!
# Low-density Boolean functions without influential `0.1 n` coalitions
(Bourgain P358, page-3 question)

Source: J. Bourgain, J. Kahn and G. Kalai, *Influential coalitions for Boolean
Functions*, arXiv:1409.3033v1 (2014), §1, paragraph after Theorem `prop3` (p. 3):
"could it be that there is some fixed `β` such that there are `f`'s with
`E f > n^{-β}` for which no `S` of size `0.1 n` has influence `Ω(1)`?"

For a Boolean function `f : {0,1}^n → {0,1}` and `S ⊆ [n]`, `E f` is the uniform
probability that `f = 1`, and
`I^+_S(f) = μ_{[n]\S}({u : ∃ v ∈ Ω(S), f(u,v)=1}) - E f`.
The theorem states the open possibility of a fixed `β > 0` and a family `f_n` with
`E f_n > n^{-β}` while every coalition of size `0.1 n` has influence tending to `0`
(uniformly, i.e. none has influence `Ω(1)`).

Conventions:
* Probability on `{0,1}^n = Fin n → Bool` is normalized counting measure.
* `0.1 n` is interpreted as `n / 10` in `ℕ` (the source suppresses floors).
* The density is also required to be at most `1/2`. Without an upper bound the
  constant function `1` (density `1`, all `I^+_S = 0`) satisfies the statement
  trivially. By KKL (Theorem 2.4 of the source) any family as below must in fact
  have density tending to `0`.
* "No `S` has influence `Ω(1)`" is expressed by requiring, for every `c > 0`, that
  `I^+_S(f_n) < c` for all such `S` and all sufficiently large `n`.
-/

namespace OMA.S_bourgain_p358_coalition

/-- Uniform probability of a predicate on the Boolean cube `{0,1}^n`. -/
noncomputable def cubeProb {n : ℕ} (P : (Fin n → Bool) → Prop) : ℝ := by
  classical
  exact ((Finset.univ.filter P).card : ℝ) / (2 : ℝ) ^ n

/-- `E f = μ{f = 1}` for a Boolean function on `{0,1}^n`. -/
noncomputable def expectation {n : ℕ} (f : (Fin n → Bool) → Bool) : ℝ :=
  cubeProb (fun x ↦ f x = true)

/-- `I^+_S(f)`: influence of the coalition `S` toward one. -/
noncomputable def Iplus {n : ℕ} (f : (Fin n → Bool) → Bool)
    (S : Finset (Fin n)) : ℝ :=
  cubeProb (fun x : Fin n → Bool ↦
    ∃ y : Fin n → Bool, f y = true ∧ ∀ i : Fin n, i ∉ S → x i = y i) -
    expectation f

/-- The page-3 question of P358: existence of a fixed `β > 0` and a family of
Boolean functions of density greater than `n^{-β}` such that no coalition of
size `0.1 n` has influence `Ω(1)`. -/
def LowDensityNoInfluentialCoalition : Prop :=
  ∃ β : ℝ, 0 < β ∧
    ∃ f : ∀ n : ℕ, (Fin n → Bool) → Bool, ∃ N₀ : ℕ,
      (∀ n : ℕ, N₀ ≤ n → (n : ℝ) ^ (-β) < expectation (f n) ∧ expectation (f n) ≤ 1 / 2) ∧
      ∀ c : ℝ, 0 < c → ∃ Nc : ℕ, ∀ n : ℕ, Nc ≤ n →
        ∀ S : Finset (Fin n), S.card = n / 10 → Iplus (f n) S < c

theorem main : LowDensityNoInfluentialCoalition := by
  sorry

end OMA.S_bourgain_p358_coalition
