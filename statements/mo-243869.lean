import Mathlib

/-!
# For $f$ a polynomial, does strict convexity of $\log f(e^s)$ imply that the second derivative of $\log f(e^s)$ has no zeros?

Source: https://mathoverflow.net/questions/243869
Credit: @artnoage

The question: let `f` be a monic real polynomial with `f t > 0` for all `t ≥ 0`, and suppose that
`x ↦ log (f (exp x))` is strictly convex on `ℝ`. Does it follow that the second derivative of
`x ↦ log (f (exp x))` is strictly positive everywhere?

Modelling choices: the strict convexity hypothesis is stated with Mathlib's `StrictConvexOn ℝ Set.univ`
(the source also writes it as `f(s^2) f(t^2) > f(st)^2`, which read literally would fail at `s = t`,
so the intended meaning is strict convexity of `x ↦ log f(e^x)`). The second derivative is
`deriv (deriv g)` for `g x = Real.log (f.eval (Real.exp x))`; this `g` is smooth because `f.eval (exp x) > 0`.
The theorem `main` states the positive claim, as the source asks.
-/

namespace OMA.S_mo_243869

theorem main : ∀ f : Polynomial ℝ, f.Monic → (∀ t : ℝ, 0 ≤ t → 0 < f.eval t) →
    StrictConvexOn ℝ Set.univ (fun x : ℝ => Real.log (f.eval (Real.exp x))) →
    ∀ x : ℝ, 0 < deriv (deriv (fun y : ℝ => Real.log (f.eval (Real.exp y)))) x := by
  sorry

end OMA.S_mo_243869
