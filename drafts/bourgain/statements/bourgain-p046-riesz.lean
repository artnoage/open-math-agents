import Mathlib
import Mathlib.Analysis.Fourier.AddCircleMulti

/-!
# Threefold Riesz projection interpolation inequality (Bourgain P046, second question)

Source: J. Bourgain, *Some results on the bidisc algebra*, Astérisque 131 (1985),
279--298, Proposition 3 (p. 282) and the question on p. 283.

For the double Riesz projection `K = R ⊗ R` on `T^2`, Proposition 3 proves:
if `1 < p < q < ∞` and `1/p = θ + (1-θ)/q`, then
`‖K[a]‖_p ≤ C ‖a‖_1^θ ‖K[a]‖_q^(1-θ)`
for all `a ∈ L^q(T^2)`, with `C = C(p,q)`.  Bourgain states that the validity of
Proposition 3 for the threefold Riesz projection is not settled.

Conventions:
* The statement is written on finite Fourier polynomials `a` on
  `T^3 = UnitAddTorus (Fin 3)`. The general `L^q(T^3)` statement follows from this
  one by the standard density and boundedness of the threefold Riesz projection on
  `T^3` for `1 < p < q < ∞`.
* `rieszProject3` keeps only Fourier indices with all three coordinates
  nonnegative, i.e. it is the threefold product of the one-variable Riesz
  projections.
-/

namespace OMA.S_bourgain_p046_riesz

open MeasureTheory

/-- The normalized `L^p` norm on `T^d` for trigonometric functions. -/
noncomputable def lpNorm {d : Type*} [Fintype d] (p : ℝ)
    (f : UnitAddTorus d → ℂ) : ℝ :=
  (∫ x : UnitAddTorus d, ‖f x‖ ^ p) ^ (1 / p)

/-- A finite Fourier polynomial on `T^3`. -/
noncomputable def trigPoly (s : Finset (Fin 3 → ℤ)) (c : (Fin 3 → ℤ) → ℂ)
    (x : UnitAddTorus (Fin 3)) : ℂ :=
  ∑ n ∈ s, c n * UnitAddTorus.mFourier n x

/-- The threefold Riesz projection on a finite Fourier polynomial: retain the
indices whose three coordinates are all nonnegative. -/
noncomputable def rieszProject3 (s : Finset (Fin 3 → ℤ)) (c : (Fin 3 → ℤ) → ℂ)
    (x : UnitAddTorus (Fin 3)) : ℂ :=
  ∑ n ∈ s.filter (fun n ↦ ∀ i : Fin 3, 0 ≤ n i),
    c n * UnitAddTorus.mFourier n x

/-- Bourgain P046, second question: Proposition 3 extends to the threefold Riesz
projection. -/
def ThreefoldRieszProjectionConjecture : Prop :=
  ∀ p q θ : ℝ, 1 < p → p < q →
    1 / p = θ + (1 - θ) / q →
    ∃ C : ℝ, 0 < C ∧
      ∀ (s : Finset (Fin 3 → ℤ)) (c : (Fin 3 → ℤ) → ℂ),
        lpNorm p (rieszProject3 s c) ≤
          C * (lpNorm 1 (trigPoly s c)) ^ θ *
            (lpNorm q (rieszProject3 s c)) ^ (1 - θ)

theorem main : ThreefoldRieszProjectionConjecture := by
  sorry

end OMA.S_bourgain_p046_riesz
