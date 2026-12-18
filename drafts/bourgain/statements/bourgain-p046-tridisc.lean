import Mathlib
import Mathlib.Analysis.Fourier.AddCircleMulti

/-!
# ℓ¹-multipliers of `A(D^3)` (Bourgain P046, first question)

Source: J. Bourgain, *Some results on the bidisc algebra*, Astérisque 131 (1985),
279--298, p. 283, after Corollary 4.

For the bidisc algebra `A(D^2)`, Corollary 4 characterizes the positive systems
`λ = (λ_{m,n})_{m,n≥0}` for which
`∑_{m,n≥0} λ_{m,n} |f̂(m,n)| < ∞` for every `f ∈ A(D^2)`: they are exactly the
square-summable systems. Bourgain asks whether the same characterization holds for
`A(D^3)`.

Conventions:
* We model `T^3` as `UnitAddTorus (Fin 3)` and `A(D^3)` by its boundary values:
  continuous functions on `T^3` whose Fourier coefficients vanish at every
  multi-index with a negative coordinate. This is the standard identification of
  the tridisc algebra with a Fourier-supported subalgebra of `C(T^3)`.
* A positive multiplier system is a nonnegative `lam : (ℕ^3) → ℝ`. It is in
  `M(A(D^3), ℓ¹)` when `∑_{a ∈ ℕ^3} lam(a) |f̂(a)| < ∞` for every `f ∈ A(D^3)`.
  The question is whether this forces `lam ∈ ℓ²(ℕ^3)`.
-/

namespace OMA.S_bourgain_p046_tridisc

open MeasureTheory

/-- Boundary values of the tridisc algebra: continuous functions on `T^3` whose
Fourier coefficients vanish whenever one coordinate is negative. -/
def IsPolydiscAlgebra (f : C(UnitAddTorus (Fin 3), ℂ)) : Prop :=
  ∀ n : Fin 3 → ℤ, (∃ i : Fin 3, n i < 0) → UnitAddTorus.mFourierCoeff f n = 0

/-- The nonnegative multi-index corresponding to an index in `Fin 3 → ℕ`. -/
def posIndex (a : Fin 3 → ℕ) : Fin 3 → ℤ :=
  fun i ↦ (a i : ℤ)

/-- A nonnegative system `lam` is a multiplier from `A(D^3)` into `ℓ¹` when
`∑_a lam(a) |f̂(a)|` converges for every `f` in the tridisc algebra. -/
def IsL1Multiplier (lam : (Fin 3 → ℕ) → ℝ) : Prop :=
  ∀ f : C(UnitAddTorus (Fin 3), ℂ), IsPolydiscAlgebra f →
    Summable (fun a : Fin 3 → ℕ ↦ lam a * ‖UnitAddTorus.mFourierCoeff f (posIndex a)‖)

/-- The tridisc analogue of Corollary 4: a nonnegative multiplier system from
`A(D^3)` into `ℓ¹` is square-summable, and conversely. -/
def TridiscMultiplierCharacterization : Prop :=
  ∀ lam : (Fin 3 → ℕ) → ℝ, (∀ a, 0 ≤ lam a) →
    (IsL1Multiplier lam ↔ Summable (fun a : Fin 3 → ℕ ↦ lam a ^ 2))

theorem main : TridiscMultiplierCharacterization := by
  sorry

end OMA.S_bourgain_p046_tridisc
