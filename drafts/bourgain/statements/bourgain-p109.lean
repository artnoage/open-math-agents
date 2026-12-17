import Mathlib

/-!
# Periodic Airy (KdV) Strichartz estimate in L⁸ (Bourgain P109)

Source: J. Bourgain, *Fourier transform restriction phenomena for certain lattice subsets and
applications to nonlinear evolution equations. II: The KdV-equation*, Geom. Funct. Anal. 3
(1993), 209–262, §7, end of Remark (v), p. 222:

> For x³, the power in Strichartz's inequality is 8. Verifying this inequality (up to N^ε)
> in the periodic case seems an interesting and difficult problem.

The periodic Airy evolution with frequencies in `{1, ..., N}` is
`F(x,y) = ∑_{n=1}^N b_n exp(2πi (n x + n³ y))` for `(x,y) ∈ [0,1]²`. The conjectured estimate
is the eighth-moment bound
`∫_{[0,1]²} |F(x,y)|⁸ dx dy ≤ C_ε N^ε (∑_{n=1}^N |b_n|²)⁴`
for every `ε > 0`, with `C_ε` independent of `N` and the coefficients `b_n`.

The bound in arXiv:2611.32210 has an extra factor of N^(7/15).
The estimate in arXiv:2612.07774 treats the high-amplitude region.
-/

namespace OMA.S_bourgain_p109

open intervalIntegral

/-- The periodic Airy evolution with frequencies `1, ..., N`, evaluated at `(x,y)` on the
square torus. -/
noncomputable def airyPolynomial (N : ℕ) (b : Fin N → ℂ) (x y : ℝ) : ℂ :=
  ∑ n : Fin N,
    b n * Complex.exp
      (Complex.I *
        Complex.ofReal
          (2 * Real.pi *
            ((((n.1 + 1 : ℕ) : ℝ) * x) +
              ((((n.1 + 1) ^ 3 : ℕ) : ℝ) * y))))

/-- The eighth moment over one fundamental square `[0,1]²` of the cubic exponential sum. -/
noncomputable def eighthMoment (N : ℕ) (b : Fin N → ℂ) : ℝ :=
  ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, (‖airyPolynomial N b x y‖) ^ 8

/-- Conjectured periodic Airy Strichartz estimate in `L⁸`: for every `ε > 0`, there is a
constant `C_ε` such that every frequency-localized cubic exponential sum has eighth moment
at most `C_ε N^ε (∑ |b_n|²)⁴`. -/
def PeriodicAiryStrichartzL8 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
    ∀ (N : ℕ) (b : Fin N → ℂ),
      eighthMoment N b ≤
        C * (N : ℝ) ^ ε * (∑ n : Fin N, Complex.normSq (b n)) ^ 4

/-- Bourgain's periodic `L⁸` Airy/KdV Strichartz conjecture, up to `N^ε`. -/
theorem main : PeriodicAiryStrichartzL8 := by
  sorry

end OMA.S_bourgain_p109
