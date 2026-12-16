import Mathlib

/-!
# Bourgain catalog P269: bounded digits and determinant-one traces

Bourgain and Kontorovich, *On Zaremba's conjecture*, Remark 1.44 and (1.27),
https://arxiv.org/abs/1107.3776. We use the determinant-one trace set specified in their
*Beyond expansion IV: Traces of thin semigroups*, §1.3, https://arxiv.org/abs/1310.7190.
This version asks for some initial interval of digits, with no bound on multiplicity.
-/

namespace OMA.S_bourgain_p269

/-- The continued fraction matrix in (1.27) of *On Zaremba's conjecture*. -/
def digitMatrix (a : ℕ) : Matrix (Fin 2) (Fin 2) ℤ := !![0, 1; 1, (a : ℤ)]

/-- The trace of a nonempty even word in the digit matrices with digits in $[1,H]$. -/
def IsTrace (H : ℕ) (t : ℤ) : Prop :=
  ∃ digits : List ℕ, digits ≠ [] ∧ Even digits.length ∧
    (∀ a ∈ digits, 1 ≤ a ∧ a ≤ H) ∧ Matrix.trace (digits.map digitMatrix).prod = t

/-- For $H \ge 2$, every integer is admissible for the alphabet $[1,H]$ by Remark 1.10
of *Beyond expansion IV*. The conjecture asks for some such alphabet whose trace set
contains all sufficiently large integers. -/
theorem main :
    ∃ H : ℕ, 2 ≤ H ∧ ∃ N : ℤ, ∀ t : ℤ, N ≤ t → IsTrace H t := by
  sorry

end OMA.S_bourgain_p269
