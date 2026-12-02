import OMAStatements.S_arxiv_1804_06328
import Mathlib

/-!
# Cyclotomic tests for cyclic formal duality

The two cardinalities multiply to the group order. After the prime-power
case, the remaining candidates are at mixed-prime orders. Their difference
multiplicities are constant on elements of the same order, and a rational
polynomial divisibility test at one representative per divisor replaces
the simultaneous complex Fourier equations.
-/

namespace OMA.R_arxiv_1804_06328_R1

open OMA.S_arxiv_1804_06328
open Polynomial

private noncomputable def diffMask {N : ℕ} (S : Finset (ZMod N)) : ℚ[X] :=
  ∑ pair ∈ S ×ˢ S, X ^ (pair.1 - pair.2).val

private noncomputable def defect {N : ℕ} [NeZero N] (S T : Finset (ZMod N)) (y : ZMod N) : ℚ[X] :=
  C (T.card : ℚ) * diffMask S - C ((S.card : ℚ) ^ 2 * (nu T y : ℚ))

private def orderTest {N : ℕ} [NeZero N] (S T : Finset (ZMod N)) : Prop :=
  ∀ d : ℕ, d ∣ N →
    cyclotomic (addOrderOf ((d : ℕ) : ZMod N)) ℚ ∣ defect S T (d : ZMod N)

private def orderInvariant {N : ℕ} [NeZero N] (S : Finset (ZMod N)) : Prop :=
  ∀ x y : ZMod N, addOrderOf x = addOrderOf y → nu S x = nu S y

private def primePower (N : ℕ) : Prop :=
  ∃ p : ℕ, p.Prime ∧ ∃ k : ℕ, N = p ^ k

/-- Fourier inversion gives the cardinality product and the reverse duality. -/
def H1 : Prop :=
  ∀ (N : ℕ) [NeZero N] (S T : Finset (ZMod N)), IsFormallyDual S T →
    S.card * T.card = N ∧ IsFormallyDual T S

/-- Exact cyclotomic divisibility and order invariance of the difference multiplicities. -/
def H2 : Prop :=
  ∀ (N : ℕ) [NeZero N] (S T : Finset (ZMod N)), IsFormallyDual S T →
    (∀ y : ZMod N, cyclotomic (addOrderOf y) ℚ ∣ defect S T y) ∧ orderInvariant T

/-- The published classification for cyclic groups of prime-power order. -/
def H3 : Prop :=
  ∀ (N : ℕ) [NeZero N], primePower N → 1 < N →
    ∀ S T : Finset (ZMod N), IsFormallyDual S T → IsPrimitive S → IsPrimitive T →
      N = 4 ∧ S.card = 2 ∧ T.card = 2

/-- Exclude primitive pairs at mixed-prime orders using the divisor tests in both directions. -/
def H4 : Prop :=
  ∀ (N : ℕ) [NeZero N], ¬ primePower N → 1 < N →
    ∀ S T : Finset (ZMod N), S.Nonempty → T.Nonempty → IsPrimitive S → IsPrimitive T →
      S.card * T.card = N → orderInvariant S → orderInvariant T →
      orderTest S T → orderTest T S → False

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_arxiv_1804_06328.main := by
  intro fourier cyclo primeCase mixedCase N _ S T dual primS primT
  by_cases hn : N = 1
  · exact Or.inl hn
  have hn' : 1 < N := by
    have := NeZero.ne N
    omega
  by_cases hpower : primePower N
  · exact Or.inr (primeCase N hpower hn' S T dual primS primT)
  have ⟨prod, swap⟩ := fourier N S T dual
  have ⟨testsT, invariantT⟩ := cyclo N S T dual
  have ⟨testsS, invariantS⟩ := cyclo N T S swap
  exact False.elim (mixedCase N hpower hn' S T dual.1 dual.2.1 primS primT prod
    invariantS invariantT (fun d _ ↦ testsT d) (fun d _ ↦ testsS d))

end OMA.R_arxiv_1804_06328_R1
