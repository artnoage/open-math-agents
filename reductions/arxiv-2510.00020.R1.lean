import OMAStatements.S_arxiv_2510_00020
import Mathlib

/-!
# Reduction for Cauchy–Mirimanoff irreducibility

A polynomial recurrence in the quadratic argument X(X+1) produces the
residual factor. Its exact degree bounds the search for proper divisors.
The published restrictions on factor degrees remove the first primes
and constrain which degrees can occur in the remaining cases.
-/

namespace OMA.R_arxiv_2510_00020_R1

open Polynomial OMA.S_arxiv_2510_00020

private noncomputable def cauchy (p : ℕ) : Polynomial ℚ :=
  (X + 1) ^ p - X ^ p - 1

private noncomputable def trivialFactor (p : ℕ) : Polynomial ℚ :=
  X * (X + 1) * (X ^ 2 + X + 1) ^ cyclotomicMultiplicity p

/-- The expected factors separate, with the residual in the quadratic argument. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 11 ≤ p → ∃ Q : Polynomial ℚ,
    cauchy p = trivialFactor p * Q.comp (X * (X + 1))

/-- The exact degree after the prescribed factors are removed. -/
def H2 : Prop :=
  ∀ (p : ℕ) (E : Polynomial ℚ), 11 ≤ p → cauchy p = trivialFactor p * E →
    E.natDegree = p - 3 - 2 * cyclotomicMultiplicity p

/-- Published symmetries and degree bounds for irreducible factors. -/
def H3 : Prop :=
  ∀ (p : ℕ) (E : Polynomial ℚ), p.Prime → 11 ≤ p →
    cauchy p = trivialFactor p * E →
    (∀ D : Polynomial ℚ, Irreducible D → D ∣ E →
      6 ∣ D.natDegree ∧ D.comp (-X - 1) = D ∧
        (17 ≤ p → p % 3 = 2 → 12 ≤ D.natDegree)) ∧
    (23 ≤ p → p % 3 = 2 →
      ∃ L : Polynomial ℚ, Irreducible L ∧ L ∣ E ∧ 18 ≤ L.natDegree)

/-- Only smaller divisors in the remaining degree ranges need to be excluded. -/
def H4 : Prop :=
  ∀ (p : ℕ) (Q D : Polynomial ℚ), p.Prime → 19 ≤ p → (p % 3 = 2 → 31 ≤ p) →
    cauchy p = trivialFactor p * Q.comp (X * (X + 1)) →
    Irreducible D → 6 ∣ D.natDegree → D.comp (-X - 1) = D →
    (p % 3 = 2 → 12 ≤ D.natDegree) →
    2 * D.natDegree ≤ p - 3 - 2 * cyclotomicMultiplicity p →
    ¬ D ∣ Q.comp (X * (X + 1))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_arxiv_2510_00020.main := by
  intro construct degrees published exclude p hp hp11
  obtain ⟨Q, hQ⟩ := construct p hp hp11
  let E := Q.comp (X * (X + 1))
  have hdeg := degrees p E hp11 hQ
  have hm : cyclotomicMultiplicity p = 1 ∨ cyclotomicMultiplicity p = 2 := by
    unfold cyclotomicMultiplicity
    split <;> simp
  have hpos : 0 < E.natDegree := by rcases hm with hm | hm <;> omega
  have hE0 : E ≠ 0 := by
    intro hz
    simp [hz] at hpos
  refine ⟨E, (irreducible_iff_degree_lt E hE0 (not_isUnit_of_natDegree_pos E hpos)).mpr ?_, hQ⟩
  intro P hPdeg hPd
  by_contra hPunit
  have hP0 := ne_zero_of_dvd_ne_zero hE0 hPd
  obtain ⟨D, hDi, hDP⟩ := WfDvdMonoid.exists_irreducible_factor hPunit hP0
  have hDE := hDP.trans hPd
  have hsmall : 2 * D.natDegree ≤ E.natDegree := by
    have hbound := natDegree_le_of_dvd hDP hP0
    rw [degree_eq_natDegree hP0] at hPdeg
    have hPbound : P.natDegree ≤ E.natDegree / 2 := WithBot.coe_le_coe.mp hPdeg
    omega
  obtain ⟨smallDegrees, largeDivisor⟩ := published p E hp hp11 hQ
  obtain ⟨hsix, hreflection, htwelve⟩ := smallDegrees D hDi hDE
  have hDpos := hDi.natDegree_pos
  have hD6 := Nat.le_of_dvd hDpos hsix
  have hp19 : 19 ≤ p := by
    by_contra h
    interval_cases p <;> norm_num at hp
    all_goals
      norm_num [cyclotomicMultiplicity] at hdeg
      omega
  have hp29 : p % 3 = 2 → 29 ≤ p := by
    intro hp3
    have extra := htwelve (by omega) hp3
    by_contra h
    interval_cases p <;> norm_num at hp
    all_goals norm_num at hp3
    all_goals
      norm_num [cyclotomicMultiplicity] at hdeg
      omega
  have hp31 : p % 3 = 2 → 31 ≤ p := by
    intro hp3
    by_contra h
    have hpEq : p = 29 := by have := hp29 hp3; omega
    have hE24 : E.natDegree = 24 := by
      simpa [hpEq, cyclotomicMultiplicity] using hdeg
    obtain ⟨L, hLi, ⟨F, hF⟩, hL18⟩ := largeDivisor (by omega) hp3
    have hF0 : F ≠ 0 := right_ne_zero_of_mul (hF ▸ hE0)
    have hDnotL : ¬ D ∣ L := by
      intro hd
      have hassoc := hDi.associated_of_dvd hLi hd
      have := natDegree_le_of_dvd hassoc.dvd_dvd.2 hDi.ne_zero
      omega
    have hDF : D ∣ F := (hDi.prime.dvd_mul.mp (hF ▸ hDE)).resolve_left hDnotL
    have hbound := natDegree_le_of_dvd hDF hF0
    have hproduct := congrArg natDegree hF
    rw [natDegree_mul hLi.ne_zero hF0] at hproduct
    have := htwelve (by omega) hp3
    omega
  exact exclude p Q D hp hp19 hp31 hQ hDi hsix hreflection (htwelve (by omega)) (hdeg ▸ hsmall) hDE

end OMA.R_arxiv_2510_00020_R1
