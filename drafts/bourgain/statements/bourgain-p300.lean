import Mathlib

/-!
# Bounded occupancy of thin strips in the unit square (Bourgain P300)

Source: Péter Varjú's contribution in "Remembering Jean Bourgain (1954–2018)",
Notices AMS 68 (2021), no. 6, p. 957. See also the grid version in C. Demeter and R. Zhang,
"On the N-set occupancy problem", arXiv:2403.10678, Question 1.2.
https://www.ams.org/notices/202106/rnoti-p942.pdf
https://arxiv.org/abs/2403.10678
-/

namespace OMA.S_bourgain_p300

/-- There is an absolute integer `C ≥ 1` such that for every integer `n ≥ 1` one can choose
`n` distinct points in `[0,1]²` with at most `C` of them within Euclidean distance `1/n`
of every affine line. The boundary is included. -/
theorem main :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ n : ℕ, 1 ≤ n →
      ∃ S : Finset (ℝ × ℝ),
        S.card = n ∧
        (∀ p ∈ S, 0 ≤ p.1 ∧ p.1 ≤ 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1) ∧
        ∀ a b c : ℝ, a ^ 2 + b ^ 2 = 1 →
          (S.filter (fun p ↦ |a * p.1 + b * p.2 - c| ≤ 1 / (n : ℝ))).card ≤ C := by
  sorry

end OMA.S_bourgain_p300
