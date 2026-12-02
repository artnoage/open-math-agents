import OMAStatements.S_arxiv_2211_14909
import Mathlib

/-!
# Counting marked growth and deletion of fixed polyominoes

Count the ways to add a marked cell to a normalized polyomino or to remove
a marked cell from a larger one while preserving connectivity. Translation
normalization gives the same count from the two ends of the operation.
The remaining conjecture is an inequality between mean numbers of valid
local moves.
-/

namespace OMA.R_arxiv_2211_14909_R1

open OMA.S_arxiv_2211_14909

private abbrev Cell := ℤ × ℤ

private abbrev Connected (S : Finset Cell) : Prop :=
  (grid.induce (S : Set Cell)).Connected

private abbrev Growth (n : ℕ) :=
  {u : Finset Cell × Cell // u.1.card = n ∧ IsPoly u.1 ∧ u.2 ∉ u.1 ∧
    Connected (insert u.2 u.1)}

private abbrev Deletion (n : ℕ) :=
  {u : Finset Cell × Cell // u.1.card = n ∧ IsPoly u.1 ∧ u.2 ∈ u.1 ∧
    Connected (u.1.erase u.2)}

private noncomputable def meanGrowth (n : ℕ) : ℚ := (Nat.card (Growth n) : ℚ) / (P n : ℚ)

private noncomputable def meanDeletion (n : ℕ) : ℚ := (Nat.card (Deletion n) : ℚ) / (P n : ℚ)

/-- Marked growth and marked deletion count the same incidences. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → Nat.card (Growth n) = Nat.card (Deletion (n + 1))

/-- The levels and their growth incidences have positive finite counts. -/
def H2 : Prop :=
  ∀ n : ℕ, 0 < n → 0 < P n ∧ 0 < Nat.card (Growth n)

/-- Compare the expected numbers of legal local moves in three consecutive sizes. -/
def H3 : Prop :=
  ∀ n : ℕ, 2 ≤ n →
    meanGrowth (n - 1) * meanDeletion (n + 1) ≤ meanGrowth n * meanDeletion n

theorem main : H1 → H2 → H3 → type_of% @OMA.S_arxiv_2211_14909.main := by
  intro balance positive compare n hn
  have hn0 : 0 < n := by omega
  have hprev : 0 < n - 1 := by omega
  have hsize : n - 1 + 1 = n := by omega
  have hPrev := balance (n - 1) hprev
  rw [hsize] at hPrev
  have hNext := balance n hn0
  have h := compare n hn
  unfold meanGrowth meanDeletion at h
  rw [← hPrev, ← hNext] at h
  have hpPrev : 0 < (P (n - 1) : ℚ) := by exact_mod_cast (positive _ hprev).1
  have hp : 0 < (P n : ℚ) := by exact_mod_cast (positive n hn0).1
  have hpNext : 0 < (P (n + 1) : ℚ) := by exact_mod_cast (positive _ (by omega)).1
  have haPrev : 0 < (Nat.card (Growth (n - 1)) : ℚ) := by
    exact_mod_cast (positive _ hprev).2
  have ha : 0 < (Nat.card (Growth n) : ℚ) := by exact_mod_cast (positive _ hn0).2
  rw [div_mul_div_comm, div_mul_div_comm, mul_comm (↑(Nat.card (Growth n)) : ℚ)
    (↑(Nat.card (Growth (n - 1))) : ℚ)] at h
  have hMul := (div_le_div_iff₀ (mul_pos hpPrev hpNext) (mul_pos hp hp)).mp h
  have hFinal := (mul_le_mul_iff_right₀ (mul_pos haPrev ha)).mp (by
    simpa only [mul_comm] using hMul)
  exact_mod_cast (show (P n : ℚ) ^ 2 ≤ (P (n - 1) : ℚ) * (P (n + 1) : ℚ) by
    simpa only [pow_two, mul_comm (↑(P (n + 1)) : ℚ)] using hFinal)

end OMA.R_arxiv_2211_14909_R1
