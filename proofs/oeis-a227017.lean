import OMAStatements.S_oeis_a227017
import Mathlib

-- Problem: Corrected formulas for OEIS A227017
-- The first formula fails at n = 2: a(2) = floor(4/(1/2+1/3+1/4+1/5)) = 3, but the right side
-- gives 32/4 = 8. One kernel evaluation decides it.

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a227017.main) := fun h => by
  have := h.1 2 (by norm_num)
  revert this
  decide +kernel
