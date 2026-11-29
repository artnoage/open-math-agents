import OMAStatements.S_oeis_a271914
import Mathlib

-- Problem: A271914 isosceles-free sets in grids
-- Clause 4 fails for n = 6, k = 12: a 17-point set (row 0 minus columns 0, 8, 11, plus columns
-- 0 and 11 of rows 1, 2, 4, 5) has no isosceles triangle, so T 6 12 >= 17 > 16.

open OMA.S_oeis_a271914 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a271914.main) := by
  classical
  intro h
  have := h.2.2.2 6 12 (by norm_num) (by decide) (by norm_num)
  unfold T at this
  have := Finset.le_sup (f := Finset.card) (s := Finset.univ.filter Good)
    (b := ({(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(0,7),(0,9),(0,10),
      (1,0),(1,11),(2,0),(2,11),(4,0),(4,11),(5,0),(5,11)} : Finset (Fin 6 × Fin 12)))
    (Finset.mem_filter.2 ⟨Finset.mem_univ _, by unfold Good collinear; decide +kernel⟩)
  have := le_trans (by decide : 17 ≤ _) this
  omega
