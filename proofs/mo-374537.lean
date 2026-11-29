import OMAStatements.S_mo_374537
import Mathlib

-- Problem: appended Vandermonde rows need not give invertible row minors
-- Over ZMod 2, k = 2, nodes 0,1; rows (inl 0, inr 0) give two equal rows (1,0),(1,0), determinant 0.

theorem OMA.solution : type_of% @OMA.S_mo_374537.main := fun h =>
  h 2 (fun i => i.1) (by decide +kernel)
    ⟨fun i => if i = 0 then .inl 0 else .inr 0, by decide +kernel⟩ (by decide +kernel)
