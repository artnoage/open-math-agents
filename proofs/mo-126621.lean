import OMAStatements.S_mo_126621
import Mathlib

-- Problem: Vandermonde-type matrix, every row minor nonzero
-- Take A i j = i^j over the rationals; every row minor is a Vandermonde determinant of distinct nodes.

theorem OMA.solution : type_of% @OMA.S_mo_126621.main := fun m n _ =>
  ⟨fun i j => (i.1 : ℚ) ^ j.1, fun r => Matrix.det_vandermonde_ne_zero_iff.2 fun i j h =>
    r.injective (Fin.ext (by exact_mod_cast h))⟩
