import OMAStatements.S_oeis_a179535
import Mathlib

-- Problem: A179535 Sun's congruences
-- False: clause 3 at p = 3 (jacobiSym (-10) 3 = -1) claims a 0 + a 1 + a 2 = 0 mod 9; decide refutes it.

open OMA.S_oeis_a179535 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a179535.main) := fun h =>
  absurd (h.2.2.1 3 Nat.prime_three (by decide) (by decide +kernel)) (by decide +kernel)
