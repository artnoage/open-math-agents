import OMAStatements.S_oeis_a347140
import Mathlib

-- Problem: A347140 forbidden substrings
-- False: K = 38532 contains 532 but its string reappears after 6 steps.

open OMA.S_oeis_a347140 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a347140.main) := fun h =>
  h 38532 (by decide) ⟨[5,3,2], by decide, [3,8], [], by decide +kernel⟩ 6
    ⟨[8,5,3,2,1,1,1], [], by decide +kernel⟩
