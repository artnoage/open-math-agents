import OMAStatements.S_mo_497105
import Mathlib

-- Problem: gcd(2^n - 5, 3^n - 7) = 1 for all n >= 1
-- False: for n = 591403862 the prime p = 1040942311 divides both 2^n - 5 and 3^n - 7;
-- reduce_mod_char evaluates the modular powers in ZMod p.

open OMA.S_mo_497105 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_497105.main) := by
  intro h
  have a := (ZMod.intCast_zmod_eq_zero_iff_dvd (2 ^ 591403862 - 5) 1040942311).1 (by push_cast; reduce_mod_char)
  have b := (ZMod.intCast_zmod_eq_zero_iff_dvd (3 ^ 591403862 - 7) 1040942311).1 (by push_cast; reduce_mod_char)
  have := Int.dvd_coe_gcd a b
  rw [h _ (by norm_num)] at this
  norm_num at this
