import OMAStatements.S_oeis_a190423
import Mathlib

-- Problem: A190423 records of least k with p+k, p+2k prime
-- The set of records is empty: 2+2j is even and >2, so works 2 j is false. A record p is 2
-- (then works 2 k) or has 2 < p (then works 2 j for some j).

open OMA.S_oeis_a190423 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a190423.main) := by
  intro h
  obtain ⟨p, hp, k, ⟨hw, -⟩, hb⟩ := h.nonempty
  have n : ∀ j, ¬ works 2 j := by
    rintro j ⟨h1, -, h3⟩
    have := h3.eq_one_or_self_of_dvd 2 ⟨j+1, by ring⟩; omega
  rcases hp.two_le.eq_or_lt with rfl | h2
  · exact n k hw
  · obtain ⟨j, -, hj⟩ := hb 2 Nat.prime_two h2; exact n j hj
