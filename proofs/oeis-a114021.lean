import OMAStatements.S_oeis_a114021
import Mathlib

-- Problem: A114021, disproof at n = 39: sqrt 39 < 7 so m <= 45, and no product of two primes lies in 40..45.

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a114021.main) := fun h => by
  obtain ⟨_, ⟨p, q, hp, hq, rfl⟩, h1, h2⟩ := h 39 (by norm_num)
  have : Real.sqrt 39 < 7 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have a : 39 < p * q := by exact_mod_cast h1
  have b : p * q < 46 := by
    have : ((p * q : ℕ) : ℝ) < 46 := by push_cast at h2 ⊢; linarith
    exact_mod_cast this
  have := hp.two_le
  have := hq.two_le
  have : p ≤ 22 := by nlinarith
  have : q ≤ 22 := by nlinarith
  interval_cases p <;> norm_num at hp <;> interval_cases q <;> first | omega | norm_num at hq
