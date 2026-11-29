import OMAStatements.S_oeis_a293129
import Mathlib

-- Problem: A293129 a(2^n+1) = 1
-- With N = 2^(n+1) every possible term needs an odd divisor d >= 3 of N (or m = 1 with k too big), so all terms vanish.

open OMA.S_oeis_a293129 Finset

theorem OMA.solution : type_of% @OMA.S_oeis_a293129.main := by
  intro n hn
  have h2 : 1 < 2 ^ n := Nat.one_lt_two_pow (by omega)
  have o : ∀ d, d % 2 = 1 → d ∣ 2 ^ (n + 1) → d = 1 := fun d h1 h2 => by
    obtain ⟨j, -, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 h2
    cases j <;> simp_all [pow_succ] <;> omega
  have he : 2 * (2 ^ n + 1) - 1 = 2 ^ (n + 1) + 1 := by rw [pow_succ]; omega
  simp only [a, he]
  rw [sum_eq_zero, mul_zero, sub_zero]
  intro m hm
  obtain ⟨c, rfl⟩ : ∃ c, m = c + 1 := ⟨m - 1, by have := (mem_Icc.1 hm).1; omega⟩
  rw [positiveCoeff, negativeCoeff, sum_eq_zero, sum_eq_zero, zero_div, zero_div, add_zero]
  · intro k _
    refine if_neg fun e => ?_
    have := o (2 * (c + 1) + 1) (by omega) ⟨2 * c + 1 + k, by linarith⟩
    omega
  · intro k hk
    refine if_neg fun e => ?_
    rw [show 2 * (c + 1) - 1 = 2 * c + 1 by omega] at e
    have := o (2 * c + 1) (by omega) ⟨k + 1, by linarith⟩
    have := mem_range.1 hk
    obtain rfl : c = 0 := by omega
    have := pow_succ 2 n
    omega
