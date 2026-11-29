import OMAStatements.S_oeis_a007223
import Mathlib

-- Problem: Mathar's Catalan-type identity (A007223)
-- With c = catalan: (n+2) c(n+1) = 2(2n+1) c n, (n+2) C(2n,n+2) = n(n-1) c n, C(2m,m+1) = m c m, and
-- sum_{k=1}^{n-1} c k c(n-k) = c(n+1) - 2 c n; the two parities of n then reduce to these.

open OMA.S_oeis_a007223 Finset in
theorem OMA.solution : type_of% @OMA.S_oeis_a007223.main := by
  have c1 (n : ℕ) : (n + 1) * catalan n = (2 * n).choose n := by
    rw [← Nat.centralBinom_eq_two_mul_choose, succ_mul_catalan_eq_centralBinom]
  have c2 (n : ℕ) : (n + 2) * catalan (n + 1) = 2 * (2 * n + 1) * catalan n := by
    have := Nat.succ_mul_centralBinom_succ n
    rw [← succ_mul_catalan_eq_centralBinom, ← succ_mul_catalan_eq_centralBinom] at this
    nlinarith
  have c4 (m : ℕ) : (2 * m).choose (m + 1) = m * catalan m := by
    have h := Nat.choose_succ_right_eq (2 * m) m
    rw [show 2 * m - m = m by omega, ← c1] at h
    exact Nat.eq_of_mul_eq_mul_right (Nat.succ_pos m) (by rw [Nat.succ_eq_add_one, h]; ring)
  have c3 (n : ℕ) : (n + 2) * (2 * n).choose (n + 2) = n * (n - 1) * catalan n := by
    have h := Nat.choose_succ_right_eq (2 * n) (n + 1)
    rw [show 2 * n - (n + 1) = n - 1 by omega, c4] at h
    rw [mul_comm, h]; ring
  have c5 (n : ℕ) : ∑ k ∈ Icc 1 n, catalan k * catalan (n + 1 - k) + 2 * catalan (n + 1) = catalan (n + 1 + 1) := by
    have := catalan_succ (n + 1)
    rw [Fin.sum_univ_eq_sum_range (fun i => catalan i * catalan (n + 1 - i)), sum_range_succ, sum_range_succ'] at this
    rw [show Icc 1 n = Ico 1 (n + 1) by ext; simp, sum_Ico_eq_sum_range]
    simp at this ⊢
    simp only [add_comm 1, Nat.add_sub_add_right]
    rw [this]
    ring
  have gg (n : ℕ) : Nat.gcd (n + 2) n = Nat.gcd 2 n := by
    rw [Nat.gcd_comm, add_comm, Nat.gcd_add_self_right, Nat.gcd_comm]
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h5 : ∑ k ∈ Icc 1 m, (catalan k : ℚ) * catalan (m + 1 - k) = catalan (m + 1 + 1) - 2 * catalan (m + 1) := by
    have := congrArg (Nat.cast : ℕ → ℚ) (c5 m)
    push_cast at this
    linarith
  unfold a007223 catalanConj
  rw [Nat.add_sub_cancel, h5]
  rcases Nat.even_or_odd' m with ⟨j, rfl | rfl⟩
  · have g : Nat.gcd (2 * j + 1 + 2) (2 * j + 1) = 1 := by rw [gg]; simp
    have h3 := congrArg (Nat.cast : ℕ → ℚ) (c3 (2 * j + 1))
    have h2 := congrArg (Nat.cast : ℕ → ℚ) (c2 (2 * j + 1))
    rw [g, if_neg (by omega)]
    simp at h3 h2 ⊢
    rw [div_eq_div_iff (by positivity) two_ne_zero]
    refine mul_left_cancel₀ (show (2 * (j : ℚ) + 1 + 2) ≠ 0 by positivity) ?_
    linear_combination 2 * h3 - (2 * (j : ℚ) + 1) * h2
  · have g : Nat.gcd (2 * j + 1 + 1 + 2) (2 * j + 1 + 1) = 2 := by
      rw [gg]; exact Nat.gcd_eq_left ⟨j + 1, by ring⟩
    have h3 := congrArg (Nat.cast : ℕ → ℚ) (c3 (2 * j + 1 + 1))
    have h2 := congrArg (Nat.cast : ℕ → ℚ) (c2 (2 * j + 1 + 1))
    have h4 := congrArg (Nat.cast : ℕ → ℚ) (c4 (j + 1))
    rw [g, if_pos (by omega), Nat.prime_two.divisors, sum_pair (by decide),
      show 2 * (2 * j + 1 + 1) / 2 = 2 * (j + 1) by omega, show (2 * j + 1 + 1 + 2) / 2 = j + 1 + 1 by omega,
      show (2 * j + 1 + 1) / 2 = j + 1 by omega]
    simp at h3 h2 h4 ⊢
    rw [h4, div_eq_div_iff (by positivity) two_ne_zero]
    refine mul_left_cancel₀ (show (2 * (j : ℚ) + 1 + 1 + 2) ≠ 0 by positivity) ?_
    linear_combination 2 * h3 - (2 * (j : ℚ) + 1 + 1) * h2
