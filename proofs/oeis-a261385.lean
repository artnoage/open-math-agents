import OMAStatements.S_oeis_a261385
import Mathlib

-- Problem: A261385 prime(prime(m))*prime(prime(n)) products
-- Disproof: d = 1, r = 1 forces m = n; then with x = prime(prime m) we get (x+1)^2 = q + 1 for
-- a prime q = x(x+2), a product of two numbers > 1, contradiction.

open OMA.S_oeis_a261385 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a261385.main) := by
  intro h
  obtain ⟨m, n, -, hn, hr, p, -, e⟩ := h.1 1 one_ne_zero 1 one_pos
  have : n = m := by field_simp at hr; exact_mod_cast hr
  subst this
  have hx : (P (P n)).Prime := Nat.prime_nth_prime _
  have hq : (P p).Prime := Nat.prime_nth_prime _
  have : P p = P (P n) * (P (P n) + 2) := by zify; nlinarith
  exact Nat.not_prime_mul hx.ne_one (by omega) (this ▸ hq)
