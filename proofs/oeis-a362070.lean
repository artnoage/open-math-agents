import OMAStatements.S_oeis_a362070
import Mathlib

-- Problem: A362070 a(n) != a(n+1)
-- Disproof: a(1715) = a(1716) = 91, each checked by minimality certificates in the kernel.

open OMA.S_oeis_a362070 Finset

theorem L {P : ℕ → Prop} {b : ℕ} (h : P b) (g : ∀ m < b, ¬P m) : sInf {m | P m} = b :=
  le_antisymm (Nat.sInf_le h) (le_of_not_gt fun x => g _ x (Nat.sInf_mem ⟨b, h⟩))

theorem G (n b : ℕ) (f : ℕ → ℕ) (hb : kempner n = b)
    (h : ∀ k ∈ Icc 1 b, (0 < f k ∧ n ∣ ∏ t ∈ Icc 1 (f k), ∏ i ∈ range k, (t + i)) ∧
      ∀ m < f k, ¬(0 < m ∧ n ∣ ∏ t ∈ Icc 1 m, ∏ i ∈ range k, (t + i))) :
    a n = ∑ k ∈ Icc 1 b, f k := by
  simp only [a, hb]
  exact sum_congr rfl fun k hk => L (h k hk).1 (h k hk).2

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a362070.main) := fun h =>
  h.1 1715 (by decide) <| by
    rw [G 1715 21 (fun k => [21,13,7,6,5,4,3,3,3,3,3,3,2,2,2,2,2,2,2,2,1].getD (k-1) 0)
      (L (by decide) (by decide)) (by decide +kernel),
      G (1715+1) 13 (14 - ·) (L (by decide) (by decide)) (by decide +kernel)]
    decide
