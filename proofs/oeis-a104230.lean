import OMAStatements.S_oeis_a104230
import Mathlib

-- Problem: A104230: squares as sums of at most three primes
-- The statement uses a Finset of primes, so the primes must be distinct. For n = 2 we need
-- distinct primes summing to 4. Every such prime is at most 4, so the Finset is a subset of
-- {2, 3}, whose subset sums are 0, 2, 3, 5. None equals 4. Hence the statement is false.

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a104230.main) := by
  intro h
  obtain ⟨s, -, hp, hs⟩ := h 2 le_rfl
  have hsub : s ⊆ ({2, 3} : Finset ℕ) := by
    intro p hp'
    have hpp := hp p hp'
    have hle : p ≤ 4 := by
      have : p ≤ ∑ q ∈ s, q := Finset.single_le_sum (f := fun q => q) (fun _ _ => Nat.zero_le _) hp'
      omega
    interval_cases p <;> first | exact absurd hpp (by decide) | simp
  have : s ∈ ({2, 3} : Finset ℕ).powerset := Finset.mem_powerset.mpr hsub
  have h4 : ∑ p ∈ s, p = 4 := by simpa using hs
  have : ∀ t ∈ ({2, 3} : Finset ℕ).powerset, ∑ p ∈ t, p ≠ 4 := by decide
  exact this s ‹_› h4
