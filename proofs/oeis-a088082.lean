import OMAStatements.S_oeis_a088082
import Mathlib

-- Problem: A088082, disproof at n = 3: A088081(3) = 5 < A088081(4) = 7 but 4 is not prime.
-- Good 5 3 and Good 7 4 by explicit prime pairs; Good p 4 forces p >= 6 (gap divisible by 4).

open OMA.S_oeis_a088082

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a088082.main) := fun h => by
  have g : Good 5 3 := fun r hr => by
    obtain ⟨a, b⟩ := Finset.mem_Icc.1 hr
    interval_cases r
    exacts [⟨2, 3, by decide⟩, ⟨3, 5, by decide⟩, ⟨2, 5, by decide⟩]
  have g7 : Good 7 4 := fun r hr => by
    obtain ⟨a, b⟩ := Finset.mem_Icc.1 hr
    interval_cases r
    exacts [⟨2, 3, by decide⟩, ⟨3, 5, by decide⟩, ⟨2, 5, by decide⟩, ⟨3, 7, by decide⟩]
  have u : A088081 3 ≤ 5 := Nat.sInf_le ⟨by decide, g⟩
  have m : A088081 4 ∈ {p | p.Prime ∧ Good p 4} := Nat.sInf_mem ⟨7, by decide, g7⟩
  obtain ⟨q, q', hq, -, l, e, d⟩ := m.2 4 (by simp)
  have := hq.two_le
  exact absurd (h 3 (by decide) (by change _ < A088081 4; omega)) (by decide)
