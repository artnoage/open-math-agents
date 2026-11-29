import OMAStatements.S_oeis_a125758

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a125758.main) := fun h => by
  have w : OMA.S_oeis_a125758.applyWord (Nat.digits 2 4).reverse ((1:ℕ):ℝ) = ((1:ℕ):ℝ) := by
    norm_num [OMA.S_oeis_a125758.applyWord, OMA.S_oeis_a125758.applyBit]
  have := (h 1 one_pos).1 ⟨4, by norm_num, ⟨1, one_pos, w⟩, w⟩
  omega
