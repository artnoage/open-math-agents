import OMAStatements.S_oeis_a214280

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a214280.main) := fun h => by
  obtain ⟨p, _, s, hs, hd⟩ := h 0
  obtain ⟨q, hq⟩ := Finset.card_pos.1 hs
  exact (fun _ d => by induction d <;> assumption : ∀ q, OMA.S_oeis_a214280.Descendant p q → False) q (hd q hq)
