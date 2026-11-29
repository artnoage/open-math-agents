import OMAStatements.S_mo_417824
import Mathlib

-- Problem: closed walks minus injective ones are bounded by pairs of equal positions times V^k
-- The non-injective tuples lie in the union over i /= j of {f | f i = f j}; each of those has at most V^k
-- elements (restrict to the other coordinates), and there are at most (k+1)^2 pairs.

open OMA.S_mo_417824 Finset Function in
theorem OMA.solution : type_of% @OMA.S_mo_417824.main := by
  intro V _ G k
  classical
  have key (i j : Fin (k+1)) (h : i ≠ j) :
      #{f : Fin (k+1) → V | f i = f j} ≤ Fintype.card V ^ k := by
    obtain ⟨t, rfl⟩ := Fin.exists_succAbove_eq h.symm
    simpa using card_le_card_of_injOn (t := (univ : Finset (Fin k → V))) (fun f => f ∘ i.succAbove)
      (by simp) fun f hf g hg e => funext <| Fin.succAboveCases i
      ((mem_filter.1 hf).2.trans <| (congrFun e t).trans (mem_filter.1 hg).2.symm)
      (fun y => congrFun e y)
  have hN : Nat.card {f : Fin (k+1) → V // ¬ Injective f} ≤ (k+1)*(k+1)*Fintype.card V ^ k := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    refine (card_le_card fun f hf => mem_biUnion.2 ?_).trans (card_biUnion_le.trans ((sum_le_card_nsmul univ.offDiag _ _ fun p hp => key p.1 p.2 (mem_offDiag.1 hp).2.2).trans ?_))
    · obtain ⟨i, j, e, h⟩ := not_injective_iff.1 (mem_filter.1 hf).2
      exact ⟨(i, j), mem_offDiag.2 ⟨mem_univ _, mem_univ _, h⟩, by simpa using e⟩
    · simpa [offDiag_card] using Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  have : Finite (CyclicTuple G k) := Subtype.finite
  have : Finite (InjectiveTuple G k) := Subtype.finite
  have := Nat.card_le_card_of_injective (α := CyclicTuple G k)
    (β := InjectiveTuple G k ⊕ {f : Fin (k+1) → V // ¬ Injective f})
    (fun f => if h : Injective f.val then .inl ⟨f, h⟩ else .inr ⟨f.val, h⟩)
    (fun f g e => by
      simp only at e
      split_ifs at e <;> first | exact Subtype.ext_iff.1 (Sum.inl.inj e) | (apply Subtype.ext; simpa using e))
  rw [Nat.card_sum] at this
  omega
