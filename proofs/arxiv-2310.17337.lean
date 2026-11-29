import OMAStatements.S_arxiv_2310_17337
import Mathlib

-- Problem: C_k isolation conjecture
-- Truncated tetrahedron (12 vertices, 18 edges, k = 8): every closed neighbourhood misses an 8-cycle.

open OMA.S_arxiv_2310_17337 SimpleGraph

def Q : SimpleGraph (Fin 12) := fromRel fun a b => (a.1, b.1) ∈ [(0,1),(0,2),(0,11),(1,2),(1,7),(2,3),(3,4),(3,5),(4,5),(4,10),(5,6),(6,7),(6,8),(7,8),(8,9),(9,10),(9,11),(10,11)]

instance : DecidableRel Q.Adj := fun a b => by unfold Q; rw [fromRel_adj]; infer_instance

def cy : Fin 12 → Fin 8 → Fin 12 :=
  ![![3,4,10,9,8,7,6,5],![3,4,10,11,9,8,6,5],![4,5,6,7,8,9,11,10],![0,1,7,6,8,9,10,11],![0,2,1,7,6,8,9,11],![0,2,1,7,8,9,10,11],![0,1,2,3,4,10,9,11],![0,2,3,5,4,10,9,11],![0,1,2,3,5,4,10,11],![0,1,7,6,5,4,3,2],![0,1,7,8,6,5,3,2],![1,2,3,4,5,6,8,7]]

set_option maxRecDepth 100000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2310_17337.main) := by
  intro h
  have c : ∀ v a b, (cycleGraph 8).Adj a b → Q.Adj (cy v a) (cy v b) := by decide
  have d : ∀ v, Function.Injective (cy v) ∧ ∀ i, cy v i ≠ v ∧ ¬Q.Adj v (cy v i) := by decide
  have e := h 8 (by norm_num) _ Q (by decide) fun ⟨e⟩ => by simpa using Fintype.card_congr e.toEquiv
  have g : Nat.card Q.edgeSet = 18 := by rw [Nat.card_eq_fintype_card, ← edgeFinset_card]; decide
  rw [g] at e
  have f : isoNum Q 8 < 2 := by norm_num at e; exact_mod_cast (by linarith : (isoNum Q 8 : ℝ) < 2)
  have := Nat.sInf_mem (s := {n | ∃ D : Finset (Fin 12), D.card = n ∧ IsIsolating Q 8 D})
    ⟨_, Finset.univ, rfl, fun f _ => ⟨0, .inl (Finset.mem_univ _)⟩⟩
  obtain ⟨D, hc, hD⟩ := this
  obtain ⟨v, hv⟩ := (Finset.card_le_one_iff_subset_singleton (s := D)).mp (by unfold isoNum at f; omega)
  obtain ⟨i, hi | ⟨x, hx, hi⟩⟩ := hD ⟨cy v, fun h => c v _ _ h⟩ (d v).1
  · exact ((d v).2 i).1 (Finset.mem_singleton.mp (hv hi))
  · exact ((d v).2 i).2 (Finset.mem_singleton.mp (hv hx) ▸ hi)
