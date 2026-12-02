import OMAStatements.S_arxiv_2407_01198
import Mathlib

/-!
# Reduction for zero-weight cycles

After deleting surplus edges, each remaining edge meets a vertex of
degree exactly the required minimum. Adding a vertex potential at both
ends of each edge and subtracting twice it at the vertex preserves
cycle weights. This puts the vertex weights in a common choice of
representatives modulo doubles, with zero used in the zero coset.
-/

namespace OMA.R_arxiv_2407_01198_R1

open OMA.S_arxiv_2407_01198
open scoped Classical

private def EveryEdgeTight {V : Type} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (d : ℕ) : Prop :=
  ∀ u v, G.Adj u v → G.degree u = d ∨ G.degree v = d

private def Normalized {V A : Type} [AddCommGroup A] [Fintype A] (w : V → A) : Prop :=
  (∀ u v, (∃ x : A, w u - w v = x + x) → w u = w v) ∧
  (∀ v, (∃ x : A, w v = x + x) → w v = 0) ∧
  (Odd (Fintype.card A) → ∀ v, w v = 0)

/-- Delete edges until every edge meets a vertex of the threshold degree. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : ℕ), 0 < d → d ≤ G.minDegree →
    ∃ K : SimpleGraph V, K ≤ G ∧ d ≤ K.minDegree ∧ EveryEdgeTight K d

/-- Normalize vertex weights without changing any closed-walk weight. -/
def H2 : Prop :=
  ∀ (A : Type) [AddCommGroup A] [Fintype A] (V : Type) (G : SimpleGraph V)
    (wv : V → A) (we : Sym2 V → A),
    ∃ (wv' : V → A) (we' : Sym2 V → A), Normalized wv' ∧
      ∀ (u : V) (c : G.Walk u u), cycleWeight G wv' we' c = cycleWeight G wv we c

/-- The order-two consequence of Diwan's minimum-degree bound. -/
def H3 : Prop :=
  ∀ (A : Type) [AddCommGroup A] [Fintype A] (V : Type) [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (wv : V → A) (we : Sym2 V → A),
    Fintype.card A = 2 → 3 ≤ G.minDegree →
    ∃ (u : V) (c : G.Walk u u), c.IsCycle ∧ cycleWeight G wv we c = 0

/-- Remaining graphs have a tight endpoint at every edge and normalized weights. -/
def H4 : Prop :=
  ∀ (A : Type) [AddCommGroup A] [Fintype A] (V : Type) [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (wv : V → A) (we : Sym2 V → A),
    3 ≤ Fintype.card A → Fintype.card A + 1 ≤ G.minDegree →
    EveryEdgeTight G (Fintype.card A + 1) → Normalized wv →
    ∃ (u : V) (c : G.Walk u u), c.IsCycle ∧ cycleWeight G wv we c = 0

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_arxiv_2407_01198.main := by
  intro sparsify normalize two remaining A group fintype V vertexFintype decEq G decAdj
    wv we hcard hdeg
  by_cases htwo : Fintype.card A = 2
  · exact two A V G wv we htwo (by simpa only [htwo] using hdeg)
  have hthree : 3 ≤ Fintype.card A := by omega
  obtain ⟨K, hKG, hKdeg, hKtight⟩ :=
    sparsify V G (Fintype.card A + 1) (by omega) hdeg
  obtain ⟨wv', we', hnormalized, hweight⟩ := normalize A V K wv we
  obtain ⟨u, c, hcycle, hzero⟩ := remaining A V K wv' we' hthree hKdeg hKtight hnormalized
  refine ⟨u, c.mapLe hKG, hcycle.mapLe hKG, ?_⟩
  simpa only [cycleWeight, SimpleGraph.Walk.support_mapLe_eq_support,
    SimpleGraph.Walk.edges_mapLe_eq_edges] using (hweight u c).symm.trans hzero

end OMA.R_arxiv_2407_01198_R1
