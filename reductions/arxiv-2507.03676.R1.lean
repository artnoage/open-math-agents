import OMAStatements.S_arxiv_2507_03676

namespace OMA.R_arxiv_2507_03676_R1

open OMA.S_arxiv_2507_03676

theorem neighbor_ncard_comap {V W : Type} (G : SimpleGraph W) (e : V ≃ W) (v : V) :
    ((G.comap e).neighborSet v).ncard = (G.neighborSet (e v)).ncard :=
  Set.ncard_congr' (Equiv.subtypeEquiv e fun _ => Iff.rfl)

private def DenseMatching : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    (∀ v, Fintype.card V ≤ 2 * (G.neighborSet v).ncard) →
    ∀ k : ℕ, 2 * k ≤ Fintype.card V →
      ∃ e : (Fin k × Bool) ↪ V, ∀ i, G.Adj (e (i, false)) (e (i, true))

/-- The lower bound on the extension threshold for every positive maximum degree. -/
def H1 : Prop :=
  ∀ (Δ : ℕ), 0 < Δ → ∀ d : ℝ, ExtensionAt Δ d → (Δ : ℝ) / (Δ + 1) ≤ d

/-- A graph with minimum degree at least half the order contains every matching
whose endpoints fit in its vertex set. -/
def H2 : Prop := DenseMatching

/-- Extend a partial embedding when the guest consists of edges and isolates. -/
def H3 : Prop := DenseMatching → ExtensionAt 1 (1 / 2)

/-- The upper threshold for maximum degree at least two. -/
def H4 : Prop :=
  ∀ Δ : ℕ, 2 ≤ Δ → ExtensionAt Δ ((Δ : ℝ) / (Δ + 1))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_arxiv_2507_03676.main := by
  intro hlow hmatch hone hhigh Δ hΔ
  refine ⟨?_, fun d hd => hlow Δ hΔ d hd⟩
  by_cases h : Δ = 1
  · subst Δ
    convert hone hmatch using 1
    norm_num
  · exact hhigh Δ (by omega)

end OMA.R_arxiv_2507_03676_R1
