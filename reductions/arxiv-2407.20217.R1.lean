import OMAStatements.S_arxiv_2407_20217

namespace OMA.R_arxiv_2407_20217_R1

open OMA.S_arxiv_2407_20217

private def Loopless {n m : ℕ} (G : MultiGraph n m) : Prop :=
  ∀ i, (G i).1 ≠ (G i).2

private def Optimal {n m : ℕ} (G : MultiGraph n m) (p : ℝ) : Prop :=
  ∀ H : MultiGraph n m, ConnectedWith H Finset.univ → reliability H p ≤ reliability G p

private noncomputable def multiplicity {n m : ℕ} (G : MultiGraph n m) (a b : Fin n) : ℕ :=
  ({i : Fin m | Endpoints (G i) a b} : Set (Fin m)).ncard

private def ThreeBalanced (G : MultiGraph 3 8) : Prop :=
  ∃ σ : Equiv.Perm (Fin 3),
    multiplicity G (σ 0) (σ 1) = 3 ∧ multiplicity G (σ 0) (σ 2) = 3 ∧
      multiplicity G (σ 1) (σ 2) = 2

/-- An optimal connected graph on at least two vertices has no loop. -/
def H1 : Prop :=
  ∀ n m : ℕ, 2 ≤ n → ∀ p : ℝ, 0 < p → p < 1 → ∀ G : MultiGraph n m,
    ConnectedWith G Finset.univ → Optimal G p → Loopless G

/-- At order three the optimal multiplicities are two, three, and three. -/
def H2 : Prop :=
  ∀ p : ℝ, 0 < p → p < 1 → ∀ G : MultiGraph 3 8, Optimal G p → Loopless G →
    ThreeBalanced G

/-- These small-order optimizers are contractions of explicit Petersen forests. -/
def H3 : Prop :=
  (∀ G : MultiGraph 1 6, BalancedWeakSubdivision G) ∧
  (∀ G : MultiGraph 2 7, Loopless G → BalancedWeakSubdivision G) ∧
  (∀ G : MultiGraph 3 8, Loopless G → ThreeBalanced G → BalancedWeakSubdivision G)

/-- The higher orders, for loopless optimal graphs. -/
def H4 : Prop :=
  ∀ n : ℕ, 4 ≤ n → ∀ p : ℝ, 0 < p → p < 1 →
    ∀ G : MultiGraph n (n + 5), ConnectedWith G Finset.univ → Optimal G p → Loopless G →
      BalancedWeakSubdivision G

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_arxiv_2407_20217.main := by
  intro h₁ h₂ h₃ h₄ n hn p hp hp' G hG hopt
  by_cases h : n = 1
  · subst n
    exact h₃.1 G
  have hl := h₁ n (n + 5) (by omega) p hp hp' G hG hopt
  by_cases h' : n = 2
  · subst n
    exact h₃.2.1 G hl
  by_cases h'' : n = 3
  · subst n
    exact h₃.2.2 G hl (h₂ p hp hp' G hopt hl)
  exact h₄ n (by omega) p hp hp' G hG hopt hl

end OMA.R_arxiv_2407_20217_R1
