import Mathlib

/-!
# Uniform expansion of the Markoff graphs modulo primes (Bourgain P376)

Source: J. Bourgain, A. Gamburd and P. Sarnak, "Markoff Triples and Strong Approximation",
C. R. Math. Acad. Sci. Paris 354 (2016), 131–135, remark after Conjecture 1;
arXiv:1505.06411. Formal statement following the normalized coordinates in
https://arxiv.org/abs/2608.07880
-/

namespace OMA.S_bourgain_p376

abbrev Triple (p : ℕ) := ZMod p × ZMod p × ZMod p

/-- Vertices modulo `p`: nonzero triples in `F_p^3` on `x^2 + y^2 + z^2 = xyz`. -/
noncomputable def MarkoffVertices (p : ℕ) [NeZero p] : Finset (Triple p) := by
  classical
  exact Finset.univ.filter fun v ↦
    v ≠ (0, 0, 0) ∧
      v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2 = v.1 * v.2.1 * v.2.2

def moveX {p : ℕ} (v : Triple p) : Triple p :=
  (v.2.1 * v.2.2 - v.1, v.2.1, v.2.2)

def moveY {p : ℕ} (v : Triple p) : Triple p :=
  (v.1, v.1 * v.2.2 - v.2.1, v.2.2)

def moveZ {p : ℕ} (v : Triple p) : Triple p :=
  (v.1, v.2.1, v.1 * v.2.1 - v.2.2)

/-- Adjacency by one Vieta move, with loops ignored. -/
def MarkoffAdjacent {p : ℕ} (u v : Triple p) : Prop :=
  u ≠ v ∧ (v = moveX u ∨ v = moveY u ∨ v = moveZ u)

/-- Vertices outside `S` having a neighbor in `S`. -/
noncomputable def boundaryNeighbors (p : ℕ) [NeZero p]
    (S : Finset (Triple p)) : Finset (Triple p) := by
  classical
  exact (MarkoffVertices p).filter fun v ↦
    v ∉ S ∧ ∃ u ∈ S, MarkoffAdjacent u v

/-- There is a real `h > 0` such that for every prime `p ≥ 5` and every subset
`S ⊆ V_p` with `1 ≤ |S| ≤ |V_p|/2`, at least `h |S|` vertices outside `S`
have a neighbor in `S`. -/
theorem main :
    ∃ h : ℝ, 0 < h ∧
      ∀ (p : ℕ) (hp : Nat.Prime p), 5 ≤ p →
        letI : NeZero p := ⟨hp.ne_zero⟩
        ∀ S : Finset (Triple p),
          S ⊆ MarkoffVertices p →
          1 ≤ S.card →
          (S.card : ℝ) ≤ ((MarkoffVertices p).card : ℝ) / 2 →
          h * (S.card : ℝ) ≤ ((boundaryNeighbors p S).card : ℝ) := by
  sorry

end OMA.S_bourgain_p376
