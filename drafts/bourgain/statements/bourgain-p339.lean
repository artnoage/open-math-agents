import Mathlib

open scoped MatrixGroups

/-!
# Uniform expansion of SL₂ over prime fields (Bourgain P339)

Source: J. Bourgain, "Some Diophantine applications of the theory of group expansion",
in Thin groups and superstrong approximation, MSRI Publ. 61 (2014), p. 4, Conjecture 4,
eq. (2-6).
https://library.slmath.org/books/Book61/files/10bourg.pdf

Conventions from Bourgain, Section 2:
* For a group `G` and a finite set `S`, the undirected Cayley graph has an edge between
  `x` and `y` when `x * y⁻¹ ∈ S ∪ S⁻¹`.
* The edge boundary `∂A` is the set of edges with one endpoint in `A` and the other outside
  `A`, counted once per undirected crossing edge.
* The Cheeger constant is the minimum of `|∂A| / |A|` over nonempty `A` with
  `|A| ≤ |G| / 2`.
-/

namespace OMA.S_bourgain_p339

/-- Undirected Cayley adjacency: `x` and `y` are adjacent when `x * y⁻¹ ∈ S` or its inverse
lies in `S`, i.e. `x * y⁻¹ ∈ S ∪ S⁻¹`. -/
def CayleyAdjacent {G : Type*} [Group G] (S : Finset G) (x y : G) : Prop :=
  x * y⁻¹ ∈ S ∨ y * x⁻¹ ∈ S

/-- Crossing edges from `A` to its complement, represented by ordered pairs `(x, y)` with
`x ∈ A`, `y ∉ A`, and `x * y⁻¹ ∈ S ∪ S⁻¹`. Each undirected crossing edge occurs once. -/
noncomputable def edgeBoundary {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (S A : Finset G) : Finset (G × G) := by
  classical
  exact (A ×ˢ Aᶜ).filter fun p ↦ CayleyAdjacent S p.1 p.2

/-- Bourgain's Cheeger constant of the Cayley graph of `G` with respect to `S`:
the infimum of `|∂A| / |A|` over nonempty `A` with `|A| ≤ |G| / 2`. -/
noncomputable def cheegerConstant (G : Type*) [Group G] [Fintype G] [DecidableEq G]
    (S : Finset G) : ℝ :=
  sInf {r : ℝ | ∃ A : Finset G, A.Nonempty ∧ 2 * A.card ≤ Fintype.card G ∧
      r = ((edgeBoundary S A).card : ℝ) / (A.card : ℝ)}

/-- Bourgain's Conjecture 4 (Lubotzky–Weiss): for each fixed cardinality `k` there is
`c = c_k > 0` such that every generating `k`-element subset `S` of `SL₂(p)` has Cheeger
constant `> c`, for every prime `p`. -/
theorem main :
    ∀ k : ℕ, ∃ c : ℝ, 0 < c ∧
      ∀ (p : ℕ) (hp : Nat.Prime p),
        letI : Fact p.Prime := ⟨hp⟩
        ∀ S : Finset (SL(2, ZMod p)),
          S.card = k →
          Subgroup.closure (S : Set (SL(2, ZMod p))) = ⊤ →
          c < cheegerConstant (SL(2, ZMod p)) S := by
  sorry

end OMA.S_bourgain_p339
