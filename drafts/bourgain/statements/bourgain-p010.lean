import Mathlib

/-!
# Translation-invariant subspaces of `L¹(G)` isomorphic to `L¹(G)` (Bourgain P010)

Source: J. Bourgain, "A counterexample to a complementation problem",
Compositio Math. 43 (1981), 133–144, §3 "Remarks and Questions", item 4, Problem 5, p. 142.
https://numdam.org/item/CM_1981__43_1_133_0.pdf

> PROBLEM 5: Let G be an uncountable compact abelian group and E a translation invariant
> subspace of L¹(G), such that E is isomorphic to L¹(G). Must E be complemented?

Conventions:
* `G` is a compact Hausdorff abelian topological group with its Borel σ-algebra, written
  additively. An infinite compact Hausdorff group is uncountable, so `Uncountable G` only
  excludes finite groups, where every subspace is complemented.
* `L¹(G)` is the space of **complex** integrable functions for a Haar measure `μ`. On a
  compact group Haar measures differ by a positive scalar (Mathlib's
  `isAddHaarMeasure_eq_of_isProbabilityMeasure` after normalization), which does not change
  `L¹(G)` up to isomorphism. Complex scalars are the convention of harmonic analysis on compact
  abelian groups (complex characters, Rosenthal's memoir cited by Bourgain, and the restatement
  by Kalton and Pełczyński, Math. Ann. 309 (1997)). The complex statement implies the real one
  (complexify `E` and take real parts of a complex projection). Over all groups the converse
  also holds, so the two universal statements are equivalent.
* `E` is a complex linear subspace that every translation `f ↦ f (g + ·)` maps into itself.
  "Isomorphic" means a linear homeomorphism `E ≃L[ℂ] L¹(G)` for the subspace topology on `E`.
  `E` is then complete, hence closed, so closedness need not be assumed.
* "Complemented" means `Submodule.ClosedComplemented`: there is a continuous linear projection
  of `L¹(G)` onto `E`.
-/

namespace OMA.S_bourgain_p010

open MeasureTheory

/-- Bourgain's Problem 5 (affirmative form): on every uncountable compact abelian group, a
translation-invariant subspace of complex `L¹(G)` that is isomorphic to `L¹(G)` is
complemented. -/
theorem main :
    ∀ (G : Type*) [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
      [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G] [Uncountable G]
      (μ : Measure G) [μ.IsAddHaarMeasure] (E : Submodule ℂ (Lp ℂ 1 μ)),
      (∀ (g : G) (f : Lp ℂ 1 μ), f ∈ E →
        Lp.compMeasurePreserving (fun x : G ↦ g + x) (measurePreserving_add_left μ g) f ∈ E) →
      Nonempty (E ≃L[ℂ] Lp ℂ 1 μ) →
      E.ClosedComplemented := by
  sorry

end OMA.S_bourgain_p010
