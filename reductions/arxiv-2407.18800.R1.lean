import OMAStatements.S_arxiv_2407_18800
import Mathlib

/-!
# Local constraints on toroidal list-coloring obstructions

A minimal induced obstruction has a proper list coloring after deleting
any vertex. Every listed color at that vertex must already occur on a
distinct neighbor. A maximal Hall-deficient set shows that the palette\nis smaller than the vertex set.
List Brooks disposes of the remaining graphs of maximum degree at most
five.
-/

namespace OMA.R_arxiv_2407_18800_R1

open OMA.S_arxiv_2407_18800
open scoped Classical

private def Fits {n : ℕ} (G : SimpleGraph (Fin n)) (L : Fin n → Finset ℕ)
    (c : Fin n → ℕ) : Prop :=
  (∀ v, c v ∈ L v) ∧ ∀ u v, G.Adj u v → c u ≠ c v

private def FitsWithout {n : ℕ} (G : SimpleGraph (Fin n)) (L : Fin n → Finset ℕ)
    (v : Fin n) (c : Fin n → ℕ) : Prop :=
  (∀ u, u ≠ v → c u ∈ L u) ∧
    ∀ a b, a ≠ v → b ≠ v → G.Adj a b → c a ≠ c b

private def VertexCritical {n : ℕ} (G : SimpleGraph (Fin n)) (L : Fin n → Finset ℕ) : Prop :=
  (¬ ∃ c, Fits G L c) ∧ ∀ v, ∃ c, FitsWithout G L v c

private def LocalMatching {n : ℕ} (G : SimpleGraph (Fin n)) (L : Fin n → Finset ℕ) : Prop :=
  ∀ v, ∃ e : {a : ℕ // a ∈ L v} ↪ Fin n, ∀ a, G.Adj v (e a) ∧ a.val ∈ L (e a)

private noncomputable def palette {n : ℕ} (L : Fin n → Finset ℕ) : Finset ℕ :=
  Finset.univ.biUnion L

private noncomputable def degree {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) : ℕ :=
  (Finset.univ.filter (G.Adj v)).card

/-- A bad five-list assignment has a vertex-critical induced restriction. -/
def H1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), Toroidal G → G.Colorable 5 →
    ∀ L : Fin n → Finset ℕ, (∀ v, (L v).card = 5) → (¬ ∃ c, Fits G L c) →
      ∃ (m : ℕ) (K : SimpleGraph (Fin m)) (M : Fin m → Finset ℕ),
        Toroidal K ∧ K.Colorable 5 ∧ (∀ v, (M v).card = 5) ∧ VertexCritical K M

/-- Critical assignments force five matched neighbors and a bounded palette. -/
def H2 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (L : Fin n → Finset ℕ),
    (∀ v, (L v).card = 5) → VertexCritical G L →
    LocalMatching G L ∧ (∀ v, 5 ≤ degree G v) ∧ (palette L).card < n

/-- The maximum-degree-five case of the list version of Brooks's theorem. -/
def H3 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.Colorable 5 →
    (∀ v, degree G v ≤ 5) → ListColorable G 5

/-- The remaining toroidal assignments meet the local matching and palette constraints. -/
def H4 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), Toroidal G → G.Colorable 5 →
    (∀ v, 5 ≤ degree G v) → (∃ v, 6 ≤ degree G v) →
    ∀ L : Fin n → Finset ℕ, (∀ v, (L v).card = 5) →
      LocalMatching G L → (palette L).card < n → ∃ c, Fits G L c

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_arxiv_2407_18800.main := by
  intro minimal matching brooks remaining n G htor
  constructor
  · intro h
    obtain ⟨c, hc, hproper⟩ := h (fun _ ↦ Finset.range 5) (by simp)
    exact ⟨⟨fun v ↦ ⟨c v, Finset.mem_range.mp (hc v)⟩, fun hadj heq ↦
      hproper _ _ hadj (congrArg Fin.val heq)⟩⟩
  · intro hcol L hsize
    change ∃ c, Fits G L c
    by_contra hb
    obtain ⟨m, K, M, ktor, kcol, hM, hcrit⟩ := minimal n G htor hcol L hsize hb
    obtain ⟨hmatch, hmin, hpalette⟩ := matching m K M hM hcrit
    by_cases hmax : ∀ v, degree K v ≤ 5
    · exact hcrit.1 (brooks m K kcol hmax M hM)
    · push Not at hmax
      obtain ⟨v, hv⟩ := hmax
      exact hcrit.1 (remaining m K ktor kcol hmin ⟨v, hv⟩ M hM hmatch hpalette)

end OMA.R_arxiv_2407_18800_R1
