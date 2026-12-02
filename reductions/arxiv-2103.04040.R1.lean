import OMAStatements.S_arxiv_2103_04040
import Mathlib

/-!
# Reduction for two-element p-bases

The smallest counterexample has no nontrivial normal subgroup of order
prime to p. A normal self-centralizing subgroup of a Sylow subgroup
supplies a p-base when it has at most two generators. The abelian Sylow and
solvable cases in H3 follow from Sambale, Theorem 4(i) and Theorem 2.
-/

namespace OMA.R_arxiv_2103_04040_R1

open OMA.S_arxiv_2103_04040

private def NormalSelfCentralizing {G : Type} [Group G] {p : ℕ}
    (P : Sylow p G) (Q : Subgroup G) : Prop :=
  Q ≤ (P : Subgroup G) ∧ (P : Subgroup G) ≤ Subgroup.normalizer (Q : Set G) ∧
    (P : Subgroup G) ⊓ Subgroup.centralizer (Q : Set G) ≤ Q

private def HasSmallPBase (G : Type) [Group G] (p : ℕ) : Prop :=
  ∃ Δ : Finset G, Δ.card ≤ 2 ∧ IsPBase p Δ

/-- Sambale's self-centralizing subgroup criterion. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (p : ℕ), p.Prime →
    ∀ (P : Sylow p G) (Δ : Finset G),
      NormalSelfCentralizing P (Subgroup.closure (Δ : Set G)) → IsPBase p Δ

/-- A two-element p-base lifts through a normal subgroup of order prime to p. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (p : ℕ), p.Prime →
    ∀ (N : Subgroup G) [N.Normal],
      (¬ p ∣ Nat.card N) → HasSmallPBase (G ⧸ N) p → HasSmallPBase G p

/-- The published cases of abelian Sylow subgroups and solvable groups at p ≥ 5. -/
def H3 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (p : ℕ), p.Prime →
    ∀ P : Sylow p G,
      IsMulCommutative (P : Subgroup G) ∨ (5 ≤ p ∧ Group.IsSolvable G) → HasSmallPBase G p

/-- Remaining groups after the quotient, generation, and published cases. -/
def H4 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (p : ℕ), p.Prime →
    (∀ N : Subgroup G, N.Normal → (¬ p ∣ Nat.card N) → N = ⊥) →
    ∀ P : Sylow p G, (¬ IsMulCommutative (P : Subgroup G)) →
      (¬ (5 ≤ p ∧ Group.IsSolvable G)) →
      (∀ Δ : Finset G, Δ.card ≤ 2 →
        ¬ NormalSelfCentralizing P (Subgroup.closure (Δ : Set G))) →
      HasSmallPBase G p

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_arxiv_2103_04040.main := by
  classical
  intro selfCentralizing lift published remaining G group finite p hp
  suffices all : ∀ n : ℕ, ∀ (K : Type) [Group K] [Finite K],
      Nat.card K = n → HasSmallPBase K p by
    exact all (Nat.card G) G rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro K groupK finiteK hcard
    by_cases hN : ∀ N : Subgroup K, N.Normal → (¬ p ∣ Nat.card N) → N = ⊥
    · let P : Sylow p K := default
      by_cases hpub : IsMulCommutative (P : Subgroup K) ∨ (5 ≤ p ∧ Group.IsSolvable K)
      · exact published K p hp P hpub
      · by_cases hsmall : ∃ Δ : Finset K, Δ.card ≤ 2 ∧
            NormalSelfCentralizing P (Subgroup.closure (Δ : Set K))
        · obtain ⟨Δ, hΔ, hcentral⟩ := hsmall
          exact ⟨Δ, hΔ, selfCentralizing K p hp P Δ hcentral⟩
        · exact remaining K p hp hN P (fun h ↦ hpub (Or.inl h))
            (fun h ↦ hpub (Or.inr h)) (fun Δ hΔ hc ↦ hsmall ⟨Δ, hΔ, hc⟩)
    · push Not at hN
      obtain ⟨N, hnormal, hprime, hne⟩ := hN
      let : N.Normal := hnormal
      refine lift K p hp N hprime (ih (Nat.card (K ⧸ N)) ?_ (K ⧸ N) rfl)
      rw [← hcard]
      have hNcard : 1 < Nat.card N := by
        have hpos : 0 < Nat.card N := Nat.card_pos
        have hneOne : Nat.card N ≠ 1 := fun h ↦ hne (N.eq_bot_iff_card.mpr h)
        omega
      calc
        Nat.card (K ⧸ N) = 1 * Nat.card (K ⧸ N) := (one_mul _).symm
        _ < Nat.card N * Nat.card (K ⧸ N) := Nat.mul_lt_mul_of_pos_right hNcard Nat.card_pos
        _ = Nat.card K := N.card_mul_index

end OMA.R_arxiv_2103_04040_R1
