import OMAStatements.S_arxiv_2505_21222
import Mathlib

/-!
# Reduction to centerless, directly indecomposable groups

Synchronization lifts through a central kernel and is preserved by finite
direct products. Odd-order groups and finite simple groups are covered by
Huang, Lisi, Rizzoli and Sabatini, as are symmetric groups and solvable
groups whose every quotient has a Sylow pair meeting in the core at each
prime. Lisi and Sabatini also settle orders involving at most two primes.
Normal Sylow subgroups impose no constraint, and an individual Sylow
subgroup has a minimal intersection by finiteness.
-/

namespace OMA.R_arxiv_2505_21222_R1

open OMA.S_arxiv_2505_21222

universe u

private def FamilyGoal {G : Type u} [Group G] {n : ℕ} {p : Fin n → ℕ}
    (P : (i : Fin n) → Sylow (p i) G) : Prop :=
  ∃ x : G, ∀ (i : Fin n) (g : G),
    ¬ conjugateIntersection (P i).toSubgroup g <
      conjugateIntersection (P i).toSubgroup x

private def Sync (G : Type u) [Group G] : Prop :=
  ∀ (n : ℕ) (p : Fin n → ℕ), Function.Injective p → (∀ i, (p i).Prime) →
    ∀ P : (i : Fin n) → Sylow (p i) G, FamilyGoal P

private def Splits (G : Type u) [Group G] : Prop :=
  ∃ A B : Subgroup G, Nontrivial A ∧ Nontrivial B ∧ Nonempty (G ≃* (A × B))

private def TwoPrimeOrder (G : Type u) : Prop :=
  ∃ (p q a b : ℕ), p.Prime ∧ q.Prime ∧ Nat.card G = p ^ a * q ^ b

private def SolvableGood (G : Type u) [Group G] : Prop :=
  Group.IsSolvable G ∧ ∀ (N : Subgroup G) [N.Normal] (p : ℕ), p.Prime →
    ∃ P Q : Sylow p (G ⧸ N),
      P.toSubgroup ⊓ Q.toSubgroup = ⨅ R : Sylow p (G ⧸ N), R.toSubgroup

private def PublishedCases (G : Type) [Group G] : Prop :=
  Odd (Nat.card G) ∨ IsSimpleGroup G ∨ SolvableGood G ∨ TwoPrimeOrder G ∨
    ∃ m : ℕ, Nonempty (G ≃* Equiv.Perm (Fin m))

/-- Synchronization lifts through surjections with central kernel. -/
def H1 : Prop :=
  ∀ (G H : Type) [Group G] [Group H] [Finite G] [Finite H] (f : G →* H),
    Function.Surjective f → f.ker ≤ Subgroup.center G → Sync H → Sync G

/-- Synchronization is preserved by direct products. -/
def H2 : Prop :=
  ∀ (A B : Type) [Group A] [Group B] [Finite A] [Finite B],
    Sync A → Sync B → Sync (A × B)

/-- Synchronization for the published classes of finite groups. -/
def H3 : Prop :=
  ∀ (G : Type) [Group G] [Finite G], PublishedCases G → Sync G

/-- The remaining families in the even, centerless, directly indecomposable case. -/
def H4 : Prop :=
  ∀ (G : Type) [Group G] [Finite G],
    ¬ PublishedCases G → Subgroup.center G = ⊥ → ¬ Splits G →
    ∀ (n : ℕ) (p : Fin n → ℕ), 1 < n → Function.Injective p → (∀ i, (p i).Prime) →
      ∀ P : (i : Fin n) → Sylow (p i) G,
        (∀ i, ¬ (P i).toSubgroup.Normal) →
        FamilyGoal P

theorem normal_intersection {G : Type*} [Group G] (H : Subgroup G) (hH : H.Normal) (g : G) :
    conjugateIntersection H g = H := by
  let : H.Normal := hH
  rw [conjugateIntersection]
  change H ⊓ H.map (MulAut.conj (g⁻¹)) = H
  rw [Subgroup.Normal.map_conj_eq, inf_idem]

theorem exists_min_intersection {G : Type*} [Group G] [Finite G] (H : Subgroup G) :
    ∃ x : G, ∀ g : G, ¬ conjugateIntersection H g < conjugateIntersection H x := by
  classical
  obtain ⟨x, hx⟩ := Set.Finite.exists_minimalFor (fun g : G ↦ conjugateIntersection H g)
    Set.univ (Set.toFinite _) ⟨1, Set.mem_univ _⟩
  refine ⟨x, ?_⟩
  intro g hlt
  exact not_le_of_gt hlt (hx.2 (Set.mem_univ g) hlt.le)

theorem sync_of_atMostOneNonNormal {G : Type*} [Group G] [Finite G] (n : ℕ)
    (p : Fin n → ℕ) (P : (i : Fin n) → Sylow (p i) G)
    (h : ∀ i j, ¬ (P i).toSubgroup.Normal → ¬ (P j).toSubgroup.Normal → i = j) :
    ∃ x : G, ∀ (i : Fin n) (g : G),
      ¬ conjugateIntersection (P i).toSubgroup g <
        conjugateIntersection (P i).toSubgroup x := by
  classical
  by_cases hex : ∃ i, ¬ (P i).toSubgroup.Normal
  · obtain ⟨i, hi⟩ := hex
    obtain ⟨x, hx⟩ := exists_min_intersection (P i).toSubgroup
    refine ⟨x, ?_⟩
    intro j g
    by_cases hj : (P j).toSubgroup.Normal
    · simp [normal_intersection _ hj]
    · have : i = j := h i j hi hj
      subst j
      exact hx g
  · refine ⟨1, ?_⟩
    intro i g
    have hi : (P i).toSubgroup.Normal := by
      by_contra hn
      exact hex ⟨i, hn⟩
    simp [normal_intersection _ hi]


theorem map_conjugate {G H : Type*} [Group G] [Group H] (f : G →* H) (P : Subgroup G) (g : G) :
    (P.map (MulAut.conj g⁻¹).toMonoidHom).map f =
      (P.map f).map (MulAut.conj (f g)⁻¹).toMonoidHom := by
  rw [Subgroup.map_map, Subgroup.map_map]
  congr 1
  ext x
  simp


theorem sync_of_equiv {G H : Type*} [Group G] [Group H] [Finite G] (e : G ≃* H)
    (sync : Sync H) : Sync G := by
  intro n p hp hprime P
  let Q : (i : Fin n) → Sylow (p i) H := fun i =>
    let : Fact (p i).Prime := ⟨hprime i⟩
    (P i).mapSurjective (f := e.toMonoidHom) e.surjective
  obtain ⟨y, hy⟩ := sync n p hp hprime Q
  refine ⟨e.symm y, ?_⟩
  intro i g hlt
  have hmap (z : G) : (conjugateIntersection (P i).toSubgroup z).map e.toMonoidHom =
      conjugateIntersection (Q i).toSubgroup (e z) := by
    unfold conjugateIntersection
    rw [Subgroup.map_inf _ _ _ e.injective, map_conjugate]
    rfl
  have hm := (Subgroup.map_lt_map_iff_of_injective (f := e.toMonoidHom) e.injective).mpr hlt
  rw [hmap, hmap, e.apply_symm_apply] at hm
  exact hy i (e g) hm

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_arxiv_2505_21222.main := by
  intro liftCentral directProduct known remaining
  classical
  have byCard (m : ℕ) : ∀ (G : Type) [Group G] [Finite G],
      Nat.card G = m → Sync G := by
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro G _ _ hm
      by_cases hk : PublishedCases G
      · exact known G hk
      by_cases hz : Subgroup.center G = ⊥
      · by_cases hs : Splits G
        · obtain ⟨A, B, hA, hB, ⟨e⟩⟩ := hs
          let : Nontrivial A := hA
          let : Nontrivial B := hB
          have hcard : m = Nat.card A * Nat.card B := by
            rw [← hm, Nat.card_congr e.toEquiv, Nat.card_prod]
          have hAl : Nat.card A < m := by
            rw [hcard]
            simpa using Nat.mul_lt_mul_of_pos_left (Finite.one_lt_card (α := B)) (Nat.card_pos (α := A))
          have hBl : Nat.card B < m := by
            rw [hcard]
            simpa using Nat.mul_lt_mul_of_pos_right (Finite.one_lt_card (α := A)) (Nat.card_pos (α := B))
          refine liftCentral G (A × B) e.toMonoidHom e.surjective ?_
            (directProduct A B (ih _ hAl A rfl) (ih _ hBl B rfl))
          rw [e.toMonoidHom.ker_eq_bot e.injective]
          exact bot_le
        · intro n p hp hprime P
          let J := {i : Fin n // ¬ (P i).toSubgroup.Normal}
          let k := Fintype.card J
          by_cases hJ : 1 < k
          · let e := (Fintype.equivFin J).symm
            let j : Fin k → Fin n := fun i => (e i).val
            have hj : Function.Injective j := Subtype.val_injective.comp e.injective
            obtain ⟨x, hx⟩ := remaining G hk hz hs
              k (p ∘ j) hJ (hp.comp hj) (fun i => hprime (j i))
              (fun i => P (j i)) (fun i => (e i).property)
            refine ⟨x, ?_⟩
            intro i g
            by_cases hi : (P i).toSubgroup.Normal
            · simp [normal_intersection _ hi]
            · let ii : J := ⟨i, hi⟩
              have hg := hx (e.symm ii) g
              change ¬ conjugateIntersection (P (j (e.symm ii))).toSubgroup g <
                conjugateIntersection (P (j (e.symm ii))).toSubgroup x at hg
              dsimp only [j] at hg
              rw [e.apply_symm_apply ii] at hg
              exact hg
          · have hsJ : Subsingleton J :=
              Fintype.card_le_one_iff_subsingleton.mp (Nat.le_of_not_gt hJ)
            apply sync_of_atMostOneNonNormal n p P
            intro i j hi hj
            exact congrArg Subtype.val (hsJ.elim (⟨i, hi⟩ : J) ⟨j, hj⟩)
      · let Z := Subgroup.center G
        have hZ : 1 < Nat.card Z := Z.one_lt_card_iff_ne_bot.mpr hz
        have hcard : m = Nat.card (G ⧸ Z) * Nat.card Z := by
          rw [← hm, Subgroup.card_eq_card_quotient_mul_card_subgroup Z]
        have hlt : Nat.card (G ⧸ Z) < m := by
          rw [hcard]
          simpa using Nat.mul_lt_mul_of_pos_left hZ (Nat.card_pos (α := G ⧸ Z))
        refine liftCentral G (G ⧸ Z) (QuotientGroup.mk' Z)
          (QuotientGroup.mk'_surjective Z) ?_ (ih _ hlt (G ⧸ Z) rfl)
        rw [QuotientGroup.ker_mk']
  intro G _ _
  -- Every finite group has an isomorphic representative in the base universe.
  let := Fintype.ofFinite G
  let : Small.{0} G := Small.mk' (Fintype.equivFin G)
  let e : G ≃* Shrink.{0} G := Shrink.mulEquiv.symm
  let : Finite (Shrink.{0} G) := Finite.of_equiv G e.toEquiv
  exact sync_of_equiv e (byCard (Nat.card (Shrink.{0} G)) (Shrink.{0} G) rfl)

end OMA.R_arxiv_2505_21222_R1
