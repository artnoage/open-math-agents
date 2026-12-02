import OMAStatements.S_arxiv_2003_09162
import Mathlib

/-!
# Reduction to the extremal density of 3-flow-critical graphs

Discard isolated vertices. The reduced-density and potential results of
Jafari restrict the edge count and internal densities. At the one
remaining edge count, splitting a degree-four vertex produces a
potential-six graph. Jafari's Lemma 28 and Theorem 25 give a flow after
this split. The residual graphs must also satisfy cut and degree-sum bounds.

## References
* Li, Ma, Shi, Wang and Wu, On 3-flow-critical graphs.
* Jafari, The Modular Nash--Williams Theorem, arXiv:2610.07034, v4.
-/

namespace OMA.R_arxiv_2003_09162_R1

open OMA.S_arxiv_2003_09162

private def LoopFree {V E : Type} (tail head : E → V) : Prop :=
  ∀ e, tail e ≠ head e

private def SimpleEnds {V E : Type} (tail head : E → V) : Prop :=
  ∀ e f, ((tail e = tail f ∧ head e = head f) ∨ (tail e = head f ∧ head e = tail f)) → e = f

private def degree {V E : Type} [Fintype E] [DecidableEq V]
    (tail head : E → V) (v : V) : ℕ :=
  (Finset.univ.filter fun e => tail e = v ∨ head e = v).card

private def noIsolated {V E : Type} (tail head : E → V) : Prop :=
  ∀ v, ∃ e, tail e = v ∨ head e = v

private def inside {V E : Type} [Fintype E] [DecidableEq V]
    (tail head : E → V) (S : Finset V) : Finset E :=
  Finset.univ.filter fun e => tail e ∈ S ∧ head e ∈ S

private def across {V E : Type} [Fintype E] [DecidableEq V]
    (tail head : E → V) (S : Finset V) : Finset E :=
  Finset.univ.filter fun e => (tail e ∈ S) ≠ (head e ∈ S)

private def Sparse {V E : Type} [Fintype E] [DecidableEq V]
    (tail head : E → V) : Prop :=
  (∀ S : Finset V, 3 ≤ S.card → (inside tail head S).card ≤ 3 * S.card - 6) ∧
  (∀ S : Finset V, 5 ≤ S.card → (inside tail head S).card ≤ 3 * S.card - 7)

private def Cuts {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (tail head : E → V) : Prop :=
  ∀ S : Finset V, 3 ≤ S.card → 3 ≤ Sᶜ.card →
    5 + (if 5 ≤ S.card then 1 else 0) + (if 5 ≤ Sᶜ.card then 1 else 0) ≤
      (across tail head S).card

private def degreeCount {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (tail head : E → V) (d : ℕ) : ℕ :=
  (Finset.univ.filter fun v => degree tail head v = d).card

/-- Restrict to incident vertices, which have degree at least three. -/
def H1 : Prop :=
  ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (tail head : E → V), LoopFree tail head → IsThreeFlowCritical tail head →
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (tail' head' : E → W),
      Fintype.card W ≤ Fintype.card V ∧ LoopFree tail' head' ∧
        IsThreeFlowCritical tail' head' ∧ noIsolated tail' head' ∧
        ∀ v, 3 ≤ degree tail' head' v

/-- The published sparsity and degree bounds for the support of a critical graph. -/
def H2 : Prop :=
  ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (tail head : E → V), LoopFree tail head → IsThreeFlowCritical tail head →
    noIsolated tail head → SimpleEnds tail head ∧ Sparse tail head ∧
      (5 ≤ Fintype.card V → Fintype.card E ≤ 3 * Fintype.card V - 7)

/-- The degree-four split and the potential-six case give a flow at the extremal count. -/
def H3 : Prop :=
  ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (tail head : E → V), LoopFree tail head → SimpleEnds tail head → Sparse tail head →
    (∀ v, 3 ≤ degree tail head v) → 7 ≤ Fintype.card V →
    Fintype.card E = 3 * Fintype.card V - 7 → (∃ v, degree tail head v = 4) →
    ∃ f, IsNowhereZeroFlow tail head 3 f

/-- The remaining critical graphs meet the cut and degree constraints at density 3n − 7. -/
def H4 : Prop :=
  ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (tail head : E → V), LoopFree tail head → IsThreeFlowCritical tail head →
    7 ≤ Fintype.card V → Fintype.card E = 3 * Fintype.card V - 7 →
    SimpleEnds tail head → Sparse tail head → Cuts tail head →
    (∀ v, 3 ≤ degree tail head v ∧ degree tail head v ≠ 4) →
    14 ≤ 3 * degreeCount tail head 3 + degreeCount tail head 5 →
    (8 ≤ Fintype.card V → ∀ S : Finset V, S.card = 3 →
      (∀ v ∈ S, degree tail head v = 3) → (inside tail head S).card ≤ 1) →
    (Fintype.card V = 7 →
      degreeCount tail head 3 = 4 ∧ degreeCount tail head 5 = 2 ∧ degreeCount tail head 6 = 1) →
    False

theorem cut_partition {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (tail head : E → V) (S : Finset V) :
    (inside tail head S).card + (inside tail head Sᶜ).card +
      (across tail head S).card = Fintype.card E := by
  classical
  have hd : Disjoint (inside tail head S) (inside tail head Sᶜ) := by
    refine Finset.disjoint_left.mpr ?_
    intro e he hf
    simp [inside] at he hf
    exact hf.1 he.1
  have hc : Disjoint (inside tail head S ∪ inside tail head Sᶜ) (across tail head S) := by
    refine Finset.disjoint_left.mpr ?_
    intro e he hf
    simp only [Finset.mem_union, inside, across, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_compl] at he hf
    rcases he with ⟨ht, hh⟩ | ⟨ht, hh⟩ <;> simp [ht, hh] at hf
  have hu : (inside tail head S ∪ inside tail head Sᶜ) ∪ across tail head S = Finset.univ := by
    ext e
    by_cases ht : tail e ∈ S <;> by_cases hh : head e ∈ S <;> simp [inside, across, ht, hh]
  simpa only [Finset.card_union_of_disjoint hc, Finset.card_union_of_disjoint hd,
    Finset.card_univ] using congrArg Finset.card hu

theorem cuts_of_sparse {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (tail head : E → V) (hs : Sparse tail head)
    (hm : Fintype.card E = 3 * Fintype.card V - 7) : Cuts tail head := by
  intro S hS hT
  have hn := Finset.card_add_card_compl S
  have he := cut_partition tail head S
  have hs₀ := hs.1 S hS
  have ht₀ := hs.1 Sᶜ hT
  by_cases hs₅ : 5 ≤ S.card <;> by_cases ht₅ : 5 ≤ Sᶜ.card
  · have hs₁ := hs.2 S hs₅
    have ht₁ := hs.2 Sᶜ ht₅
    simp only [hs₅, ht₅, if_true]
    omega
  · have hs₁ := hs.2 S hs₅
    simp only [hs₅, ht₅, if_true, if_false]
    omega
  · have ht₁ := hs.2 Sᶜ ht₅
    simp only [hs₅, ht₅, if_true, if_false]
    omega
  · simp only [hs₅, ht₅, if_false]
    omega

theorem degree_as_incidence {V E : Type} [Fintype E] [DecidableEq V]
    (tail head : E → V) (hl : LoopFree tail head) (v : V) :
    degree tail head v =
      (∑ e : E, if tail e = v then 1 else 0) + (∑ e : E, if head e = v then 1 else 0) := by
  rw [← Finset.sum_add_distrib]
  simp only [degree, Finset.card_filter]
  apply Finset.sum_congr rfl
  intro e _
  have hne := hl e
  by_cases ht : tail e = v <;> by_cases hh : head e = v <;> simp_all

theorem sum_degree_on {V E : Type} [Fintype E] [DecidableEq V]
    (tail head : E → V) (hl : LoopFree tail head) (S : Finset V) :
    ∑ v ∈ S, degree tail head v = 2 * (inside tail head S).card + (across tail head S).card := by
  have hcount (endpt : E → V) :
      (∑ v ∈ S, ∑ e : E, if endpt e = v then (1 : ℕ) else 0) =
        ∑ e : E, if endpt e ∈ S then 1 else 0 := by
    rw [Finset.sum_comm]
    simp [eq_comm]
  simp only [degree_as_incidence tail head hl, Finset.sum_add_distrib, hcount,
    inside, across, Finset.card_filter, Finset.mul_sum]
  simp only [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  by_cases ht : tail e ∈ S <;> by_cases hh : head e ∈ S <;> simp [ht, hh]

theorem sum_degree {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (tail head : E → V) (hl : LoopFree tail head) :
    (∑ v, degree tail head v) = 2 * Fintype.card E := by
  simpa [inside, across] using sum_degree_on tail head hl Finset.univ

theorem cubic_triples {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (tail head : E → V) (hl : LoopFree tail head) (hc : Cuts tail head)
    (hn : 8 ≤ Fintype.card V) (S : Finset V) (hS : S.card = 3)
    (hdeg : ∀ v ∈ S, degree tail head v = 3) : (inside tail head S).card ≤ 1 := by
  have hcard := Finset.card_add_card_compl S
  have hcompl : 5 ≤ Sᶜ.card := by omega
  have hcut := hc S (by omega) (by omega)
  simp [hS, hcompl] at hcut
  have hsum : ∑ v ∈ S, degree tail head v = 9 := by
    rw [Finset.sum_congr rfl hdeg]
    simp [hS]
  rw [sum_degree_on tail head hl S] at hsum
  omega

theorem sum_degree_indicator {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (tail head : E → V) (d k : ℕ) :
    (∑ v, if degree tail head v = d then k else 0) = k * degreeCount tail head d := by
  rw [← Finset.sum_filter]
  simp [degreeCount, Nat.mul_comm]

theorem degree_deficit {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (tail head : E → V) (hl : LoopFree tail head)
    (hn : 7 ≤ Fintype.card V) (hm : Fintype.card E = 3 * Fintype.card V - 7)
    (hd : ∀ v, 3 ≤ degree tail head v ∧ degree tail head v ≠ 4) :
    14 ≤ 3 * degreeCount tail head 3 + degreeCount tail head 5 := by
  classical
  have hloc (v : V) :
      6 ≤ degree tail head v + (if degree tail head v = 3 then 3 else 0) +
        (if degree tail head v = 5 then 1 else 0) := by
    have hv := hd v
    split <;> split <;> omega
  have h := Finset.sum_le_sum (s := (Finset.univ : Finset V)) (fun v _ => hloc v)
  have hleft : (∑ _ : V, (6 : ℕ)) = Fintype.card V * 6 := by simp
  rw [hleft, Finset.sum_add_distrib, Finset.sum_add_distrib, sum_degree tail head hl,
    sum_degree_indicator, sum_degree_indicator] at h
  omega

theorem degree_le_of_simple {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (tail head : E → V) (hl : LoopFree tail head) (hs : SimpleEnds tail head)
    (v : V) : degree tail head v ≤ Fintype.card V - 1 := by
  classical
  let I := Finset.univ.filter fun e : E => tail e = v ∨ head e = v
  let other : E → V := fun e => if tail e = v then head e else tail e
  have hins : (I.image other) ⊆ (Finset.univ : Finset V).erase v := by
    intro w hw
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hw
    have hn := hl e
    have hm : tail e = v ∨ head e = v := (Finset.mem_filter.mp he).2
    rw [Finset.mem_erase]
    refine ⟨?_, Finset.mem_univ _⟩
    by_cases h : tail e = v
    · simpa [other, h, eq_comm] using hn
    · simp [other, h]
  have hinj : Set.InjOn other (I : Set E) := by
    intro e he f hf hef
    have he' : tail e = v ∨ head e = v := (Finset.mem_filter.mp he).2
    have hf' : tail f = v ∨ head f = v := (Finset.mem_filter.mp hf).2
    apply hs e f
    by_cases ht : tail e = v <;> by_cases ht' : tail f = v <;>
      simp only [other, ht, ht', if_true, if_false] at hef
    · exact Or.inl ⟨ht.trans ht'.symm, hef⟩
    · exact Or.inr ⟨ht.trans (hf'.resolve_left ht').symm, hef⟩
    · exact Or.inr ⟨hef, (he'.resolve_left ht).trans ht'.symm⟩
    · exact Or.inl ⟨hef, (he'.resolve_left ht).trans (hf'.resolve_left ht').symm⟩
  have hcard := Finset.card_le_card hins
  rw [Finset.card_image_of_injOn hinj, Finset.card_erase_of_mem (Finset.mem_univ v),
    Finset.card_univ] at hcard
  exact hcard

theorem seven_degrees {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (tail head : E → V) (hl : LoopFree tail head) (hs : SimpleEnds tail head)
    (hd : ∀ v, 3 ≤ degree tail head v ∧ degree tail head v ≠ 4)
    (hn : Fintype.card V = 7) (hm : Fintype.card E = 3 * Fintype.card V - 7) :
    degreeCount tail head 3 = 4 ∧ degreeCount tail head 5 = 2 ∧ degreeCount tail head 6 = 1 := by
  classical
  have hloc (v : V) : degree tail head v = 3 ∨ degree tail head v = 5 ∨ degree tail head v = 6 := by
    have hv := hd v
    have hle := degree_le_of_simple tail head hl hs v
    omega
  have hN : degreeCount tail head 3 + degreeCount tail head 5 + degreeCount tail head 6 = 7 := by
    calc
      _ = ∑ v, ((if degree tail head v = 3 then 1 else 0) +
                (if degree tail head v = 5 then 1 else 0) +
                (if degree tail head v = 6 then 1 else 0)) := by
        simp only [Finset.sum_add_distrib, sum_degree_indicator, one_mul]
      _ = ∑ _ : V, (1 : ℕ) := Finset.sum_congr rfl fun v _ => by
        rcases hloc v with h | h | h <;> simp [h]
      _ = 7 := by simp [hn]
  have hE : 3 * degreeCount tail head 3 + 5 * degreeCount tail head 5 +
      6 * degreeCount tail head 6 = 28 := by
    calc
      _ = ∑ v, ((if degree tail head v = 3 then 3 else 0) +
                (if degree tail head v = 5 then 5 else 0) +
                (if degree tail head v = 6 then 6 else 0)) := by
        simp only [Finset.sum_add_distrib, sum_degree_indicator]
      _ = ∑ v, degree tail head v := Finset.sum_congr rfl fun v _ => by
        rcases hloc v with h | h | h <;> simp [h]
      _ = 28 := by rw [sum_degree tail head hl, hm, hn]
  omega

theorem small_core_edge_bound (V E : Type) [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] (tail head : E → V)
    (hloop : ∀ e, tail e ≠ head e)
    (hunique : ∀ e f, ((tail e = tail f ∧ head e = head f) ∨
      (tail e = head f ∧ head e = tail f)) → e = f)
    (hcard : Fintype.card V ≤ 4) : Fintype.card E ≤ 8 := by
  classical
  let F : Bool × E → V × V := fun x ↦ if x.1 then (tail x.2, head x.2) else (head x.2, tail x.2)
  have hinj : Function.Injective F := by
    rintro ⟨b, e⟩ ⟨c, f⟩ heq
    have hef : e = f := by
      apply hunique e f
      cases b <;> cases c <;> simp [F, Prod.mk.injEq] at heq
      all_goals aesop
    subst f
    cases b <;> cases c <;> simp [F, Prod.mk.injEq] at heq ⊢
    all_goals first | exact (hloop e heq.1).elim | exact (hloop e heq.1.symm).elim
  have h := Fintype.card_le_of_injective F hinj
  simp only [Fintype.card_prod, Fintype.card_bool] at h
  have : Fintype.card V * Fintype.card V ≤ 16 := Nat.mul_le_mul hcard hcard
  omega


theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_arxiv_2003_09162.main := by
  intro support sparse splitDegreeFour residual V E _ _ _ _ tail head hloop hcrit hn
  obtain ⟨W, _FW, _DW, tail', head', hcard, hloop', hcrit', hsupport, hdeg⟩ :=
    support V E tail head hloop hcrit
  obtain ⟨hsimple, hsparse, hbound⟩ := sparse W E tail' head' hloop' hcrit' hsupport
  by_cases h5 : 5 ≤ Fintype.card W
  · have he := hbound h5
    by_cases h7 : 7 ≤ Fintype.card W
    · by_cases hgoal : Fintype.card E ≤ 3 * Fintype.card W - 8
      · omega
      · have htight : Fintype.card E = 3 * Fintype.card W - 7 := by omega
        have hdegree (v : W) : 3 ≤ degree tail' head' v ∧ degree tail' head' v ≠ 4 := by
          refine ⟨hdeg v, fun hv => ?_⟩
          exact hcrit'.2.1 (splitDegreeFour W E tail' head' hloop' hsimple hsparse hdeg
            h7 htight ⟨v, hv⟩)
        have hcuts := cuts_of_sparse tail' head' hsparse htight
        exact (residual W E tail' head' hloop' hcrit' h7 htight hsimple hsparse
          hcuts hdegree
          (degree_deficit tail' head' hloop' h7 htight hdegree)
          (cubic_triples tail' head' hloop' hcuts)
          (fun h => seven_degrees tail' head' hloop' hsimple hdegree h htight)).elim
    · omega
  · have he := small_core_edge_bound W E tail' head' hloop' hsimple (by omega)
    omega

end OMA.R_arxiv_2003_09162_R1
