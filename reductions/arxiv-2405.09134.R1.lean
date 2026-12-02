import OMAStatements.S_arxiv_2405_09134
import Mathlib

open OMA.S_arxiv_2405_09134

namespace RipsReductionAux

open OMA.S_arxiv_2405_09134

theorem small_floor {n : ℕ} (r : ℝ) (hr : 0 ≤ r) (s : Finset (Lattice n)) :
    Small r s ↔ Small (⌊r⌋₊ : ℝ) s := by
  constructor
  · intro h x hx y hy
    exact_mod_cast Nat.le_floor (h x hx y hy)
  · intro h x hx y hy
    exact (h x hx y hy).trans (Nat.floor_le hr)

private def realizationEquiv {n : ℕ} {r t : ℝ}
    (h : ∀ s : Finset (Lattice n), Small r s ↔ Small t s) : Realization n r ≃ Realization n t where
  toFun p := ⟨p.1, by
    obtain ⟨s, hs, hzero, hnonneg, hsum⟩ := p.2
    exact ⟨s, (h s).mp hs, hzero, hnonneg, hsum⟩⟩
  invFun p := ⟨p.1, by
    obtain ⟨s, hs, hzero, hnonneg, hsum⟩ := p.2
    exact ⟨s, (h s).mpr hs, hzero, hnonneg, hsum⟩⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl

theorem realizationEquiv_continuous {n : ℕ} {r t : ℝ}
    (h : ∀ s : Finset (Lattice n), Small r s ↔ Small t s) :
    @Continuous (Realization n r) (Realization n t) (weakTopology n r) (weakTopology n t)
      (realizationEquiv h) := by
  rw [weakTopology, continuous_iSup_dom]
  intro s
  rw [continuous_coinduced_dom]
  let j : {s : Finset (Lattice n) // Small t s} := ⟨s.1, (h s.1).mp s.2⟩
  let f : FaceRealization (r := r) s.1 → FaceRealization (r := t) j.1 :=
    fun p ↦ ⟨realizationEquiv h p.1, p.2⟩
  have hf : Continuous f := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    exact continuous_subtype_val.comp continuous_subtype_val
  have hj : @Continuous (FaceRealization (r := t) j.1) (Realization n t)
      inferInstance (weakTopology n t) Subtype.val := by
    unfold weakTopology
    exact continuous_iSup_rng (i := j) continuous_coinduced_rng
  exact @Continuous.comp _ _ _ _ _ (weakTopology n t) f Subtype.val hj hf

private noncomputable def floorHomeomorph (n : ℕ) (r : ℝ) (hr : 0 ≤ r) :
    @Homeomorph (Realization n r) (Realization n (⌊r⌋₊ : ℝ))
      (weakTopology n r) (weakTopology n (⌊r⌋₊ : ℝ)) := by
  exact @Homeomorph.mk _ _ (weakTopology n r) (weakTopology n (⌊r⌋₊ : ℝ))
    (realizationEquiv (small_floor r hr)) (realizationEquiv_continuous (small_floor r hr))
    (realizationEquiv_continuous (fun s ↦ (small_floor r hr s).symm))

theorem finite_l1_ball {n : ℕ} (x : Lattice n) (N : ℕ) :
    Set.Finite {y : Lattice n | l1Distance x y ≤ N} := by
  have hf : (Set.univ.pi (fun i : Fin n ↦ Set.Icc (x i - (N : ℤ)) (x i + N))).Finite :=
    Set.Finite.pi fun _ ↦ Set.finite_Icc _ _
  apply hf.subset
  intro y hy
  simp only [Set.mem_ofPred_eq, l1Distance] at hy
  simp only [Set.mem_univ_pi, Set.mem_Icc]
  intro i
  have hi : (x i - y i).natAbs ≤ N := by
    apply le_trans (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)) hy
  have hi' : |x i - y i| ≤ (N : ℤ) := by
    have hcast : ((x i - y i).natAbs : ℤ) ≤ N := by exact_mod_cast hi
    simpa using hcast
  have := abs_le.mp hi'
  omega


private noncomputable def simplexSet {n : ℕ} (s : Finset (Lattice n)) : Set (Lattice n → ℝ) :=
  {f | (∀ x ∉ s, f x = 0) ∧ (∀ x ∈ s, 0 ≤ f x) ∧ ∑ x ∈ s, f x = 1}

theorem simplexSet_convex {n : ℕ} (s : Finset (Lattice n)) : Convex ℝ (simplexSet s) := by
  intro x hx y hy a b ha hb hab
  rcases hx with ⟨hx0, hxp, hxs⟩
  rcases hy with ⟨hy0, hyp, hys⟩
  refine ⟨?_, ?_, ?_⟩
  · intro z hz
    simp [hx0 z hz, hy0 z hz]
  · intro z hz
    exact add_nonneg (mul_nonneg ha (hxp z hz)) (mul_nonneg hb (hyp z hz))
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hxs, hys, mul_one, hab]

theorem simplexSet_nonempty {n : ℕ} (s : Finset (Lattice n)) (hs : s.Nonempty) :
    (simplexSet s).Nonempty := by
  classical
  obtain ⟨z, hz⟩ := hs
  refine ⟨fun x ↦ if x = z then 1 else 0, ?_⟩
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    have : x ≠ z := by intro h; subst x; exact hx hz
    simp [this]
  · intro x hx
    change 0 ≤ (if x = z then (1 : ℝ) else 0)
    split_ifs <;> norm_num
  · simp [hz]

private noncomputable def simplexHomeomorph {n : ℕ} {r : ℝ} (s : Finset (Lattice n))
    (hs : Small r s) : FaceRealization (r := r) s ≃ₜ simplexSet s where
  toFun p := ⟨p.val.val, p.property, by
    obtain ⟨t, ht, ht0, htp, hts⟩ := p.val.property
    refine ⟨?_, ?_⟩
    · intro x hx
      by_cases hxt : x ∈ t
      · exact htp x hxt
      · rw [ht0 x hxt]
    · have hs' : ∑ x ∈ s, p.val.val x = ∑ x ∈ s ∪ t, p.val.val x := by
        apply Finset.sum_subset Finset.subset_union_left
        intro x hx hxnot
        exact p.property x hxnot
      have ht' : ∑ x ∈ t, p.val.val x = ∑ x ∈ s ∪ t, p.val.val x := by
        apply Finset.sum_subset Finset.subset_union_right
        intro x hx hxnot
        exact ht0 x hxnot
      exact hs'.trans (ht'.symm.trans hts)⟩
  invFun p := ⟨⟨p.val, ⟨s, hs, p.property⟩⟩, p.property.1⟩
  left_inv p := by cases p; rfl
  right_inv p := by cases p; rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem simplex_contractible {n : ℕ} {r : ℝ} (s : Finset (Lattice n))
    (hs : Small r s) (hne : s.Nonempty) : ContractibleSpace (FaceRealization (r := r) s) := by
  let : ContractibleSpace (simplexSet s) :=
    (simplexSet_convex s).contractibleSpace (simplexSet_nonempty s hne)
  exact (simplexHomeomorph s hs).contractibleSpace


end RipsReductionAux

namespace OMA.R_arxiv_2405_09134_R1

private def lexPositive {n : ℕ} (z : Lattice n) : Prop :=
  ∃ i : Fin n, 0 < z i ∧ ∀ j, i < j → z j = 0

private def upperLinkVertices (n k m : ℕ) (x : Fin n → ℕ) : Set (Lattice n) :=
  {z | lexPositive z ∧ l1Distance 0 z ≤ k ∧
    ∀ i, -(x i : ℤ) ≤ z i ∧ z i ≤ ((m - x i : ℕ) : ℤ)}

private abbrev UpperLink (n k m : ℕ) (x : Fin n → ℕ) :=
  {p : Realization n (k : ℝ) // ∀ z ∉ upperLinkVertices n k m x, p.val z = 0}

private def knownRange (n k : ℕ) : Prop :=
  n ≤ 5 ∨ (n = 6 ∧ 10 ≤ k) ∨ n * n + n - 1 ≤ k

/-- Weak and coordinatewise topology coincide on the locally finite realization. -/
def H1 : Prop :=
  ∀ (n : ℕ) (r : ℝ), weakTopology n r = (inferInstance : TopologicalSpace (Realization n r))

/-- The proved scale ranges of Virk, Gupta–Sarkar–Shukla and Zaremsky. -/
def H2 : Prop :=
  ∀ n k : ℕ, 0 < n → n ≤ k → knownRange n k →
    @ContractibleSpace (Realization n (k : ℝ)) (weakTopology n (k : ℝ))

/-- Contractibility of every translated lexicographic deletion link suffices by box exhaustion. -/
def H3 : Prop :=
  ∀ n k : ℕ, 0 < n → n ≤ k →
    (∀ m : ℕ, ∀ x : Fin n → ℕ, (∀ i, x i ≤ m) → (∃ i, x i < m) →
      ContractibleSpace (UpperLink n k m x)) →
    ContractibleSpace (Realization n (k : ℝ))

/-- The remaining finite list of lexicographic deletion links at each dimension and scale. -/
def H4 : Prop :=
  ∀ n k : ℕ, 6 ≤ n → n ≤ k → k < n * n + n - 1 → (n = 6 → k < 10) →
    ∀ m : ℕ, m ≤ 2 * k → k < n * m → ∀ x : Fin n → ℕ, (∀ i, x i ≤ m) → (∃ i, x i < m) →
      ContractibleSpace (UpperLink n k m x)

theorem abs_coord_le {n k : ℕ} {z : Lattice n} (h : l1Distance 0 z ≤ k)
    (i : Fin n) : (z i).natAbs ≤ k := by
  apply le_trans _ h
  simp only [l1Distance, Pi.zero_apply, zero_sub, Int.natAbs_neg]
  exact Finset.single_le_sum (f := fun i ↦ (z i).natAbs)
    (fun j _ ↦ Nat.zero_le _) (Finset.mem_univ _)

private theorem boxed_iff {k a b : ℕ} {z : ℤ} (hz : z.natAbs ≤ k) :
    (-(a : ℤ) ≤ z ∧ z ≤ (b : ℤ)) ↔
      (-(min k a : ℕ) ≤ z ∧ z ≤ ((min k b : ℕ) : ℤ)) := by
  omega

private theorem same_link_vertices {n k m m' : ℕ} {x y : Fin n → ℕ}
    (hleft : ∀ i, min k (x i) = min k (y i))
    (hright : ∀ i, min k (m - x i) = min k (m' - y i)) :
    upperLinkVertices n k m x = upperLinkVertices n k m' y := by
  ext z
  constructor
  · intro ⟨hl, hd, hb⟩
    refine ⟨hl, hd, fun i ↦ ?_⟩
    have hh := (boxed_iff (abs_coord_le hd i)).mp (hb i)
    rw [hleft i, hright i] at hh
    exact (boxed_iff (abs_coord_le hd i)).mpr hh
  · intro ⟨hl, hd, hb⟩
    refine ⟨hl, hd, fun i ↦ ?_⟩
    have hh := (boxed_iff (abs_coord_le hd i)).mp (hb i)
    rw [← hleft i, ← hright i] at hh
    exact (boxed_iff (abs_coord_le hd i)).mpr hh

/-- Every deletion-link type already occurs in a box of side length at most twice the scale. -/
private theorem short_box {n k m : ℕ} (hk : 0 < k) (x : Fin n → ℕ)
    (hx : ∀ i, x i ≤ m) (hne : ∃ i, x i < m) :
    ∃ (m' : ℕ) (y : Fin n → ℕ), m' ≤ 2 * k ∧ (∀ i, y i ≤ m') ∧
      (∃ i, y i < m') ∧ upperLinkVertices n k m x = upperLinkVertices n k m' y := by
  by_cases hm : m ≤ 2 * k
  · exact ⟨m, x, hm, hx, hne, rfl⟩
  let y (i : Fin n) : ℕ :=
    if x i < k then x i else if m - x i < k then 2 * k - (m - x i) else k
  have hleft (i : Fin n) : min k (x i) = min k (y i) := by
    unfold y
    split_ifs <;> omega
  have hright (i : Fin n) : min k (m - x i) = min k (2 * k - y i) := by
    have hxi := hx i
    unfold y
    split_ifs <;> omega
  refine ⟨2 * k, y, le_rfl, ?_, ?_, same_link_vertices hleft hright⟩
  · intro i
    unfold y
    split_ifs <;> omega
  · obtain ⟨i, hi⟩ := hne
    refine ⟨i, ?_⟩
    unfold y
    split_ifs <;> omega

private theorem upperLink_nonempty {n k m : ℕ} (hk : 0 < k) {x : Fin n → ℕ}
    (hx : ∀ i, x i ≤ m) (hne : ∃ i, x i < m) :
    (upperLinkVertices n k m x).Nonempty := by
  classical
  obtain ⟨i, hi⟩ := hne
  let e (j : Fin n) : ℤ := if j = i then 1 else 0
  refine ⟨e, ⟨i, by simp [e], ?_⟩, ?_, ?_⟩
  · intro j hj
    simp [e, ne_of_gt hj]
  · have hd : l1Distance (0 : Lattice n) e = 1 := by
      simp only [l1Distance, Pi.zero_apply, zero_sub, Int.natAbs_neg]
      rw [Finset.sum_eq_single i]
      · simp [e]
      · intro j _ hj
        simp [e, hj]
      · simp
    omega
  · intro j
    have hj := hx j
    unfold e
    by_cases h : j = i
    · subst j
      omega
    · simp [h]

private theorem upperLink_small {n k m : ℕ} {x : Fin n → ℕ}
    (hx : ∀ i, x i ≤ m) (hkm : n * m ≤ k) :
    ∀ z ∈ upperLinkVertices n k m x, ∀ w ∈ upperLinkVertices n k m x,
      l1Distance z w ≤ k := by
  intro z hz w hw
  have hd (i : Fin n) : (z i - w i).natAbs ≤ m := by
    have hz' := hz.2.2 i
    have hw' := hw.2.2 i
    have hx' := hx i
    omega
  unfold l1Distance
  calc
    (∑ i : Fin n, (z i - w i).natAbs) ≤ ∑ _i : Fin n, m :=
      Finset.sum_le_sum (fun i _ ↦ hd i)
    _ = n * m := by simp
    _ ≤ k := hkm

private theorem upperLink_finite {n k m : ℕ} (x : Fin n → ℕ) :
    (upperLinkVertices n k m x).Finite :=
  (RipsReductionAux.finite_l1_ball (0 : Lattice n) k).subset (fun _ hz ↦ hz.2.1)

/-- When the full box has diameter at most the scale, each nonempty link is one simplex. -/
private theorem short_link_contractible {n k m : ℕ} (hk : 0 < k) (x : Fin n → ℕ)
    (hx : ∀ i, x i ≤ m) (hne : ∃ i, x i < m) (hkm : n * m ≤ k) :
    ContractibleSpace (UpperLink n k m x) := by
  classical
  let f := upperLink_finite (k := k) (m := m) x
  let s := f.toFinset
  have hs : Small (k : ℝ) s := by
    intro z hz w hw
    exact_mod_cast upperLink_small hx hkm _ (f.mem_toFinset.mp hz) _ (f.mem_toFinset.mp hw)
  have hns : s.Nonempty := by
    obtain ⟨z, hz⟩ := upperLink_nonempty hk hx hne
    exact ⟨z, f.mem_toFinset.mpr hz⟩
  have heq : (s : Set (Lattice n)) = upperLinkVertices n k m x := f.coe_toFinset
  unfold UpperLink
  rw [← heq]
  exact RipsReductionAux.simplex_contractible s hs hns

private theorem integer_scale_cases (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4)
    (n k : ℕ) (hn : 0 < n) (hk : n ≤ k) :
    @ContractibleSpace (Realization n (k : ℝ)) (weakTopology n (k : ℝ)) := by
  by_cases h : knownRange n k
  · exact h2 n k hn hk h
  have h6 : 6 ≤ n := by
    by_contra! h5
    exact h (Or.inl (by omega))
  have hs : k < n * n + n - 1 := by
    by_contra! hl
    exact h (Or.inr (Or.inr hl))
  have h10 (he : n = 6) : k < 10 := by
    by_contra! hl
    exact h (Or.inr (Or.inl ⟨he, hl⟩))
  rw [h1 n (k : ℝ)]
  apply h3 n k hn hk
  intro m x hx hne
  obtain ⟨m', y, hm', hy, hne', hvertices⟩ := short_box (hn.trans_le hk) x hx hne
  have hsmall : ContractibleSpace (UpperLink n k m' y) := by
    by_cases hkm : n * m' ≤ k
    · exact short_link_contractible (hn.trans_le hk) y hy hne' hkm
    · exact h4 n k h6 hk hs h10 m' hm' (Nat.lt_of_not_ge hkm) y hy hne'
  unfold UpperLink at hsmall ⊢
  rwa [hvertices]

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_arxiv_2405_09134.main := by
  intro h1 h2 h3 h4 n r hn hr
  have hr0 : 0 ≤ r := (Nat.cast_nonneg n).trans hr
  let e := RipsReductionAux.floorHomeomorph n r hr0
  have he := @Homeomorph.contractibleSpace_iff _ _ (weakTopology n r)
    (weakTopology n (⌊r⌋₊ : ℝ)) e
  exact he.mpr (integer_scale_cases h1 h2 h3 h4 n ⌊r⌋₊ hn (Nat.le_floor hr))

end OMA.R_arxiv_2405_09134_R1
