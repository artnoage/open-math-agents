import OMAStatements.S_oeis_a366141
import Mathlib

/-!
# Proof of OEIS A366141 (`∀ k, T(n, k) / T(n, n - k) → 1`)

For an `n × n` Boolean matrix `r`, `Reach` is reflexive-transitive closure, so flipping or zeroing
the diagonal preserves `Reach` and `SameComp`. Hence matrices whose strongly connected components
are all singletons (`IsSingleton r`) contribute the identical main term `D(n) * n.choose k` to both
`T(n, k)` and `T(n, n - k)`, where `D(n)` is the number of irreflexive labeled DAGs on `Fin n`.

Any admissible (`Ok`) matrix with non-minimal component vertices `U` (`1 ≤ |U| = d ≤ n - 1`) is
uniquely determined by `U`, the component representative map `U → Fin n`, at most `k` chosen
`1`-blocks (for `T(n, k)`) or `0`-blocks (for `T(n, n - k)`), and its condensed DAG `g₀` supported
outside `U`. Turning `U` into an acyclic source prefix injects `dagOnCompl U × 𝒫(extPairs U)` into
`dagSet n` with `|extPairs U| = d(n - d) + d(d - 1)/2 ≥ d · ⌊n / 2⌋`, bounding the non-singleton
contributions in both numerator and denominator by `(k + 1) n^k D(n) / 2^⌊n / 4⌋`.
-/

namespace Gemini1OeisA366141

open OMA.S_oeis_a366141

lemma ncard_univ_filter {α : Type*} [Fintype α] (P : α → Prop) [DecidablePred P] :
    Set.ncard {x : α | P x} = (Finset.univ.filter P).card := by
  have h : {x : α | P x} = ((Finset.univ.filter P : Finset α) : Set α) := by ext x; simp
  rw [h, Set.ncard_coe_finset]

lemma reach_refl {n : ℕ} (r : Fin n → Fin n → Bool) (i : Fin n) : Reach r i i :=
  Relation.ReflTransGen.refl

lemma reach_trans {n : ℕ} {r : Fin n → Fin n → Bool} {i j k : Fin n}
    (h₁ : Reach r i j) (h₂ : Reach r j k) : Reach r i k :=
  Relation.ReflTransGen.trans h₁ h₂

lemma sameComp_refl {n : ℕ} (r : Fin n → Fin n → Bool) (i : Fin n) : SameComp r i i :=
  ⟨reach_refl r i, reach_refl r i⟩

lemma sameComp_symm {n : ℕ} {r : Fin n → Fin n → Bool} {i j : Fin n}
    (h : SameComp r i j) : SameComp r j i :=
  ⟨h.2, h.1⟩

lemma sameComp_trans {n : ℕ} {r : Fin n → Fin n → Bool} {i j k : Fin n}
    (h₁ : SameComp r i j) (h₂ : SameComp r j k) : SameComp r i k :=
  ⟨reach_trans h₁.1 h₂.1, reach_trans h₂.2 h₁.2⟩

lemma reach_mono {n : ℕ} {r₁ r₂ : Fin n → Fin n → Bool}
    (h : ∀ a b, r₁ a b = true → r₂ a b = true) {i j : Fin n} (hr : Reach r₁ i j) :
    Reach r₂ i j := by
  induction hr with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact ih.tail (h _ _ hstep)

lemma reach_imp_offDiag {n : ℕ} {r₁ r₂ : Fin n → Fin n → Bool}
    (h : ∀ a b, a ≠ b → r₁ a b = r₂ a b) {i j : Fin n} (hr : Reach r₁ i j) :
    Reach r₂ i j := by
  induction hr with
  | refl => exact Relation.ReflTransGen.refl
  | @tail b c _ hstep ih =>
    by_cases hbc : b = c
    · subst hbc; exact ih
    · exact ih.tail (by rwa [← h b c hbc])

lemma sameComp_congr_offDiag {n : ℕ} {r₁ r₂ : Fin n → Fin n → Bool}
    (h : ∀ a b, a ≠ b → r₁ a b = r₂ a b) (i j : Fin n) :
    SameComp r₁ i j ↔ SameComp r₂ i j :=
  ⟨fun ⟨h₁, h₂⟩ => ⟨reach_imp_offDiag h h₁, reach_imp_offDiag h h₂⟩,
   fun ⟨h₁, h₂⟩ => ⟨reach_imp_offDiag (fun a b hab => (h a b hab).symm) h₁,
     reach_imp_offDiag (fun a b hab => (h a b hab).symm) h₂⟩⟩

/-- Every strongly connected component of `r` is a singleton. -/
def IsSingleton {n : ℕ} (r : Fin n → Fin n → Bool) : Prop :=
  ∀ i j : Fin n, SameComp r i j → i = j

/-- An irreflexive Boolean relation with only singleton strongly connected components. -/
def IsDAG {n : ℕ} (g : Fin n → Fin n → Bool) : Prop :=
  (∀ i, g i i = false) ∧ IsSingleton g

lemma isSingleton_congr_offDiag {n : ℕ} {r₁ r₂ : Fin n → Fin n → Bool}
    (h : ∀ a b, a ≠ b → r₁ a b = r₂ a b) :
    IsSingleton r₁ ↔ IsSingleton r₂ := by
  simp only [IsSingleton, sameComp_congr_offDiag h]

lemma ok_of_isSingleton {n : ℕ} {r : Fin n → Fin n → Bool} (h : IsSingleton r) : Ok r := by
  intro i j i' j' hi hj
  rw [h i i' hi, h j j' hj]

noncomputable def dagSet (n : ℕ) : Finset (Fin n → Fin n → Bool) := by
  classical
  exact Finset.univ.filter IsDAG

noncomputable def D (n : ℕ) : ℕ := (dagSet n).card

lemma D_pos (n : ℕ) : 0 < D n := by
  classical
  let z : Fin n → Fin n → Bool := fun _ _ => false
  have hz_reach : ∀ i j : Fin n, Reach z i j → i = j := by
    intro i j hr
    induction hr with
    | refl => rfl
    | tail _ hstep _ => simp [z] at hstep
  have hz : z ∈ dagSet n := by
    simp only [dagSet, Finset.mem_filter, Finset.mem_univ, true_and, IsDAG, IsSingleton]
    exact ⟨fun _ => rfl, fun i j hij => hz_reach i j hij.1⟩
  exact Finset.card_pos.mpr ⟨z, hz⟩

noncomputable def singSet (n m : ℕ) : Finset (Fin n → Fin n → Bool) := by
  classical
  exact Finset.univ.filter (fun r => IsSingleton r ∧ numOnes r = m)

noncomputable def nonSingSet (n m : ℕ) : Finset (Fin n → Fin n → Bool) := by
  classical
  exact Finset.univ.filter (fun r => Ok r ∧ ¬ IsSingleton r ∧ numOnes r = m)

lemma T_eq_sing_add_nonSing (n m : ℕ) :
    T n m = (singSet n m).card + (nonSingSet n m).card := by
  classical
  rw [T, ncard_univ_filter]
  have hpart : Finset.univ.filter (fun r : Fin n → Fin n → Bool => Ok r ∧ numOnes r = m) =
      singSet n m ∪ nonSingSet n m := by
    ext r
    simp only [singSet, nonSingSet, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hok, hnum⟩
      by_cases hs : IsSingleton r
      · exact Or.inl ⟨hs, hnum⟩
      · exact Or.inr ⟨hok, hs, hnum⟩
    · rintro (⟨hs, hnum⟩ | ⟨hok, _, hnum⟩)
      · exact ⟨ok_of_isSingleton hs, hnum⟩
      · exact ⟨hok, hnum⟩
  have hdisj : Disjoint (singSet n m) (nonSingSet n m) := by
    rw [Finset.disjoint_left]
    intro r h₁ h₂
    simp only [singSet, nonSingSet, Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
    exact h₂.2.1 h₁.1
  rw [hpart, Finset.card_union_of_disjoint hdisj]

lemma numOnes_of_isSingleton {n : ℕ} {r : Fin n → Fin n → Bool} (hs : IsSingleton r) :
    numOnes r = (Finset.univ.filter (fun i : Fin n => r i i = true)).card := by
  classical
  rw [numOnes, ncard_univ_filter]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_left_iff_imp]
  intro _ j hij
  rw [hs i j hij]

def offDiag {n : ℕ} (r : Fin n → Fin n → Bool) : Fin n → Fin n → Bool :=
  fun i j => if i = j then false else r i j

def mkMat {n : ℕ} (g : Fin n → Fin n → Bool) (S : Finset (Fin n)) : Fin n → Fin n → Bool :=
  fun i j => if i = j then decide (i ∈ S) else g i j

lemma singSet_card (n m : ℕ) : (singSet n m).card = D n * n.choose m := by
  classical
  have hcard_prod : ((dagSet n ×ˢ Finset.powersetCard m (Finset.univ : Finset (Fin n)))).card =
      D n * n.choose m := by
    rw [Finset.card_product, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, D]
  rw [← hcard_prod]
  symm
  refine Finset.card_bij (fun p _ => mkMat p.1 p.2) ?_ ?_ ?_
  · rintro ⟨g, S⟩ hp
    simp only [Finset.mem_product, dagSet, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_powersetCard] at hp
    have hsing : IsSingleton (mkMat g S) :=
      (isSingleton_congr_offDiag (fun a b hab => by simp [mkMat, hab])).mpr hp.1.2
    simp only [singSet, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨hsing, ?_⟩
    rw [numOnes_of_isSingleton hsing]
    have hS : Finset.univ.filter (fun i : Fin n => mkMat g S i i = true) = S := by
      ext i; simp [mkMat]
    rw [hS, hp.2.2]
  · rintro ⟨g₁, S₁⟩ hp₁ ⟨g₂, S₂⟩ hp₂ heq
    simp only [Finset.mem_product, dagSet, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
    have hS : S₁ = S₂ := by
      ext i
      have hi := congr_fun (congr_fun heq i) i
      simpa [mkMat] using hi
    have hg : g₁ = g₂ := by
      ext i j
      by_cases hij : i = j
      · subst hij; rw [hp₁.1.1 i, hp₂.1.1 i]
      · have hij_eq := congr_fun (congr_fun heq i) j
        simpa [mkMat, hij] using hij_eq
    exact Prod.ext hg hS
  · intro r hr
    simp only [singSet, Finset.mem_filter, Finset.mem_univ, true_and] at hr
    refine ⟨(offDiag r, Finset.univ.filter (fun i : Fin n => r i i = true)), ?_, ?_⟩
    · simp only [Finset.mem_product, dagSet, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_powersetCard, Finset.subset_univ, IsDAG]
      refine ⟨⟨fun i => by simp [offDiag], ?_⟩, ?_⟩
      · exact (isSingleton_congr_offDiag (fun a b hab => by simp [offDiag, hab])).mpr hr.1
      · rw [← numOnes_of_isSingleton hr.1, hr.2]
    · ext i j
      by_cases hij : i = j
      · subst hij; simp [mkMat]
      · simp [mkMat, offDiag, hij]

/-- Irreflexive DAGs on `Fin n` with no edges incident to `U`. -/
noncomputable def dagOnCompl {n : ℕ} (U : Finset (Fin n)) : Finset (Fin n → Fin n → Bool) := by
  classical
  exact (dagSet n).filter (fun g => ∀ i j, (i ∈ U ∨ j ∈ U) → g i j = false)

/-- Allowed source-extension pairs `(u, v)` with `u ∈ U` and either `v ∉ U` or `u < v`. -/
def extPairs {n : ℕ} (U : Finset (Fin n)) : Finset (Fin n × Fin n) :=
  Finset.univ.filter (fun p : Fin n × Fin n => p.1 ∈ U ∧ (p.2 ∉ U ∨ p.1 < p.2))

lemma extPairs_card_ge {n : ℕ} (U : Finset (Fin n)) (hn : 1 ≤ n) (hU : U.card ≤ n - 1) :
    U.card * (n / 2) ≤ (extPairs U).card := by
  let E₁ : Finset (Fin n × Fin n) := U ×ˢ (Finset.univ \ U)
  let E₂ : Finset (Fin n × Fin n) := (U ×ˢ U).filter (fun p => p.1 < p.2)
  let E₃ : Finset (Fin n × Fin n) := (U ×ˢ U).filter (fun p => p.2 < p.1)
  let Ed : Finset (Fin n × Fin n) := (U ×ˢ U).filter (fun p => p.1 = p.2)
  have hpart_ext : extPairs U = E₁ ∪ E₂ := by
    ext ⟨a, b⟩
    simp only [extPairs, E₁, E₂, Finset.mem_union, Finset.mem_filter, Finset.mem_product,
      Finset.mem_sdiff, Finset.mem_univ, true_and]
    by_cases hbU : b ∈ U <;> simp [hbU]
  have hdisj_ext : Disjoint E₁ E₂ := by
    rw [Finset.disjoint_left]
    rintro ⟨a, b⟩ h₁ h₂
    simp only [E₁, E₂, Finset.mem_filter, Finset.mem_product, Finset.mem_sdiff] at h₁ h₂
    exact h₁.2.2 h₂.1.2
  have hE₁_card : E₁.card = U.card * (n - U.card) := by
    rw [Finset.card_product]
    have hsdiff := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin n)) U
    have hinter : (Finset.univ ∩ U).card = U.card := by simp
    have huniv : (Finset.univ : Finset (Fin n)).card = n := Fintype.card_fin n
    have : (Finset.univ \ U).card = n - U.card := by omega
    rw [this]
  have hE₂_eq_E₃ : E₂.card = E₃.card := by
    refine Finset.card_bij (fun p _ => p.swap) ?_ ?_ ?_
    · rintro ⟨a, b⟩ hp
      simp only [E₂, E₃, Finset.mem_filter, Finset.mem_product, Prod.swap] at hp ⊢
      exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
    · rintro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ heq
      exact Prod.ext (Prod.mk.inj heq).2 (Prod.mk.inj heq).1
    · rintro ⟨a, b⟩ hp
      refine ⟨(b, a), ?_, by simp [Prod.swap]⟩
      simp only [E₂, E₃, Finset.mem_filter, Finset.mem_product] at hp ⊢
      exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
  have hEd_card : Ed.card = U.card := by
    have heq : Ed = U.image (fun u => (u, u)) := by
      ext ⟨a, b⟩
      simp only [Ed, Finset.mem_filter, Finset.mem_product, Finset.mem_image]
      constructor
      · rintro ⟨⟨ha, _⟩, rfl⟩; exact ⟨a, ha, rfl⟩
      · rintro ⟨u, hu, heq⟩; cases heq; exact ⟨⟨hu, hu⟩, rfl⟩
    rw [heq, Finset.card_image_of_injective _ (fun x y h => (Prod.mk.inj h).1)]
  have hU2_part : U ×ˢ U = Ed ∪ (E₂ ∪ E₃) := by
    ext ⟨a, b⟩
    simp only [Ed, E₂, E₃, Finset.mem_union, Finset.mem_filter, Finset.mem_product]
    constructor
    · intro hab
      rcases lt_trichotomy a b with hlt | heq | hgt
      · exact Or.inr (Or.inl ⟨hab, hlt⟩)
      · exact Or.inl ⟨hab, heq⟩
      · exact Or.inr (Or.inr ⟨hab, hgt⟩)
    · rintro (⟨hab, _⟩ | ⟨hab, _⟩ | ⟨hab, _⟩) <;> exact hab
  have hd₁ : Disjoint E₂ E₃ := by
    rw [Finset.disjoint_left]
    rintro ⟨a, b⟩ h₂ h₃
    simp only [E₂, E₃, Finset.mem_filter] at h₂ h₃
    exact lt_asymm h₂.2 h₃.2
  have hd₂ : Disjoint Ed (E₂ ∪ E₃) := by
    rw [Finset.disjoint_left]
    rintro ⟨a, b⟩ hd h23
    simp only [Ed, E₂, E₃, Finset.mem_union, Finset.mem_filter] at hd h23
    rcases h23 with h₂ | h₃
    · exact ne_of_lt h₂.2 hd.2
    · exact ne_of_gt h₃.2 hd.2
  have hsq : U.card * U.card = U.card + 2 * E₂.card := by
    have hcard := congr_arg Finset.card hU2_part
    rw [Finset.card_product, Finset.card_union_of_disjoint hd₂,
      Finset.card_union_of_disjoint hd₁, hEd_card, ← hE₂_eq_E₃] at hcard
    omega
  have hext_card : (extPairs U).card = E₁.card + E₂.card := by
    rw [hpart_ext, Finset.card_union_of_disjoint hdisj_ext]
  have h2half : 2 * (n / 2) ≤ n := Nat.mul_div_le n 2
  have hsub : U.card + (n - U.card) = n := by omega
  have hle1 : U.card + 1 ≤ n := by omega
  have h2le : 2 * (U.card * (n / 2)) ≤ 2 * (extPairs U).card := by
    nlinarith
  omega

def extDAG {n : ℕ} (g₀ : Fin n → Fin n → Bool) (E : Finset (Fin n × Fin n)) :
    Fin n → Fin n → Bool :=
  fun i j => g₀ i j || decide ((i, j) ∈ E)

lemma dagOnCompl_card_mul_le {n : ℕ} (U : Finset (Fin n)) (hn : 1 ≤ n) (hU : U.card ≤ n - 1) :
    (dagOnCompl U).card * 2 ^ (U.card * (n / 2)) ≤ D n := by
  classical
  have hpow : 2 ^ (U.card * (n / 2)) ≤ ((extPairs U).powerset).card := by
    rw [Finset.card_powerset]
    exact Nat.pow_le_pow_right (by omega) (extPairs_card_ge U hn hU)
  calc (dagOnCompl U).card * 2 ^ (U.card * (n / 2))
      ≤ (dagOnCompl U).card * ((extPairs U).powerset).card := Nat.mul_le_mul_left _ hpow
    _ = (dagOnCompl U ×ˢ (extPairs U).powerset).card := (Finset.card_product _ _).symm
    _ ≤ D n := ?_
  rw [D]
  refine Finset.card_le_card_of_injOn (fun p => extDAG p.1 p.2) ?_ ?_
  · rintro ⟨g₀, E⟩ hp
    have hp_prod := Finset.mem_product.mp hp
    have hg₀_filt := Finset.mem_filter.mp hp_prod.1
    have hg₀_dag : IsDAG g₀ := (Finset.mem_filter.mp hg₀_filt.1).2
    have hg₀_diag := hg₀_dag.1
    have hg₀_sing := hg₀_dag.2
    have hg₀_U : ∀ i j, i ∈ U ∨ j ∈ U → g₀ i j = false := hg₀_filt.2
    have hE_sub : E ⊆ extPairs U := Finset.mem_powerset.mp hp_prod.2
    have hmemU_of_E : ∀ {a b}, (a, b) ∈ E → a ∈ U ∧ (b ∉ U ∨ a < b) := by
      intro a b hab
      have := hE_sub hab
      simpa [extPairs] using this
    let g := extDAG g₀ E
    have hg_diag : ∀ i, g i i = false := by
      intro i
      have hni : (i, i) ∉ E := by
        intro hii
        rcases (hmemU_of_E hii).2 with hiU | hlt
        · exact hiU (hmemU_of_E hii).1
        · exact lt_irrefl i hlt
      simp [g, extDAG, hg₀_diag i, hni]
    have claimA : ∀ {a b : Fin n}, Reach g a b → a ∉ U → b ∉ U ∧ Reach g₀ a b := by
      intro a b hr
      induction hr with
      | refl => intro ha; exact ⟨ha, Relation.ReflTransGen.refl⟩
      | @tail b c _ hstep ih =>
        intro ha
        obtain ⟨hbU, hr₀⟩ := ih ha
        have hnotE : (b, c) ∉ E := fun hbc => hbU (hmemU_of_E hbc).1
        have hg₀_bc : g₀ b c = true := by simpa [g, extDAG, hnotE] using hstep
        have hcU : c ∉ U := fun hc => by rw [hg₀_U b c (Or.inr hc)] at hg₀_bc; cases hg₀_bc
        exact ⟨hcU, hr₀.tail hg₀_bc⟩
    have claimC : ∀ {a b : Fin n}, Reach g a b → b ∈ U → a ∈ U ∧ a ≤ b := by
      intro a b hr
      induction hr with
      | refl => intro hb; exact ⟨hb, le_refl a⟩
      | @tail b c _ hstep ih =>
        intro hcU
        have hbU : b ∈ U := by
          by_contra hb_not
          have hnotE : (b, c) ∉ E := fun hbc => hb_not (hmemU_of_E hbc).1
          have hg₀_bc : g₀ b c = true := by simpa [g, extDAG, hnotE] using hstep
          rw [hg₀_U b c (Or.inr hcU)] at hg₀_bc
          cases hg₀_bc
        have hg₀_bc : g₀ b c = false := hg₀_U b c (Or.inl hbU)
        have hbcE : (b, c) ∈ E := by simpa [g, extDAG, hg₀_bc] using hstep
        have hlt : b < c := by
          rcases (hmemU_of_E hbcE).2 with hc_not | hlt
          · exact absurd hcU hc_not
          · exact hlt
        obtain ⟨haU, hab⟩ := ih hbU
        exact ⟨haU, hab.trans hlt.le⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg_diag, fun i j ⟨h₁, h₂⟩ => ?_⟩
    by_cases hi : i ∈ U
    · obtain ⟨hj, hji⟩ := claimC h₂ hi
      obtain ⟨_, hij⟩ := claimC h₁ hj
      exact le_antisymm hij hji
    · obtain ⟨hj, h₁₀⟩ := claimA h₁ hi
      obtain ⟨_, h₂₀⟩ := claimA h₂ hj
      exact hg₀_sing i j ⟨h₁₀, h₂₀⟩
  · rintro ⟨g₁, E₁⟩ hp₁ ⟨g₂, E₂⟩ hp₂ heq
    have hp₁' := Finset.mem_product.mp (Finset.mem_coe.mp hp₁)
    have hp₂' := Finset.mem_product.mp (Finset.mem_coe.mp hp₂)
    have hg₁_U := (Finset.mem_filter.mp hp₁'.1).2
    have hg₂_U := (Finset.mem_filter.mp hp₂'.1).2
    have hE₁_sub := Finset.mem_powerset.mp hp₁'.2
    have hE₂_sub := Finset.mem_powerset.mp hp₂'.2
    have hE : E₁ = E₂ := by
      ext ⟨a, b⟩
      by_cases hab : (a, b) ∈ extPairs U
      · have haU : a ∈ U := (Finset.mem_filter.mp hab).2.1
        have h₁ : g₁ a b = false := hg₁_U a b (Or.inl haU)
        have h₂ : g₂ a b = false := hg₂_U a b (Or.inl haU)
        have hij := congr_fun (congr_fun heq a) b
        simpa [extDAG, h₁, h₂] using hij
      · constructor <;> intro hm <;>
          exact absurd (by first | exact hE₁_sub hm | exact hE₂_sub hm) hab
    subst hE
    refine Prod.ext ?_ rfl
    ext a b
    by_cases habE : (a, b) ∈ E₁
    · have haU : a ∈ U := (Finset.mem_filter.mp (hE₁_sub habE)).2.1
      rw [hg₁_U a b (Or.inl haU), hg₂_U a b (Or.inl haU)]
    · have hij := congr_fun (congr_fun heq a) b
      simpa [extDAG, habE] using hij

/-- Minimal vertex in its strongly connected component. -/
def minRep {n : ℕ} (r : Fin n → Fin n → Bool) (i : Fin n) : Prop :=
  ∀ j : Fin n, SameComp r i j → i ≤ j

noncomputable def U_of {n : ℕ} (r : Fin n → Fin n → Bool) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun i => ¬ minRep r i)

noncomputable def rep {n : ℕ} (r : Fin n → Fin n → Bool) (i : Fin n) : Fin n := by
  classical
  exact (Finset.univ.filter (SameComp r i)).min'
    ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, sameComp_refl r i⟩⟩

lemma sameComp_rep {n : ℕ} (r : Fin n → Fin n → Bool) (i : Fin n) :
    SameComp r i (rep r i) := by
  classical
  have hm := Finset.min'_mem (Finset.univ.filter (SameComp r i))
    ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, sameComp_refl r i⟩⟩
  exact (Finset.mem_filter.mp hm).2

lemma minRep_rep {n : ℕ} (r : Fin n → Fin n → Bool) (i : Fin n) :
    minRep r (rep r i) := by
  classical
  intro j hij
  have hij' : SameComp r i j := sameComp_trans (sameComp_rep r i) hij
  exact Finset.min'_le _ j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hij'⟩)

lemma rep_not_mem_U_of {n : ℕ} (r : Fin n → Fin n → Bool) (i : Fin n) :
    rep r i ∉ U_of r := by
  classical
  simp only [U_of, Finset.mem_filter, Finset.mem_univ, true_and, not_not]
  exact minRep_rep r i

lemma rep_eq_self_of_not_mem {n : ℕ} (r : Fin n → Fin n → Bool) {i : Fin n}
    (hi : i ∉ U_of r) : rep r i = i := by
  classical
  simp only [U_of, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
  apply le_antisymm
  · exact Finset.min'_le _ i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, sameComp_refl r i⟩)
  · exact hi (rep r i) (sameComp_rep r i)

lemma U_of_card_bounds {n : ℕ} {m : ℕ} {r : Fin n → Fin n → Bool}
    (hn : 1 ≤ n) (hr : r ∈ nonSingSet n m) :
    1 ≤ (U_of r).card ∧ (U_of r).card ≤ n - 1 := by
  classical
  simp only [nonSingSet, Finset.mem_filter, Finset.mem_univ, true_and] at hr
  obtain ⟨_, hnsing, _⟩ := hr
  constructor
  · apply Finset.card_pos.mpr
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    apply hnsing
    intro i j hij
    have hi : i ∉ U_of r := by rw [hemp]; simp
    have hj : j ∉ U_of r := by rw [hemp]; simp
    simp only [U_of, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi hj
    exact le_antisymm (hi j hij) (hj i (sameComp_symm hij))
  · let i₀ : Fin n := ⟨0, by omega⟩
    have hnot : rep r i₀ ∉ U_of r := rep_not_mem_U_of r i₀
    have hsub : U_of r ⊆ Finset.univ.erase (rep r i₀) := by
      intro x hx
      exact Finset.mem_erase.mpr ⟨fun heq => hnot (heq ▸ hx), Finset.mem_univ x⟩
    calc (U_of r).card ≤ (Finset.univ.erase (rep r i₀)).card := Finset.card_le_card hsub
      _ = n - 1 := by rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]

noncomputable def g₀_of {n : ℕ} (r : Fin n → Fin n → Bool) : Fin n → Fin n → Bool :=
  fun i j => if i ≠ j ∧ i ∉ U_of r ∧ j ∉ U_of r then r i j else false

lemma g₀_of_mem_dagOnCompl {n : ℕ} (r : Fin n → Fin n → Bool) :
    g₀_of r ∈ dagOnCompl (U_of r) := by
  classical
  simp only [dagOnCompl, dagSet, Finset.mem_filter, Finset.mem_univ, true_and, IsDAG, IsSingleton]
  refine ⟨⟨fun i => by simp [g₀_of], ?_⟩, ?_⟩
  · intro i j ⟨h₁, h₂⟩
    by_contra hij
    have h_imp_r : ∀ a b, g₀_of r a b = true → r a b = true := by
      intro a b hab
      by_cases hc : a ≠ b ∧ a ∉ U_of r ∧ b ∉ U_of r
      · simpa [g₀_of, hc] using hab
      · simp [g₀_of, hc] at hab
    have hsc_r : SameComp r i j := ⟨reach_mono h_imp_r h₁, reach_mono h_imp_r h₂⟩
    have out_not_U : ∀ {a b}, Reach (g₀_of r) a b → a ≠ b → a ∉ U_of r := by
      intro a b hr hab
      induction hr with
      | refl => exact absurd rfl hab
      | @tail b c hab_r hstep ih =>
        by_cases hab' : a = b
        · subst hab'
          by_cases hc : a ≠ c ∧ a ∉ U_of r ∧ c ∉ U_of r
          · exact hc.2.1
          · simp [g₀_of, hc] at hstep
        · exact ih hab'
    have hi : i ∉ U_of r := out_not_U h₁ hij
    have hj : j ∉ U_of r := out_not_U h₂ (Ne.symm hij)
    simp only [U_of, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi hj
    exact hij (le_antisymm (hi j hsc_r) (hj i (sameComp_symm hsc_r)))
  · intro i j hU
    rcases hU with hi | hj
    · simp [g₀_of, hi]
    · simp [g₀_of, hj]

noncomputable def onesRep {n : ℕ} (r : Fin n → Fin n → Bool) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun i => r i i = true ∧ minRep r i)

noncomputable def zerosRep {n : ℕ} (r : Fin n → Fin n → Bool) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun i => r i i = false ∧ minRep r i)

lemma onesRep_card {n : ℕ} (r : Fin n → Fin n → Bool) : (onesRep r).card = numOnes r := by
  classical
  rw [numOnes, ncard_univ_filter]
  congr 1
  ext i
  constructor <;> intro hi
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, (Finset.mem_filter.mp hi).2⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, (Finset.mem_filter.mp hi).2⟩

lemma onesRep_add_zerosRep_card {n : ℕ} (r : Fin n → Fin n → Bool) :
    (onesRep r).card + (zerosRep r).card = n - (U_of r).card := by
  classical
  have hpart : Finset.univ \ U_of r = onesRep r ∪ zerosRep r := by
    ext i
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, U_of, onesRep, zerosRep,
      Finset.mem_union, Finset.mem_filter, not_not]
    cases r i i <;> simp
  have hdisj : Disjoint (onesRep r) (zerosRep r) := by
    rw [Finset.disjoint_left]
    intro i h₁ h₂
    simp only [onesRep, zerosRep, Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
    rw [h₁.1] at h₂; exact Bool.noConfusion h₂.1
  have hsdiff := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin n)) (U_of r)
  have hinter : (Finset.univ ∩ U_of r).card = (U_of r).card := by simp
  have huniv : (Finset.univ : Finset (Fin n)).card = n := Fintype.card_fin n
  have hcard := congr_arg Finset.card hpart
  rw [Finset.card_union_of_disjoint hdisj] at hcard
  omega

def powersetLe (k n : ℕ) : Finset (Finset (Fin n)) :=
  Finset.univ.powerset.filter (fun Z => Z.card ≤ k)

lemma entry_eq_of_ok {n : ℕ} {r : Fin n → Fin n → Bool} (hok : Ok r) (i j : Fin n) :
    r i j = if rep r i = rep r j then decide (rep r i ∈ onesRep r)
            else g₀_of r (rep r i) (rep r j) := by
  have hrep : r i j = r (rep r i) (rep r j) := hok i j (rep r i) (rep r j) (sameComp_rep r i) (sameComp_rep r j)
  rw [hrep]
  by_cases heq : rep r i = rep r j
  · rw [if_pos heq, ← heq]
    have hmem : rep r i ∈ onesRep r ↔ r (rep r i) (rep r i) = true := by
      simp [onesRep, minRep_rep r i]
    cases hval : r (rep r i) (rep r i) <;> simp [hmem, hval]
  · rw [if_neg heq]
    have h₁ : rep r i ∉ U_of r := rep_not_mem_U_of r i
    have h₂ : rep r j ∉ U_of r := rep_not_mem_U_of r j
    simp [g₀_of, heq, h₁, h₂]

lemma entry_eq_of_ok_zeros {n : ℕ} {r : Fin n → Fin n → Bool} (hok : Ok r) (i j : Fin n) :
    r i j = if rep r i = rep r j then !decide (rep r i ∈ zerosRep r)
            else g₀_of r (rep r i) (rep r j) := by
  have hrep : r i j = r (rep r i) (rep r j) := hok i j (rep r i) (rep r j) (sameComp_rep r i) (sameComp_rep r j)
  rw [hrep]
  by_cases heq : rep r i = rep r j
  · rw [if_pos heq, ← heq]
    have hmem : rep r i ∈ zerosRep r ↔ r (rep r i) (rep r i) = false := by
      simp [zerosRep, minRep_rep r i]
    cases hval : r (rep r i) (rep r i) <;> simp [hmem, hval]
  · rw [if_neg heq]
    have h₁ : rep r i ∉ U_of r := rep_not_mem_U_of r i
    have h₂ : rep r j ∉ U_of r := rep_not_mem_U_of r j
    simp [g₀_of, heq, h₁, h₂]

lemma slice_card_le_one {n k : ℕ} (U : Finset (Fin n)) :
    ((nonSingSet n k).filter (fun r => U_of r = U)).card ≤
      n ^ U.card * (powersetLe k n).card * (dagOnCompl U).card := by
  classical
  let Tgt : Finset ((U → Fin n) × Finset (Fin n) × (Fin n → Fin n → Bool)) :=
    Finset.univ ×ˢ (powersetLe k n ×ˢ dagOnCompl U)
  have hTgt_card : Tgt.card = n ^ U.card * (powersetLe k n).card * (dagOnCompl U).card := by
    rw [Finset.card_product, Finset.card_product, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_coe, mul_assoc]
  rw [← hTgt_card]
  refine Finset.card_le_card_of_injOn
    (fun r => (fun u : U => rep r u.1, onesRep r, g₀_of r)) ?_ ?_
  · intro r hr
    obtain ⟨hr_ns, hU_eq⟩ := Finset.mem_filter.mp hr
    obtain ⟨_, _, hnum⟩ := (Finset.mem_filter.mp hr_ns).2
    refine Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_product.mpr ⟨?_, ?_⟩⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),
        by rw [onesRep_card, hnum]⟩
    · rw [← hU_eq]; exact g₀_of_mem_dagOnCompl r
  · intro r₁ hr₁ r₂ hr₂ heq
    obtain ⟨hr₁_ns, hU₁⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hr₁)
    obtain ⟨hr₂_ns, hU₂⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hr₂)
    have hok₁ : Ok r₁ := (Finset.mem_filter.mp hr₁_ns).2.1
    have hok₂ : Ok r₂ := (Finset.mem_filter.mp hr₂_ns).2.1
    have hφ : (fun u : U => rep r₁ u.1) = (fun u : U => rep r₂ u.1) := (Prod.mk.inj heq).1
    have hZ : onesRep r₁ = onesRep r₂ := (Prod.mk.inj (Prod.mk.inj heq).2).1
    have hg : g₀_of r₁ = g₀_of r₂ := (Prod.mk.inj (Prod.mk.inj heq).2).2
    have hrep_eq : ∀ i : Fin n, rep r₁ i = rep r₂ i := by
      intro i
      by_cases hi : i ∈ U
      · exact congr_fun hφ ⟨i, hi⟩
      · rw [rep_eq_self_of_not_mem r₁ (hU₁.symm ▸ hi),
            rep_eq_self_of_not_mem r₂ (hU₂.symm ▸ hi)]
    ext i j
    rw [entry_eq_of_ok hok₁ i j, entry_eq_of_ok hok₂ i j, hrep_eq i, hrep_eq j, hZ, hg]

lemma slice_card_le_two {n k : ℕ} (hk : k ≤ n) (U : Finset (Fin n)) :
    ((nonSingSet n (n - k)).filter (fun r => U_of r = U)).card ≤
      n ^ U.card * (powersetLe k n).card * (dagOnCompl U).card := by
  classical
  let Tgt : Finset ((U → Fin n) × Finset (Fin n) × (Fin n → Fin n → Bool)) :=
    Finset.univ ×ˢ (powersetLe k n ×ˢ dagOnCompl U)
  have hTgt_card : Tgt.card = n ^ U.card * (powersetLe k n).card * (dagOnCompl U).card := by
    rw [Finset.card_product, Finset.card_product, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_coe, mul_assoc]
  rw [← hTgt_card]
  refine Finset.card_le_card_of_injOn
    (fun r => (fun u : U => rep r u.1, zerosRep r, g₀_of r)) ?_ ?_
  · intro r hr
    obtain ⟨hr_ns, hU_eq⟩ := Finset.mem_filter.mp hr
    obtain ⟨_, _, hnum⟩ := (Finset.mem_filter.mp hr_ns).2
    have hsum := onesRep_add_zerosRep_card r
    rw [onesRep_card, hnum, hU_eq] at hsum
    have hzca : (zerosRep r).card ≤ k := by omega
    refine Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_product.mpr ⟨?_, ?_⟩⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), hzca⟩
    · rw [← hU_eq]; exact g₀_of_mem_dagOnCompl r
  · intro r₁ hr₁ r₂ hr₂ heq
    obtain ⟨hr₁_ns, hU₁⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hr₁)
    obtain ⟨hr₂_ns, hU₂⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hr₂)
    have hok₁ : Ok r₁ := (Finset.mem_filter.mp hr₁_ns).2.1
    have hok₂ : Ok r₂ := (Finset.mem_filter.mp hr₂_ns).2.1
    have hφ : (fun u : U => rep r₁ u.1) = (fun u : U => rep r₂ u.1) := (Prod.mk.inj heq).1
    have hZ : zerosRep r₁ = zerosRep r₂ := (Prod.mk.inj (Prod.mk.inj heq).2).1
    have hg : g₀_of r₁ = g₀_of r₂ := (Prod.mk.inj (Prod.mk.inj heq).2).2
    have hrep_eq : ∀ i : Fin n, rep r₁ i = rep r₂ i := by
      intro i
      by_cases hi : i ∈ U
      · exact congr_fun hφ ⟨i, hi⟩
      · rw [rep_eq_self_of_not_mem r₁ (hU₁.symm ▸ hi),
            rep_eq_self_of_not_mem r₂ (hU₂.symm ▸ hi)]
    ext i j
    rw [entry_eq_of_ok_zeros hok₁ i j, entry_eq_of_ok_zeros hok₂ i j,
        hrep_eq i, hrep_eq j, hZ, hg]

lemma descFactorial_le_pow (n : ℕ) : ∀ d : ℕ, n.descFactorial d ≤ n ^ d
  | 0 => by simp
  | d + 1 => by
    rw [Nat.descFactorial_succ, pow_succ']
    exact Nat.mul_le_mul (Nat.sub_le n d) (descFactorial_le_pow n d)

lemma choose_le_pow (n d : ℕ) : n.choose d ≤ n ^ d := by
  have hpos : 0 < d.factorial := Nat.factorial_pos d
  calc n.choose d ≤ d.factorial * n.choose d := Nat.le_mul_of_pos_left _ hpos
    _ = n.descFactorial d := (Nat.descFactorial_eq_factorial_mul_choose n d).symm
    _ ≤ n ^ d := descFactorial_le_pow n d

lemma powersetLe_card_le (k n : ℕ) (hn : 1 ≤ n) :
    (powersetLe k n).card ≤ (k + 1) * n ^ k := by
  have hcov : powersetLe k n ⊆
      (Finset.range (k + 1)).biUnion (fun j => Finset.powersetCard j (Finset.univ : Finset (Fin n))) := by
    intro Z hZ
    simp only [powersetLe, Finset.mem_filter, Finset.mem_powerset, Finset.mem_biUnion,
      Finset.mem_range, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hZ ⊢
    exact ⟨Z.card, by omega, rfl⟩
  calc (powersetLe k n).card
      ≤ ((Finset.range (k + 1)).biUnion
          (fun j => Finset.powersetCard j (Finset.univ : Finset (Fin n)))).card :=
        Finset.card_le_card hcov
    _ ≤ ∑ j ∈ Finset.range (k + 1),
          (Finset.powersetCard j (Finset.univ : Finset (Fin n))).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _j ∈ Finset.range (k + 1), n ^ k := by
        refine Finset.sum_le_sum fun j hj => ?_
        rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
        calc n.choose j ≤ n ^ j := choose_le_pow n j
          _ ≤ n ^ k := Nat.pow_le_pow_right hn (by simp at hj; omega)
    _ = (k + 1) * n ^ k := by simp

lemma cube_le_two_pow : ∀ q : ℕ, 20 ≤ q → (4 * q + 3) ^ 3 ≤ 2 ^ q := by
  intro q hq
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hq
  induction t with
  | zero => decide
  | succ t ih =>
    have hstep : (4 * (20 + (t + 1)) + 3) ^ 3 ≤ 2 * (4 * (20 + t) + 3) ^ 3 := by
      set a := 4 * (20 + t) + 3
      have ha : 83 ≤ a := by omega
      have heq : 4 * (20 + (t + 1)) + 3 = a + 4 := by omega
      rw [heq]
      nlinarith [sq_nonneg a]
    calc (4 * (20 + (t + 1)) + 3) ^ 3
        ≤ 2 * (4 * (20 + t) + 3) ^ 3 := hstep
      _ ≤ 2 * 2 ^ (20 + t) := Nat.mul_le_mul_left 2 (ih (by omega))
      _ = 2 ^ (20 + (t + 1)) := by ring

lemma exp_dom_step {n d : ℕ} (hn : 80 ≤ n) (hd : 1 ≤ d) :
    2 ^ (n / 4) * n * n ^ (2 * d) ≤ 2 ^ (d * (n / 2)) := by
  let q := n / 4
  have hq : 20 ≤ q := by omega
  have hn_le : n ≤ 4 * q + 3 := by omega
  have hcube : n ^ 3 ≤ 2 ^ q :=
    le_trans (Nat.pow_le_pow_left hn_le 3) (cube_le_two_pow q hq)
  have hnd : n * n ^ (2 * d) ≤ (n ^ 3) ^ d := by
    calc n * n ^ (2 * d)
        = n ^ 1 * n ^ (2 * d) := by simp
      _ = n ^ (2 * d + 1) := by rw [← pow_add]; ring_nf
      _ ≤ n ^ (3 * d) := Nat.pow_le_pow_right (by omega) (by omega)
      _ = (n ^ 3) ^ d := pow_mul n 3 d
  have hpow_q : (n ^ 3) ^ d ≤ 2 ^ (d * q) := by
    calc (n ^ 3) ^ d ≤ (2 ^ q) ^ d := Nat.pow_le_pow_left hcube d
      _ = 2 ^ (d * q) := by rw [← pow_mul, mul_comm]
  have hexp : q + d * q ≤ d * (n / 2) := by
    have h2q : 2 * q ≤ n / 2 := by omega
    nlinarith
  calc 2 ^ q * n * n ^ (2 * d)
      = 2 ^ q * (n * n ^ (2 * d)) := by ring
    _ ≤ 2 ^ q * 2 ^ (d * q) := Nat.mul_le_mul_left _ (le_trans hnd hpow_q)
    _ = 2 ^ (q + d * q) := (pow_add 2 q (d * q)).symm
    _ ≤ 2 ^ (d * (n / 2)) := Nat.pow_le_pow_right (by omega) hexp

lemma nonSingSet_bound_from_slices {n k m : ℕ} (hn : 80 ≤ n)
    (hslice : ∀ U : Finset (Fin n),
      ((nonSingSet n m).filter (fun r => U_of r = U)).card ≤
        n ^ U.card * (powersetLe k n).card * (dagOnCompl U).card) :
    2 ^ (n / 4) * (nonSingSet n m).card ≤ (k + 1) * n ^ k * D n := by
  classical
  have hn1 : 1 ≤ n := by omega
  let Pk := (powersetLe k n).card
  have hPk : Pk ≤ (k + 1) * n ^ k := powersetLe_card_le k n hn1
  have hper_d : ∀ d ∈ Finset.Icc 1 (n - 1),
      2 ^ (n / 4) * n *
        ((nonSingSet n m).filter (fun r => (U_of r).card = d)).card ≤ Pk * D n := by
    intro d hd
    simp only [Finset.mem_Icc] at hd
    have hpart_d : (nonSingSet n m).filter (fun r => (U_of r).card = d) =
        (Finset.powersetCard d (Finset.univ : Finset (Fin n))).biUnion
          (fun U => (nonSingSet n m).filter (fun r => U_of r = U)) := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_powersetCard,
        Finset.subset_univ, true_and]
      constructor
      · rintro ⟨hr, hcard⟩; exact ⟨U_of r, hcard, hr, rfl⟩
      · rintro ⟨U, hcard, hr, hU⟩; exact ⟨hr, hU ▸ hcard⟩
    have hper_U : ∀ U ∈ Finset.powersetCard d (Finset.univ : Finset (Fin n)),
        ((nonSingSet n m).filter (fun r => U_of r = U)).card * 2 ^ (d * (n / 2)) ≤
          n ^ d * Pk * D n := by
      intro U hU
      have hU_card : U.card = d := (Finset.mem_powersetCard.mp hU).2
      have hdag := dagOnCompl_card_mul_le U hn1 (hU_card ▸ hd.2)
      have hsl := hslice U
      rw [hU_card] at hsl hdag
      calc ((nonSingSet n m).filter (fun r => U_of r = U)).card * 2 ^ (d * (n / 2))
          ≤ (n ^ d * Pk * (dagOnCompl U).card) * 2 ^ (d * (n / 2)) :=
            Nat.mul_le_mul_right _ hsl
        _ = n ^ d * Pk * ((dagOnCompl U).card * 2 ^ (d * (n / 2))) := by ring
        _ ≤ n ^ d * Pk * D n := Nat.mul_le_mul_left _ hdag
    have hd_sum : ((nonSingSet n m).filter (fun r => (U_of r).card = d)).card *
        2 ^ (d * (n / 2)) ≤ n ^ (2 * d) * Pk * D n := by
      rw [hpart_d]
      calc ((Finset.powersetCard d (Finset.univ : Finset (Fin n))).biUnion
              (fun U => (nonSingSet n m).filter (fun r => U_of r = U))).card * 2 ^ (d * (n / 2))
          ≤ (∑ U ∈ Finset.powersetCard d (Finset.univ : Finset (Fin n)),
              ((nonSingSet n m).filter (fun r => U_of r = U)).card) * 2 ^ (d * (n / 2)) :=
            Nat.mul_le_mul_right _ Finset.card_biUnion_le
        _ = ∑ U ∈ Finset.powersetCard d (Finset.univ : Finset (Fin n)),
              ((nonSingSet n m).filter (fun r => U_of r = U)).card * 2 ^ (d * (n / 2)) :=
            Finset.sum_mul _ _ _
        _ ≤ ∑ _U ∈ Finset.powersetCard d (Finset.univ : Finset (Fin n)),
              n ^ d * Pk * D n := Finset.sum_le_sum hper_U
        _ = n.choose d * (n ^ d * Pk * D n) := by
            rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
              Fintype.card_fin, smul_eq_mul]
        _ ≤ n ^ d * (n ^ d * Pk * D n) := Nat.mul_le_mul_right _ (choose_le_pow n d)
        _ = n ^ (2 * d) * Pk * D n := by rw [pow_mul', sq]; ring
    have hmul : (2 ^ (n / 4) * n *
        ((nonSingSet n m).filter (fun r => (U_of r).card = d)).card) * 2 ^ (d * (n / 2)) ≤
        (Pk * D n) * 2 ^ (d * (n / 2)) := by
      calc (2 ^ (n / 4) * n *
            ((nonSingSet n m).filter (fun r => (U_of r).card = d)).card) * 2 ^ (d * (n / 2))
          = 2 ^ (n / 4) * n *
              (((nonSingSet n m).filter (fun r => (U_of r).card = d)).card * 2 ^ (d * (n / 2))) := by
            ring
        _ ≤ 2 ^ (n / 4) * n * (n ^ (2 * d) * Pk * D n) := Nat.mul_le_mul_left _ hd_sum
        _ = (2 ^ (n / 4) * n * n ^ (2 * d)) * (Pk * D n) := by ring
        _ ≤ 2 ^ (d * (n / 2)) * (Pk * D n) := Nat.mul_le_mul_right _ (exp_dom_step hn hd.1)
        _ = (Pk * D n) * 2 ^ (d * (n / 2)) := by ring
    exact Nat.le_of_mul_le_mul_right hmul (by positivity)
  have hcov_all : nonSingSet n m ⊆ (Finset.Icc 1 (n - 1)).biUnion
      (fun d => (nonSingSet n m).filter (fun r => (U_of r).card = d)) := by
    intro r hr
    have hb := U_of_card_bounds hn1 hr
    simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter]
    exact ⟨(U_of r).card, hb, hr, rfl⟩
  have htot : 2 ^ (n / 4) * n * (nonSingSet n m).card ≤ n * (Pk * D n) := by
    calc 2 ^ (n / 4) * n * (nonSingSet n m).card
        ≤ 2 ^ (n / 4) * n * ((Finset.Icc 1 (n - 1)).biUnion
            (fun d => (nonSingSet n m).filter (fun r => (U_of r).card = d))).card :=
          Nat.mul_le_mul_left _ (Finset.card_le_card hcov_all)
      _ ≤ 2 ^ (n / 4) * n * ∑ d ∈ Finset.Icc 1 (n - 1),
            ((nonSingSet n m).filter (fun r => (U_of r).card = d)).card :=
          Nat.mul_le_mul_left _ Finset.card_biUnion_le
      _ = ∑ d ∈ Finset.Icc 1 (n - 1),
            2 ^ (n / 4) * n * ((nonSingSet n m).filter (fun r => (U_of r).card = d)).card :=
          Finset.mul_sum _ _ _
      _ ≤ ∑ _d ∈ Finset.Icc 1 (n - 1), Pk * D n := Finset.sum_le_sum hper_d
      _ = (Finset.Icc 1 (n - 1)).card * (Pk * D n) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ n * (Pk * D n) := by
          refine Nat.mul_le_mul_right _ ?_
          rw [Nat.card_Icc]
          omega
  have htot' : (2 ^ (n / 4) * (nonSingSet n m).card) * n ≤ (Pk * D n) * n := by
    nlinarith
  calc 2 ^ (n / 4) * (nonSingSet n m).card
      ≤ Pk * D n := Nat.le_of_mul_le_mul_right htot' (by omega)
    _ ≤ (k + 1) * n ^ k * D n := Nat.mul_le_mul_right _ hPk

lemma choose_le_two_pow_elem (q m : ℕ) : q.choose m ≤ 2 ^ q := by
  have h : (Finset.powersetCard m (Finset.range q)).card ≤ (Finset.range q).powerset.card :=
    Finset.card_le_card (fun S hS => Finset.mem_powerset.mpr (Finset.mem_powersetCard.mp hS).1)
  simpa using h

lemma pow_le_const_mul_descFactorial (q : ℕ) :
    ∀ m : ℕ, 2 * m ≤ q → q ^ m ≤ 2 ^ m * q.descFactorial m
  | 0, _ => by simp
  | m + 1, hq => by
    rw [Nat.descFactorial_succ]
    have ih := pow_le_const_mul_descFactorial q m (by omega)
    have hqm : q ≤ 2 * (q - m) := by omega
    calc q ^ (m + 1)
        = q * q ^ m := pow_succ' q m
      _ ≤ (2 * (q - m)) * (2 ^ m * q.descFactorial m) := Nat.mul_le_mul hqm ih
      _ = 2 ^ (m + 1) * ((q - m) * q.descFactorial m) := by ring

lemma pow_le_const_mul_two_pow (m q : ℕ) (hq : 2 * m ≤ q) :
    q ^ m ≤ 2 ^ m * m.factorial * 2 ^ q := by
  calc q ^ m
      ≤ 2 ^ m * q.descFactorial m := pow_le_const_mul_descFactorial q m hq
    _ = 2 ^ m * (m.factorial * q.choose m) := by
        rw [Nat.descFactorial_eq_factorial_mul_choose]
    _ = 2 ^ m * m.factorial * q.choose m := by ring
    _ ≤ 2 ^ m * m.factorial * 2 ^ q := Nat.mul_le_mul_left _ (choose_le_two_pow_elem q m)

theorem main_thm : ∀ k : ℕ, Filter.Tendsto
    (fun n : ℕ => (T n k : ℝ) / (T n (n - k) : ℝ)) Filter.atTop (nhds 1) := by
  intro k
  rw [Metric.tendsto_atTop]
  intro ε hε
  let C : ℕ := 2 * (k + 1) * 5 ^ k * 2 ^ (k + 1) * (k + 1).factorial
  obtain ⟨Q₁, hQ₁⟩ := exists_nat_gt ((C : ℝ) / ε)
  let Q₀ : ℕ := max (max 20 (2 * (k + 1))) (Q₁ + 1)
  refine ⟨4 * Q₀ + 4, fun n hn => ?_⟩
  let q : ℕ := n / 4
  have hq_ge : Q₀ ≤ q := by omega
  have hq20 : 20 ≤ q := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hq_ge
  have hq2k : 2 * (k + 1) ≤ q := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hq_ge
  have hqQ₁ : Q₁ + 1 ≤ q := le_trans (le_max_right _ _) hq_ge
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hn80 : 80 ≤ n := by omega
  have hk_le_n : k ≤ n := by omega

  let M : ℕ := (singSet n k).card
  let E₁ : ℕ := (nonSingSet n k).card
  let E₂ : ℕ := (nonSingSet n (n - k)).card

  have hM_eq : M = D n * n.choose k := singSet_card n k
  have hM_symm : (singSet n (n - k)).card = M := by
    rw [singSet_card n (n - k), Nat.choose_symm hk_le_n, ← hM_eq]
  have hM_pos_nat : 0 < M := by
    rw [hM_eq]
    exact Nat.mul_pos (D_pos n) (Nat.choose_pos hk_le_n)
  have hD_le_M : D n ≤ M := by
    rw [hM_eq]
    exact Nat.le_mul_of_pos_right _ (Nat.choose_pos hk_le_n)
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_pos_nat

  have hT₁ : T n k = M + E₁ := T_eq_sing_add_nonSing n k
  have hT₂ : T n (n - k) = M + E₂ := by
    rw [T_eq_sing_add_nonSing n (n - k), hM_symm]

  have hb₁ : 2 ^ q * E₁ ≤ (k + 1) * n ^ k * M :=
    le_trans (nonSingSet_bound_from_slices hn80 slice_card_le_one)
      (Nat.mul_le_mul_left _ hD_le_M)
  have hb₂ : 2 ^ q * E₂ ≤ (k + 1) * n ^ k * M :=
    le_trans (nonSingSet_bound_from_slices hn80 (slice_card_le_two hk_le_n))
      (Nat.mul_le_mul_left _ hD_le_M)

  have hn_le_5q : n ≤ 5 * q := by omega
  have hnk_le : n ^ k ≤ 5 ^ k * q ^ k := by
    calc n ^ k ≤ (5 * q) ^ k := Nat.pow_le_pow_left hn_le_5q k
      _ = 5 ^ k * q ^ k := mul_pow 5 q k

  have hpow_q : q ^ (k + 1) ≤ 2 ^ (k + 1) * (k + 1).factorial * 2 ^ q :=
    pow_le_const_mul_two_pow (k + 1) q hq2k

  have hsum_nat : q * (E₁ + E₂) * 2 ^ q ≤ C * M * 2 ^ q := by
    have hE_sum : 2 ^ q * (E₁ + E₂) ≤ 2 * (k + 1) * n ^ k * M := by
      have := Nat.add_le_add hb₁ hb₂
      nlinarith
    calc q * (E₁ + E₂) * 2 ^ q
        = q * (2 ^ q * (E₁ + E₂)) := by ring
      _ ≤ q * (2 * (k + 1) * n ^ k * M) := Nat.mul_le_mul_left q hE_sum
      _ ≤ q * (2 * (k + 1) * (5 ^ k * q ^ k) * M) := by
          refine Nat.mul_le_mul_left q (Nat.mul_le_mul_right M (Nat.mul_le_mul_left _ hnk_le))
      _ = 2 * (k + 1) * 5 ^ k * M * q ^ (k + 1) := by rw [pow_succ']; ring
      _ ≤ 2 * (k + 1) * 5 ^ k * M * (2 ^ (k + 1) * (k + 1).factorial * 2 ^ q) :=
          Nat.mul_le_mul_left _ hpow_q
      _ = C * M * 2 ^ q := by dsimp [C]; ring
  have hq_E_le : q * (E₁ + E₂) ≤ C * M :=
    Nat.le_of_mul_le_mul_right hsum_nat (by positivity)
  have hq_E_real : (q : ℝ) * ((E₁ : ℝ) + (E₂ : ℝ)) ≤ (C : ℝ) * (M : ℝ) := by
    exact_mod_cast hq_E_le

  have hden_pos : (0 : ℝ) < (M : ℝ) + (E₂ : ℝ) := by positivity
  rw [Real.dist_eq, hT₁, hT₂, Nat.cast_add, Nat.cast_add]
  have hdiff_eq : ((M : ℝ) + (E₁ : ℝ)) / ((M : ℝ) + (E₂ : ℝ)) - 1 =
      ((E₁ : ℝ) - (E₂ : ℝ)) / ((M : ℝ) + (E₂ : ℝ)) := by
    field_simp [hden_pos.ne']; ring
  rw [hdiff_eq, abs_div, abs_of_pos hden_pos]
  have habs_le : |(E₁ : ℝ) - (E₂ : ℝ)| ≤ (E₁ : ℝ) + (E₂ : ℝ) := by
    have h₁ : (0 : ℝ) ≤ E₁ := Nat.cast_nonneg E₁
    have h₂ : (0 : ℝ) ≤ E₂ := Nat.cast_nonneg E₂
    rw [abs_le]; constructor <;> linarith
  have hdiv_le_M : |(E₁ : ℝ) - (E₂ : ℝ)| / ((M : ℝ) + (E₂ : ℝ)) ≤
      ((E₁ : ℝ) + (E₂ : ℝ)) / (M : ℝ) := by
    calc |(E₁ : ℝ) - (E₂ : ℝ)| / ((M : ℝ) + (E₂ : ℝ))
        ≤ ((E₁ : ℝ) + (E₂ : ℝ)) / ((M : ℝ) + (E₂ : ℝ)) :=
          div_le_div_of_nonneg_right habs_le hden_pos.le
      _ ≤ ((E₁ : ℝ) + (E₂ : ℝ)) / (M : ℝ) :=
          div_le_div_of_nonneg_left (by positivity) hM_pos
            (le_add_of_nonneg_right (Nat.cast_nonneg E₂))
  have hEM_le_Cq : ((E₁ : ℝ) + (E₂ : ℝ)) / (M : ℝ) ≤ (C : ℝ) / (q : ℝ) := by
    rw [div_le_div_iff₀ hM_pos hq_pos]
    linarith
  have hCq_lt : (C : ℝ) / (q : ℝ) < ε := by
    have hQ₁_lt_q : (Q₁ : ℝ) < (q : ℝ) := by exact_mod_cast (show Q₁ < q by omega)
    have hC_lt_qε : (C : ℝ) < ε * (q : ℝ) := by
      have h1 : (C : ℝ) < (Q₁ : ℝ) * ε := (div_lt_iff₀ hε).mp hQ₁
      nlinarith
    exact (div_lt_iff₀ hq_pos).mpr (by linarith)
  exact lt_of_le_of_lt (le_trans hdiv_le_M hEM_le_Cq) hCq_lt

end Gemini1OeisA366141

theorem OMA.solution : type_of% @OMA.S_oeis_a366141.main :=
  Gemini1OeisA366141.main_thm
