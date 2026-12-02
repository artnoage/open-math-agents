import OMAStatements.S_arxiv_2305_00279

namespace OMA.R_arxiv_2305_00279_R1

open OMA.S_arxiv_2305_00279
open scoped BigOperators

/-- Sums and differences of commuting operators with integer eigenvalues. -/
def H1 : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (A B : Module.End ℂ V), Commute A B →
    (∀ z, A.HasEigenvalue z → ∃ k : ℤ, z = (k : ℂ)) →
    (∀ z, B.HasEigenvalue z → ∃ k : ℤ, z = (k : ℂ)) →
    (∀ z, (A + B).HasEigenvalue z → ∃ k : ℤ, z = (k : ℂ)) ∧
    (∀ z, (A - B).HasEigenvalue z → ∃ k : ℤ, z = (k : ℂ))

/-- A conjugation-invariant sum of conjugate involutions has rational eigenvalues.
An eigenvalue that is also an algebraic integer must be an integer. -/
def H2 : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (Γ : Type) [Group Γ] (ρ : Γ →* Module.End ℂ V) (T : Finset Γ),
    (∀ a ∈ T, a * a = 1) →
    (∀ a ∈ T, ∀ b ∈ T, ∃ g : Γ, g * a = b * g) →
    (∀ g a : Γ, a ∈ T ↔ g * a * g⁻¹ ∈ T) →
    ∀ z, (∑ a ∈ T, ρ a).HasEigenvalue z → IsIntegral ℤ z → ∃ k : ℤ, z = (k : ℂ)

open Module.End

private def rightTranslate {Γ : Type} [Group Γ] : Γ →* Module.End ℂ (Γ → ℂ) where
  toFun a :=
    { toFun := fun f p => f (p * a)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_one' := by ext f p; change f (p * 1) = f p; rw [mul_one]
  map_mul' a b := by ext f p; change f (p * (a * b)) = f ((p * a) * b); rw [mul_assoc]

private noncomputable def actionSum {Γ : Type} [Group Γ] (T : Finset Γ) :
    Module.End ℂ (Γ → ℂ) :=
  ∑ t ∈ T, rightTranslate t

private noncomputable def actionMatrix {Γ : Type} [Group Γ] (T : Finset Γ) : Matrix Γ Γ ℤ := by
  classical
  exact fun p q => if p⁻¹ * q ∈ T then 1 else 0

private theorem actionSum_eq_toLin {Γ : Type} [Group Γ] [Fintype Γ] [DecidableEq Γ] (T : Finset Γ) :
    (actionMatrix T |>.map (algebraMap ℤ ℂ)).toLin' = actionSum T := by
  classical
  apply LinearMap.ext
  intro f
  funext p
  simp only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Matrix.map_apply, actionSum,
    LinearMap.sum_apply, Finset.sum_apply]
  change ∑ q, (↑(actionMatrix T p q) : ℂ) * f q = ∑ t ∈ T, f (p * t)
  calc
    _ = ∑ q ∈ Finset.univ.filter (fun q => p⁻¹ * q ∈ T), f q := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro q _
      by_cases h : p⁻¹ * q ∈ T <;> simp [actionMatrix, h]
    _ = _ := by
      refine Finset.sum_nbij' (fun q => p⁻¹ * q) (fun t => p * t) ?_ ?_ ?_ ?_ ?_
      · intro q hq; simpa using hq
      · intro t ht; simpa using ht
      · intro q _; simp
      · intro t _; simp
      · intro q _; simp

private theorem eigenvalue_isIntegral {Γ : Type} [Group Γ] [Fintype Γ]
    (T : Finset Γ) (z : ℂ) (hz : (actionSum T).HasEigenvalue z) : IsIntegral ℤ z := by
  classical
  have hr := (hasEigenvalue_iff_isRoot_charpoly _ z).mp hz
  rw [← actionSum_eq_toLin T, ← LinearMap.charpoly_toMatrix _ (Pi.basisFun ℂ Γ),
    LinearMap.toMatrix_eq_toMatrix', LinearMap.toMatrix'_toLin', Matrix.charpoly_map] at hr
  refine ⟨(actionMatrix T).charpoly, (actionMatrix T).charpoly_monic, ?_⟩
  simpa only [Polynomial.IsRoot, Polynomial.eval_map] using hr

private abbrev Perm (n : ℕ) := Equiv.Perm (Fin n)

private noncomputable def swaps {n : ℕ} (R : Fin n → Fin n → Prop) : Finset (Perm n) := by
  classical
  exact Finset.univ.filter (fun t => ∃ a b, R a b ∧ t = Equiv.swap a b)

private theorem mem_swaps {n : ℕ} {R : Fin n → Fin n → Prop} {t : Perm n} :
    t ∈ swaps R ↔ ∃ a b, R a b ∧ t = Equiv.swap a b := by
  classical
  simp [swaps]

private noncomputable def edgesOn {n : ℕ} (S : VertexSet n) (G : Graph n) : Finset (Perm n) :=
  swaps (fun a b => a ∈ S ∧ b ∈ S ∧ G.Adj a b)

private noncomputable def completeOn {n : ℕ} (S : VertexSet n) : Finset (Perm n) :=
  swaps (fun a b => a ∈ S ∧ b ∈ S ∧ a ≠ b)

private theorem graph_action_eq {n : ℕ} (G : Graph n) :
    (cayleyMatrix G).toLin' = actionSum (edgesOn Set.univ G) := by
  classical
  have heq : cayleyMatrix G =
      (actionMatrix (edgesOn Set.univ G)).map (algebraMap ℤ ℂ) := by
    ext p q
    have hpq :
        (p⁻¹ * q ∈ edgesOn Set.univ G) ↔
          ∃ a b, G.Adj a b ∧ q = p * Equiv.swap a b := by
      rw [edgesOn, mem_swaps]
      constructor
      · rintro ⟨a, b, ⟨_, _, hab⟩, h⟩
        exact ⟨a, b, hab, by rw [← h, mul_inv_cancel_left]⟩
      · rintro ⟨a, b, hab, rfl⟩
        exact ⟨a, b, ⟨Set.mem_univ _, Set.mem_univ _, hab⟩, inv_mul_cancel_left _ _⟩
    simp [cayleyMatrix, actionMatrix, hpq]
  rw [heq, actionSum_eq_toLin]

private theorem graph_eigenvalues {n : ℕ} (G : Graph n) :
    IntegralCayley G ↔
      ∀ z, (actionSum (edgesOn Set.univ G)).HasEigenvalue z → ∃ k : ℤ, z = (k : ℂ) := by
  classical
  have hc : (actionSum (edgesOn Set.univ G)).charpoly = (cayleyMatrix G).charpoly := by
    rw [← graph_action_eq G, ← LinearMap.charpoly_toMatrix _ (Pi.basisFun ℂ (Perm n)),
      LinearMap.toMatrix_eq_toMatrix', LinearMap.toMatrix'_toLin']
  simp [IntegralCayley, hasEigenvalue_iff_isRoot_charpoly, hc]

/-- Conjugation permutes the terms of a finite class sum. -/
theorem sum_commute_of_conj {Γ R : Type} [Group Γ] [Semiring R] (ρ : Γ →* R) (T : Finset Γ)
    (g : Γ) (h : ∀ t : Γ, t ∈ T ↔ g * t * g⁻¹ ∈ T) :
    Commute (∑ t ∈ T, ρ t) (ρ g) := by
  classical
  symm
  show ρ g * (∑ t ∈ T, ρ t) = (∑ t ∈ T, ρ t) * ρ g
  simp only [Finset.mul_sum, Finset.sum_mul, ← map_mul]
  refine Finset.sum_nbij' (fun t => g * t * g⁻¹) (fun u => g⁻¹ * u * g) ?_ ?_ ?_ ?_ ?_
  · exact fun t ht => (h t).mp ht
  · intro u hu
    apply (h (g⁻¹ * u * g)).mpr
    simpa [mul_assoc] using hu
  · intro t _
    simp [mul_assoc]
  · intro u _
    simp [mul_assoc]
  · intro t _
    simp [mul_assoc]

private def fixOutside {n : ℕ} (S : VertexSet n) : Subgroup (Perm n) where
  carrier := {g | ∀ x ∉ S, g x = x}
  one_mem' := fun _ _ => rfl
  mul_mem' {g h} hg hh := fun x hx => by
    change g (h x) = x
    rw [hh x hx, hg x hx]
  inv_mem' {g} hg := fun x hx => by
    change g⁻¹ x = x
    apply g.injective
    simp [hg x hx]

private theorem swap_mem_fixOutside {n : ℕ} {S : VertexSet n} {a b : Fin n}
    (ha : a ∈ S) (hb : b ∈ S) : Equiv.swap a b ∈ fixOutside S := by
  intro x hx
  exact Equiv.swap_apply_of_ne_of_ne (fun h => hx (h.symm ▸ ha)) (fun h => hx (h.symm ▸ hb))

private theorem fixOutside_mem_iff {n : ℕ} {S : VertexSet n} {g : Perm n}
    (hg : g ∈ fixOutside S) (x : Fin n) : g x ∈ S ↔ x ∈ S := by
  constructor
  · intro hgx
    by_contra hx
    exact hx ((hg x hx) ▸ hgx)
  · intro hx
    by_contra hgx
    have heq : g x = x := g.injective (hg (g x) hgx)
    exact hgx (heq.symm ▸ hx)

private theorem complete_conj {n : ℕ} {S : VertexSet n} {g : Perm n}
    (hg : g ∈ fixOutside S) (t : Perm n) :
    t ∈ completeOn S ↔ g * t * g⁻¹ ∈ completeOn S := by
  have forward (f : Perm n) (hf : f ∈ fixOutside S) (u : Perm n)
      (hu : u ∈ completeOn S) : f * u * f⁻¹ ∈ completeOn S := by
    obtain ⟨a, b, ⟨ha, hb, hne⟩, rfl⟩ := mem_swaps.mp hu
    exact mem_swaps.mpr ⟨f a, f b,
      ⟨(fixOutside_mem_iff hf a).mpr ha, (fixOutside_mem_iff hf b).mpr hb,
        f.injective.ne hne⟩, (Equiv.swap_apply_apply f a b).symm⟩
  refine ⟨forward g hg t, fun h => ?_⟩
  simpa [mul_assoc] using forward g⁻¹ ((fixOutside S).inv_mem hg) _ h

private theorem complete_has_integer_eigenvalues (h₂ : H2) {n : ℕ} (S : VertexSet n) :
    ∀ z, (actionSum (completeOn S)).HasEigenvalue z → ∃ k : ℤ, z = (k : ℂ) := by
  classical
  let K := fixOutside S
  let T : Finset K := Finset.univ.filter (fun t => (t : Perm n) ∈ completeOn S)
  let ρ : K →* Module.End ℂ (Perm n → ℂ) := rightTranslate.comp K.subtype
  have hsum : (∑ t ∈ T, ρ t) = actionSum (completeOn S) := by
    unfold actionSum
    refine Finset.sum_nbij Subtype.val ?_ Subtype.val_injective.injOn ?_ (fun _ _ => rfl)
    · intro t ht
      simpa [T] using ht
    · intro t ht
      obtain ⟨a, b, ⟨ha, hb, _⟩, rfl⟩ := mem_swaps.mp ht
      exact ⟨⟨Equiv.swap a b, swap_mem_fixOutside ha hb⟩, by simpa [T] using ht, rfl⟩
  have square (t : K) (ht : t ∈ T) : t * t = 1 := by
    have ht' : (t : Perm n) ∈ completeOn S := by simpa [T] using ht
    obtain ⟨a, b, _, he⟩ := mem_swaps.mp ht'
    apply Subtype.ext
    change (t : Perm n) * (t : Perm n) = 1
    rw [he, Equiv.swap_mul_self]
  have sameClass (t : K) (ht : t ∈ T) (u : K) (hu : u ∈ T) :
      ∃ g : K, g * t = u * g := by
    have ht' : (t : Perm n) ∈ completeOn S := by simpa [T] using ht
    have hu' : (u : Perm n) ∈ completeOn S := by simpa [T] using hu
    obtain ⟨a, b, ⟨ha, hb, hab⟩, he⟩ := mem_swaps.mp ht'
    obtain ⟨c, d, ⟨hc, hd, hcd⟩, hf⟩ := mem_swaps.mp hu'
    let f : K := ⟨Equiv.swap a c, swap_mem_fixOutside ha hc⟩
    let x := (f : Perm n) b
    have hfc : (f : Perm n) a = c := Equiv.swap_apply_left a c
    have hx : x ∈ S := (fixOutside_mem_iff f.property b).mpr hb
    have hxc : x ≠ c := fun h => hab ((f : Perm n).injective (hfc.trans h.symm))
    let l : K := ⟨Equiv.swap x d, swap_mem_fixOutside hx hd⟩
    let g : K := l * f
    have hgc : (g : Perm n) a = c := by
      change Equiv.swap x d ((f : Perm n) a) = c
      rw [hfc, Equiv.swap_apply_of_ne_of_ne hxc.symm hcd]
    have hgd : (g : Perm n) b = d := Equiv.swap_apply_left x d
    refine ⟨g, Subtype.ext ?_⟩
    change (g : Perm n) * (t : Perm n) = (u : Perm n) * (g : Perm n)
    rw [he, hf, Equiv.mul_swap_eq_swap_mul, hgc, hgd]
  intro z hz
  have hcl (g t : K) : t ∈ T ↔ g * t * g⁻¹ ∈ T := by
    simpa [T] using complete_conj g.property (t : Perm n)
  exact h₂ (Perm n → ℂ) K ρ T square sameClass hcl z (hsum ▸ hz)
    (eigenvalue_isIntegral _ z hz)

private def IntegerEigenvalues {V : Type} [AddCommGroup V] [Module ℂ V]
    (A : Module.End ℂ V) : Prop :=
  ∀ z, A.HasEigenvalue z → ∃ k : ℤ, z = (k : ℂ)

private theorem zero_integer {V : Type} [AddCommGroup V] [Module ℂ V] :
    IntegerEigenvalues (0 : Module.End ℂ V) := by
  intro z hz
  obtain ⟨v, hv⟩ := hz.exists_hasEigenvector
  have he : z • v = 0 := by simpa using hv.apply_eq_smul.symm
  exact ⟨0, by simpa using (smul_eq_zero.mp he).resolve_right (hasEigenvector_iff.mp hv).2⟩

private theorem sum_integer (h₁ : H1) {V I : Type} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (s : Finset I) (A : I → Module.End ℂ V)
    (hi : ∀ i ∈ s, IntegerEigenvalues (A i))
    (hc : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Commute (A i) (A j)) :
    IntegerEigenvalues (∑ i ∈ s, A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (zero_integer (V := V))
  | insert i s hn ih =>
      rw [Finset.sum_insert hn]
      have hinc (j : I) (hj : j ∈ s) : j ∈ insert i s := Finset.mem_insert_of_mem hj
      have hcomm : Commute (A i) (∑ j ∈ s, A j) :=
        Commute.sum_right _ _ _ (fun j hj => hc i (Finset.mem_insert_self i s)
          j (hinc j hj) (fun he => hn (he.symm ▸ hj)))
      exact (h₁ V _ _ hcomm (hi i (Finset.mem_insert_self i s))
        (ih (fun j hj => hi j (hinc j hj))
          (fun j hj k hk hjk => hc j (hinc j hj) k (hinc k hk) hjk))).1

private def supported {n : ℕ} (T : Finset (Perm n)) (S : VertexSet n) : Prop :=
  ∀ t ∈ T, t ∈ fixOutside S

private theorem supported_mono {n : ℕ} {S U : VertexSet n} {T : Finset (Perm n)}
    (h : supported T S) (hSU : S ⊆ U) : supported T U :=
  fun t ht x hx => h t ht x (fun hs => hx (hSU hs))

private theorem edges_supported {n : ℕ} (S : VertexSet n) (G : Graph n) :
    supported (edgesOn S G) S := by
  intro t ht
  obtain ⟨a, b, ⟨ha, hb, _⟩, rfl⟩ := mem_swaps.mp ht
  exact swap_mem_fixOutside ha hb

private theorem complete_supported {n : ℕ} (S : VertexSet n) :
    supported (completeOn S) S := by
  intro t ht
  obtain ⟨a, b, ⟨ha, hb, _⟩, rfl⟩ := mem_swaps.mp ht
  exact swap_mem_fixOutside ha hb

private theorem one_not_mem_edges {n : ℕ} (S : VertexSet n) (G : Graph n) :
    1 ∉ edgesOn S G := by
  intro h
  obtain ⟨a, b, ⟨_, _, hab⟩, heq⟩ := mem_swaps.mp h
  exact hab.ne (Equiv.swap_eq_refl_iff.mp heq.symm)

private theorem one_not_mem_complete {n : ℕ} (S : VertexSet n) :
    1 ∉ completeOn S := by
  intro h
  obtain ⟨a, b, ⟨_, _, hab⟩, heq⟩ := mem_swaps.mp h
  exact hab (Equiv.swap_eq_refl_iff.mp heq.symm)

private theorem disjoint_of_support {n : ℕ} {S U : VertexSet n} {T W : Finset (Perm n)}
    (hSU : Disjoint S U) (hT : supported T S) (hW : supported W U) (hne : 1 ∉ T) :
    Disjoint T W := by
  apply Finset.disjoint_left.mpr
  intro t ht hw
  have hid : t = 1 := by
    apply Equiv.ext
    intro x
    change t x = x
    by_cases hx : x ∈ S
    · exact hW t hw x (fun hu => Set.disjoint_left.mp hSU hx hu)
    · exact hT t ht x hx
  exact hne (hid ▸ ht)

private theorem commute_of_support {n : ℕ} {S U : VertexSet n} {T W : Finset (Perm n)}
    (hSU : Disjoint S U) (hT : supported T S) (hW : supported W U) :
    Commute (actionSum T) (actionSum W) := by
  apply Commute.sum_left
  intro t ht
  apply Commute.sum_right
  intro w hw
  have h : Equiv.Perm.Disjoint t w := by
    intro x
    by_cases hx : x ∈ S
    · exact Or.inr (hW w hw x (fun hu => Set.disjoint_left.mp hSU hx hu))
    · exact Or.inl (hT t ht x hx)
  exact h.commute.map (rightTranslate : Perm n →* Module.End ℂ (Perm n → ℂ))

private theorem complete_commutes {n : ℕ} {S : VertexSet n} {T : Finset (Perm n)}
    (hT : supported T S) : Commute (actionSum (completeOn S)) (actionSum T) := by
  apply Commute.sum_right
  intro t ht
  exact sum_commute_of_conj rightTranslate (completeOn S) t (complete_conj (hT t ht))

private def block {n : ℕ} {I : Type} (S : VertexSet n) (f : Fin n → I) (i : I) :
    VertexSet n := {a ∈ S | f a = i}

private theorem disjoint_blocks {n : ℕ} {I : Type} (S : VertexSet n) (f : Fin n → I)
    {i j : I} (hij : i ≠ j) : Disjoint (block S f i) (block S f j) := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  exact hij (hx.2.symm.trans hy.2)

private theorem actionSum_partition {n : ℕ} {I : Type} [Fintype I] [DecidableEq I]
    {region : I → VertexSet n} (T : I → Finset (Perm n))
    (hr : ∀ i j, i ≠ j → Disjoint (region i) (region j))
    (ht : ∀ i, supported (T i) (region i)) (hne : ∀ i, 1 ∉ T i) :
    actionSum (Finset.univ.biUnion T) = ∑ i, actionSum (T i) := by
  classical
  apply Finset.sum_biUnion
  intro i _ j _ hij
  exact disjoint_of_support (hr i j hij) (ht i) (ht j) (hne i)

private theorem partition_integer (h₁ : H1) {n : ℕ} {I : Type} [Fintype I] [DecidableEq I]
    {region : I → VertexSet n} (T : I → Finset (Perm n))
    (hr : ∀ i j, i ≠ j → Disjoint (region i) (region j))
    (ht : ∀ i, supported (T i) (region i)) (hne : ∀ i, 1 ∉ T i)
    (hs : ∀ i, IntegerEigenvalues (actionSum (T i))) :
    IntegerEigenvalues (actionSum (Finset.univ.biUnion T)) := by
  rw [actionSum_partition T hr ht hne]
  exact sum_integer h₁ _ _ (fun i _ => hs i)
    (fun i _ j _ hij => commute_of_support (hr i j hij) (ht i) (ht j))

private theorem simultaneous_partitions {n : ℕ} {I : Type} [Fintype I] [DecidableEq I]
    {region : I → VertexSet n} (C T : I → Finset (Perm n))
    (hr : ∀ i j, i ≠ j → Disjoint (region i) (region j))
    (hc : ∀ i, supported (C i) (region i)) (ht : ∀ i, supported (T i) (region i))
    (hci : ∀ i, 1 ∉ C i) (hti : ∀ i, 1 ∉ T i)
    (h : ∀ i, Commute (actionSum (C i)) (actionSum (T i))) :
    Commute (actionSum (Finset.univ.biUnion C)) (actionSum (Finset.univ.biUnion T)) := by
  rw [actionSum_partition C hr hc hci, actionSum_partition T hr ht hti]
  apply Commute.sum_left
  intro i _
  apply Commute.sum_right
  intro j _
  by_cases hij : i = j
  · subst j
    exact h i
  · exact commute_of_support (hr i j hij) (hc i) (ht j)

private theorem edges_partition {n : ℕ} {I : Type} [Fintype I] [DecidableEq I]
    (S : VertexSet n) (G : Graph n) (f : Fin n → I)
    (he : ∀ a ∈ S, ∀ b ∈ S, G.Adj a b → f a = f b) :
    edgesOn S G = Finset.univ.biUnion (fun i => edgesOn (block S f i) G) := by
  classical
  ext t
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, edgesOn, mem_swaps]
  constructor
  · rintro ⟨a, b, ⟨ha, hb, hab⟩, heq⟩
    exact ⟨f a, a, b, ⟨⟨ha, rfl⟩, ⟨hb, (he a ha b hb hab).symm⟩, hab⟩, heq⟩
  · rintro ⟨i, a, b, ⟨ha, hb, hab⟩, heq⟩
    exact ⟨a, b, ⟨ha.1, hb.1, hab⟩, heq⟩

private def active {n : ℕ} {I : Type} (S : VertexSet n) (f : Fin n → Option I) :
    VertexSet n := {a ∈ S | ∃ i, f a = some i}

private noncomputable def crossOn {n : ℕ} {I : Type} (S : VertexSet n)
    (f : Fin n → Option I) : Finset (Perm n) :=
  swaps (fun a b => a ∈ S ∧ b ∈ S ∧ ∃ i j, i ≠ j ∧ f a = some i ∧ f b = some j)

private theorem cross_disjoint {n : ℕ} {I : Type} [Fintype I] [DecidableEq I]
    (S : VertexSet n) (f : Fin n → Option I) (T : I → Finset (Perm n))
    (hT : ∀ i, supported (T i) (block S f (some i))) :
    Disjoint (crossOn S f) (Finset.univ.biUnion T) := by
  classical
  apply Finset.disjoint_left.mpr
  intro t ht hu
  obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hu
  obtain ⟨a, b, ⟨_, _, j, k, hjk, haj, hbk⟩, rfl⟩ := mem_swaps.mp ht
  have hab : a ≠ b := by
    intro he
    subst b
    exact hjk (Option.some.inj (haj.symm.trans hbk))
  have ha : a ∈ block S f (some i) := by
    by_contra hn
    have he := hT i _ hi a hn
    rw [Equiv.swap_apply_left] at he
    exact hab he.symm
  have hb : b ∈ block S f (some i) := by
    by_contra hn
    have he := hT i _ hi b hn
    rw [Equiv.swap_apply_right] at he
    exact hab he
  exact hjk (Option.some.inj (haj.symm.trans (ha.2.trans (hb.2.symm.trans hbk))))

private theorem complete_partition {n : ℕ} {I : Type} [Fintype I] [DecidableEq I]
    (S : VertexSet n) (f : Fin n → Option I) :
    completeOn (active S f) =
      crossOn S f ∪ Finset.univ.biUnion (fun i => completeOn (block S f (some i))) := by
  classical
  ext t
  simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and,
    completeOn, crossOn, mem_swaps]
  constructor
  · rintro ⟨a, b, ⟨⟨ha, i, hai⟩, ⟨hb, j, hbj⟩, hab⟩, rfl⟩
    by_cases hij : i = j
    · subst j
      exact Or.inr ⟨i, a, b, ⟨⟨ha, hai⟩, ⟨hb, hbj⟩, hab⟩, rfl⟩
    · exact Or.inl ⟨a, b, ⟨ha, hb, i, j, hij, hai, hbj⟩, rfl⟩
  · rintro (⟨a, b, ⟨ha, hb, i, j, hij, hai, hbj⟩, rfl⟩ |
        ⟨i, a, b, ⟨⟨ha, hai⟩, ⟨hb, hbi⟩, hab⟩, rfl⟩)
    · refine ⟨a, b, ⟨⟨ha, i, hai⟩, ⟨hb, j, hbj⟩, ?_⟩, rfl⟩
      intro he
      subst b
      exact hij (Option.some.inj (hai.symm.trans hbj))
    · exact ⟨a, b, ⟨⟨ha, i, hai⟩, ⟨hb, i, hbi⟩, hab⟩, rfl⟩

private theorem biUnion_supported_active {n : ℕ} {I : Type} [Fintype I] [DecidableEq I]
    {S : VertexSet n} {f : Fin n → Option I} (T : I → Finset (Perm n))
    (hT : ∀ i, supported (T i) (block S f (some i))) :
    supported (Finset.univ.biUnion T) (active S f) := by
  classical
  intro t ht
  obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp ht
  have hsub : block S f (some i) ⊆ active S f := fun _ hx => ⟨hx.1, i, hx.2⟩
  exact supported_mono (hT i) hsub t hi

private theorem actionSum_union {Γ : Type} [Group Γ] [DecidableEq Γ]
    {T U : Finset Γ} (h : Disjoint T U) :
    actionSum (T ∪ U) = actionSum T + actionSum U :=
  Finset.sum_union h

private theorem cross_action_eq {n : ℕ} {I : Type} [Fintype I] [DecidableEq I]
    (S : VertexSet n) (f : Fin n → Option I) :
    actionSum (crossOn S f) = actionSum (completeOn (active S f)) -
      actionSum (Finset.univ.biUnion (fun i => completeOn (block S f (some i)))) := by
  rw [complete_partition S f, actionSum_union
    (cross_disjoint S f _ (fun i => complete_supported (block S f (some i))))]
  abel

private theorem disjoint_some_blocks {n : ℕ} {I : Type} (S : VertexSet n)
    (f : Fin n → Option I) (i j : I) (hij : i ≠ j) :
    Disjoint (block S f (some i)) (block S f (some j)) :=
  disjoint_blocks S f (fun he => hij (Option.some.inj he))

private theorem cross_integer (h₁ : H1) (h₂ : H2) {n : ℕ} {I : Type}
    [Fintype I] [DecidableEq I] (S : VertexSet n) (f : Fin n → Option I) :
    IntegerEigenvalues (actionSum (crossOn S f)) := by
  let T (i : I) := completeOn (block S f (some i))
  have hs (i : I) : supported (T i) (block S f (some i)) := complete_supported _
  have hb : IntegerEigenvalues (actionSum (Finset.univ.biUnion T)) :=
    partition_integer h₁ T (disjoint_some_blocks S f) hs (fun i => one_not_mem_complete _) (fun i =>
      complete_has_integer_eigenvalues h₂ (block S f (some i)))
  rw [cross_action_eq S f]
  exact (h₁ (Perm n → ℂ) _ _ (complete_commutes (biUnion_supported_active T hs))
    (complete_has_integer_eigenvalues h₂ _) hb).2

private theorem integral_of_disjointUnion (h₁ : H1) {n : ℕ} {S : VertexSet n} {G : Graph n}
    (h : DisjointUnionOf (fun T H => IntegerEigenvalues (actionSum (edgesOn T H))) S G) :
    IntegerEigenvalues (actionSum (edgesOn S G)) := by
  obtain ⟨m, f, hf, hblocks⟩ := h
  rw [edges_partition S G f hf]
  exact partition_integer h₁ _ (fun _ _ => disjoint_blocks S f) (fun i => edges_supported (block S f i) G)
    (fun i => one_not_mem_edges (block S f i) G) hblocks

private theorem integral_of_weakJoin (h₁ : H1) (h₂ : H2) {n : ℕ}
    {S : VertexSet n} {G : Graph n}
    (h : WeakJoinOf
      (fun T H => IntegerEigenvalues (actionSum (edgesOn T H))) S G) :
    IntegerEigenvalues (actionSum (edgesOn S G)) := by
  classical
  obtain ⟨m, _, f, H, hi, hsupport, _, hG⟩ := h
  let T (i : Fin m) := edgesOn (block S f (some i)) (H i)
  have he (i : Fin m) : edgesOn S (H i) = T i := by
    ext t
    change (t ∈ edgesOn S (H i)) ↔ t ∈ edgesOn (block S f (some i)) (H i)
    simp only [edgesOn, mem_swaps]
    constructor
    · rintro ⟨a, b, ⟨ha, hb, hab⟩, rfl⟩
      obtain ⟨hai, hbi⟩ := hsupport i a ha b hb hab
      exact ⟨a, b, ⟨⟨ha, hai⟩, ⟨hb, hbi⟩, hab⟩, rfl⟩
    · rintro ⟨a, b, ⟨ha, hb, hab⟩, rfl⟩
      exact ⟨a, b, ⟨ha.1, hb.1, hab⟩, rfl⟩
  have split : edgesOn S G = crossOn S f ∪ Finset.univ.biUnion T := by
    ext t
    simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and, T,
      edgesOn, crossOn, mem_swaps]
    constructor
    · rintro ⟨a, b, ⟨ha, hb, hab⟩, rfl⟩
      rcases (hG a ha b hb).mp hab with ⟨i, h⟩ | h
      · obtain ⟨hai, hbi⟩ := hsupport i a ha b hb h
        exact Or.inr ⟨i, a, b, ⟨⟨ha, hai⟩, ⟨hb, hbi⟩, h⟩, rfl⟩
      · exact Or.inl ⟨a, b, ⟨ha, hb, h⟩, rfl⟩
    · rintro (⟨a, b, ⟨ha, hb, hc⟩, rfl⟩ | ⟨i, a, b, ⟨ha, hb, hab⟩, rfl⟩)
      · exact ⟨a, b, ⟨ha, hb, (hG a ha b hb).mpr (Or.inr hc)⟩, rfl⟩
      · exact ⟨a, b, ⟨ha.1, hb.1, (hG a ha.1 b hb.1).mpr (Or.inl ⟨i, hab⟩)⟩, rfl⟩
  have hs (i : Fin m) : supported (T i) (block S f (some i)) := edges_supported _ _
  have ht (i : Fin m) : 1 ∉ T i := one_not_mem_edges _ _
  have hc : Commute (actionSum (crossOn S f)) (actionSum (Finset.univ.biUnion T)) := by
    rw [cross_action_eq S f]
    apply (complete_commutes (biUnion_supported_active T hs)).sub_left
    exact simultaneous_partitions _ T (disjoint_some_blocks S f) (fun i => complete_supported (block S f (some i))) hs
      (fun i => one_not_mem_complete _) ht (fun i => complete_commutes (hs i))
  rw [split, actionSum_union (cross_disjoint S f T hs)]
  exact (h₁ (Perm n → ℂ) _ _ hc (cross_integer h₁ h₂ S f)
    (partition_integer h₁ T (disjoint_some_blocks S f) hs ht (fun i => he i ▸ hi i))).1

private theorem integral_of_generalized (h₁ : H1) (h₂ : H2) {n : ℕ}
    (d : ℕ) (S : VertexSet n) (G : Graph n) (h : GeneralizedAtMost d S G) :
    IntegerEigenvalues (actionSum (edgesOn S G)) := by
  classical
  induction d generalizing S G with
  | zero =>
    obtain ⟨m, f, hf⟩ := h
    have he : edgesOn S G = crossOn S (fun a => some (f a)) := by
      ext t
      simp only [edgesOn, crossOn, mem_swaps]
      constructor
      · rintro ⟨a, b, ⟨ha, hb, hab⟩, rfl⟩
        exact ⟨a, b, ⟨ha, hb, f a, f b, (hf a ha b hb).mp hab, rfl, rfl⟩, rfl⟩
      · rintro ⟨a, b, ⟨ha, hb, i, j, hij, hai, hbj⟩, rfl⟩
        exact ⟨a, b, ⟨ha, hb, (hf a ha b hb).mpr
          (by simpa only [← Option.some.inj hai, ← Option.some.inj hbj] using hij)⟩, rfl⟩
    rw [he]
    exact cross_integer h₁ h₂ S (fun a => some (f a))
  | succ d ih =>
    rcases h with h | h
    · exact ih S G h
    · apply integral_of_weakJoin h₁ h₂
      obtain ⟨m, hm, f, H, hH, hpart, hactive, hj⟩ := h
      refine ⟨m, hm, f, H, fun i => integral_of_disjointUnion h₁ ?_, hpart, hactive, hj⟩
      obtain ⟨l, g, hg, hcomp⟩ := hH i
      exact ⟨l, g, hg, fun j => ih _ _ (hcomp j)⟩

/-- The nonzero function supplies an eigenvector for the transposition Cayley matrix. -/
theorem integer_of_translation_eigenvector {n : ℕ} {G : Graph n} (hG : IntegralCayley G)
    (F : Equiv.Perm (Fin n) → ℂ) (hF : F ≠ 0) (z : ℂ)
    (T : Finset (Equiv.Perm (Fin n)))
    (hT : ∀ t, t ∈ T ↔ ∃ a b, G.Adj a b ∧ t = Equiv.swap a b)
    (h : ∀ p : Equiv.Perm (Fin n), (∑ t ∈ T, F (p * t)) = z * F p) :
    ∃ k : ℤ, z = (k : ℂ) := by
  classical
  apply (graph_eigenvalues G).mp hG z
  apply hasEigenvalue_of_hasEigenvector
  refine hasEigenvector_iff.mpr ⟨mem_eigenspace_iff.mpr ?_, hF⟩
  funext p
  simp only [actionSum, LinearMap.sum_apply, Finset.sum_apply]
  change (∑ t ∈ edgesOn Set.univ G, F (p * t)) = z * F p
  have he : edgesOn Set.univ G = T := by
    ext t
    rw [hT]
    simp only [edgesOn, mem_swaps, Set.mem_univ, true_and]
  rw [he]
  exact h p

/-- Cayley integrality forces Laplacian integrality of the underlying graph. -/
def H3 : Prop :=
  ∀ (n : ℕ) (G : Graph n) [DecidableRel G.Adj],
    IntegralCayley G → ∀ z, (G.lapMatrix ℂ).charpoly.IsRoot z → ∃ k : ℤ, z = (k : ℂ)

/-- The remaining implication for integrality candidates passing the Laplacian test. -/
def H4 : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ (G : Graph n) [DecidableRel G.Adj],
    IntegralCayley G →
    (∀ z, (G.lapMatrix ℂ).charpoly.IsRoot z → ∃ k : ℤ, z = (k : ℂ)) →
    ∃ depth : ℕ, GeneralizedAtMost depth Set.univ G

/-- The full sufficiency direction for the recursive graph class. -/
theorem generalized_integral (h₁ : H1) (h₂ : H2) (n : ℕ) (G : Graph n)
    (h : ∃ depth : ℕ, GeneralizedAtMost depth Set.univ G) : IntegralCayley G := by
  obtain ⟨d, hd⟩ := h
  exact (graph_eigenvalues G).mpr (integral_of_generalized h₁ h₂ d Set.univ G hd)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_arxiv_2305_00279.main := by
  classical
  intro h₁ h₂ h₃ h₄ n hn G
  constructor
  · intro hG
    exact h₄ n hn G hG (h₃ n G hG)
  · exact generalized_integral h₁ h₂ n G

end OMA.R_arxiv_2305_00279_R1
