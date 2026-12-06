import OMAStatements.S_mo_188420
import Mathlib

namespace OMA.P_mo_188420

open Set Filter Topology
open scoped BigOperators Real

/-! ### Part 1: Bruschlinsky group `π¹(K) = C(K, Circle) / exp(C(K, ℝ))` -/

/-- The subgroup of null-homotopic (exponentially liftable) continuous maps `X → Circle`. -/
def NullHomotopic (X : Type*) [TopologicalSpace X] : Subgroup C(X, Circle) where
  carrier := {f | ∃ φ : C(X, ℝ), ∀ x, f x = Circle.exp (φ x)}
  one_mem' := ⟨0, fun _ => by simp⟩
  mul_mem' := by
    rintro f g ⟨φ, hφ⟩ ⟨ψ, hψ⟩
    exact ⟨φ + ψ, fun x => by simp [hφ x, hψ x, Circle.exp_add]⟩
  inv_mem' := by
    rintro f ⟨φ, hφ⟩
    exact ⟨-φ, fun x => by simp [hφ x, Circle.exp_neg]⟩

/-- The Bruschlinsky group `π¹(X) = C(X, Circle) ⧸ NullHomotopic X`. -/
abbrev Bruschlinsky (X : Type*) [TopologicalSpace X] : Type _ :=
  C(X, Circle) ⧸ NullHomotopic X

/-- Homeomorphic spaces have isomorphic Bruschlinsky groups. -/
noncomputable def bruschlinskyEquivOfHomeomorph {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) :
    Bruschlinsky Y ≃* Bruschlinsky X := by
  let eC : C(X, Y) := ⟨e, e.continuous⟩
  let eInvC : C(Y, X) := ⟨e.symm, e.symm.continuous⟩
  let compE : C(Y, Circle) ≃* C(X, Circle) :=
    { toFun := fun f => f.comp eC
      invFun := fun g => g.comp eInvC
      left_inv := fun f => by ext y; simp [eC, eInvC]
      right_inv := fun g => by ext x; simp [eC, eInvC]
      map_mul' := fun f g => by ext x; rfl }
  refine QuotientGroup.congr (NullHomotopic Y) (NullHomotopic X) compE ?_
  ext f
  simp only [Subgroup.mem_map, compE, MulEquiv.coe_mk, Equiv.coe_fn_mk]
  constructor
  · rintro ⟨g, ⟨φ, hφ⟩, rfl⟩
    exact ⟨φ.comp eC, fun x => by simpa [eC] using hφ (e x)⟩
  · rintro ⟨ψ, hψ⟩
    refine ⟨f.comp eInvC, ⟨ψ.comp eInvC, fun y => ?_⟩, ?_⟩
    · simpa [eInvC] using hψ (e.symm y)
    · ext x; simp [eC, eInvC]

/-- Two maps `f, g : C(X, Circle)` with `‖(f x : ℂ) - g x‖ < 2` everywhere have the same class. -/
lemma circle_inv_mul_mem_slitPlane_of_norm_sub_lt_two {u v : Circle}
    (h : ‖(u : ℂ) - (v : ℂ)‖ < 2) : ((u⁻¹ * v : Circle) : ℂ) ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  by_cases him : (((u⁻¹ * v : Circle) : ℂ)).im = 0
  · left
    have hnorm : ‖((u⁻¹ * v : Circle) : ℂ)‖ = 1 := Circle.norm_coe _
    have hsq : (((u⁻¹ * v : Circle) : ℂ)).re ^ 2 = 1 := by
      have hn2 := Complex.normSq_eq_norm_sq (((u⁻¹ * v : Circle) : ℂ))
      rw [Complex.normSq_apply, him, mul_zero, add_zero, hnorm, one_pow] at hn2
      linarith [sq (((u⁻¹ * v : Circle) : ℂ)).re]
    have hne : ((u⁻¹ * v : Circle) : ℂ) ≠ -1 := by
      intro heq
      have hvu : (v : ℂ) = -(u : ℂ) := by
        have hmul : (u : ℂ) * ((u⁻¹ * v : Circle) : ℂ) = (v : ℂ) := by
          have : u * (u⁻¹ * v) = v := by simp
          simpa [Circle.coe_mul] using congrArg Subtype.val this
        rw [heq, mul_neg, mul_one] at hmul
        exact hmul.symm
      rw [hvu, sub_neg_eq_add, ← two_smul ℝ (u : ℂ), norm_smul, Real.norm_eq_abs,
        abs_of_pos (by norm_num : (0 : ℝ) < 2), Circle.norm_coe, mul_one] at h
      exact lt_irrefl 2 h
    rcases sq_eq_one_iff.mp hsq with h1 | hm1
    · linarith
    · exfalso; apply hne
      exact Complex.ext (by simpa using hm1) (by simpa using him)
  · right; exact him

lemma circle_exp_arg_eq {u : Circle} : Circle.exp (Complex.arg (u : ℂ)) = u := by
  apply Subtype.ext
  have h := Complex.norm_mul_exp_arg_mul_I (u : ℂ)
  rw [Circle.norm_coe, Complex.ofReal_one, one_mul] at h
  simpa [Circle.coe_exp] using h

lemma circle_exp_eq_iff (x y : ℝ) :
    Circle.exp x = Circle.exp y ↔ ∃ k : ℤ, x - y = k * (2 * Real.pi) := by
  constructor
  · intro h
    have h1 : Complex.exp ((x - y : ℝ) * Complex.I) = 1 := by
      have hc : Complex.exp ((x : ℂ) * Complex.I) = Complex.exp ((y : ℂ) * Complex.I) := by
        simpa [Circle.coe_exp] using congrArg Subtype.val h
      rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub, hc, div_self (Complex.exp_ne_zero _)]
    rw [Complex.exp_eq_one_iff] at h1
    rcases h1 with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have hmul : ((x - y : ℝ) : ℂ) * Complex.I = ((k * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
      rw [hk]; push_cast; ring
    have hci := mul_right_cancel₀ Complex.I_ne_zero hmul
    exact Complex.ofReal_injective hci
  · rintro ⟨k, hk⟩
    apply Subtype.ext
    have h1 : Complex.exp (((x - y : ℝ) : ℂ) * Complex.I) = 1 := by
      rw [Complex.exp_eq_one_iff]
      refine ⟨k, ?_⟩
      rw [hk]; push_cast; ring
    rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub, div_eq_one_iff_eq (Complex.exp_ne_zero _)] at h1
    simpa [Circle.coe_exp] using h1

lemma circle_eq_of_norm_sub_lt_two {X : Type*} [TopologicalSpace X]
    {f g : C(X, Circle)} (h : ∀ x, ‖(f x : ℂ) - (g x : ℂ)‖ < 2) :
    (QuotientGroup.mk f : Bruschlinsky X) = QuotientGroup.mk g := by
  rw [QuotientGroup.eq]
  change f⁻¹ * g ∈ NullHomotopic X
  refine ⟨⟨fun x => Complex.arg (((f⁻¹ * g) x : Circle) : ℂ), ?_⟩, fun x => ?_⟩
  · rw [continuous_iff_continuousAt]
    intro x
    have hmem : (((f⁻¹ * g) x : Circle) : ℂ) ∈ Complex.slitPlane :=
      circle_inv_mul_mem_slitPlane_of_norm_sub_lt_two (h x)
    have hc : Continuous (fun y : X => (((f⁻¹ * g) y : Circle) : ℂ)) :=
      continuous_subtype_val.comp (f⁻¹ * g).continuous
    exact (Complex.continuousAt_arg hmem).comp_of_eq hc.continuousAt rfl
  · exact circle_exp_arg_eq.symm

lemma circle_mul_mem_slitPlane_of_norm_sub_lt {u v : Circle}
    (h : ‖(u : ℂ) - (v : ℂ)‖ < 1) : ((u⁻¹ * v : Circle) : ℂ) ∈ Complex.slitPlane :=
  circle_inv_mul_mem_slitPlane_of_norm_sub_lt_two (lt_trans h one_lt_two)

/-- Uniqueness of continuous lifts on a connected space up to a constant multiple of `2π`. -/
lemma lift_sub_eq_const_of_connected {X : Type*} [TopologicalSpace X] [ConnectedSpace X]
    {θ₁ θ₂ : C(X, ℝ)} (h : ∀ x, Circle.exp (θ₁ x) = Circle.exp (θ₂ x)) :
    ∃ k : ℤ, ∀ x, θ₁ x - θ₂ x = k * (2 * Real.pi) := by
  let g : X → ℝ := fun x => (θ₁ x - θ₂ x) / (2 * Real.pi)
  have hg_cont : Continuous g := (θ₁.continuous.sub θ₂.continuous).div_const _
  have hg_int : ∀ x, ∃ k : ℤ, g x = (k : ℝ) := fun x => by
    rcases (circle_exp_eq_iff (θ₁ x) (θ₂ x)).mp (h x) with ⟨k, hk⟩
    exact ⟨k, by simp only [g, hk]; field_simp [Real.pi_ne_zero]⟩
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
  obtain ⟨k₀, hk₀⟩ := hg_int x₀
  have hpre_open : IsOpen (g ⁻¹' {(k₀ : ℝ)}) := by
    have heq : g ⁻¹' {(k₀ : ℝ)} = g ⁻¹' Set.Ioo ((k₀ : ℝ) - 1 / 2) ((k₀ : ℝ) + 1 / 2) := by
      ext x
      simp only [mem_preimage, mem_singleton_iff, mem_Ioo]
      constructor
      · intro hx; rw [hx]; constructor <;> linarith
      · rintro ⟨h1, h2⟩
        rcases hg_int x with ⟨k, hk⟩
        rw [hk] at h1 h2 ⊢
        have hlt1 : (k₀ : ℤ) - 1 < k := by
          have : ((k₀ - 1 : ℤ) : ℝ) < (k : ℝ) := by push_cast; linarith
          exact_mod_cast this
        have hlt2 : k < (k₀ : ℤ) + 1 := by
          have : (k : ℝ) < ((k₀ + 1 : ℤ) : ℝ) := by push_cast; linarith
          exact_mod_cast this
        have hkeq : k = k₀ := by omega
        rw [hkeq]
    rw [heq]
    exact isOpen_Ioo.preimage hg_cont
  have hpre_closed : IsClosed (g ⁻¹' {(k₀ : ℝ)}) := isClosed_singleton.preimage hg_cont
  have hne : (g ⁻¹' {(k₀ : ℝ)}).Nonempty := ⟨x₀, hk₀⟩
  have huniv : g ⁻¹' {(k₀ : ℝ)} = Set.univ :=
    IsClopen.eq_univ ⟨hpre_closed, hpre_open⟩ hne
  refine ⟨k₀, fun x => ?_⟩
  have hx : g x = (k₀ : ℝ) := by
    have : x ∈ g ⁻¹' {(k₀ : ℝ)} := by rw [huniv]; trivial
    exact this
  simp only [g] at hx
  exact (div_eq_iff hpi).mp hx

/-! ### Part 2: Path lifting, path change, and winding number -/

/-- Existence of a continuous real lift for any path `γ : C(Icc (0 : ℝ) 1, Circle)`. -/
lemma exists_path_lift (γ : C(Icc (0 : ℝ) 1, Circle)) :
    ∃ θ : C(Icc (0 : ℝ) 1, ℝ), ∀ t, Circle.exp (θ t) = γ t := by
  have huc : UniformContinuous (fun t : Icc (0 : ℝ) 1 => (γ t : ℂ)) :=
    CompactSpace.uniformContinuous_of_continuous (continuous_subtype_val.comp γ.continuous)
  rw [Metric.uniformContinuous_iff] at huc
  obtain ⟨δ, hδpos, hδ⟩ := huc 1 one_pos
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / δ)
  have hm_pos : 0 < m := by
    by_contra h0
    have hm0 : m = 0 := Nat.eq_zero_of_not_pos h0
    subst hm0
    have : (0 : ℝ) < 1 / δ := div_pos one_pos hδpos
    linarith
  have hstep : (1 : ℝ) / (m : ℝ) < δ := by
    have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
    rw [div_lt_iff₀ hmR]
    have := (div_lt_iff₀ hδpos).mp hm
    linarith
  -- Construct lifts inductively on [0, k / m] for k = 0, ..., m
  have hpt : ∀ k : ℕ, k ≤ m → ((k : ℝ) / (m : ℝ)) ∈ Icc (0 : ℝ) 1 := fun k hk => by
    have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
    exact ⟨div_nonneg (Nat.cast_nonneg k) hmR.le, (div_le_one hmR).mpr (Nat.cast_le.mpr hk)⟩
  have h_ind : ∀ k : ℕ, k ≤ m →
      ∃ θ : Icc (0 : ℝ) 1 → ℝ,
        ContinuousOn θ {t : Icc (0 : ℝ) 1 | (t : ℝ) ≤ (k : ℝ) / (m : ℝ)} ∧
        ∀ t : Icc (0 : ℝ) 1, (t : ℝ) ≤ (k : ℝ) / (m : ℝ) → Circle.exp (θ t) = γ t := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨fun _ => Complex.arg (γ ⟨0, left_mem_Icc.mpr zero_le_one⟩ : ℂ), continuousOn_const, ?_⟩
      intro t ht
      have ht0 : t = ⟨0, left_mem_Icc.mpr zero_le_one⟩ := by
        apply Subtype.ext
        simp only [Nat.cast_zero, zero_div] at ht
        exact le_antisymm ht t.2.1
      rw [ht0]
      exact circle_exp_arg_eq
    | succ k ih =>
      intro hk1
      obtain ⟨θ₀, hθ₀_cont, hθ₀_exp⟩ := ih (Nat.le_of_succ_le hk1)
      let p : Icc (0 : ℝ) 1 := ⟨(k : ℝ) / (m : ℝ), hpt k (Nat.le_of_succ_le hk1)⟩
      let θ : Icc (0 : ℝ) 1 → ℝ := fun t =>
        if (t : ℝ) ≤ (k : ℝ) / (m : ℝ) then θ₀ t
        else θ₀ p + Complex.arg (((γ p)⁻¹ * γ t : Circle) : ℂ)
      have hclose : ∀ t : Icc (0 : ℝ) 1,
          (k : ℝ) / (m : ℝ) ≤ (t : ℝ) → (t : ℝ) ≤ ((k + 1 : ℕ) : ℝ) / (m : ℝ) →
          ‖(γ p : ℂ) - (γ t : ℂ)‖ < 1 := by
        intro t ht1 ht2
        have hdist : dist p t < δ := by
          rw [Subtype.dist_eq, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr ht1)]
          have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
          have : (t : ℝ) - (k : ℝ) / (m : ℝ) ≤ 1 / (m : ℝ) := by
            push_cast at ht2
            rw [add_div] at ht2
            linarith
          linarith
        simpa [dist_eq_norm] using hδ hdist
      have harg_cont : ContinuousOn (fun t : Icc (0 : ℝ) 1 =>
          θ₀ p + Complex.arg (((γ p)⁻¹ * γ t : Circle) : ℂ))
          {t : Icc (0 : ℝ) 1 | (k : ℝ) / (m : ℝ) ≤ (t : ℝ) ∧ (t : ℝ) ≤ ((k + 1 : ℕ) : ℝ) / (m : ℝ)} := by
        intro t ht
        refine ContinuousAt.continuousWithinAt ?_
        refine continuousAt_const.add ?_
        have hmem : (((γ p)⁻¹ * γ t : Circle) : ℂ) ∈ Complex.slitPlane :=
          circle_mul_mem_slitPlane_of_norm_sub_lt (hclose t ht.1 ht.2)
        have hc : Continuous (fun s : Icc (0 : ℝ) 1 => (((γ p)⁻¹ * γ s : Circle) : ℂ)) :=
          continuous_subtype_val.comp (continuous_const.mul γ.continuous)
        exact (Complex.continuousAt_arg hmem).comp_of_eq hc.continuousAt rfl
      have hagree : ∀ t : Icc (0 : ℝ) 1,
          (t : ℝ) ≤ (k : ℝ) / (m : ℝ) → (k : ℝ) / (m : ℝ) ≤ (t : ℝ) →
          θ₀ t = θ₀ p + Complex.arg (((γ p)⁻¹ * γ t : Circle) : ℂ) := by
        intro t ht1 ht2
        have htp : t = p := Subtype.ext (le_antisymm ht1 ht2)
        rw [htp, inv_mul_cancel, Circle.coe_one, Complex.arg_one, add_zero]
      have hS1_closed : IsClosed {t : Icc (0 : ℝ) 1 | (t : ℝ) ≤ (k : ℝ) / (m : ℝ)} :=
        isClosed_le continuous_subtype_val continuous_const
      have hS2_closed : IsClosed {t : Icc (0 : ℝ) 1 | (k : ℝ) / (m : ℝ) ≤ (t : ℝ) ∧
          (t : ℝ) ≤ ((k + 1 : ℕ) : ℝ) / (m : ℝ)} :=
        (isClosed_le continuous_const continuous_subtype_val).inter
          (isClosed_le continuous_subtype_val continuous_const)
      have hunion : {t : Icc (0 : ℝ) 1 | (t : ℝ) ≤ ((k + 1 : ℕ) : ℝ) / (m : ℝ)} ⊆
          {t : Icc (0 : ℝ) 1 | (t : ℝ) ≤ (k : ℝ) / (m : ℝ)} ∪
          {t : Icc (0 : ℝ) 1 | (k : ℝ) / (m : ℝ) ≤ (t : ℝ) ∧ (t : ℝ) ≤ ((k + 1 : ℕ) : ℝ) / (m : ℝ)} := by
        intro t ht
        by_cases hle : (t : ℝ) ≤ (k : ℝ) / (m : ℝ)
        · exact Or.inl hle
        · exact Or.inr ⟨le_of_not_ge hle, ht⟩
      have hθ_c1 : ContinuousOn θ {t : Icc (0 : ℝ) 1 | (t : ℝ) ≤ (k : ℝ) / (m : ℝ)} :=
        hθ₀_cont.congr fun t ht => if_pos ht
      have hθ_c2 : ContinuousOn θ {t : Icc (0 : ℝ) 1 | (k : ℝ) / (m : ℝ) ≤ (t : ℝ) ∧
          (t : ℝ) ≤ ((k + 1 : ℕ) : ℝ) / (m : ℝ)} := by
        refine harg_cont.congr fun t ht => ?_
        simp only [θ]
        split_ifs with hle
        · exact hagree t hle ht.1
        · rfl
      refine ⟨θ, (hθ_c1.union_of_isClosed hθ_c2 hS1_closed hS2_closed).mono hunion, ?_⟩
      intro t ht
      simp only [θ]
      split_ifs with hle
      · exact hθ₀_exp t hle
      · rw [Circle.exp_add, hθ₀_exp p le_rfl, circle_exp_arg_eq, mul_inv_cancel_left]
  obtain ⟨θ, hθ_cont, hθ_exp⟩ := h_ind m le_rfl
  have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
  have huniv : {t : Icc (0 : ℝ) 1 | (t : ℝ) ≤ (m : ℝ) / (m : ℝ)} = Set.univ := by
    ext t; simp [div_self hmR, t.2.2]
  rw [huniv, continuousOn_univ] at hθ_cont
  exact ⟨⟨θ, hθ_cont⟩, fun t => hθ_exp t (by rw [div_self hmR]; exact t.2.2)⟩

/-- The total angle change `θ(1) - θ(0)` of any continuous lift `θ` of `γ : C(Icc 0 1, Circle)`. -/
noncomputable def pathChange (γ : C(Icc (0 : ℝ) 1, Circle)) : ℝ :=
  (exists_path_lift γ).choose ⟨1, right_mem_Icc.mpr zero_le_one⟩ -
  (exists_path_lift γ).choose ⟨0, left_mem_Icc.mpr zero_le_one⟩

lemma pathChange_eq_of_lift {γ : C(Icc (0 : ℝ) 1, Circle)} {θ : C(Icc (0 : ℝ) 1, ℝ)}
    (hθ : ∀ t, Circle.exp (θ t) = γ t) :
    pathChange γ = θ ⟨1, right_mem_Icc.mpr zero_le_one⟩ - θ ⟨0, left_mem_Icc.mpr zero_le_one⟩ := by
  have h1 := (exists_path_lift γ).choose_spec
  obtain ⟨k, hk⟩ := lift_sub_eq_const_of_connected (θ₁ := (exists_path_lift γ).choose) (θ₂ := θ)
    (fun t => (h1 t).trans (hθ t).symm)
  have h0 := hk ⟨0, left_mem_Icc.mpr zero_le_one⟩
  have h1' := hk ⟨1, right_mem_Icc.mpr zero_le_one⟩
  simp only [pathChange]
  linarith

lemma pathChange_mul (γ₁ γ₂ : C(Icc (0 : ℝ) 1, Circle)) :
    pathChange (γ₁ * γ₂) = pathChange γ₁ + pathChange γ₂ := by
  obtain ⟨θ₁, hθ₁⟩ := exists_path_lift γ₁
  obtain ⟨θ₂, hθ₂⟩ := exists_path_lift γ₂
  have h12 : ∀ t, Circle.exp ((θ₁ + θ₂) t) = (γ₁ * γ₂) t := fun t => by
    simp [Circle.exp_add, hθ₁ t, hθ₂ t]
  rw [pathChange_eq_of_lift h12, pathChange_eq_of_lift hθ₁, pathChange_eq_of_lift hθ₂]
  simp; ring

lemma pathChange_inv (γ : C(Icc (0 : ℝ) 1, Circle)) :
    pathChange γ⁻¹ = -pathChange γ := by
  obtain ⟨θ, hθ⟩ := exists_path_lift γ
  have hinv : ∀ t, Circle.exp ((-θ) t) = γ⁻¹ t := fun t => by
    simp [Circle.exp_neg, hθ t]
  rw [pathChange_eq_of_lift hinv, pathChange_eq_of_lift hθ]
  simp; ring

lemma pathChange_zpow (γ : C(Icc (0 : ℝ) 1, Circle)) (n : ℤ) :
    pathChange (γ ^ n) = (n : ℝ) * pathChange γ := by
  induction n using Int.induction_on with
  | zero =>
    rw [zpow_zero, Int.cast_zero, zero_mul]
    simpa using pathChange_eq_of_lift (γ := 1) (θ := 0) (fun t => by simp)
  | succ k ih =>
    rw [zpow_add_one, pathChange_mul, ih]
    push_cast; ring
  | pred k ih =>
    rw [zpow_sub_one, pathChange_mul, pathChange_inv, ih]
    push_cast; ring

lemma pathChange_finset_prod {ι : Type*} (s : Finset ι) (γ : ι → C(Icc (0 : ℝ) 1, Circle)) :
    pathChange (∏ i ∈ s, γ i) = ∑ i ∈ s, pathChange (γ i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty]
    simpa using pathChange_eq_of_lift (γ := 1) (θ := 0) (fun t => by simp)
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, pathChange_mul, ih]

lemma pathChange_exp (φ : C(Icc (0 : ℝ) 1, ℝ)) :
    pathChange (Circle.exp.comp φ) =
      φ ⟨1, right_mem_Icc.mpr zero_le_one⟩ - φ ⟨0, left_mem_Icc.mpr zero_le_one⟩ :=
  pathChange_eq_of_lift (θ := φ) (fun _ => rfl)

lemma pathChange_const (c : Circle) :
    pathChange (ContinuousMap.const (Icc (0 : ℝ) 1) c) = 0 := by
  have h := pathChange_eq_of_lift (γ := ContinuousMap.const _ c)
    (θ := ContinuousMap.const _ (Complex.arg (c : ℂ))) (fun _ => circle_exp_arg_eq)
  simpa using h

lemma pathChange_exp_circle :
    pathChange ⟨fun t : Icc (0 : ℝ) 1 => Circle.exp (2 * Real.pi * (t : ℝ)),
      Circle.exp.continuous.comp (continuous_const.mul continuous_subtype_val)⟩ = 2 * Real.pi := by
  have h := pathChange_eq_of_lift
    (γ := ⟨fun t : Icc (0 : ℝ) 1 => Circle.exp (2 * Real.pi * (t : ℝ)),
      Circle.exp.continuous.comp (continuous_const.mul continuous_subtype_val)⟩)
    (θ := ⟨fun t : Icc (0 : ℝ) 1 => 2 * Real.pi * (t : ℝ),
      continuous_const.mul continuous_subtype_val⟩)
    (fun _ => rfl)
  simpa using h

lemma circle_exp_pathChange (γ : C(Icc (0 : ℝ) 1, Circle)) :
    Circle.exp (pathChange γ) =
      (γ ⟨0, left_mem_Icc.mpr zero_le_one⟩)⁻¹ * γ ⟨1, right_mem_Icc.mpr zero_le_one⟩ := by
  obtain ⟨θ, hθ⟩ := exists_path_lift γ
  rw [pathChange_eq_of_lift hθ, sub_eq_add_neg, Circle.exp_add, Circle.exp_neg, hθ, hθ, mul_comm]

/-- Reversing a path negates `pathChange`. -/
lemma pathChange_reverse (γ : C(Icc (0 : ℝ) 1, Circle)) :
    pathChange (γ.comp ⟨fun t : Icc (0 : ℝ) 1 => ⟨1 - (t : ℝ), by linarith [t.2.2], by linarith [t.2.1]⟩,
      (continuous_const.sub continuous_subtype_val).subtype_mk _⟩) = -pathChange γ := by
  obtain ⟨θ, hθ⟩ := exists_path_lift γ
  let rev : C(Icc (0 : ℝ) 1, Icc (0 : ℝ) 1) :=
    ⟨fun t => ⟨1 - (t : ℝ), by linarith [t.2.2], by linarith [t.2.1]⟩,
      (continuous_const.sub continuous_subtype_val).subtype_mk _⟩
  change pathChange (γ.comp rev) = -pathChange γ
  rw [pathChange_eq_of_lift (γ := γ.comp rev) (θ := θ.comp rev) (fun t => hθ (rev t)),
    pathChange_eq_of_lift hθ]
  have h0 : rev ⟨0, left_mem_Icc.mpr zero_le_one⟩ = ⟨1, right_mem_Icc.mpr zero_le_one⟩ := by
    apply Subtype.ext; simp [rev]
  have h1 : rev ⟨1, right_mem_Icc.mpr zero_le_one⟩ = ⟨0, left_mem_Icc.mpr zero_le_one⟩ := by
    apply Subtype.ext; simp [rev]
  simp only [ContinuousMap.comp_apply, h0, h1]
  ring

/-- Formula for `pathChange` as a finite sum of `Complex.arg` increments when mesh is fine enough. -/
lemma pathChange_eq_sum_arg (γ : C(Icc (0 : ℝ) 1, Circle)) {m : ℕ} (hm : 0 < m)
    (hmesh : ∀ t₁ t₂ : Icc (0 : ℝ) 1, |(t₁ : ℝ) - (t₂ : ℝ)| ≤ 1 / (m : ℝ) →
      ‖(γ t₁ : ℂ) - (γ t₂ : ℂ)‖ < 1) :
    pathChange γ = ∑ k : Fin m,
      Complex.arg (((γ ⟨(k.1 : ℝ) / (m : ℝ),
        div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
        (div_le_one (Nat.cast_pos.mpr hm)).mpr (Nat.cast_le.mpr (Nat.le_of_lt k.2))⟩)⁻¹ *
        γ ⟨((k.1 + 1 : ℕ) : ℝ) / (m : ℝ),
        div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
        (div_le_one (Nat.cast_pos.mpr hm)).mpr (Nat.cast_le.mpr k.2)⟩ : Circle) : ℂ) := by
  obtain ⟨θ, hθ⟩ := exists_path_lift γ
  rw [pathChange_eq_of_lift hθ]
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  let pt : ∀ k : ℕ, k ≤ m → Icc (0 : ℝ) 1 := fun k hk =>
    ⟨(k : ℝ) / (m : ℝ), div_nonneg (Nat.cast_nonneg _) hmR.le,
      (div_le_one hmR).mpr (Nat.cast_le.mpr hk)⟩
  -- On each subinterval [k/m, (k+1)/m], θ(t) - θ(k/m) = arg((γ(k/m))⁻¹ * γ(t))
  have hstep : ∀ k : Fin m,
      θ (pt (k.1 + 1) k.2) - θ (pt k.1 (Nat.le_of_lt k.2)) =
        Complex.arg (((γ (pt k.1 (Nat.le_of_lt k.2)))⁻¹ * γ (pt (k.1 + 1) k.2) : Circle) : ℂ) := by
    intro k
    let p0 := pt k.1 (Nat.le_of_lt k.2)
    let p1 := pt (k.1 + 1) k.2
    let seg : C(Icc (0 : ℝ) 1, Icc (0 : ℝ) 1) :=
      ⟨fun s => ⟨(1 - (s : ℝ)) * (p0 : ℝ) + (s : ℝ) * (p1 : ℝ),
        by
          have h0 : 0 ≤ (p0 : ℝ) := p0.2.1
          have h1 : 0 ≤ (p1 : ℝ) := p1.2.1
          have hs0 : 0 ≤ (s : ℝ) := s.2.1
          have hs1 : 0 ≤ 1 - (s : ℝ) := sub_nonneg.mpr s.2.2
          positivity,
        by
          have h0 : (p0 : ℝ) ≤ 1 := p0.2.2
          have h1 : (p1 : ℝ) ≤ 1 := p1.2.2
          have hs0 : 0 ≤ (s : ℝ) := s.2.1
          have hs1 : 0 ≤ 1 - (s : ℝ) := sub_nonneg.mpr s.2.2
          nlinarith⟩,
        ((continuous_const.sub continuous_subtype_val).mul continuous_const |>.add
          (continuous_subtype_val.mul continuous_const)).subtype_mk _⟩
    have hclose : ∀ s : Icc (0 : ℝ) 1, ‖(γ p0 : ℂ) - (γ (seg s) : ℂ)‖ < 1 := by
      intro s
      apply hmesh
      have hdiff : (seg s : ℝ) - (p0 : ℝ) = (s : ℝ) * (1 / (m : ℝ)) := by
        simp only [seg, ContinuousMap.coe_mk, pt, p0, p1]
        push_cast; field_simp [hmR.ne']; ring
      rw [abs_sub_comm, hdiff, abs_of_nonneg (mul_nonneg s.2.1 (div_nonneg zero_le_one hmR.le))]
      exact mul_le_of_le_one_left (div_nonneg zero_le_one hmR.le) s.2.2
    let ψ : C(Icc (0 : ℝ) 1, ℝ) :=
      ⟨fun s => θ p0 + Complex.arg (((γ p0)⁻¹ * γ (seg s) : Circle) : ℂ), by
        rw [continuous_iff_continuousAt]
        intro s
        refine continuousAt_const.add ?_
        have hmem : (((γ p0)⁻¹ * γ (seg s) : Circle) : ℂ) ∈ Complex.slitPlane :=
          circle_mul_mem_slitPlane_of_norm_sub_lt (hclose s)
        have hc : Continuous (fun r : Icc (0 : ℝ) 1 => (((γ p0)⁻¹ * γ (seg r) : Circle) : ℂ)) :=
          continuous_subtype_val.comp (continuous_const.mul (γ.continuous.comp seg.continuous))
        exact (Complex.continuousAt_arg hmem).comp_of_eq hc.continuousAt rfl⟩
    have hψ_exp : ∀ s : Icc (0 : ℝ) 1, Circle.exp (ψ s) = Circle.exp ((θ.comp seg) s) := by
      intro s
      simp only [ψ, ContinuousMap.coe_mk, ContinuousMap.comp_apply]
      rw [Circle.exp_add, hθ p0, circle_exp_arg_eq, mul_inv_cancel_left, hθ (seg s)]
    obtain ⟨c, hc⟩ := lift_sub_eq_const_of_connected hψ_exp
    have hs0 : seg ⟨0, left_mem_Icc.mpr zero_le_one⟩ = p0 := by
      apply Subtype.ext; simp [seg]
    have hs1 : seg ⟨1, right_mem_Icc.mpr zero_le_one⟩ = p1 := by
      apply Subtype.ext; simp [seg]
    have hc0 := hc ⟨0, left_mem_Icc.mpr zero_le_one⟩
    have hc1 := hc ⟨1, right_mem_Icc.mpr zero_le_one⟩
    simp only [ψ, ContinuousMap.coe_mk, ContinuousMap.comp_apply, hs0, hs1,
      inv_mul_cancel, Circle.coe_one, Complex.arg_one, add_zero, sub_self] at hc0 hc1
    linarith
  have htel : ∀ r : ℕ, (hr : r ≤ m) →
      θ (pt r hr) - θ (pt 0 (Nat.zero_le m)) =
        ∑ k : Fin m, if k.1 < r then
          Complex.arg (((γ (pt k.1 (Nat.le_of_lt k.2)))⁻¹ * γ (pt (k.1 + 1) k.2) : Circle) : ℂ)
        else 0 := by
    intro r
    induction r with
    | zero =>
      intro _; simp
    | succ r ih =>
      intro hr
      have hrm : r < m := hr
      have hr0 : r ≤ m := Nat.le_of_lt hrm
      have hsum_split : (∑ k : Fin m, if k.1 < r + 1 then
            Complex.arg (((γ (pt k.1 (Nat.le_of_lt k.2)))⁻¹ * γ (pt (k.1 + 1) k.2) : Circle) : ℂ)
          else 0) =
          (∑ k : Fin m, if k.1 < r then
            Complex.arg (((γ (pt k.1 (Nat.le_of_lt k.2)))⁻¹ * γ (pt (k.1 + 1) k.2) : Circle) : ℂ)
          else 0) +
          Complex.arg (((γ (pt r hr0))⁻¹ * γ (pt (r + 1) hr) : Circle) : ℂ) := by
        have hpt_eq : ∀ k : Fin m,
            (if k.1 < r + 1 then
              Complex.arg (((γ (pt k.1 (Nat.le_of_lt k.2)))⁻¹ * γ (pt (k.1 + 1) k.2) : Circle) : ℂ)
            else 0) =
            (if k.1 < r then
              Complex.arg (((γ (pt k.1 (Nat.le_of_lt k.2)))⁻¹ * γ (pt (k.1 + 1) k.2) : Circle) : ℂ)
            else 0) +
            (if k = ⟨r, hrm⟩ then
              Complex.arg (((γ (pt r hr0))⁻¹ * γ (pt (r + 1) hr) : Circle) : ℂ)
            else 0) := by
          intro k
          by_cases hlt : k.1 < r
          · have hlt1 : k.1 < r + 1 := Nat.lt_succ_of_lt hlt
            have hne : k ≠ ⟨r, hrm⟩ := fun h => by subst h; exact Nat.lt_irrefl _ hlt
            simp [hlt, hlt1, hne]
          · by_cases heq : k.1 = r
            · have hk_eq : k = ⟨r, hrm⟩ := Fin.ext heq
              subst hk_eq
              simp
            · have hlt1 : ¬ k.1 < r + 1 := by omega
              have hne : k ≠ ⟨r, hrm⟩ := fun h => heq (congrArg Fin.val h)
              simp [hlt, hlt1, hne]
        simp_rw [hpt_eq, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      rw [hsum_split, ← ih hr0, ← hstep ⟨r, hrm⟩]
      ring
  have hfull := htel m le_rfl
  have hp0 : pt 0 (Nat.zero_le m) = ⟨0, left_mem_Icc.mpr zero_le_one⟩ := by
    apply Subtype.ext; simp [pt]
  have hpm : pt m le_rfl = ⟨1, right_mem_Icc.mpr zero_le_one⟩ := by
    apply Subtype.ext; simp [pt, div_self hmR.ne']
  rw [hp0, hpm] at hfull
  rw [hfull]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [k.2, pt]

/-- Homotopy invariance of `pathChange` for free-loop homotopies `H : C(Icc 0 1 × Icc 0 1, Circle)`. -/
lemma pathChange_homotopy_loop (H : C(Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1, Circle))
    (hloop : ∀ s : Icc (0 : ℝ) 1,
      H (s, ⟨0, left_mem_Icc.mpr zero_le_one⟩) = H (s, ⟨1, right_mem_Icc.mpr zero_le_one⟩)) :
    pathChange (H.comp (ContinuousMap.prodMk (ContinuousMap.const _ ⟨0, left_mem_Icc.mpr zero_le_one⟩) (ContinuousMap.id _))) =
    pathChange (H.comp (ContinuousMap.prodMk (ContinuousMap.const _ ⟨1, right_mem_Icc.mpr zero_le_one⟩) (ContinuousMap.id _))) := by
  let slice : Icc (0 : ℝ) 1 → C(Icc (0 : ℝ) 1, Circle) := fun s =>
    H.comp (ContinuousMap.prodMk (ContinuousMap.const _ s) (ContinuousMap.id _))
  -- Show s ↦ pathChange (slice s) is continuous and takes values in 2πℤ
  have huc : UniformContinuous (fun p : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 => (H p : ℂ)) :=
    CompactSpace.uniformContinuous_of_continuous (continuous_subtype_val.comp H.continuous)
  rw [Metric.uniformContinuous_iff] at huc
  obtain ⟨δ, hδpos, hδ⟩ := huc 1 one_pos
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / δ)
  have hm_pos : 0 < m := by
    by_contra h0
    have hm0 : m = 0 := Nat.eq_zero_of_not_pos h0
    subst hm0
    linarith [div_pos one_pos hδpos]
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  have hstep_lt : (1 : ℝ) / (m : ℝ) < δ := by
    rw [div_lt_iff₀ hmR]
    linarith [(div_lt_iff₀ hδpos).mp hm]
  have hclose : ∀ s t₁ t₂ : Icc (0 : ℝ) 1, |(t₁ : ℝ) - (t₂ : ℝ)| ≤ 1 / (m : ℝ) →
      ‖(slice s t₁ : ℂ) - (slice s t₂ : ℂ)‖ < 1 := by
    intro s t₁ t₂ hle
    have hd : dist (s, t₁) (s, t₂) < δ := by
      rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Subtype.dist_eq, Real.dist_eq]
      linarith
    simpa [slice, dist_eq_norm] using hδ hd
  let pt : ∀ k : ℕ, k ≤ m → Icc (0 : ℝ) 1 := fun k hk =>
    ⟨(k : ℝ) / (m : ℝ), div_nonneg (Nat.cast_nonneg _) hmR.le,
      (div_le_one hmR).mpr (Nat.cast_le.mpr hk)⟩
  have hcont_pc : Continuous (fun s : Icc (0 : ℝ) 1 => pathChange (slice s)) := by
    have heq : (fun s : Icc (0 : ℝ) 1 => pathChange (slice s)) = fun s =>
        ∑ k : Fin m, Complex.arg (((slice s (pt k.1 (Nat.le_of_lt k.2)))⁻¹ *
          slice s (pt (k.1 + 1) k.2) : Circle) : ℂ) := by
      ext s
      exact pathChange_eq_sum_arg (slice s) hm_pos (hclose s)
    rw [heq]
    refine continuous_finsetSum Finset.univ fun k _ => ?_
    rw [continuous_iff_continuousAt]
    intro s
    have hnorm : ‖(slice s (pt k.1 (Nat.le_of_lt k.2)) : ℂ) - (slice s (pt (k.1 + 1) k.2) : ℂ)‖ < 1 := by
      apply hclose s
      simp only [pt]
      have : ((k.1 : ℝ) / (m : ℝ)) - (((k.1 + 1 : ℕ) : ℝ) / (m : ℝ)) = -(1 / (m : ℝ)) := by
        push_cast; ring
      rw [this, abs_neg, abs_of_pos (div_pos one_pos hmR)]
    have hmem := circle_mul_mem_slitPlane_of_norm_sub_lt hnorm
    have hmap : Continuous (fun s' : Icc (0 : ℝ) 1 =>
        (((slice s' (pt k.1 (Nat.le_of_lt k.2)))⁻¹ * slice s' (pt (k.1 + 1) k.2) : Circle) : ℂ)) :=
      continuous_subtype_val.comp
        ((H.continuous.comp (continuous_id.prodMk continuous_const)).inv.mul
          (H.continuous.comp (continuous_id.prodMk continuous_const)))
    exact (Complex.continuousAt_arg hmem).comp_of_eq (hmap.continuousAt (x := s)) rfl
  have hint_pc : ∀ s : Icc (0 : ℝ) 1, Circle.exp (pathChange (slice s)) = 1 := by
    intro s
    rw [circle_exp_pathChange]
    have h01 : slice s ⟨0, left_mem_Icc.mpr zero_le_one⟩ = slice s ⟨1, right_mem_Icc.mpr zero_le_one⟩ :=
      hloop s
    rw [h01, inv_mul_cancel]
  obtain ⟨k, hk⟩ := lift_sub_eq_const_of_connected
    (θ₁ := ⟨fun s => pathChange (slice s), hcont_pc⟩)
    (θ₂ := 0) (fun s => by simpa using hint_pc s)
  have h0 := hk ⟨0, left_mem_Icc.mpr zero_le_one⟩
  have h1 := hk ⟨1, right_mem_Icc.mpr zero_le_one⟩
  simp only [ContinuousMap.coe_mk, ContinuousMap.coe_zero, Pi.zero_apply, sub_zero] at h0 h1
  exact h0.trans h1.symm

/-- A continuous map `g : C(S, Circle)` on a convex set `S ⊆ ℂ` has `pathChange (g ∘ γ) = 0` on every loop `γ` in `S`. -/
lemma pathChange_eq_zero_of_convex {S : Set ℂ} (hS : Convex ℝ S)
    (g : C(S, Circle)) (γ : C(Icc (0 : ℝ) 1, S))
    (hloop : γ ⟨0, left_mem_Icc.mpr zero_le_one⟩ = γ ⟨1, right_mem_Icc.mpr zero_le_one⟩) :
    pathChange (g.comp γ) = 0 := by
  let x₀ := γ ⟨0, left_mem_Icc.mpr zero_le_one⟩
  let H : C(Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1, Circle) :=
    ⟨fun p => g ⟨(1 - (p.1 : ℝ)) • (γ p.2 : ℂ) + (p.1 : ℝ) • (x₀ : ℂ),
      hS (γ p.2).2 x₀.2 (sub_nonneg.mpr p.1.2.2) p.1.2.1 (by ring)⟩,
      g.continuous.comp
        ((((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
            (continuous_subtype_val.comp (γ.continuous.comp continuous_snd))).add
          ((continuous_subtype_val.comp continuous_fst).smul continuous_const)).subtype_mk _)⟩
  have hH_loop : ∀ s : Icc (0 : ℝ) 1,
      H (s, ⟨0, left_mem_Icc.mpr zero_le_one⟩) = H (s, ⟨1, right_mem_Icc.mpr zero_le_one⟩) := by
    intro s; simp only [H, ContinuousMap.coe_mk, hloop]
  have hhom := pathChange_homotopy_loop H hH_loop
  have hleft : H.comp (ContinuousMap.prodMk (ContinuousMap.const _ ⟨0, left_mem_Icc.mpr zero_le_one⟩)
      (ContinuousMap.id _)) = g.comp γ := by
    ext t; simp [H]
  have hright : H.comp (ContinuousMap.prodMk (ContinuousMap.const _ ⟨1, right_mem_Icc.mpr zero_le_one⟩)
      (ContinuousMap.id _)) = ContinuousMap.const _ (g x₀) := by
    ext t; simp [H]
  rw [hleft, hright, pathChange_const] at hhom
  exact hhom

/-! ### Part 3: Bounded/unbounded components of `Kᶜ`, direction maps, and `Φ` -/

/-- Normalization map `z ↦ (z - a) / ‖z - a‖` as a point of `Circle` for `z ≠ a`. -/
noncomputable def dirVal (a z : ℂ) (h : z ≠ a) : Circle :=
  ⟨(z - a) / (‖z - a‖ : ℂ), by
    simp only [Submonoid.unitSphere, Submonoid.mem_mk, Subsemigroup.mem_mk,
      mem_sphere_zero_iff_norm, norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
      div_self (norm_ne_zero_iff.mpr (sub_ne_zero.mpr h))]⟩

lemma continuous_dirVal (a : ℂ) :
    Continuous (fun z : {w : ℂ // w ≠ a} => dirVal a z.1 z.2) := by
  refine Continuous.subtype_mk ?_ _
  exact (continuous_subtype_val.sub continuous_const).div
    (Complex.continuous_ofReal.comp (continuous_subtype_val.sub continuous_const).norm)
    (fun z => by
      simp [Complex.ofReal_eq_zero, sub_eq_zero, z.2])

/-- Direction map `dirMap K a : C(K, Circle)` for `a ∉ K`. -/
noncomputable def dirMap (K : Set ℂ) (a : ℂ) (ha : a ∉ K) : C(K, Circle) :=
  ⟨fun z => dirVal a z.1 (fun h => ha (h ▸ z.2)), by
    refine Continuous.subtype_mk ?_ _
    exact (continuous_subtype_val.sub continuous_const).div
      (Complex.continuous_ofReal.comp (continuous_subtype_val.sub continuous_const).norm)
      (fun z => by
        simp only [ne_eq, Complex.ofReal_eq_zero, norm_eq_zero, sub_eq_zero]
        exact fun h => ha (h ▸ z.2))⟩

/-- Its class in `Bruschlinsky K`. -/
noncomputable def dirClass (K : Set ℂ) (a : ℂ) (ha : a ∉ K) : Bruschlinsky K :=
  QuotientGroup.mk (dirMap K a ha)

/-- Moving `a` along a path in `Kᶜ` does not change `dirClass K a`. -/
lemma dirClass_eq_of_joinedIn {K : Set ℂ} (hK : IsCompact K) {a b : ℂ}
    (ha : a ∉ K) (hb : b ∉ K) (hjoin : JoinedIn Kᶜ a b) :
    dirClass K a ha = dirClass K b hb := by
  obtain ⟨γ, hγ⟩ := hjoin
  have hK_cpt : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let F : C(Icc (0 : ℝ) 1 × K, Circle) :=
    ⟨fun p => dirVal (γ p.1) p.2.1 (fun h => hγ p.1 (h ▸ p.2.2)), by
      refine Continuous.subtype_mk ?_ _
      exact ((continuous_subtype_val.comp continuous_snd).sub (γ.continuous.comp continuous_fst)).div
        (Complex.continuous_ofReal.comp
          ((continuous_subtype_val.comp continuous_snd).sub (γ.continuous.comp continuous_fst)).norm)
        (fun p => by
          simp only [ne_eq, Complex.ofReal_eq_zero, norm_eq_zero, sub_eq_zero]
          exact fun h => hγ p.1 (h ▸ p.2.2))⟩
  have huc : UniformContinuous (fun p : Icc (0 : ℝ) 1 × K => (F p : ℂ)) :=
    CompactSpace.uniformContinuous_of_continuous (continuous_subtype_val.comp F.continuous)
  rw [Metric.uniformContinuous_iff] at huc
  obtain ⟨δ, hδpos, hδ⟩ := huc 1 one_pos
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / δ)
  have hm_pos : 0 < m := by
    by_contra h0
    have hm0 : m = 0 := Nat.eq_zero_of_not_pos h0
    subst hm0
    linarith [div_pos one_pos hδpos]
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  have hstep_lt : (1 : ℝ) / (m : ℝ) < δ := by
    rw [div_lt_iff₀ hmR]; linarith [(div_lt_iff₀ hδpos).mp hm]
  let pt : ∀ k : ℕ, k ≤ m → Icc (0 : ℝ) 1 := fun k hk =>
    ⟨(k : ℝ) / (m : ℝ), div_nonneg (Nat.cast_nonneg _) hmR.le,
      (div_le_one hmR).mpr (Nat.cast_le.mpr hk)⟩
  have hstep_eq : ∀ k : ℕ, (hk : k ≤ m) →
      dirClass K (γ (pt 0 (Nat.zero_le m))) (hγ _) = dirClass K (γ (pt k hk)) (hγ _) := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      rw [ih (Nat.le_of_succ_le hk)]
      apply circle_eq_of_norm_sub_lt_two
      intro z
      have hd : dist (pt k (Nat.le_of_succ_le hk), z) (pt (k + 1) hk, z) < δ := by
        rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Subtype.dist_eq, Real.dist_eq]
        simp only [pt]
        have : ((k : ℝ) / (m : ℝ)) - (((k + 1 : ℕ) : ℝ) / (m : ℝ)) = -(1 / (m : ℝ)) := by
          push_cast; ring
        rw [this, abs_neg, abs_of_pos (div_pos one_pos hmR)]
        exact hstep_lt
      have hlt1 : ‖(F (pt k (Nat.le_of_succ_le hk), z) : ℂ) - (F (pt (k + 1) hk, z) : ℂ)‖ < 1 := by
        simpa [dist_eq_norm] using hδ hd
      exact lt_trans hlt1 one_lt_two
  have h0 : γ (pt 0 (Nat.zero_le m)) = a := by
    have : pt 0 (Nat.zero_le m) = 0 := by apply Subtype.ext; simp [pt]
    rw [this, γ.source]
  have h1 : γ (pt m le_rfl) = b := by
    have : pt m le_rfl = 1 := by apply Subtype.ext; simp [pt, div_self hmR.ne']
    rw [this, γ.target]
  have heq := hstep_eq m le_rfl
  convert heq using 1 <;> simp [dirClass, dirMap, h0, h1]

/-- For `‖a‖` strictly larger than all `‖z‖` (`z ∈ K`), `dirClass K a = 1`. -/
lemma dirClass_eq_one_of_gt_norm {K : Set ℂ} {R : ℝ} (hRpos : 0 < R) (hKR : ∀ z ∈ K, ‖z‖ < R)
    {a : ℂ} (haR : R ≤ ‖a‖) (ha : a ∉ K) :
    dirClass K a ha = 1 := by
  have ha0 : a ≠ 0 := by
    intro h0; subst h0; simp at haR; linarith
  have hconst_mem : (QuotientGroup.mk (ContinuousMap.const K (dirVal a 0 ha0.symm)) : Bruschlinsky K) = 1 := by
    rw [QuotientGroup.eq_one_iff]
    exact ⟨ContinuousMap.const K (Complex.arg (dirVal a 0 ha0.symm : ℂ)), fun _ => circle_exp_arg_eq.symm⟩
  rw [← hconst_mem]
  apply circle_eq_of_norm_sub_lt_two
  intro z
  have hzR : ‖z.1‖ < R := hKR z.1 z.2
  have hre : (0 : ℝ) < (((dirVal a 0 ha0.symm)⁻¹ * dirVal a z.1 (fun h => ha (h ▸ z.2)) : Circle) : ℂ).re := by
    have hinv : (((dirVal a 0 ha0.symm)⁻¹ : Circle) : ℂ) = -(star a) / (‖a‖ : ℂ) := by
      rw [Circle.coe_inv_eq_conj]
      simp only [dirVal, zero_sub, norm_neg, map_div₀, map_neg, Complex.conj_ofReal, Complex.star_def]
    have hmul : (((dirVal a 0 ha0.symm)⁻¹ * dirVal a z.1 (fun h => ha (h ▸ z.2)) : Circle) : ℂ) =
        (-(star a) * (z.1 - a)) / ((‖a‖ : ℂ) * (‖z.1 - a‖ : ℂ)) := by
      rw [Circle.coe_mul, hinv]
      simp only [dirVal]
      ring
    rw [hmul]
    have hden_pos : 0 < ‖a‖ * ‖z.1 - a‖ :=
      mul_pos (norm_pos_iff.mpr ha0) (norm_pos_iff.mpr (sub_ne_zero.mpr (fun h => ha (h ▸ z.2))))
    have hden_cast : ((‖a‖ : ℂ) * (‖z.1 - a‖ : ℂ)) = ((‖a‖ * ‖z.1 - a‖ : ℝ) : ℂ) := by push_cast; rfl
    rw [hden_cast, Complex.div_ofReal_re]
    refine div_pos ?_ hden_pos
    have hnum : -(star a) * (z.1 - a) = ((‖a‖ ^ 2 : ℝ) : ℂ) - star a * z.1 := by
      rw [mul_sub, neg_mul, neg_mul, sub_neg_eq_add, add_comm]
      have hsq : star a * a = ((‖a‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
      rw [hsq]; ring
    rw [hnum, Complex.sub_re, Complex.ofReal_re]
    have hbound : (star a * z.1).re ≤ ‖a‖ * ‖z.1‖ := by
      calc (star a * z.1).re ≤ ‖star a * z.1‖ := Complex.re_le_norm _
        _ = ‖a‖ * ‖z.1‖ := by rw [norm_mul, norm_star]
    have hlt : ‖a‖ * ‖z.1‖ < ‖a‖ ^ 2 := by
      rw [sq]
      exact mul_lt_mul_of_pos_left (lt_of_lt_of_le hzR haR) (norm_pos_iff.mpr ha0)
    linarith
  have hsq : ‖(dirVal a z.1 (fun h => ha (h ▸ z.2)) : ℂ) - (dirVal a 0 ha0.symm : ℂ)‖ ^ 2 =
      2 - 2 * (((dirVal a 0 ha0.symm)⁻¹ * dirVal a z.1 (fun h => ha (h ▸ z.2)) : Circle) : ℂ).re := by
    let u := (dirVal a 0 ha0.symm : ℂ)
    let v := (dirVal a z.1 (fun h => ha (h ▸ z.2)) : ℂ)
    have hu : ‖u‖ = 1 := Circle.norm_coe _
    have hv : ‖v‖ = 1 := Circle.norm_coe _
    have huv : (((dirVal a 0 ha0.symm)⁻¹ * dirVal a z.1 (fun h => ha (h ▸ z.2)) : Circle) : ℂ) = star u * v := by
      rw [Circle.coe_mul, Circle.coe_inv_eq_conj]; rfl
    rw [huv, ← Complex.normSq_eq_norm_sq, Complex.normSq_sub, Complex.normSq_eq_norm_sq,
      Complex.normSq_eq_norm_sq, hu, hv]
    have hmul_re : (star u * v).re = (v * star u).re := by rw [mul_comm]
    simp only [Complex.star_def] at hmul_re ⊢
    rw [← hmul_re]
    ring
  have hlt4 : ‖(dirVal a z.1 (fun h => ha (h ▸ z.2)) : ℂ) - (dirVal a 0 ha0.symm : ℂ)‖ ^ 2 < 2 ^ 2 := by
    linarith
  change ‖(dirVal a z.1 (fun h => ha (h ▸ z.2)) : ℂ) - (dirVal a 0 ha0.symm : ℂ)‖ < 2
  nlinarith [norm_nonneg ((dirVal a z.1 (fun h => ha (h ▸ z.2)) : ℂ) - (dirVal a 0 ha0.symm : ℂ))]

/-- For any compact `K ⊆ ℂ`, there is a radius `R > 0` with `K ⊆ Metric.ball 0 R`. -/
lemma exists_pos_ball_superset {K : Set ℂ} (hK : IsCompact K) :
    ∃ R : ℝ, 0 < R ∧ ∀ z ∈ K, ‖z‖ < R := by
  obtain ⟨r, hr⟩ := hK.isBounded.subset_ball (0 : ℂ)
  refine ⟨max r 1, lt_of_lt_of_le one_pos (le_max_right r 1), fun z hz => ?_⟩
  have hzr : ‖z‖ < r := by simpa [Metric.mem_ball, dist_zero_right] using hr hz
  exact lt_of_lt_of_le hzr (le_max_left r 1)

/-- The exterior `{z : ℂ | R ≤ ‖z‖}` is path-connected for `R > 0`. -/
lemma isPathConnected_norm_ge {R : ℝ} (hR : 0 < R) :
    IsPathConnected {z : ℂ | R ≤ ‖z‖} := by
  refine ⟨(R : ℂ), by simp [le_abs_self R], ?_⟩
  intro z hz
  have hz0 : z ≠ 0 := by intro h; subst h; simp at hz; linarith
  have hzn : R ≤ ‖z‖ := hz
  have h1 : JoinedIn {w : ℂ | R ≤ ‖w‖} (R : ℂ) ((‖z‖ : ℝ) : ℂ) := by
    refine ⟨⟨⟨fun t => (((1 - (t : ℝ)) * R + (t : ℝ) * ‖z‖ : ℝ) : ℂ),
      Complex.continuous_ofReal.comp
        (((continuous_const.sub continuous_subtype_val).mul continuous_const).add
          (continuous_subtype_val.mul continuous_const))⟩, by simp, by simp⟩, fun t => ?_⟩
    change R ≤ ‖(((1 - (t : ℝ)) * R + (t : ℝ) * ‖z‖ : ℝ) : ℂ)‖
    rw [Complex.norm_real, Real.norm_eq_abs]
    have hval : R ≤ (1 - (t : ℝ)) * R + (t : ℝ) * ‖z‖ := by nlinarith [t.2.1, t.2.2]
    rw [abs_of_nonneg (le_trans hR.le hval)]
    exact hval
  have h2 : JoinedIn {w : ℂ | R ≤ ‖w‖} ((‖z‖ : ℝ) : ℂ) z := by
    refine ⟨⟨⟨fun t => (‖z‖ : ℂ) * Complex.exp (((t : ℝ) * z.arg : ℝ) * Complex.I),
      continuous_const.mul (Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp (continuous_subtype_val.mul continuous_const)).mul continuous_const))⟩,
      by simp, by simpa using Complex.norm_mul_exp_arg_mul_I z⟩, fun t => ?_⟩
    change R ≤ ‖(‖z‖ : ℂ) * Complex.exp (((t : ℝ) * z.arg : ℝ) * Complex.I)‖
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z),
      Complex.norm_exp_ofReal_mul_I, mul_one]
    exact hzn
  exact h1.trans h2

/-- Every connected component of open `Kᶜ` in `ℂ` is open and path-connected. -/
lemma isOpen_and_pathConnected_of_comp {K : Set ℂ} (hK : IsCompact K)
    (c : ConnectedComponents ↥(Kᶜ)) :
    let U : Set ℂ := Subtype.val '' {x : ↥(Kᶜ) | ConnectedComponents.mk x = c}
    IsOpen U ∧ IsPathConnected U ∧ frontier U ⊆ K := by
  intro U
  obtain ⟨x₀, hx₀⟩ := Quotient.exists_rep c
  have hKc_open : IsOpen (Kᶜ) := hK.isClosed.isOpen_compl
  have hU_eq : U = connectedComponentIn (Kᶜ) x₀.1 := by
    ext z
    simp only [U, mem_image, mem_setOf_eq]
    constructor
    · rintro ⟨y, hy, rfl⟩
      have hsame : ConnectedComponents.mk y = ConnectedComponents.mk x₀ := hy.trans hx₀.symm
      rw [ConnectedComponents.coe_eq_coe] at hsame
      rw [connectedComponentIn_eq_image x₀.2]
      exact ⟨y, hsame ▸ mem_connectedComponent, rfl⟩
    · intro hz
      rw [connectedComponentIn_eq_image x₀.2] at hz
      rcases hz with ⟨y, hy, rfl⟩
      refine ⟨y, ?_, rfl⟩
      rw [← hx₀]
      change ConnectedComponents.mk y = ConnectedComponents.mk x₀
      rw [ConnectedComponents.coe_eq_coe]
      exact (connectedComponent_eq hy).symm
  have hU_open : IsOpen U := by
    rw [hU_eq]
    exact hKc_open.connectedComponentIn
  have hU_conn : IsConnected U := by
    rw [hU_eq]
    exact isConnected_connectedComponentIn_iff.mpr x₀.2
  have hU_pc : IsPathConnected U := (hU_open.isConnected_iff_isPathConnected).mp hU_conn
  have hU_front : frontier U ⊆ K := by
    intro z hz
    by_contra hzK
    have hzKc : z ∈ Kᶜ := hzK
    have hU_rel_closed : closure U ∩ Kᶜ = U := by
      refine Subset.antisymm ?_ (subset_inter subset_closure (by rw [hU_eq]; exact connectedComponentIn_subset _ _))
      intro w ⟨hwcl, hwKc⟩
      have hW_open : IsOpen (connectedComponentIn Kᶜ w) := hKc_open.connectedComponentIn
      have hW_nhds : connectedComponentIn Kᶜ w ∈ 𝓝 w := hW_open.mem_nhds (mem_connectedComponentIn hwKc)
      obtain ⟨y, hyW, hyU⟩ := (mem_closure_iff_nhds.mp hwcl) _ hW_nhds
      rw [hU_eq] at hyU ⊢
      have heq_cc : connectedComponentIn Kᶜ w = connectedComponentIn Kᶜ x₀.1 :=
        (connectedComponentIn_eq hyW).trans (connectedComponentIn_eq hyU).symm
      rw [← heq_cc]
      exact mem_connectedComponentIn hwKc
    have hzU : z ∈ U := hU_rel_closed ▸ ⟨hz.1, hzKc⟩
    exact hz.2 (hU_open.interior_eq.symm ▸ hzU)
  exact ⟨hU_open, hU_pc, hU_front⟩

/-- The unique unbounded connected component of `Kᶜ`. -/
noncomputable def unboundedComp {K : Set ℂ} (hK : IsCompact K) : ConnectedComponents ↥(Kᶜ) :=
  let R := (exists_pos_ball_superset hK).choose
  let hR := (exists_pos_ball_superset hK).choose_spec
  ConnectedComponents.mk ⟨(R : ℂ), fun h => by
    have := hR.2 (R : ℂ) h
    rw [Complex.norm_real, Real.norm_of_nonneg hR.1.le] at this
    exact lt_irrefl R this⟩

/-- Every `z` with `‖z‖ ≥ R` (where `K ⊆ ball 0 R`) lies in `unboundedComp hK`. -/
lemma mem_unboundedComp_of_norm_ge {K : Set ℂ} (hK : IsCompact K)
    {R : ℝ} (hRpos : 0 < R) (hKR : ∀ z ∈ K, ‖z‖ < R) {z : ℂ} (hzR : R ≤ ‖z‖) (hz : z ∉ K) :
    ConnectedComponents.mk (⟨z, hz⟩ : ↥(Kᶜ)) = unboundedComp hK := by
  set R₀ := (exists_pos_ball_superset hK).choose
  have hR₀ := (exists_pos_ball_superset hK).choose_spec
  set R₁ := max R R₀
  have hR₁_pos : 0 < R₁ := lt_of_lt_of_le hRpos (le_max_left R R₀)
  have hsubR : {w : ℂ | R ≤ ‖w‖} ⊆ Kᶜ := fun w hw hK' => not_lt_of_ge hw (hKR w hK')
  have hsubR₀ : {w : ℂ | R₀ ≤ ‖w‖} ⊆ Kᶜ := fun w hw hK' => not_lt_of_ge hw (hR₀.2 w hK')
  have hR1_geR : R ≤ ‖(R₁ : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_of_nonneg hR₁_pos.le]; exact le_max_left R R₀
  have hR1_geR0 : R₀ ≤ ‖(R₁ : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_of_nonneg hR₁_pos.le]; exact le_max_right R R₀
  have hR0_geR0 : R₀ ≤ ‖(R₀ : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_of_nonneg hR₀.1.le]
  have hj1 : JoinedIn Kᶜ z (R₁ : ℂ) :=
    ((isPathConnected_norm_ge hRpos).joinedIn z hzR (R₁ : ℂ) hR1_geR).mono hsubR
  have hj2 : JoinedIn Kᶜ (R₁ : ℂ) (R₀ : ℂ) :=
    ((isPathConnected_norm_ge hR₀.1).joinedIn (R₁ : ℂ) hR1_geR0 (R₀ : ℂ) hR0_geR0).mono hsubR₀
  have hj := hj1.trans hj2
  have hR0_notK : (R₀ : ℂ) ∉ K := fun h => by
    have := hR₀.2 (R₀ : ℂ) h
    rw [Complex.norm_real, Real.norm_of_nonneg hR₀.1.le] at this
    exact lt_irrefl R₀ this
  have hcc : ConnectedComponents.mk (⟨z, hz⟩ : ↥(Kᶜ)) =
      ConnectedComponents.mk (⟨(R₀ : ℂ), hR0_notK⟩ : ↥(Kᶜ)) := by
    rw [ConnectedComponents.coe_eq_coe]
    obtain ⟨γ, hγ⟩ := hj
    have hsub_rng : Set.range γ ⊆ Kᶜ := by rintro _ ⟨t, rfl⟩; exact hγ t
    have hz_in : z ∈ connectedComponentIn Kᶜ (R₀ : ℂ) :=
      (isPreconnected_range γ.continuous).subset_connectedComponentIn ⟨1, γ.target⟩ hsub_rng ⟨0, γ.source⟩
    rw [connectedComponentIn_eq_image hR0_notK] at hz_in
    rcases hz_in with ⟨y, hy, hyz⟩
    have hy_eq : y = ⟨z, hz⟩ := Subtype.ext hyz
    rw [← hy_eq]
    exact (connectedComponent_eq hy).symm
  exact hcc

/-- Bounded connected components of `Kᶜ`. -/
abbrev BddComp {K : Set ℂ} (hK : IsCompact K) :=
  {c : ConnectedComponents ↥(Kᶜ) // c ≠ unboundedComp hK}

/-- For every `c : BddComp hK`, its points are bounded by any `R` with `K ⊆ ball 0 R`. -/
lemma norm_lt_of_mem_bddComp {K : Set ℂ} (hK : IsCompact K)
    {R : ℝ} (hRpos : 0 < R) (hKR : ∀ z ∈ K, ‖z‖ < R)
    (c : BddComp hK) {z : ↥(Kᶜ)} (hz : ConnectedComponents.mk z = c.1) :
    ‖z.1‖ < R := by
  by_contra hge
  push_neg at hge
  have hinf := mem_unboundedComp_of_norm_ge hK hRpos hKR hge z.2
  exact c.2 (hz.symm.trans hinf)

/-- `dirClass K a` depends only on the connected component of `a` in `Kᶜ`. -/
lemma dirClass_eq_of_same_comp {K : Set ℂ} (hK : IsCompact K) {a b : ℂ}
    (ha : a ∉ K) (hb : b ∉ K)
    (hcomp : ConnectedComponents.mk (⟨a, ha⟩ : ↥(Kᶜ)) = ConnectedComponents.mk (⟨b, hb⟩ : ↥(Kᶜ))) :
    dirClass K a ha = dirClass K b hb := by
  have hpc := (isOpen_and_pathConnected_of_comp hK (ConnectedComponents.mk ⟨a, ha⟩)).2.1
  have haU : a ∈ Subtype.val '' {x : ↥(Kᶜ) | ConnectedComponents.mk x = ConnectedComponents.mk ⟨a, ha⟩} :=
    ⟨⟨a, ha⟩, rfl, rfl⟩
  have hbU : b ∈ Subtype.val '' {x : ↥(Kᶜ) | ConnectedComponents.mk x = ConnectedComponents.mk ⟨a, ha⟩} :=
    ⟨⟨b, hb⟩, hcomp.symm, rfl⟩
  have hsub : Subtype.val '' {x : ↥(Kᶜ) | ConnectedComponents.mk x = ConnectedComponents.mk ⟨a, ha⟩} ⊆ Kᶜ := by
    rintro _ ⟨x, _, rfl⟩; exact x.2
  exact dirClass_eq_of_joinedIn hK ha hb ((hpc.joinedIn a haU b hbU).mono hsub)

/-- For any `a` in the unbounded component of `Kᶜ`, `dirClass K a = 1`. -/
lemma dirClass_eq_one_of_unboundedComp {K : Set ℂ} (hK : IsCompact K) {a : ℂ} (ha : a ∉ K)
    (hinf : ConnectedComponents.mk (⟨a, ha⟩ : ↥(Kᶜ)) = unboundedComp hK) :
    dirClass K a ha = 1 := by
  obtain ⟨R, hRpos, hKR⟩ := exists_pos_ball_superset hK
  have hRnotK : (R : ℂ) ∉ K := fun h => by
    have := hKR (R : ℂ) h
    rw [Complex.norm_real, Real.norm_of_nonneg hRpos.le] at this
    exact lt_irrefl R this
  have hRnorm : R ≤ ‖(R : ℂ)‖ := by rw [Complex.norm_real, Real.norm_of_nonneg hRpos.le]
  have hRinf : ConnectedComponents.mk (⟨(R : ℂ), hRnotK⟩ : ↥(Kᶜ)) = unboundedComp hK :=
    mem_unboundedComp_of_norm_ge hK hRpos hKR hRnorm hRnotK
  rw [dirClass_eq_of_same_comp hK ha hRnotK (hinf.trans hRinf.symm)]
  exact dirClass_eq_one_of_gt_norm hRpos hKR hRnorm hRnotK

/-- Representative point of a connected component of `Kᶜ`. -/
noncomputable def compRep {K : Set ℂ} (c : ConnectedComponents ↥(Kᶜ)) : ↥(Kᶜ) :=
  (Quotient.exists_rep c).choose

lemma compRep_mk {K : Set ℂ} (c : ConnectedComponents ↥(Kᶜ)) :
    ConnectedComponents.mk (compRep c) = c :=
  (Quotient.exists_rep c).choose_spec

/-- The group homomorphism `Φ : (BddComp hK →₀ ℤ) →+ Additive (Bruschlinsky K)`. -/
noncomputable def phi {K : Set ℂ} (hK : IsCompact K) :
    (BddComp hK →₀ ℤ) →+ Additive (Bruschlinsky K) :=
  Finsupp.liftAddHom fun c : BddComp hK =>
    zmultiplesHom (Additive (Bruschlinsky K)) (Additive.ofMul (dirClass K (compRep c.1).1 (compRep c.1).2))

lemma phi_apply_single {K : Set ℂ} (hK : IsCompact K) (c : BddComp hK) (n : ℤ) :
    Additive.toMul (phi hK (Finsupp.single c n)) =
      (dirClass K (compRep c.1).1 (compRep c.1).2) ^ n := by
  simp [phi, zmultiplesHom]

lemma phi_apply_prod {K : Set ℂ} (hK : IsCompact K) (g : BddComp hK →₀ ℤ) :
    Additive.toMul (phi hK g) =
      ∏ c ∈ g.support, (dirClass K (compRep c.1).1 (compRep c.1).2) ^ (g c) := by
  have hsum : g = ∑ c ∈ g.support, Finsupp.single c (g c) := (Finsupp.sum_single g).symm
  conv_lhs => rw [hsum]
  rw [map_sum]
  have hprod : ∀ (s : Finset (BddComp hK)) (f : BddComp hK → Additive (Bruschlinsky K)),
      Additive.toMul (∑ c ∈ s, f c) = ∏ c ∈ s, Additive.toMul (f c) := by
    intro s f
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, toMul_add, ih]
  rw [hprod]
  refine Finset.prod_congr rfl fun c _ => phi_apply_single hK c (g c)

/-! ### Part 4: Injectivity of `Φ` -/

/-- The circle loop `t ↦ a + r * exp(2π i t)`. -/
noncomputable def circleLoop (a : ℂ) (r : ℝ) : C(Icc (0 : ℝ) 1, ℂ) :=
  ⟨fun t => a + (r : ℂ) * (Circle.exp (2 * Real.pi * (t : ℝ)) : ℂ),
    continuous_const.add (continuous_const.mul
      (continuous_subtype_val.comp (Circle.exp.continuous.comp (continuous_const.mul continuous_subtype_val))))⟩

lemma circleLoop_ne_center (a : ℂ) {r : ℝ} (hr : 0 < r) (t : Icc (0 : ℝ) 1) :
    circleLoop a r t ≠ a := by
  simp only [circleLoop, ContinuousMap.coe_mk, ne_eq, add_eq_left, mul_eq_zero,
    Complex.ofReal_eq_zero]
  push_neg
  exact ⟨hr.ne', Circle.coe_ne_zero _⟩

lemma circleLoop_norm_sub (a : ℂ) {r : ℝ} (hr : 0 < r) (t : Icc (0 : ℝ) 1) :
    ‖circleLoop a r t - a‖ = r := by
  simp only [circleLoop, ContinuousMap.coe_mk, add_sub_cancel_left, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg hr.le, Circle.norm_coe, mul_one]

/-- `pathChange` of `dirVal a` along `circleLoop a r` (`r > 0`) is `2π`. -/
lemma pathChange_dirVal_circleLoop_self (a : ℂ) {r : ℝ} (hr : 0 < r) :
    pathChange ⟨fun t => dirVal a (circleLoop a r t) (circleLoop_ne_center a hr t),
      (continuous_dirVal a).comp
        (Continuous.subtype_mk (circleLoop a r).continuous (circleLoop_ne_center a hr))⟩ = 2 * Real.pi := by
  have heq : (⟨fun t => dirVal a (circleLoop a r t) (circleLoop_ne_center a hr t),
      (continuous_dirVal a).comp
        (Continuous.subtype_mk (circleLoop a r).continuous (circleLoop_ne_center a hr))⟩ : C(Icc (0 : ℝ) 1, Circle)) =
      ⟨fun t => Circle.exp (2 * Real.pi * (t : ℝ)),
        Circle.exp.continuous.comp (continuous_const.mul continuous_subtype_val)⟩ := by
    ext t
    change (dirVal a (circleLoop a r t) (circleLoop_ne_center a hr t) : ℂ) =
      (Circle.exp (2 * Real.pi * (t : ℝ)) : ℂ)
    simp only [dirVal, circleLoop, ContinuousMap.coe_mk, add_sub_cancel_left, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg hr.le, Circle.norm_coe, mul_one]
    rw [mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hr.ne')]
  rw [heq]
  exact pathChange_exp_circle

/-- `pathChange` of `dirVal b` along `circleLoop a r` (`r > 0`, `‖b - a‖ > r`) is `0`. -/
lemma pathChange_dirVal_circleLoop_outside {a b : ℂ} {r : ℝ} (hr : 0 < r) (hba : r < ‖b - a‖)
    (hne : ∀ t : Icc (0 : ℝ) 1, circleLoop a r t ≠ b) :
    pathChange ⟨fun t => dirVal b (circleLoop a r t) (hne t),
      (continuous_dirVal b).comp
        (Continuous.subtype_mk (circleLoop a r).continuous hne)⟩ = 0 := by
  let S : Set ℂ := Metric.closedBall a r
  have hS_conv : Convex ℝ S := convex_closedBall a r
  have hb_not_S : b ∉ S := by
    simp only [S, Metric.mem_closedBall, dist_eq_norm, not_le]; exact hba
  let g : C(S, Circle) :=
    ⟨fun z => dirVal b z.1 (fun h => hb_not_S (h ▸ z.2)),
      (continuous_dirVal b).comp
        (Continuous.subtype_mk continuous_subtype_val (fun z (h : z.1 = b) => hb_not_S (h ▸ z.2)))⟩
  have hloop_S : ∀ t : Icc (0 : ℝ) 1, circleLoop a r t ∈ S := fun t => by
    rw [Metric.mem_closedBall, dist_eq_norm, circleLoop_norm_sub a hr t]
  let γ : C(Icc (0 : ℝ) 1, S) :=
    ⟨fun t => ⟨circleLoop a r t, hloop_S t⟩,
      (circleLoop a r).continuous.subtype_mk hloop_S⟩
  have hloop : γ ⟨0, left_mem_Icc.mpr zero_le_one⟩ = γ ⟨1, right_mem_Icc.mpr zero_le_one⟩ := by
    apply Subtype.ext
    simp only [γ, ContinuousMap.coe_mk, circleLoop, mul_zero, mul_one, Circle.exp_zero,
      Circle.exp_two_pi]
  exact pathChange_eq_zero_of_convex hS_conv g γ hloop

/-- Injectivity of `Φ : (BddComp hK →₀ ℤ) →+ Additive (Bruschlinsky K)`. -/
theorem phi_injective {K : Set ℂ} (hK : IsCompact K) : Function.Injective (phi hK) := by
  rw [injective_iff_map_eq_zero]
  intro g hg
  by_contra hg_ne
  have hsupp_ne : g.support.Nonempty := Finsupp.support_nonempty_iff.mpr hg_ne
  obtain ⟨c₀, hc₀⟩ := hsupp_ne
  -- From phi hK g = 0, obtain a continuous lift φ : C(K, ℝ) of ∏ c ∈ g.support, (dirMap a_c)^(g c)
  have hprod_eq : (∏ c ∈ g.support, (dirClass K (compRep c.1).1 (compRep c.1).2) ^ (g c)) = 1 := by
    rw [← phi_apply_prod hK g, hg]; rfl
  let fProd : C(K, Circle) := ∏ c ∈ g.support, (dirMap K (compRep c.1).1 (compRep c.1).2) ^ (g c)
  have hfProd_mk : (QuotientGroup.mk fProd : Bruschlinsky K) = 1 := by
    have : QuotientGroup.mk' (NullHomotopic K) fProd =
        ∏ c ∈ g.support, (dirClass K (compRep c.1).1 (compRep c.1).2) ^ (g c) := by
      simp only [fProd, dirClass, map_prod, map_zpow]; rfl
    exact this.trans hprod_eq
  rw [QuotientGroup.eq_one_iff] at hfProd_mk
  obtain ⟨φ, hφ⟩ := hfProd_mk
  -- Tietze extension of φ : C(K, ℝ) to phiExt : C(ℂ, ℝ)
  obtain ⟨phiExt, hphiExt⟩ := ContinuousMap.exists_restrict_eq hK.isClosed φ
  -- Let U₀ be the open bounded connected component c₀
  let U₀ : Set ℂ := Subtype.val '' {x : ↥(Kᶜ) | ConnectedComponents.mk x = c₀.1}
  have ⟨hU₀_open, _, hU₀_front⟩ := isOpen_and_pathConnected_of_comp hK c₀.1
  let a₀ : ℂ := (compRep c₀.1).1
  have ha₀_U₀ : a₀ ∈ U₀ := ⟨compRep c₀.1, compRep_mk c₀.1, rfl⟩
  -- For d ∈ g.support with d ≠ c₀, compRep d.1 ∉ closure U₀
  have hother_not_cl : ∀ d ∈ g.support, d ≠ c₀ → (compRep d.1).1 ∉ closure U₀ := by
    intro d _ hdc hmem
    let Ud : Set ℂ := Subtype.val '' {x : ↥(Kᶜ) | ConnectedComponents.mk x = d.1}
    have hUd_open := (isOpen_and_pathConnected_of_comp hK d.1).1
    have had_Ud : (compRep d.1).1 ∈ Ud := ⟨compRep d.1, compRep_mk d.1, rfl⟩
    obtain ⟨y, hyUd, hyU₀⟩ := (mem_closure_iff_nhds.mp hmem) Ud (hUd_open.mem_nhds had_Ud)
    rcases hyUd with ⟨x₁, hx₁, rfl⟩
    rcases hyU₀ with ⟨x₂, hx₂, hx12⟩
    have hx_eq : x₁ = x₂ := Subtype.ext hx12.symm
    subst hx_eq
    exact hdc (Subtype.ext (hx₁.symm.trans hx₂))
  -- Define G : {z : ℂ // z ≠ a₀} → Circle by gluing ∏ dirVal(a_c)^(g c) on U₀ and exp(phiExt) on U₀ᶜ
  classical
  let F_in : {z : ℂ // z ≠ a₀} → Circle := fun z =>
    (dirVal a₀ z.1 z.2) ^ (g c₀) *
    ∏ c ∈ g.support.erase c₀,
      (if h : z.1 = (compRep c.1).1 then 1 else dirVal (compRep c.1).1 z.1 h) ^ (g c)
  let G : {z : ℂ // z ≠ a₀} → Circle := fun z =>
    if z.1 ∈ U₀ then F_in z else Circle.exp (phiExt z.1)
  have hF_in_agree_cl : ∀ z : {z : ℂ // z ≠ a₀}, z.1 ∈ frontier U₀ →
      F_in z = Circle.exp (phiExt z.1) := by
    intro z hz
    have hzK : z.1 ∈ K := hU₀_front hz
    have hphi_eq : phiExt z.1 = φ ⟨z.1, hzK⟩ := by
      have := congrArg (fun (m : C(K, ℝ)) => m ⟨z.1, hzK⟩) hphiExt
      simpa using this
    rw [hphi_eq, ← hφ ⟨z.1, hzK⟩]
    simp only [fProd, F_in, ContinuousMap.coe_prod, Finset.prod_apply, ContinuousMap.coe_zpow,
      Pi.pow_apply]
    rw [← Finset.mul_prod_erase g.support _ hc₀]
    refine congrArg₂ (· * ·) rfl ?_
    refine Finset.prod_congr rfl fun c hc => ?_
    have hne : z.1 ≠ (compRep c.1).1 := fun h => (compRep c.1).2 (h ▸ hzK)
    simp [hne, dirMap]; rfl
  have hG_cont : Continuous G := by
    let S1 : Set {z : ℂ // z ≠ a₀} := {z | z.1 ∈ closure U₀}
    let S2 : Set {z : ℂ // z ≠ a₀} := {z | z.1 ∉ U₀}
    have hS1_closed : IsClosed S1 := isClosed_closure.preimage continuous_subtype_val
    have hS2_closed : IsClosed S2 := hU₀_open.isClosed_compl.preimage continuous_subtype_val
    have hcov : (Set.univ : Set {z : ℂ // z ≠ a₀}) ⊆ S1 ∪ S2 := fun z _ => by
      by_cases h : z.1 ∈ U₀
      · exact Or.inl (subset_closure h)
      · exact Or.inr h
    have hG_on_S1 : ContinuousOn G S1 := by
      have hF_cont_S1 : ContinuousOn F_in S1 := by
        have h1 : ContinuousOn (fun z : {z : ℂ // z ≠ a₀} => (dirVal a₀ z.1 z.2) ^ (g c₀)) S1 :=
          ((continuous_dirVal a₀).zpow (g c₀)).continuousOn
        have h2 : ContinuousOn (fun z : {z : ℂ // z ≠ a₀} =>
            ∏ c ∈ g.support.erase c₀,
              (if h : z.1 = (compRep c.1).1 then 1 else dirVal (compRep c.1).1 z.1 h) ^ (g c)) S1 := by
          refine continuousOn_finset_prod _ fun c hc => ?_
          have hne_c : ∀ z ∈ S1, z.1 ≠ (compRep c.1).1 := fun z hz heq =>
            hother_not_cl c (Finset.mem_of_mem_erase hc) (Finset.ne_of_mem_erase hc) (heq ▸ hz)
          have hcont_c : ContinuousOn (fun z : {z : ℂ // z ≠ a₀} =>
              if h : z.1 = (compRep c.1).1 then (1 : Circle) else dirVal (compRep c.1).1 z.1 h) S1 := by
            rw [continuousOn_iff_continuous_restrict]
            change Continuous (fun z : S1 =>
              if h : z.1.1 = (compRep c.1).1 then (1 : Circle) else dirVal (compRep c.1).1 z.1.1 h)
            have hfun : (fun z : S1 =>
                if h : z.1.1 = (compRep c.1).1 then (1 : Circle) else dirVal (compRep c.1).1 z.1.1 h) =
                fun z : S1 => dirVal (compRep c.1).1 z.1.1 (hne_c z.1 z.2) := by
              funext z; simp [hne_c z.1 z.2]
            rw [hfun]
            exact (continuous_dirVal (compRep c.1).1).comp
              (Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val)
                (fun z => hne_c z.1 z.2))
          exact hcont_c.zpow (g c)
        exact h1.mul h2
      refine hF_cont_S1.congr fun z hz => ?_
      simp only [G]
      split_ifs with hzU
      · rfl
      · exact (hF_in_agree_cl z ⟨hz, fun hint => hzU (interior_subset hint)⟩).symm
    have hG_on_S2 : ContinuousOn G S2 := by
      refine (Circle.exp.continuous.comp (phiExt.continuous.comp continuous_subtype_val)).continuousOn.congr fun z hz => ?_
      have hz' : z.1 ∉ U₀ := hz
      simp [G, hz']
    rw [← continuousOn_univ]
    exact (hG_on_S1.union_of_isClosed hG_on_S2 hS1_closed hS2_closed).mono hcov
  -- Now choose ε > 0 with closedBall a₀ ε ⊆ U₀, and R' > R + ‖a₀‖ so sphere a₀ R' ⊆ U₀ᶜ
  obtain ⟨ε, hεpos, hεsub⟩ := Metric.isOpen_iff.mp hU₀_open a₀ ha₀_U₀
  set r₀ := ε / 2
  have hr₀_pos : 0 < r₀ := half_pos hεpos
  have hcb_U₀ : Metric.closedBall a₀ r₀ ⊆ U₀ :=
    (Metric.closedBall_subset_ball (half_lt_self hεpos)).trans hεsub
  obtain ⟨R, hRpos, hKR⟩ := exists_pos_ball_superset hK
  set R₁ := R + ‖a₀‖ + 1
  have hR₁_pos : 0 < R₁ := by positivity
  have hsph_not_U₀ : ∀ z : ℂ, ‖z - a₀‖ = R₁ → z ∉ U₀ := by
    intro z hz hU
    rcases hU with ⟨x, hx, rfl⟩
    have hlt := norm_lt_of_mem_bddComp hK hRpos hKR c₀ hx
    have htri : ‖x.1 - a₀‖ ≤ ‖x.1‖ + ‖a₀‖ := norm_sub_le _ _
    linarith
  -- Radial homotopy H(s, t) = G(circleLoop a₀ ((1 - s) * r₀ + s * R₁) t)
  have hrad_pos : ∀ s : Icc (0 : ℝ) 1, 0 < (1 - (s : ℝ)) * r₀ + (s : ℝ) * R₁ := fun s => by
    by_cases hs : (s : ℝ) = 0
    · simp [hs, hr₀_pos]
    · have hs_pos : 0 < (s : ℝ) := lt_of_le_of_ne s.2.1 (Ne.symm hs)
      have h1 : 0 ≤ (1 - (s : ℝ)) * r₀ := mul_nonneg (sub_nonneg.mpr s.2.2) hr₀_pos.le
      have h2 : 0 < (s : ℝ) * R₁ := mul_pos hs_pos hR₁_pos
      linarith
  let H : C(Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1, Circle) :=
    ⟨fun p => G ⟨circleLoop a₀ ((1 - (p.1 : ℝ)) * r₀ + (p.1 : ℝ) * R₁) p.2,
      circleLoop_ne_center a₀ (hrad_pos p.1) p.2⟩,
      hG_cont.comp (Continuous.subtype_mk
        (continuous_const.add
          ((Complex.continuous_ofReal.comp
            (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul continuous_const).add
              ((continuous_subtype_val.comp continuous_fst).mul continuous_const))).mul
            (continuous_subtype_val.comp
              (Circle.exp.continuous.comp (continuous_const.mul (continuous_subtype_val.comp continuous_snd)))))) _)⟩
  have hH_loop : ∀ s : Icc (0 : ℝ) 1,
      H (s, ⟨0, left_mem_Icc.mpr zero_le_one⟩) = H (s, ⟨1, right_mem_Icc.mpr zero_le_one⟩) := by
    intro s
    simp only [H, ContinuousMap.coe_mk]
    congr 1; apply Subtype.ext
    simp [circleLoop, Circle.exp_two_pi]
  have hhom := pathChange_homotopy_loop H hH_loop
  -- Evaluate RHS (s = 1): on sphere(a₀, R₁) ⊆ U₀ᶜ, G = Circle.exp ∘ phiExt, so pathChange = 0
  have hRHS : pathChange (H.comp (ContinuousMap.prodMk (ContinuousMap.const _ ⟨1, right_mem_Icc.mpr zero_le_one⟩)
      (ContinuousMap.id _))) = 0 := by
    let φ_loop : C(Icc (0 : ℝ) 1, ℝ) := phiExt.comp (circleLoop a₀ R₁)
    have hEq : H.comp (ContinuousMap.prodMk (ContinuousMap.const _ ⟨1, right_mem_Icc.mpr zero_le_one⟩)
        (ContinuousMap.id _)) = Circle.exp.comp φ_loop := by
      ext t
      have hnot : circleLoop a₀ R₁ t ∉ U₀ := hsph_not_U₀ _ (circleLoop_norm_sub a₀ hR₁_pos t)
      simp [H, G, hnot, φ_loop]
    rw [hEq, pathChange_exp]
    simp [φ_loop, circleLoop, Circle.exp_two_pi]
  -- Evaluate LHS (s = 0): on sphere(a₀, r₀) ⊆ U₀, G = F_in, so pathChange = (g c₀) * 2π
  have hLHS : pathChange (H.comp (ContinuousMap.prodMk (ContinuousMap.const _ ⟨0, left_mem_Icc.mpr zero_le_one⟩)
      (ContinuousMap.id _))) = (g c₀ : ℝ) * (2 * Real.pi) := by
    have hloop_in_U₀ : ∀ t : Icc (0 : ℝ) 1, circleLoop a₀ r₀ t ∈ U₀ := fun t =>
      hcb_U₀ (by rw [Metric.mem_closedBall, dist_eq_norm, circleLoop_norm_sub a₀ hr₀_pos t])
    have hother_gt : ∀ c ∈ g.support.erase c₀, r₀ < ‖(compRep c.1).1 - a₀‖ := by
      intro c hc
      by_contra hle
      push_neg at hle
      have hmem : (compRep c.1).1 ∈ U₀ := hcb_U₀ (by simpa [Metric.mem_closedBall, dist_eq_norm] using hle)
      exact hother_not_cl c (Finset.mem_of_mem_erase hc) (Finset.ne_of_mem_erase hc) (subset_closure hmem)
    have hother_ne : ∀ c ∈ g.support.erase c₀, ∀ t : Icc (0 : ℝ) 1, circleLoop a₀ r₀ t ≠ (compRep c.1).1 := by
      intro c hc t heq
      have h1 := circleLoop_norm_sub a₀ hr₀_pos t
      rw [heq] at h1
      linarith [hother_gt c hc]
    let γ₀ : C(Icc (0 : ℝ) 1, Circle) :=
      ⟨fun t => dirVal a₀ (circleLoop a₀ r₀ t) (circleLoop_ne_center a₀ hr₀_pos t),
        (continuous_dirVal a₀).comp
          (Continuous.subtype_mk (circleLoop a₀ r₀).continuous (circleLoop_ne_center a₀ hr₀_pos))⟩
    let γc : ∀ c : BddComp hK, c ∈ g.support.erase c₀ → C(Icc (0 : ℝ) 1, Circle) := fun c hc =>
      ⟨fun t => dirVal (compRep c.1).1 (circleLoop a₀ r₀ t) (hother_ne c hc t),
        (continuous_dirVal (compRep c.1).1).comp
          (Continuous.subtype_mk (circleLoop a₀ r₀).continuous (hother_ne c hc))⟩
    have hEq : H.comp (ContinuousMap.prodMk (ContinuousMap.const _ ⟨0, left_mem_Icc.mpr zero_le_one⟩)
        (ContinuousMap.id _)) =
        γ₀ ^ (g c₀) * ∏ c ∈ (g.support.erase c₀).attach, (γc c.1 c.2) ^ (g c.1) := by
      ext t
      have harg : (1 - (0 : ℝ)) * r₀ + (0 : ℝ) * R₁ = r₀ := by ring
      change (G ⟨circleLoop a₀ ((1 - (0 : ℝ)) * r₀ + (0 : ℝ) * R₁) t, _⟩ : ℂ) =
        ((γ₀ ^ (g c₀) * ∏ c ∈ (g.support.erase c₀).attach, (γc c.1 c.2) ^ (g c.1)) t : ℂ)
      congr 1
      simp only [G, F_in, harg, hloop_in_U₀ t, if_true, ContinuousMap.coe_mul,
        ContinuousMap.coe_zpow, ContinuousMap.coe_prod, Pi.mul_apply, Pi.pow_apply,
        Finset.prod_apply]
      congr 1
      rw [← Finset.prod_attach (s := g.support.erase c₀)]
      refine Finset.prod_congr rfl fun c _ => ?_
      simp [hother_ne c.1 c.2 t, γc]
    rw [hEq, pathChange_mul, pathChange_zpow, pathChange_finset_prod,
      pathChange_dirVal_circleLoop_self a₀ hr₀_pos]
    have hrest : (∑ c ∈ (g.support.erase c₀).attach, pathChange ((γc c.1 c.2) ^ (g c.1))) = 0 := by
      refine Finset.sum_eq_zero fun c _ => ?_
      rw [pathChange_zpow, pathChange_dirVal_circleLoop_outside hr₀_pos (hother_gt c.1 c.2) (hother_ne c.1 c.2),
        mul_zero]
    rw [hrest, add_zero]
  rw [hLHS, hRHS] at hhom
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hgc0 : (g c₀ : ℝ) = 0 := (mul_eq_zero.mp hhom).resolve_right hpi
  have hgc0_int : g c₀ = 0 := Int.cast_eq_zero.mp hgc0
  exact (Finsupp.mem_support_iff.mp hc₀) hgc0_int

/-! ### Part 5: Convex lifting, triangle boundaries, and winding number of triangles -/

/-- Straight-line segment path from `p` to `q` in `ℂ`. -/
noncomputable def segPath (p q : ℂ) : C(Icc (0 : ℝ) 1, ℂ) :=
  ⟨fun t => (1 - (t : ℝ)) • p + (t : ℝ) • q,
    ((continuous_const.sub continuous_subtype_val).smul continuous_const).add
      (continuous_subtype_val.smul continuous_const)⟩

lemma segPath_zero (p q : ℂ) : segPath p q ⟨0, left_mem_Icc.mpr zero_le_one⟩ = p := by
  simp [segPath]

lemma segPath_one (p q : ℂ) : segPath p q ⟨1, right_mem_Icc.mpr zero_le_one⟩ = q := by
  simp [segPath]

/-- Any continuous `g : C(T, Circle)` on a compact convex `T ⊆ ℂ` admits a continuous real lift
with prescribed value at `p₀ ∈ T`. -/
lemma exists_lift_of_compact_convex {T : Set ℂ} (hT_cpt : IsCompact T) (hT_conv : Convex ℝ T)
    {p₀ : ℂ} (hp₀ : p₀ ∈ T) (g : C(T, Circle)) {θ₀ : ℝ} (hθ₀ : Circle.exp θ₀ = g ⟨p₀, hp₀⟩) :
    ∃ θ : C(T, ℝ), θ ⟨p₀, hp₀⟩ = θ₀ ∧ ∀ z : T, Circle.exp (θ z) = g z := by
  have : CompactSpace T := isCompact_iff_compactSpace.mp hT_cpt
  let ray : T → C(Icc (0 : ℝ) 1, T) := fun z =>
    ⟨fun t => ⟨(1 - (t : ℝ)) • p₀ + (t : ℝ) • z.1,
      hT_conv hp₀ z.2 (sub_nonneg.mpr t.2.2) t.2.1 (by ring)⟩,
      (((continuous_const.sub continuous_subtype_val).smul continuous_const).add
        (continuous_subtype_val.smul continuous_const)).subtype_mk _⟩
  let H : C(T × Icc (0 : ℝ) 1, Circle) :=
    ⟨fun p => g (ray p.1 p.2),
      g.continuous.comp
        ((((continuous_const.sub (continuous_subtype_val.comp continuous_snd)).smul continuous_const).add
          ((continuous_subtype_val.comp continuous_snd).smul
            (continuous_subtype_val.comp continuous_fst))).subtype_mk _)⟩
  have huc : UniformContinuous (fun p : T × Icc (0 : ℝ) 1 => (H p : ℂ)) :=
    CompactSpace.uniformContinuous_of_continuous (continuous_subtype_val.comp H.continuous)
  rw [Metric.uniformContinuous_iff] at huc
  obtain ⟨δ, hδpos, hδ⟩ := huc 1 one_pos
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / δ)
  have hm_pos : 0 < m := by
    by_contra h0
    have hm0 : m = 0 := Nat.eq_zero_of_not_pos h0
    subst hm0; linarith [div_pos one_pos hδpos]
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  have hstep_lt : (1 : ℝ) / (m : ℝ) < δ := by
    rw [div_lt_iff₀ hmR]; linarith [(div_lt_iff₀ hδpos).mp hm]
  let pt : ∀ k : ℕ, k ≤ m → Icc (0 : ℝ) 1 := fun k hk =>
    ⟨(k : ℝ) / (m : ℝ), div_nonneg (Nat.cast_nonneg _) hmR.le,
      (div_le_one hmR).mpr (Nat.cast_le.mpr hk)⟩
  have hclose : ∀ (z : T) (t₁ t₂ : Icc (0 : ℝ) 1), |(t₁ : ℝ) - (t₂ : ℝ)| ≤ 1 / (m : ℝ) →
      ‖((g.comp (ray z)) t₁ : ℂ) - ((g.comp (ray z)) t₂ : ℂ)‖ < 1 := by
    intro z t₁ t₂ hle
    have hd : dist (z, t₁) (z, t₂) < δ := by
      rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Subtype.dist_eq, Real.dist_eq]
      linarith
    simpa [H, dist_eq_norm] using hδ hd
  have hcont : Continuous (fun z : T => θ₀ + pathChange (g.comp (ray z))) := by
    refine continuous_const.add ?_
    have heq : (fun z : T => pathChange (g.comp (ray z))) = fun z =>
        ∑ k : Fin m, Complex.arg ((((g.comp (ray z)) (pt k.1 (Nat.le_of_lt k.2)))⁻¹ *
          (g.comp (ray z)) (pt (k.1 + 1) k.2) : Circle) : ℂ) := by
      ext z; exact pathChange_eq_sum_arg (g.comp (ray z)) hm_pos (hclose z)
    rw [heq]
    refine continuous_finsetSum Finset.univ fun k _ => ?_
    rw [continuous_iff_continuousAt]
    intro z
    have hnorm : ‖((g.comp (ray z)) (pt k.1 (Nat.le_of_lt k.2)) : ℂ) -
        ((g.comp (ray z)) (pt (k.1 + 1) k.2) : ℂ)‖ < 1 := by
      apply hclose z
      simp only [pt]
      have : ((k.1 : ℝ) / (m : ℝ)) - (((k.1 + 1 : ℕ) : ℝ) / (m : ℝ)) = -(1 / (m : ℝ)) := by
        push_cast; ring
      rw [this, abs_neg, abs_of_pos (div_pos one_pos hmR)]
    have hmem := circle_mul_mem_slitPlane_of_norm_sub_lt hnorm
    have hmap : Continuous (fun z' : T =>
        ((((g.comp (ray z')) (pt k.1 (Nat.le_of_lt k.2)))⁻¹ *
          (g.comp (ray z')) (pt (k.1 + 1) k.2) : Circle) : ℂ)) :=
      continuous_subtype_val.comp
        ((H.continuous.comp (continuous_id.prodMk continuous_const)).inv.mul
          (H.continuous.comp (continuous_id.prodMk continuous_const)))
    exact (Complex.continuousAt_arg hmem).comp_of_eq (hmap.continuousAt (x := z)) rfl
  refine ⟨⟨fun z => θ₀ + pathChange (g.comp (ray z)), hcont⟩, ?_, ?_⟩
  · have hconst : g.comp (ray ⟨p₀, hp₀⟩) = ContinuousMap.const _ (g ⟨p₀, hp₀⟩) := by
      ext t
      change (g ⟨(1 - (t : ℝ)) • p₀ + (t : ℝ) • p₀, _⟩ : ℂ) = (g ⟨p₀, hp₀⟩ : ℂ)
      congr 2; apply Subtype.ext; change (1 - (t : ℝ)) • p₀ + (t : ℝ) • p₀ = p₀
      rw [← add_smul]; simp
    simp only [ContinuousMap.coe_mk, hconst, pathChange_const, add_zero]
  · intro z
    simp only [ContinuousMap.coe_mk]
    rw [Circle.exp_add, hθ₀, circle_exp_pathChange]
    have h0 : ray z ⟨0, left_mem_Icc.mpr zero_le_one⟩ = ⟨p₀, hp₀⟩ := by
      apply Subtype.ext; simp [ray]
    have h1 : ray z ⟨1, right_mem_Icc.mpr zero_le_one⟩ = z := by
      apply Subtype.ext; simp [ray]
    simp only [ContinuousMap.comp_apply, h0, h1, mul_inv_cancel_left]

/-- Closed triangle `conv(p₁, p₂, p₃) ⊆ ℂ`. -/
def triSet (p₁ p₂ p₃ : ℂ) : Set ℂ :=
  {z : ℂ | ∃ a b c : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ a + b + c = 1 ∧
    z = a • p₁ + b • p₂ + c • p₃}

lemma mem_triSet_v1 (p₁ p₂ p₃ : ℂ) : p₁ ∈ triSet p₁ p₂ p₃ :=
  ⟨1, 0, 0, zero_le_one, le_rfl, le_rfl, by ring, by simp⟩

lemma mem_triSet_v2 (p₁ p₂ p₃ : ℂ) : p₂ ∈ triSet p₁ p₂ p₃ :=
  ⟨0, 1, 0, le_rfl, zero_le_one, le_rfl, by ring, by simp⟩

lemma mem_triSet_v3 (p₁ p₂ p₃ : ℂ) : p₃ ∈ triSet p₁ p₂ p₃ :=
  ⟨0, 0, 1, le_rfl, le_rfl, zero_le_one, by ring, by simp⟩

lemma convex_triSet (p₁ p₂ p₃ : ℂ) : Convex ℝ (triSet p₁ p₂ p₃) := by
  rintro x ⟨a₁, b₁, c₁, ha₁, hb₁, hc₁, hsum₁, rfl⟩ y ⟨a₂, b₂, c₂, ha₂, hb₂, hc₂, hsum₂, rfl⟩ s t hs ht hst
  refine ⟨s * a₁ + t * a₂, s * b₁ + t * b₂, s * c₁ + t * c₂,
    by positivity, by positivity, by positivity, by linear_combination s * hsum₁ + t * hsum₂ + hst, ?_⟩
  simp only [Complex.real_smul]
  push_cast; ring

lemma isCompact_triSet (p₁ p₂ p₃ : ℂ) : IsCompact (triSet p₁ p₂ p₃) := by
  let Δ : Set (ℝ × ℝ) := {q | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ 1}
  have hΔ_cpt : IsCompact Δ := by
    have hsub : Δ ⊆ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := fun q hq =>
      ⟨⟨hq.1, by linarith [hq.2.1, hq.2.2]⟩, ⟨hq.2.1, by linarith [hq.1, hq.2.2]⟩⟩
    have hΔ_eq : Δ = {q : ℝ × ℝ | 0 ≤ q.1} ∩ {q : ℝ × ℝ | 0 ≤ q.2} ∩ {q : ℝ × ℝ | q.1 + q.2 ≤ 1} := by
      ext q; simp [Δ]; tauto
    have hclosed : IsClosed Δ := by
      rw [hΔ_eq]
      exact ((isClosed_le continuous_const continuous_fst).inter
        (isClosed_le continuous_const continuous_snd)).inter
        (isClosed_le (continuous_fst.add continuous_snd) continuous_const)
    exact (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset hclosed hsub
  have himg : triSet p₁ p₂ p₃ = (fun q : ℝ × ℝ => (1 - q.1 - q.2) • p₁ + q.1 • p₂ + q.2 • p₃) '' Δ := by
    ext z; constructor
    · rintro ⟨a, b, c, ha, hb, hc, hsum, rfl⟩
      refine ⟨(b, c), ⟨hb, hc, by linarith⟩, ?_⟩
      have ha_eq : a = 1 - b - c := by linarith
      rw [ha_eq]
    · rintro ⟨⟨b, c⟩, ⟨hb, hc, hbc⟩, rfl⟩
      exact ⟨1 - b - c, b, c, by linarith, hb, hc, by ring, rfl⟩
  rw [himg]
  exact hΔ_cpt.image ((((continuous_const.sub continuous_fst).sub continuous_snd).smul continuous_const).add
    (continuous_fst.smul continuous_const) |>.add (continuous_snd.smul continuous_const))

/-- Piecewise-linear boundary loop `p₁ → p₂ → p₃ → p₁` parameterized on `[0, 1]`. -/
noncomputable def triLoop (p₁ p₂ p₃ : ℂ) : C(Icc (0 : ℝ) 1, ℂ) :=
  ⟨fun t =>
    if (t : ℝ) ≤ 1 / 3 then (1 - 3 * (t : ℝ)) • p₁ + (3 * (t : ℝ)) • p₂
    else if (t : ℝ) ≤ 2 / 3 then (2 - 3 * (t : ℝ)) • p₂ + (3 * (t : ℝ) - 1) • p₃
    else (3 - 3 * (t : ℝ)) • p₃ + (3 * (t : ℝ) - 2) • p₁, by
    let S1 : Set (Icc (0 : ℝ) 1) := {t | (t : ℝ) ≤ 1 / 3}
    let S2 : Set (Icc (0 : ℝ) 1) := {t | 1 / 3 ≤ (t : ℝ) ∧ (t : ℝ) ≤ 2 / 3}
    let S3 : Set (Icc (0 : ℝ) 1) := {t | 2 / 3 ≤ (t : ℝ)}
    have hS1 : IsClosed S1 := isClosed_le continuous_subtype_val continuous_const
    have hS2 : IsClosed S2 := (isClosed_le continuous_const continuous_subtype_val).inter
      (isClosed_le continuous_subtype_val continuous_const)
    have hS3 : IsClosed S3 := isClosed_le continuous_const continuous_subtype_val
    have hf1 : Continuous (fun t : Icc (0 : ℝ) 1 => (1 - 3 * (t : ℝ)) • p₁ + (3 * (t : ℝ)) • p₂) := by fun_prop
    have hf2 : Continuous (fun t : Icc (0 : ℝ) 1 => (2 - 3 * (t : ℝ)) • p₂ + (3 * (t : ℝ) - 1) • p₃) := by fun_prop
    have hf3 : Continuous (fun t : Icc (0 : ℝ) 1 => (3 - 3 * (t : ℝ)) • p₃ + (3 * (t : ℝ) - 2) • p₁) := by fun_prop
    have hc1 : ContinuousOn (fun t : Icc (0 : ℝ) 1 =>
        if (t : ℝ) ≤ 1 / 3 then (1 - 3 * (t : ℝ)) • p₁ + (3 * (t : ℝ)) • p₂
        else if (t : ℝ) ≤ 2 / 3 then (2 - 3 * (t : ℝ)) • p₂ + (3 * (t : ℝ) - 1) • p₃
        else (3 - 3 * (t : ℝ)) • p₃ + (3 * (t : ℝ) - 2) • p₁) S1 :=
      hf1.continuousOn.congr fun t ht => if_pos ht
    have hc2 : ContinuousOn (fun t : Icc (0 : ℝ) 1 =>
        if (t : ℝ) ≤ 1 / 3 then (1 - 3 * (t : ℝ)) • p₁ + (3 * (t : ℝ)) • p₂
        else if (t : ℝ) ≤ 2 / 3 then (2 - 3 * (t : ℝ)) • p₂ + (3 * (t : ℝ) - 1) • p₃
        else (3 - 3 * (t : ℝ)) • p₃ + (3 * (t : ℝ) - 2) • p₁) S2 := by
      refine hf2.continuousOn.congr fun t ht => ?_
      split_ifs with h1 h2
      · have heq : (t : ℝ) = 1 / 3 := le_antisymm h1 ht.1
        simp only [Complex.real_smul, heq]; norm_num
      · rfl
      · exact absurd ht.2 h2
    have hc3 : ContinuousOn (fun t : Icc (0 : ℝ) 1 =>
        if (t : ℝ) ≤ 1 / 3 then (1 - 3 * (t : ℝ)) • p₁ + (3 * (t : ℝ)) • p₂
        else if (t : ℝ) ≤ 2 / 3 then (2 - 3 * (t : ℝ)) • p₂ + (3 * (t : ℝ) - 1) • p₃
        else (3 - 3 * (t : ℝ)) • p₃ + (3 * (t : ℝ) - 2) • p₁) S3 := by
      refine hf3.continuousOn.congr fun t ht => ?_
      have h23 : (2 : ℝ) / 3 ≤ t := ht
      split_ifs with h1 h2
      · linarith
      · have heq : (t : ℝ) = 2 / 3 := le_antisymm h2 h23
        simp only [Complex.real_smul, heq]; norm_num
      · rfl
    have hcov : (Set.univ : Set (Icc (0 : ℝ) 1)) ⊆ (S1 ∪ S2) ∪ S3 := fun t _ => by
      by_cases h1 : (t : ℝ) ≤ 1 / 3
      · exact Or.inl (Or.inl h1)
      · by_cases h2 : (t : ℝ) ≤ 2 / 3
        · exact Or.inl (Or.inr ⟨le_of_not_ge h1, h2⟩)
        · exact Or.inr (le_of_not_ge h2)
    rw [← continuousOn_univ]
    exact (((hc1.union_of_isClosed hc2 hS1 hS2).union_of_isClosed hc3 (hS1.union hS2) hS3)).mono hcov⟩

lemma triLoop_mem_triSet (p₁ p₂ p₃ : ℂ) (t : Icc (0 : ℝ) 1) :
    triLoop p₁ p₂ p₃ t ∈ triSet p₁ p₂ p₃ := by
  simp only [triLoop, ContinuousMap.coe_mk]
  split_ifs with h1 h2
  · exact ⟨1 - 3 * (t : ℝ), 3 * (t : ℝ), 0, by linarith, by linarith [t.2.1], le_rfl, by ring, by simp⟩
  · exact ⟨0, 2 - 3 * (t : ℝ), 3 * (t : ℝ) - 1, le_rfl, by linarith, by linarith, by ring, by simp⟩
  · exact ⟨3 * (t : ℝ) - 2, 0, 3 - 3 * (t : ℝ), by linarith, le_rfl, by linarith [t.2.2], by ring, by simp; abel⟩

lemma triLoop_zero (p₁ p₂ p₃ : ℂ) :
    triLoop p₁ p₂ p₃ ⟨0, left_mem_Icc.mpr zero_le_one⟩ = p₁ := by
  simp [triLoop]

lemma triLoop_one (p₁ p₂ p₃ : ℂ) :
    triLoop p₁ p₂ p₃ ⟨1, right_mem_Icc.mpr zero_le_one⟩ = p₁ := by
  simp only [triLoop, ContinuousMap.coe_mk]
  split_ifs with h1 h2
  · norm_num at h1
  · norm_num at h2
  · norm_num

/-- `pathChange` along a `triLoop` equals the sum of the three edge `pathChange`s. -/
lemma pathChange_triLoop_eq_sum {p₁ p₂ p₃ : ℂ} (γ : C(Icc (0 : ℝ) 1, Circle))
    (γ₁₂ γ₂₃ γ₃₁ : C(Icc (0 : ℝ) 1, Circle))
    (h1 : ∀ s : Icc (0 : ℝ) 1, γ ⟨(s : ℝ) / 3, by linarith [s.2.1], by linarith [s.2.2]⟩ = γ₁₂ s)
    (h2 : ∀ s : Icc (0 : ℝ) 1, γ ⟨(1 + (s : ℝ)) / 3, by linarith [s.2.1], by linarith [s.2.2]⟩ = γ₂₃ s)
    (h3 : ∀ s : Icc (0 : ℝ) 1, γ ⟨(2 + (s : ℝ)) / 3, by linarith [s.2.1], by linarith [s.2.2]⟩ = γ₃₁ s) :
    pathChange γ = pathChange γ₁₂ + pathChange γ₂₃ + pathChange γ₃₁ := by
  obtain ⟨θ, hθ⟩ := exists_path_lift γ
  let m1 : C(Icc (0 : ℝ) 1, Icc (0 : ℝ) 1) :=
    ⟨fun s => ⟨(s : ℝ) / 3, by linarith [s.2.1], by linarith [s.2.2]⟩,
      (continuous_subtype_val.div_const 3).subtype_mk _⟩
  let m2 : C(Icc (0 : ℝ) 1, Icc (0 : ℝ) 1) :=
    ⟨fun s => ⟨(1 + (s : ℝ)) / 3, by linarith [s.2.1], by linarith [s.2.2]⟩,
      ((continuous_const.add continuous_subtype_val).div_const 3).subtype_mk _⟩
  let m3 : C(Icc (0 : ℝ) 1, Icc (0 : ℝ) 1) :=
    ⟨fun s => ⟨(2 + (s : ℝ)) / 3, by linarith [s.2.1], by linarith [s.2.2]⟩,
      ((continuous_const.add continuous_subtype_val).div_const 3).subtype_mk _⟩
  rw [pathChange_eq_of_lift hθ,
    pathChange_eq_of_lift (θ := θ.comp m1) (fun s => (hθ (m1 s)).trans (h1 s)),
    pathChange_eq_of_lift (θ := θ.comp m2) (fun s => (hθ (m2 s)).trans (h2 s)),
    pathChange_eq_of_lift (θ := θ.comp m3) (fun s => (hθ (m3 s)).trans (h3 s))]
  have e0 : m1 ⟨0, left_mem_Icc.mpr zero_le_one⟩ = ⟨0, left_mem_Icc.mpr zero_le_one⟩ := by
    apply Subtype.ext; norm_num [m1]
  have e1 : m1 ⟨1, right_mem_Icc.mpr zero_le_one⟩ = m2 ⟨0, left_mem_Icc.mpr zero_le_one⟩ := by
    apply Subtype.ext; norm_num [m1, m2]
  have e2 : m2 ⟨1, right_mem_Icc.mpr zero_le_one⟩ = m3 ⟨0, left_mem_Icc.mpr zero_le_one⟩ := by
    apply Subtype.ext; norm_num [m2, m3]
  have e3 : m3 ⟨1, right_mem_Icc.mpr zero_le_one⟩ = ⟨1, right_mem_Icc.mpr zero_le_one⟩ := by
    apply Subtype.ext; norm_num [m3]
  simp only [ContinuousMap.comp_apply, e0, e1, e2, e3]
  ring

/-- 2D cross product `u.re * v.im - u.im * v.re` in `ℂ`. -/
def cross (u v : ℂ) : ℝ := u.re * v.im - u.im * v.re

lemma cross_self (u : ℂ) : cross u u = 0 := by simp [cross]; ring

lemma cross_antisymm (u v : ℂ) : cross v u = -cross u v := by simp [cross]; ring

lemma cross_add_left (u₁ u₂ v : ℂ) : cross (u₁ + u₂) v = cross u₁ v + cross u₂ v := by
  simp [cross]; ring

lemma cross_add_right (u v₁ v₂ : ℂ) : cross u (v₁ + v₂) = cross u v₁ + cross u v₂ := by
  simp [cross]; ring

lemma cross_smul_left (a : ℝ) (u v : ℂ) : cross (a • u) v = a * cross u v := by
  simp [cross, Complex.real_smul]; ring

lemma cross_smul_right (a : ℝ) (u v : ℂ) : cross u (a • v) = a * cross u v := by
  simp [cross, Complex.real_smul]; ring

lemma ne_zero_of_cross_ne_zero {u v : ℂ} (h : cross u v ≠ 0) : u ≠ 0 ∧ v ≠ 0 := by
  constructor
  · intro h0; subst h0; exact h (by simp [cross])
  · intro h0; subst h0; exact h (by simp [cross])

lemma segPath_ne_zero_of_cross_pos {u v : ℂ} (h : 0 < cross u v) (t : Icc (0 : ℝ) 1) :
    segPath u v t ≠ 0 := by
  intro h0
  by_cases ht : (t : ℝ) = 0
  · have hu : u = 0 := by
      have : segPath u v t = u := by simp [segPath, ht]
      exact this.symm.trans h0
    exact (ne_zero_of_cross_ne_zero h.ne').1 hu
  · have ht_pos : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 (Ne.symm ht)
    have hcr : cross u (segPath u v t) = (t : ℝ) * cross u v := by
      simp only [segPath, ContinuousMap.coe_mk, cross_add_right, cross_smul_right, cross_self,
        mul_zero, zero_add]
    rw [h0] at hcr
    have hcr0 : cross u 0 = 0 := by simp [cross]
    rw [hcr0] at hcr
    have : 0 < (t : ℝ) * cross u v := mul_pos ht_pos h
    linarith

lemma dirVal_zero_inv_mul_im {u v : ℂ} (hu : u ≠ 0) (hv : v ≠ 0) :
    (((dirVal 0 u hu)⁻¹ * dirVal 0 v hv : Circle) : ℂ).im =
      cross u v / (‖u‖ * ‖v‖) := by
  rw [Circle.coe_mul, Circle.coe_inv_eq_conj]
  simp only [dirVal, sub_zero, map_div₀, Complex.conj_ofReal]
  have hden : ((‖u‖ : ℂ) * (‖v‖ : ℂ)) = ((‖u‖ * ‖v‖ : ℝ) : ℂ) := by push_cast; rfl
  have hfrac : (starRingEnd ℂ u / (‖u‖ : ℂ)) * (v / (‖v‖ : ℂ)) =
      (starRingEnd ℂ u * v) / ((‖u‖ * ‖v‖ : ℝ) : ℂ) := by
    rw [← hden]; ring
  rw [hfrac, Complex.div_ofReal_im]
  congr 1
  simp [cross, Complex.mul_im]
  ring

/-- Along a segment `u → v` with `cross u v > 0`, `dirVal 0` has `pathChange = arg((dirVal 0 u)⁻¹ * dirVal 0 v) ∈ (0, π)`. -/
lemma pathChange_dirVal_zero_seg_of_cross_pos {u v : ℂ} (huv : 0 < cross u v) :
    let γ : C(Icc (0 : ℝ) 1, Circle) :=
      ⟨fun t => dirVal 0 (segPath u v t) (segPath_ne_zero_of_cross_pos huv t),
        (continuous_dirVal 0).comp
          (Continuous.subtype_mk (segPath u v).continuous (segPath_ne_zero_of_cross_pos huv))⟩
    let α := Complex.arg (((dirVal 0 u (ne_zero_of_cross_ne_zero huv.ne').1)⁻¹ *
      dirVal 0 v (ne_zero_of_cross_ne_zero huv.ne').2 : Circle) : ℂ)
    pathChange γ = α ∧ 0 < α ∧ α < Real.pi := by
  intro γ α
  have hu : u ≠ 0 := (ne_zero_of_cross_ne_zero huv.ne').1
  have hv : v ≠ 0 := (ne_zero_of_cross_ne_zero huv.ne').2
  have hslit : ∀ t : Icc (0 : ℝ) 1,
      (((dirVal 0 u hu)⁻¹ * γ t : Circle) : ℂ) ∈ Complex.slitPlane := by
    intro t
    rw [Complex.mem_slitPlane_iff]
    by_cases ht : (t : ℝ) = 0
    · left
      have hseg : segPath u v t = u := by simp [segPath, ht]
      have h1 : (dirVal 0 u hu)⁻¹ * γ t = 1 := by
        have hγ : γ t = dirVal 0 u hu := by
          apply Subtype.ext
          change (dirVal 0 (segPath u v t) (segPath_ne_zero_of_cross_pos huv t) : ℂ) = (dirVal 0 u hu : ℂ)
          simp only [dirVal, hseg]
        rw [hγ, inv_mul_cancel]
      rw [h1, Circle.coe_one, Complex.one_re]
      exact one_pos
    · right
      have ht_pos : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 (Ne.symm ht)
      change (((dirVal 0 u hu)⁻¹ * dirVal 0 (segPath u v t) (segPath_ne_zero_of_cross_pos huv t) : Circle) : ℂ).im ≠ 0
      rw [dirVal_zero_inv_mul_im hu (segPath_ne_zero_of_cross_pos huv t)]
      have hcr : cross u (segPath u v t) = (t : ℝ) * cross u v := by
        simp only [segPath, ContinuousMap.coe_mk, cross_add_right, cross_smul_right, cross_self,
          mul_zero, zero_add]
      rw [hcr]
      have hpos : 0 < (t : ℝ) * cross u v / (‖u‖ * ‖segPath u v t‖) :=
        div_pos (mul_pos ht_pos huv)
          (mul_pos (norm_pos_iff.mpr hu) (norm_pos_iff.mpr (segPath_ne_zero_of_cross_pos huv t)))
      exact hpos.ne'
  let θ : C(Icc (0 : ℝ) 1, ℝ) :=
    ⟨fun t => Complex.arg (dirVal 0 u hu : ℂ) + Complex.arg (((dirVal 0 u hu)⁻¹ * γ t : Circle) : ℂ), by
      refine continuous_const.add ?_
      rw [continuous_iff_continuousAt]
      intro t
      have hc : Continuous (fun s : Icc (0 : ℝ) 1 => (((dirVal 0 u hu)⁻¹ * γ s : Circle) : ℂ)) :=
        continuous_subtype_val.comp (continuous_const.mul γ.continuous)
      exact (Complex.continuousAt_arg (hslit t)).comp_of_eq hc.continuousAt rfl⟩
  have hθ_lift : ∀ t, Circle.exp (θ t) = γ t := fun t => by
    simp only [θ, ContinuousMap.coe_mk]
    rw [Circle.exp_add, circle_exp_arg_eq, circle_exp_arg_eq, mul_inv_cancel_left]
  have hpc : pathChange γ = α := by
    rw [pathChange_eq_of_lift hθ_lift]
    have h0 : γ ⟨0, left_mem_Icc.mpr zero_le_one⟩ = dirVal 0 u hu := by
      apply Subtype.ext
      change (dirVal 0 (segPath u v ⟨0, left_mem_Icc.mpr zero_le_one⟩) (segPath_ne_zero_of_cross_pos huv _) : ℂ) = (dirVal 0 u hu : ℂ)
      simp only [dirVal, segPath_zero]
    have h1 : γ ⟨1, right_mem_Icc.mpr zero_le_one⟩ = dirVal 0 v hv := by
      apply Subtype.ext
      change (dirVal 0 (segPath u v ⟨1, right_mem_Icc.mpr zero_le_one⟩) (segPath_ne_zero_of_cross_pos huv _) : ℂ) = (dirVal 0 v hv : ℂ)
      simp only [dirVal, segPath_one]
    simp only [θ, ContinuousMap.coe_mk, h0, h1, inv_mul_cancel, Circle.coe_one, Complex.arg_one,
      add_zero]
    ring
  have him_pos : 0 < (((dirVal 0 u hu)⁻¹ * dirVal 0 v hv : Circle) : ℂ).im := by
    rw [dirVal_zero_inv_mul_im hu hv]
    exact div_pos huv (mul_pos (norm_pos_iff.mpr hu) (norm_pos_iff.mpr hv))
  have hsin_eq : Real.sin α = (((dirVal 0 u hu)⁻¹ * dirVal 0 v hv : Circle) : ℂ).im := by
    have hsin := Complex.sin_arg (((dirVal 0 u hu)⁻¹ * dirVal 0 v hv : Circle) : ℂ)
    rw [Circle.norm_coe, div_one] at hsin
    exact hsin
  have hα_pos : 0 < α := by
    by_contra hle
    have hnonpos : α ≤ 0 := not_lt.mp hle
    have hneg_pi : -Real.pi ≤ α := (Complex.neg_pi_lt_arg _).le
    have hsin_le : Real.sin α ≤ 0 := Real.sin_nonpos_of_nonpos_of_neg_pi_le hnonpos hneg_pi
    linarith
  have hα_lt_pi : α < Real.pi := by
    have hle : α ≤ Real.pi := Complex.arg_le_pi _
    have hne : α ≠ Real.pi := by
      intro heq
      rw [heq, Real.sin_pi] at hsin_eq
      linarith
    exact lt_of_le_of_ne hle hne
  exact ⟨hpc, hα_pos, hα_lt_pi⟩

/-- Core winding number lemma: if `0 = a u₁ + b u₂ + c u₃` (`a, b, c > 0`, `a + b + c = 1`)
and `0 < cross (u₂ - u₁) (u₃ - u₁)`, then `dirVal 0` has `pathChange = 2π` around `triLoop u₁ u₂ u₃`. -/
lemma pathChange_dirVal_zero_triLoop_pos {u₁ u₂ u₃ : ℂ} {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (habc : a + b + c = 1)
    (h0 : a • u₁ + b • u₂ + c • u₃ = 0) (hori : 0 < cross (u₂ - u₁) (u₃ - u₁)) :
    ∀ hne : ∀ t : Icc (0 : ℝ) 1, triLoop u₁ u₂ u₃ t ≠ 0,
      pathChange ⟨fun t => dirVal 0 (triLoop u₁ u₂ u₃ t) (hne t),
        (continuous_dirVal 0).comp
          (Continuous.subtype_mk (triLoop u₁ u₂ u₃).continuous hne)⟩ = 2 * Real.pi := by
  intro hne
  have h12 : cross u₁ u₂ = c * cross (u₂ - u₁) (u₃ - u₁) := by
    have hre : a * u₁.re + b * u₂.re + c * u₃.re = 0 := by
      have := congrArg Complex.re h0; simpa [Complex.real_smul] using this
    have him : a * u₁.im + b * u₂.im + c * u₃.im = 0 := by
      have := congrArg Complex.im h0; simpa [Complex.real_smul] using this
    simp only [cross, Complex.sub_re, Complex.sub_im]
    linear_combination (u₂.im - u₁.im) * hre - (u₂.re - u₁.re) * him -
      (u₁.re * u₂.im - u₁.im * u₂.re) * habc
  have h23 : cross u₂ u₃ = a * cross (u₂ - u₁) (u₃ - u₁) := by
    have hre : a * u₁.re + b * u₂.re + c * u₃.re = 0 := by
      have := congrArg Complex.re h0; simpa [Complex.real_smul] using this
    have him : a * u₁.im + b * u₂.im + c * u₃.im = 0 := by
      have := congrArg Complex.im h0; simpa [Complex.real_smul] using this
    simp only [cross, Complex.sub_re, Complex.sub_im]
    linear_combination (u₃.im - u₂.im) * hre - (u₃.re - u₂.re) * him -
      (u₂.re * u₃.im - u₂.im * u₃.re) * habc
  have h31 : cross u₃ u₁ = b * cross (u₂ - u₁) (u₃ - u₁) := by
    have hre : a * u₁.re + b * u₂.re + c * u₃.re = 0 := by
      have := congrArg Complex.re h0; simpa [Complex.real_smul] using this
    have him : a * u₁.im + b * u₂.im + c * u₃.im = 0 := by
      have := congrArg Complex.im h0; simpa [Complex.real_smul] using this
    simp only [cross, Complex.sub_re, Complex.sub_im]
    linear_combination (u₁.im - u₃.im) * hre - (u₁.re - u₃.re) * him -
      (u₃.re * u₁.im - u₃.im * u₁.re) * habc
  have h12_pos : 0 < cross u₁ u₂ := h12 ▸ mul_pos hc hori
  have h23_pos : 0 < cross u₂ u₃ := h23 ▸ mul_pos ha hori
  have h31_pos : 0 < cross u₃ u₁ := h31 ▸ mul_pos hb hori
  let γ : C(Icc (0 : ℝ) 1, Circle) :=
    ⟨fun t => dirVal 0 (triLoop u₁ u₂ u₃ t) (hne t),
      (continuous_dirVal 0).comp
        (Continuous.subtype_mk (triLoop u₁ u₂ u₃).continuous hne)⟩
  let γ₁₂ : C(Icc (0 : ℝ) 1, Circle) :=
    ⟨fun s => dirVal 0 (segPath u₁ u₂ s) (segPath_ne_zero_of_cross_pos h12_pos s),
      (continuous_dirVal 0).comp
        (Continuous.subtype_mk (segPath u₁ u₂).continuous (segPath_ne_zero_of_cross_pos h12_pos))⟩
  let γ₂₃ : C(Icc (0 : ℝ) 1, Circle) :=
    ⟨fun s => dirVal 0 (segPath u₂ u₃ s) (segPath_ne_zero_of_cross_pos h23_pos s),
      (continuous_dirVal 0).comp
        (Continuous.subtype_mk (segPath u₂ u₃).continuous (segPath_ne_zero_of_cross_pos h23_pos))⟩
  let γ₃₁ : C(Icc (0 : ℝ) 1, Circle) :=
    ⟨fun s => dirVal 0 (segPath u₃ u₁ s) (segPath_ne_zero_of_cross_pos h31_pos s),
      (continuous_dirVal 0).comp
        (Continuous.subtype_mk (segPath u₃ u₁).continuous (segPath_ne_zero_of_cross_pos h31_pos))⟩
  have hsum : pathChange γ = pathChange γ₁₂ + pathChange γ₂₃ + pathChange γ₃₁ := by
    refine pathChange_triLoop_eq_sum (p₁ := u₁) (p₂ := u₂) (p₃ := u₃) γ γ₁₂ γ₂₃ γ₃₁ ?_ ?_ ?_
    · intro s
      apply Subtype.ext
      change (dirVal 0 (triLoop u₁ u₂ u₃ ⟨(s : ℝ) / 3, _⟩) (hne _) : ℂ) =
        (dirVal 0 (segPath u₁ u₂ s) (segPath_ne_zero_of_cross_pos h12_pos s) : ℂ)
      congr 2
      simp only [triLoop, segPath, ContinuousMap.coe_mk]
      rw [if_pos (by linarith [s.2.2])]
      have : 3 * ((s : ℝ) / 3) = (s : ℝ) := by ring
      rw [this]
    · intro s
      apply Subtype.ext
      change (dirVal 0 (triLoop u₁ u₂ u₃ ⟨(1 + (s : ℝ)) / 3, _⟩) (hne _) : ℂ) =
        (dirVal 0 (segPath u₂ u₃ s) (segPath_ne_zero_of_cross_pos h23_pos s) : ℂ)
      congr 2
      simp only [triLoop, segPath, ContinuousMap.coe_mk]
      split_ifs with h1 h2
      · have hs0 : (s : ℝ) = 0 := by linarith [s.2.1]
        rw [hs0]; norm_num
      · have e1 : 2 - 3 * ((1 + (s : ℝ)) / 3) = 1 - (s : ℝ) := by ring
        have e2 : 3 * ((1 + (s : ℝ)) / 3) - 1 = (s : ℝ) := by ring
        rw [e1, e2]
      · linarith [s.2.2]
    · intro s
      apply Subtype.ext
      change (dirVal 0 (triLoop u₁ u₂ u₃ ⟨(2 + (s : ℝ)) / 3, _⟩) (hne _) : ℂ) =
        (dirVal 0 (segPath u₃ u₁ s) (segPath_ne_zero_of_cross_pos h31_pos s) : ℂ)
      congr 2
      simp only [triLoop, segPath, ContinuousMap.coe_mk]
      split_ifs with h1 h2
      · linarith [s.2.1]
      · have hs0 : (s : ℝ) = 0 := by linarith [s.2.1]
        rw [hs0]; norm_num
      · have e1 : 3 - 3 * ((2 + (s : ℝ)) / 3) = 1 - (s : ℝ) := by ring
        have e2 : 3 * ((2 + (s : ℝ)) / 3) - 2 = (s : ℝ) := by ring
        rw [e1, e2]
  have ⟨hp12, hpos12, hlt12⟩ := pathChange_dirVal_zero_seg_of_cross_pos h12_pos
  have ⟨hp23, hpos23, hlt23⟩ := pathChange_dirVal_zero_seg_of_cross_pos h23_pos
  have ⟨hp31, hpos31, hlt31⟩ := pathChange_dirVal_zero_seg_of_cross_pos h31_pos
  have hexp1 : Circle.exp (pathChange γ) = 1 := by
    rw [circle_exp_pathChange]
    have h01 : γ ⟨0, left_mem_Icc.mpr zero_le_one⟩ = γ ⟨1, right_mem_Icc.mpr zero_le_one⟩ := by
      apply Subtype.ext
      change (dirVal 0 (triLoop u₁ u₂ u₃ ⟨0, left_mem_Icc.mpr zero_le_one⟩) (hne _) : ℂ) =
        (dirVal 0 (triLoop u₁ u₂ u₃ ⟨1, right_mem_Icc.mpr zero_le_one⟩) (hne _) : ℂ)
      simp only [dirVal, triLoop_zero, triLoop_one]
    rw [h01, inv_mul_cancel]
  obtain ⟨k, hk⟩ := (circle_exp_eq_iff (pathChange γ) 0).mp (by simpa using hexp1)
  rw [sub_zero] at hk
  have hlow : 0 < (k : ℝ) * (2 * Real.pi) := by rw [← hk, hsum, hp12, hp23, hp31]; linarith
  have hhigh : (k : ℝ) * (2 * Real.pi) < 3 * Real.pi := by rw [← hk, hsum, hp12, hp23, hp31]; linarith
  have hpi : 0 < Real.pi := Real.pi_pos
  have hk_gt : (0 : ℝ) < (k : ℝ) := by nlinarith
  have hk_lt : (k : ℝ) < 2 := by nlinarith
  have hk_eq : k = 1 := by
    have h1 : (0 : ℤ) < k := by exact_mod_cast hk_gt
    have h2 : k < (2 : ℤ) := by exact_mod_cast hk_lt
    omega
  rw [hk, hk_eq]; simp

/-- Reversed orientation version: if `cross (u₂ - u₁) (u₃ - u₁) < 0`, `pathChange = -2π`. -/
lemma pathChange_dirVal_zero_triLoop_neg {u₁ u₂ u₃ : ℂ} {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (habc : a + b + c = 1)
    (h0 : a • u₁ + b • u₂ + c • u₃ = 0) (hori : cross (u₂ - u₁) (u₃ - u₁) < 0) :
    ∀ hne : ∀ t : Icc (0 : ℝ) 1, triLoop u₁ u₂ u₃ t ≠ 0,
      pathChange ⟨fun t => dirVal 0 (triLoop u₁ u₂ u₃ t) (hne t),
        (continuous_dirVal 0).comp
          (Continuous.subtype_mk (triLoop u₁ u₂ u₃).continuous hne)⟩ = -(2 * Real.pi) := by
  intro hne
  have hori' : 0 < cross (u₃ - u₁) (u₂ - u₁) := by rw [cross_antisymm]; linarith
  have h0' : a • u₁ + c • u₃ + b • u₂ = 0 := by rw [← h0]; abel
  have hrev_eq : ∀ t : Icc (0 : ℝ) 1,
      triLoop u₁ u₃ u₂ ⟨1 - (t : ℝ), by linarith [t.2.2], by linarith [t.2.1]⟩ =
        triLoop u₁ u₂ u₃ t := by
    intro t
    simp only [triLoop, ContinuousMap.coe_mk]
    by_cases ht1 : (t : ℝ) < 1 / 3
    · rw [if_neg (by linarith), if_neg (by linarith), if_pos (by linarith)]
      simp only [Complex.real_smul]; push_cast; ring
    · by_cases ht2 : (t : ℝ) = 1 / 3
      · rw [ht2]; norm_num
      · have ht1' : 1 / 3 < (t : ℝ) := lt_of_le_of_ne (not_lt.mp ht1) (Ne.symm ht2)
        by_cases ht3 : (t : ℝ) < 2 / 3
        · rw [if_neg (by linarith), if_pos (by linarith), if_neg (by linarith), if_pos (by linarith)]
          simp only [Complex.real_smul]; push_cast; ring
        · by_cases ht4 : (t : ℝ) = 2 / 3
          · rw [ht4]; norm_num
          · have ht3' : 2 / 3 < (t : ℝ) := lt_of_le_of_ne (not_lt.mp ht3) (Ne.symm ht4)
            rw [if_pos (by linarith), if_neg (by linarith), if_neg (by linarith)]
            simp only [Complex.real_smul]; push_cast; ring
  have hne' : ∀ t : Icc (0 : ℝ) 1, triLoop u₁ u₃ u₂ t ≠ 0 := fun t => by
    have heq := hrev_eq ⟨1 - (t : ℝ), by linarith [t.2.2], by linarith [t.2.1]⟩
    have ht' : (⟨1 - (1 - (t : ℝ)), by linarith [t.2.1], by linarith [t.2.2]⟩ : Icc (0 : ℝ) 1) = t := by
      apply Subtype.ext; ring
    rw [ht'] at heq
    rw [heq]; exact hne _
  have hpos := pathChange_dirVal_zero_triLoop_pos ha hc hb (by linarith) h0' hori' hne'
  let γ' : C(Icc (0 : ℝ) 1, Circle) :=
    ⟨fun t => dirVal 0 (triLoop u₁ u₃ u₂ t) (hne' t),
      (continuous_dirVal 0).comp (Continuous.subtype_mk (triLoop u₁ u₃ u₂).continuous hne')⟩
  have hcomp_eq : (⟨fun t => dirVal 0 (triLoop u₁ u₂ u₃ t) (hne t),
      (continuous_dirVal 0).comp (Continuous.subtype_mk (triLoop u₁ u₂ u₃).continuous hne)⟩ : C(Icc (0 : ℝ) 1, Circle)) =
      γ'.comp ⟨fun t : Icc (0 : ℝ) 1 => ⟨1 - (t : ℝ), by linarith [t.2.2], by linarith [t.2.1]⟩,
        (continuous_const.sub continuous_subtype_val).subtype_mk _⟩ := by
    ext t
    change (dirVal 0 (triLoop u₁ u₂ u₃ t) (hne t) : ℂ) =
      (dirVal 0 (triLoop u₁ u₃ u₂ ⟨1 - (t : ℝ), by linarith [t.2.2], by linarith [t.2.1]⟩) (hne' _) : ℂ)
    congr 2; exact (hrev_eq t).symm
  rw [hcomp_eq, pathChange_reverse, hpos]

/-- `dirVal z₀` around a positively oriented triangle containing `z₀` strictly inside has `pathChange = 2π`. -/
lemma pathChange_dirVal_triLoop_inside {p₁ p₂ p₃ z₀ : ℂ} {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (habc : a + b + c = 1)
    (hz₀ : z₀ = a • p₁ + b • p₂ + c • p₃) (hori : 0 < cross (p₂ - p₁) (p₃ - p₁)) :
    ∀ hne : ∀ t : Icc (0 : ℝ) 1, triLoop p₁ p₂ p₃ t ≠ z₀,
      pathChange ⟨fun t => dirVal z₀ (triLoop p₁ p₂ p₃ t) (hne t),
        (continuous_dirVal z₀).comp
          (Continuous.subtype_mk (triLoop p₁ p₂ p₃).continuous hne)⟩ = 2 * Real.pi := by
  intro hne
  have hshift : ∀ t : Icc (0 : ℝ) 1,
      triLoop (p₁ - z₀) (p₂ - z₀) (p₃ - z₀) t = triLoop p₁ p₂ p₃ t - z₀ := by
    intro t
    simp only [triLoop, ContinuousMap.coe_mk]
    split_ifs <;> (simp only [Complex.real_smul]; push_cast; ring)
  have hne0 : ∀ t : Icc (0 : ℝ) 1, triLoop (p₁ - z₀) (p₂ - z₀) (p₃ - z₀) t ≠ 0 := fun t => by
    rw [hshift t]; exact sub_ne_zero.mpr (hne t)
  have h0 : a • (p₁ - z₀) + b • (p₂ - z₀) + c • (p₃ - z₀) = 0 := by
    have : a • (p₁ - z₀) + b • (p₂ - z₀) + c • (p₃ - z₀) =
        (a • p₁ + b • p₂ + c • p₃) - (a + b + c) • z₀ := by
      simp only [Complex.real_smul]; push_cast; ring
    rw [this, habc, one_smul, ← hz₀, sub_self]
  have hori0 : 0 < cross ((p₂ - z₀) - (p₁ - z₀)) ((p₃ - z₀) - (p₁ - z₀)) := by
    simpa [sub_sub_sub_cancel_right] using hori
  have hpos := pathChange_dirVal_zero_triLoop_pos ha hb hc habc h0 hori0 hne0
  have heq : (⟨fun t => dirVal z₀ (triLoop p₁ p₂ p₃ t) (hne t),
      (continuous_dirVal z₀).comp (Continuous.subtype_mk (triLoop p₁ p₂ p₃).continuous hne)⟩ : C(Icc (0 : ℝ) 1, Circle)) =
      ⟨fun t => dirVal 0 (triLoop (p₁ - z₀) (p₂ - z₀) (p₃ - z₀) t) (hne0 t),
        (continuous_dirVal 0).comp (Continuous.subtype_mk (triLoop (p₁ - z₀) (p₂ - z₀) (p₃ - z₀)).continuous hne0)⟩ := by
    ext t
    change (dirVal z₀ (triLoop p₁ p₂ p₃ t) (hne t) : ℂ) =
      (dirVal 0 (triLoop (p₁ - z₀) (p₂ - z₀) (p₃ - z₀) t) (hne0 t) : ℂ)
    simp only [dirVal, sub_zero, hshift t]
  rw [heq]; exact hpos

/-! ### Part 6: General-position vertex perturbation -/

/-- Perturb finitely many points `F : ι → ℂ` by `< ε` so all are nonzero and pairwise ℝ-independent. -/
lemma exists_general_position_perturbation {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : ι → ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∃ w : ι → ℂ, (∀ p, ‖w p - F p‖ < ε) ∧ (∀ p, w p ≠ 0) ∧
      (∀ p q, p ≠ q → cross (w p) (w q) ≠ 0) := by
  have hind : ∀ s : Finset ι, ∃ w : ι → ℂ,
      (∀ p ∈ s, ‖w p - F p‖ < ε) ∧ (∀ p ∈ s, w p ≠ 0) ∧
      (∀ p ∈ s, ∀ q ∈ s, p ≠ q → cross (w p) (w q) ≠ 0) := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨F, by simp, by simp, by simp⟩
    | insert a s ha ih =>
      obtain ⟨w₀, hdist₀, hne₀, hcr₀⟩ := ih
      -- Pick n : ℕ so v = 1 + n * I satisfies cross (w₀ q) v ≠ 0 for all q ∈ s
      have hbad_n : ∃ n : ℕ, ∀ q ∈ s, cross (w₀ q) (1 + (n : ℝ) * Complex.I) ≠ 0 := by
        let bad : Set ℕ := ⋃ q ∈ s, {n : ℕ | cross (w₀ q) (1 + (n : ℝ) * Complex.I) = 0}
        have hbad_fin : bad.Finite := by
          refine s.finite_toSet.biUnion fun q hq => ?_
          have hq0 : w₀ q ≠ 0 := hne₀ q hq
          by_cases hre : (w₀ q).re = 0
          · have him : (w₀ q).im ≠ 0 := fun hi => hq0 (Complex.ext hre hi)
            have hempty : {n : ℕ | cross (w₀ q) (1 + (n : ℝ) * Complex.I) = 0} = ∅ := by
              ext n; simp [cross, hre, him]
            rw [hempty]; exact Set.finite_empty
          · refine Set.Subsingleton.finite ?_
            intro n₁ hn₁ n₂ hn₂
            simp only [mem_setOf_eq, cross, Complex.add_re, Complex.one_re, Complex.mul_re,
              Complex.ofReal_re, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im,
              zero_mul, sub_self, add_zero, Complex.add_im, Complex.one_im, Complex.mul_im,
              mul_one, zero_add] at hn₁ hn₂
            have hdiff : (w₀ q).re * ((n₁ : ℝ) - (n₂ : ℝ)) = 0 := by linarith
            have heqR : (n₁ : ℝ) = (n₂ : ℝ) := sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hre)
            exact Nat.cast_injective heqR
        obtain ⟨n, hn⟩ := (Set.infinite_univ.diff hbad_fin).nonempty
        refine ⟨n, fun q hq heq => hn.2 (Set.mem_biUnion hq heq)⟩
      obtain ⟨n, hn⟩ := hbad_n
      let v : ℂ := 1 + (n : ℝ) * Complex.I
      have hv0 : v ≠ 0 := by
        intro h; have := congrArg Complex.re h; simp [v] at this
      let u : ℂ := v / (‖v‖ : ℂ)
      have hu_norm : ‖u‖ = 1 := by
        simp [u, norm_div, div_self (norm_ne_zero_iff.mpr hv0)]
      have hu_cr : ∀ q ∈ s, cross (w₀ q) u ≠ 0 := fun q hq => by
        have h : u = (‖v‖⁻¹ : ℝ) • v := by
          simp [u, Complex.real_smul, div_eq_inv_mul]
        rw [h, cross_smul_right]
        exact mul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr hv0)) (hn q hq)
      -- Pick t ∈ Ioo 0 ε so F a + t • u is nonzero and avoids cross (w₀ q) · = 0 for all q ∈ s
      let badT : Set ℝ := {t : ℝ | F a + t • u = 0} ∪
        ⋃ q ∈ s, {t : ℝ | cross (w₀ q) (F a + t • u) = 0}
      have hbadT_fin : badT.Finite := by
        refine Set.Finite.union ?_ ?_
        · refine Set.Subsingleton.finite fun t₁ ht₁ t₂ ht₂ => ?_
          simp only [mem_setOf_eq] at ht₁ ht₂
          have hsub : (t₁ - t₂) • u = 0 := by
            rw [sub_smul]; linear_combination ht₁ - ht₂
          have hu0 : u ≠ 0 := by intro h; rw [h, norm_zero] at hu_norm; norm_num at hu_norm
          exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hu0)
        · refine s.finite_toSet.biUnion fun q hq => Set.Subsingleton.finite fun t₁ ht₁ t₂ ht₂ => ?_
          simp only [mem_setOf_eq, cross_add_right, cross_smul_right] at ht₁ ht₂
          have hsub : (t₁ - t₂) * cross (w₀ q) u = 0 := by linarith
          exact sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_right (hu_cr q hq))
      obtain ⟨t, htIoo, ht_not_bad⟩ := ((Set.Ioo_infinite hε).diff hbadT_fin).nonempty
      let wa : ℂ := F a + t • u
      let w : ι → ℂ := Function.update w₀ a wa
      refine ⟨w, ?_, ?_, ?_⟩
      · intro p hp
        rcases Finset.mem_insert.mp hp with rfl | hps
        · simp only [w, Function.update_self, wa, add_sub_cancel_left, norm_smul,
            Real.norm_of_nonneg htIoo.1.le, hu_norm, mul_one]
          exact htIoo.2
        · have hpa : p ≠ a := fun h => ha (h ▸ hps)
          simp only [w, Function.update_of_ne hpa]
          exact hdist₀ p hps
      · intro p hp
        rcases Finset.mem_insert.mp hp with rfl | hps
        · simp only [w, Function.update_self, wa]
          exact fun h0 => ht_not_bad (Or.inl h0)
        · have hpa : p ≠ a := fun h => ha (h ▸ hps)
          simp only [w, Function.update_of_ne hpa]
          exact hne₀ p hps
      · intro p hp q hq hpq
        by_cases hpa : p = a
        · subst hpa
          have hqa : q ≠ p := Ne.symm hpq
          have hqs : q ∈ s := (Finset.mem_insert.mp hq).resolve_left hqa
          simp only [w, Function.update_self, Function.update_of_ne hqa, wa]
          rw [cross_antisymm]
          exact neg_ne_zero.mpr fun h0 => ht_not_bad (Or.inr (Set.mem_biUnion hqs h0))
        · have hps : p ∈ s := (Finset.mem_insert.mp hp).resolve_left hpa
          by_cases hqa : q = a
          · subst hqa
            simp only [w, Function.update_self, Function.update_of_ne hpa, wa]
            exact fun h0 => ht_not_bad (Or.inr (Set.mem_biUnion hps h0))
          · have hqs : q ∈ s := (Finset.mem_insert.mp hq).resolve_left hqa
            simp only [w, Function.update_of_ne hpa, Function.update_of_ne hqa]
            exact hcr₀ p hps q hqs hpq
  obtain ⟨w, h1, h2, h3⟩ := hind Finset.univ
  exact ⟨w, fun p => h1 p (Finset.mem_univ p), fun p => h2 p (Finset.mem_univ p),
    fun p q hpq => h3 p (Finset.mem_univ p) q (Finset.mem_univ q) hpq⟩

/-! ### Part 7: Grid triangulation, exactness, and surjectivity of `Φ` -/

/-- Index of a grid vertex `(i, j) ∈ {0..N}²`. -/
abbrev GridVtx (N : ℕ) := Fin (N + 1) × Fin (N + 1)

/-- Index of a grid triangle `(i, j, upper?) ∈ {0..N-1}² × Bool`. -/
abbrev GridTri (N : ℕ) := Fin N × Fin N × Bool

/-- Grid vertex coordinates in `[-R, R]² ⊂ ℂ`. -/
noncomputable def gridPt (R : ℝ) (N : ℕ) (p : GridVtx N) : ℂ :=
  ⟨-R + (p.1.1 : ℝ) * (2 * R / (N : ℝ)), -R + (p.2.1 : ℝ) * (2 * R / (N : ℝ))⟩

/-- The three vertex indices of a grid triangle `T = (i, j, b)` in positive orientation. -/
def triV1 {N : ℕ} (T : GridTri N) : GridVtx N := (T.1.castSucc, T.2.1.castSucc)
def triV2 {N : ℕ} (T : GridTri N) : GridVtx N :=
  if T.2.2 then (T.1.succ, T.2.1.succ) else (T.1.succ, T.2.1.castSucc)
def triV3 {N : ℕ} (T : GridTri N) : GridVtx N :=
  if T.2.2 then (T.1.castSucc, T.2.1.succ) else (T.1.succ, T.2.1.succ)

lemma triV_distinct {N : ℕ} (T : GridTri N) :
    triV1 T ≠ triV2 T ∧ triV2 T ≠ triV3 T ∧ triV3 T ≠ triV1 T := by
  rcases T with ⟨i, j, b⟩
  cases b <;> refine ⟨?_, ?_, ?_⟩ <;> intro h <;>
    simp only [triV1, triV2, triV3, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq,
      Fin.ext_iff, Fin.val_castSucc, Fin.val_succ] at h <;> omega

/-- Positive orientation of every grid triangle when `R > 0`, `N > 0`. -/
lemma gridTri_cross_pos {R : ℝ} (hR : 0 < R) {N : ℕ} (hN : 0 < N) (T : GridTri N) :
    0 < cross (gridPt R N (triV2 T) - gridPt R N (triV1 T))
              (gridPt R N (triV3 T) - gridPt R N (triV1 T)) := by
  rcases T with ⟨i, j, b⟩
  have hstep : 0 < 2 * R / (N : ℝ) := div_pos (by linarith) (Nat.cast_pos.mpr hN)
  cases b <;>
    (simp only [triV1, triV2, triV3, gridPt, cross, Bool.false_eq_true, ↓reduceIte,
      Complex.sub_re, Complex.sub_im, Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one];
     nlinarith)

/-- Explicit characterization of membership in a grid triangle `triSet (v1, v2, v3)` via coordinates. -/
lemma mem_gridTri_iff {R : ℝ} (hR : 0 < R) {N : ℕ} (hN : 0 < N) (T : GridTri N) (z : ℂ) :
    z ∈ triSet (gridPt R N (triV1 T)) (gridPt R N (triV2 T)) (gridPt R N (triV3 T)) ↔
      let h := 2 * R / (N : ℝ)
      let x₀ := -R + (T.1.1 : ℝ) * h
      let y₀ := -R + (T.2.1.1 : ℝ) * h
      if T.2.2 then
        x₀ ≤ z.re ∧ z.re - x₀ ≤ z.im - y₀ ∧ z.im ≤ y₀ + h
      else
        y₀ ≤ z.im ∧ z.im - y₀ ≤ z.re - x₀ ∧ z.re ≤ x₀ + h := by
  rcases T with ⟨i, j, b⟩
  set h := 2 * R / (N : ℝ)
  have hh : 0 < h := div_pos (by linarith) (Nat.cast_pos.mpr hN)
  set x₀ := -R + (i.1 : ℝ) * h
  set y₀ := -R + (j.1 : ℝ) * h
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, triSet, triV1, triV2, triV3, gridPt, mem_setOf_eq,
      Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one]
    constructor
    · rintro ⟨a, b', c, ha, hb, hc, habc, rfl⟩
      have hre : (a • (⟨x₀, y₀⟩ : ℂ) + b' • ⟨x₀ + h, y₀⟩ + c • ⟨x₀ + h, y₀ + h⟩).re =
          x₀ + (b' + c) * h := by
        simp [Complex.real_smul]; linear_combination x₀ * habc
      have him : (a • (⟨x₀, y₀⟩ : ℂ) + b' • ⟨x₀ + h, y₀⟩ + c • ⟨x₀ + h, y₀ + h⟩).im =
          y₀ + c * h := by
        simp [Complex.real_smul]; linear_combination y₀ * habc
      have h1 : (⟨-R + (i.1 : ℝ) * h, -R + (j.1 : ℝ) * h⟩ : ℂ) = ⟨x₀, y₀⟩ := rfl
      have h2 : (⟨-R + ((i.1 : ℝ) + 1) * h, -R + (j.1 : ℝ) * h⟩ : ℂ) = ⟨x₀ + h, y₀⟩ := by
        apply Complex.ext <;> simp [x₀, y₀]; ring
      have h3 : (⟨-R + ((i.1 : ℝ) + 1) * h, -R + ((j.1 : ℝ) + 1) * h⟩ : ℂ) = ⟨x₀ + h, y₀ + h⟩ := by
        apply Complex.ext <;> simp [x₀, y₀] <;> ring
      rw [h1, h2, h3, hre, him]
      refine ⟨by nlinarith, by nlinarith, by nlinarith⟩
    · rintro ⟨hy, hdiag, hx⟩
      let u := (z.re - x₀) / h
      let v := (z.im - y₀) / h
      refine ⟨1 - u, u - v, v, ?_, ?_, ?_, by ring, ?_⟩
      · have : u ≤ 1 := (div_le_one hh).mpr (by linarith); linarith
      · exact sub_nonneg.mpr (div_le_div_of_nonneg_right hdiag hh.le)
      · exact div_nonneg (by linarith) hh.le
      · apply Complex.ext
        · simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, sub_zero, u, v, x₀, h]
          have hh' : (2 * R / (N : ℝ)) ≠ 0 := hh.ne'
          field_simp [hh']; ring
        · simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, add_zero, u, v, y₀, h]
          have hh' : (2 * R / (N : ℝ)) ≠ 0 := hh.ne'
          field_simp [hh']; ring
  · simp only [↓reduceIte, triSet, triV1, triV2, triV3, gridPt, mem_setOf_eq,
      Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one]
    constructor
    · rintro ⟨a, b', c, ha, hb, hc, habc, rfl⟩
      have hre : (a • (⟨x₀, y₀⟩ : ℂ) + b' • ⟨x₀ + h, y₀ + h⟩ + c • ⟨x₀, y₀ + h⟩).re =
          x₀ + b' * h := by
        simp [Complex.real_smul]; linear_combination x₀ * habc
      have him : (a • (⟨x₀, y₀⟩ : ℂ) + b' • ⟨x₀ + h, y₀ + h⟩ + c • ⟨x₀, y₀ + h⟩).im =
          y₀ + (b' + c) * h := by
        simp [Complex.real_smul]; linear_combination y₀ * habc
      have h1 : (⟨-R + (i.1 : ℝ) * h, -R + (j.1 : ℝ) * h⟩ : ℂ) = ⟨x₀, y₀⟩ := rfl
      have h2 : (⟨-R + ((i.1 : ℝ) + 1) * h, -R + ((j.1 : ℝ) + 1) * h⟩ : ℂ) = ⟨x₀ + h, y₀ + h⟩ := by
        apply Complex.ext <;> simp [x₀, y₀] <;> ring
      have h3 : (⟨-R + (i.1 : ℝ) * h, -R + ((j.1 : ℝ) + 1) * h⟩ : ℂ) = ⟨x₀, y₀ + h⟩ := by
        apply Complex.ext <;> simp [x₀, y₀]; ring
      rw [h1, h2, h3, hre, him]
      refine ⟨by nlinarith, by nlinarith, by nlinarith⟩
    · rintro ⟨hx, hdiag, hy⟩
      let u := (z.re - x₀) / h
      let v := (z.im - y₀) / h
      refine ⟨1 - v, u, v - u, ?_, ?_, ?_, by ring, ?_⟩
      · have : v ≤ 1 := (div_le_one hh).mpr (by linarith); linarith
      · exact div_nonneg (by linarith) hh.le
      · exact sub_nonneg.mpr (div_le_div_of_nonneg_right hdiag hh.le)
      · apply Complex.ext
        · simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, sub_zero, u, v, x₀, h]
          have hh' : (2 * R / (N : ℝ)) ≠ 0 := hh.ne'
          field_simp [hh']; ring
        · simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, add_zero, u, v, y₀, h]
          have hh' : (2 * R / (N : ℝ)) ≠ 0 := hh.ne'
          field_simp [hh']; ring

/-- A point strictly inside `T` (`a, b, c > 0`) does NOT belong to any other grid triangle `T' ≠ T`. -/
lemma strict_interior_not_mem_other_gridTri {R : ℝ} (hR : 0 < R) {N : ℕ} (hN : 0 < N)
    {T T' : GridTri N} (hne : T' ≠ T) {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (habc : a + b + c = 1) :
    a • gridPt R N (triV1 T) + b • gridPt R N (triV2 T) + c • gridPt R N (triV3 T) ∉
      triSet (gridPt R N (triV1 T')) (gridPt R N (triV2 T')) (gridPt R N (triV3 T')) := by
  intro hmem
  rw [mem_gridTri_iff hR hN T'] at hmem
  rcases T with ⟨i, j, bT⟩
  rcases T' with ⟨i', j', bT'⟩
  set h := 2 * R / (N : ℝ)
  have hh : 0 < h := div_pos (by linarith) (Nat.cast_pos.mpr hN)
  set x₀ := -R + (i.1 : ℝ) * h
  set y₀ := -R + (j.1 : ℝ) * h
  set x₀' := -R + (i'.1 : ℝ) * h
  set y₀' := -R + (j'.1 : ℝ) * h
  have hcoord :
      let z := a • gridPt R N (triV1 (i, j, bT)) + b • gridPt R N (triV2 (i, j, bT)) +
        c • gridPt R N (triV3 (i, j, bT))
      x₀ < z.re ∧ z.re < x₀ + h ∧ y₀ < z.im ∧ z.im < y₀ + h ∧
      (if bT then z.re - x₀ < z.im - y₀ else z.im - y₀ < z.re - x₀) := by
    cases bT
    · have hre : (a • gridPt R N (triV1 (i, j, false)) + b • gridPt R N (triV2 (i, j, false)) +
          c • gridPt R N (triV3 (i, j, false))).re = x₀ + (b + c) * h := by
        simp only [triV1, triV2, triV3, gridPt, Bool.false_eq_true, ↓reduceIte,
          Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero, Fin.val_castSucc, Fin.val_succ, Nat.cast_add,
          Nat.cast_one, x₀, h]
        linear_combination (-R + (i.1 : ℝ) * (2 * R / (N : ℝ))) * habc
      have him : (a • gridPt R N (triV1 (i, j, false)) + b • gridPt R N (triV2 (i, j, false)) +
          c • gridPt R N (triV3 (i, j, false))).im = y₀ + c * h := by
        simp only [triV1, triV2, triV3, gridPt, Bool.false_eq_true, ↓reduceIte,
          Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, add_zero, Fin.val_castSucc, Fin.val_succ, Nat.cast_add,
          Nat.cast_one, y₀, h]
        linear_combination (-R + (j.1 : ℝ) * (2 * R / (N : ℝ))) * habc
      simp only [Bool.false_eq_true, ↓reduceIte, hre, him]
      refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
    · have hre : (a • gridPt R N (triV1 (i, j, true)) + b • gridPt R N (triV2 (i, j, true)) +
          c • gridPt R N (triV3 (i, j, true))).re = x₀ + b * h := by
        simp only [triV1, triV2, triV3, gridPt, ↓reduceIte,
          Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero, Fin.val_castSucc, Fin.val_succ, Nat.cast_add,
          Nat.cast_one, x₀, h]
        linear_combination (-R + (i.1 : ℝ) * (2 * R / (N : ℝ))) * habc
      have him : (a • gridPt R N (triV1 (i, j, true)) + b • gridPt R N (triV2 (i, j, true)) +
          c • gridPt R N (triV3 (i, j, true))).im = y₀ + (b + c) * h := by
        simp only [triV1, triV2, triV3, gridPt, ↓reduceIte,
          Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, add_zero, Fin.val_castSucc, Fin.val_succ, Nat.cast_add,
          Nat.cast_one, y₀, h]
        linear_combination (-R + (j.1 : ℝ) * (2 * R / (N : ℝ))) * habc
      simp only [↓reduceIte, hre, him]
      refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
  obtain ⟨hx1, hx2, hy1, hy2, hdiag⟩ := hcoord
  -- In T', z.re ∈ [x₀', x₀' + h] and z.im ∈ [y₀', y₀' + h]
  have hmem_box : x₀' ≤ (a • gridPt R N (triV1 (i, j, bT)) + b • gridPt R N (triV2 (i, j, bT)) +
        c • gridPt R N (triV3 (i, j, bT))).re ∧
      (a • gridPt R N (triV1 (i, j, bT)) + b • gridPt R N (triV2 (i, j, bT)) +
        c • gridPt R N (triV3 (i, j, bT))).re ≤ x₀' + h ∧
      y₀' ≤ (a • gridPt R N (triV1 (i, j, bT)) + b • gridPt R N (triV2 (i, j, bT)) +
        c • gridPt R N (triV3 (i, j, bT))).im ∧
      (a • gridPt R N (triV1 (i, j, bT)) + b • gridPt R N (triV2 (i, j, bT)) +
        c • gridPt R N (triV3 (i, j, bT))).im ≤ y₀' + h := by
    cases bT' <;> simp only [Bool.false_eq_true, ↓reduceIte] at hmem <;>
      refine ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hi_eq : i' = i := by
    apply Fin.ext
    have h1 : (i'.1 : ℝ) < (i.1 : ℝ) + 1 := by
      have : x₀' < x₀ + h := lt_of_le_of_lt hmem_box.1 hx2
      simp only [x₀, x₀'] at this; nlinarith
    have h2 : (i.1 : ℝ) < (i'.1 : ℝ) + 1 := by
      have : x₀ < x₀' + h := lt_of_lt_of_le hx1 hmem_box.2.1
      simp only [x₀, x₀'] at this; nlinarith
    have h1' : i'.1 < i.1 + 1 := by exact_mod_cast h1
    have h2' : i.1 < i'.1 + 1 := by exact_mod_cast h2
    omega
  have hj_eq : j' = j := by
    apply Fin.ext
    have h1 : (j'.1 : ℝ) < (j.1 : ℝ) + 1 := by
      have : y₀' < y₀ + h := lt_of_le_of_lt hmem_box.2.2.1 hy2
      simp only [y₀, y₀'] at this; nlinarith
    have h2 : (j.1 : ℝ) < (j'.1 : ℝ) + 1 := by
      have : y₀ < y₀' + h := lt_of_lt_of_le hy1 hmem_box.2.2.2
      simp only [y₀, y₀'] at this; nlinarith
    have h1' : j'.1 < j.1 + 1 := by exact_mod_cast h1
    have h2' : j.1 < j'.1 + 1 := by exact_mod_cast h2
    omega
  subst hi_eq; subst hj_eq
  cases bT <;> cases bT'
  · exact hne rfl
  · simp only [Bool.false_eq_true, ↓reduceIte] at hdiag hmem
    linarith [hmem.2.1]
  · simp only [Bool.false_eq_true, ↓reduceIte] at hdiag hmem
    linarith [hmem.2.1]
  · exact hne rfl

/-- Any nonempty intersection of two grid triangles contains a common grid vertex! -/
lemma exists_common_vertex_of_inter_gridTri {R : ℝ} (hR : 0 < R) {N : ℕ} (hN : 0 < N)
    (T₁ T₂ : GridTri N)
    (hne : (triSet (gridPt R N (triV1 T₁)) (gridPt R N (triV2 T₁)) (gridPt R N (triV3 T₁)) ∩
      triSet (gridPt R N (triV1 T₂)) (gridPt R N (triV2 T₂)) (gridPt R N (triV3 T₂))).Nonempty) :
    ∃ p : GridVtx N,
      (p = triV1 T₁ ∨ p = triV2 T₁ ∨ p = triV3 T₁) ∧
      (p = triV1 T₂ ∨ p = triV2 T₂ ∨ p = triV3 T₂) := by
  obtain ⟨z, hz1, hz2⟩ := hne
  rw [mem_gridTri_iff hR hN T₁] at hz1
  rw [mem_gridTri_iff hR hN T₂] at hz2
  rcases T₁ with ⟨i₁, j₁, b₁⟩
  rcases T₂ with ⟨i₂, j₂, b₂⟩
  set h := 2 * R / (N : ℝ)
  have hh : 0 < h := div_pos (by linarith) (Nat.cast_pos.mpr hN)
  have hbox1 : -R + (i₁.1 : ℝ) * h ≤ z.re ∧ z.re ≤ -R + (i₁.1 : ℝ) * h + h ∧
      -R + (j₁.1 : ℝ) * h ≤ z.im ∧ z.im ≤ -R + (j₁.1 : ℝ) * h + h := by
    cases b₁ <;> simp only [Bool.false_eq_true, ↓reduceIte] at hz1 <;>
      refine ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hbox2 : -R + (i₂.1 : ℝ) * h ≤ z.re ∧ z.re ≤ -R + (i₂.1 : ℝ) * h + h ∧
      -R + (j₂.1 : ℝ) * h ≤ z.im ∧ z.im ≤ -R + (j₂.1 : ℝ) * h + h := by
    cases b₂ <;> simp only [Bool.false_eq_true, ↓reduceIte] at hz2 <;>
      refine ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hi_le1 : i₁.1 ≤ i₂.1 + 1 := by
    have : (i₁.1 : ℝ) ≤ (i₂.1 : ℝ) + 1 := by nlinarith
    exact_mod_cast this
  have hi_le2 : i₂.1 ≤ i₁.1 + 1 := by
    have : (i₂.1 : ℝ) ≤ (i₁.1 : ℝ) + 1 := by nlinarith
    exact_mod_cast this
  have hj_le1 : j₁.1 ≤ j₂.1 + 1 := by
    have : (j₁.1 : ℝ) ≤ (j₂.1 : ℝ) + 1 := by nlinarith
    exact_mod_cast this
  have hj_le2 : j₂.1 ≤ j₁.1 + 1 := by
    have : (j₂.1 : ℝ) ≤ (j₁.1 : ℝ) + 1 := by nlinarith
    exact_mod_cast this
  -- Check vertex membership helper
  have hv_mem : ∀ (i j : Fin N) (b : Bool) (p : GridVtx N),
      p = triV1 (i, j, b) ∨ p = triV2 (i, j, b) ∨ p = triV3 (i, j, b) ↔
        (p = (i.castSucc, j.castSucc) ∨ p = (i.succ, j.succ) ∨
          (if b then p = (i.castSucc, j.succ) else p = (i.succ, j.castSucc))) := by
    intro i j b p
    cases b <;> simp [triV1, triV2, triV3] <;> tauto
  -- Case split on relative position of (i₁, j₁) and (i₂, j₂)
  by_cases hi : i₁.1 = i₂.1
  · have hi' : i₁ = i₂ := Fin.ext hi; subst hi'
    by_cases hj : j₁.1 = j₂.1
    · have hj' : j₁ = j₂ := Fin.ext hj; subst hj'
      exact ⟨(i₁.castSucc, j₁.castSucc), Or.inl rfl, Or.inl rfl⟩
    · rcases lt_or_gt_of_ne hj with hlt | hgt
      · have hj1 : j₂.1 = j₁.1 + 1 := by omega
        have hsucc : j₁.succ = j₂.castSucc := Fin.ext hj1.symm
        have hyj : -R + (j₂.1 : ℝ) * h = -R + (j₁.1 : ℝ) * h + h := by
          have : (j₂.1 : ℝ) = (j₁.1 : ℝ) + 1 := by exact_mod_cast hj1
          rw [this]; ring
        have hzim : z.im = -R + (j₂.1 : ℝ) * h := by linarith [hbox1.2.2.2, hbox2.2.2.1]
        cases b₁ <;> cases b₂
        · refine ⟨(i₁.succ, j₁.succ), Or.inr (Or.inr rfl), ?_⟩
          rw [hv_mem]; right; right; simp [hsucc]
        · simp only [Bool.false_eq_true, ↓reduceIte] at hz1 hz2
          linarith
        · refine ⟨(i₁.castSucc, j₁.succ), Or.inr (Or.inr rfl), ?_⟩
          rw [hv_mem]; left; simp [hsucc]
        · refine ⟨(i₁.castSucc, j₁.succ), Or.inr (Or.inr rfl), ?_⟩
          rw [hv_mem]; left; simp [hsucc]
      · have hj2 : j₁.1 = j₂.1 + 1 := by omega
        have hsucc : j₂.succ = j₁.castSucc := Fin.ext hj2.symm
        have hyj : -R + (j₁.1 : ℝ) * h = -R + (j₂.1 : ℝ) * h + h := by
          have : (j₁.1 : ℝ) = (j₂.1 : ℝ) + 1 := by exact_mod_cast hj2
          rw [this]; ring
        have hzim : z.im = -R + (j₁.1 : ℝ) * h := by linarith [hbox2.2.2.2, hbox1.2.2.1]
        cases b₁ <;> cases b₂
        · refine ⟨(i₁.succ, j₁.castSucc), Or.inr (Or.inl rfl), ?_⟩
          rw [hv_mem]; right; left; simp [hsucc]
        · refine ⟨(i₁.castSucc, j₁.castSucc), Or.inl rfl, ?_⟩
          rw [hv_mem]; right; right; simp [hsucc]
        · simp only [Bool.false_eq_true, ↓reduceIte] at hz1 hz2
          linarith
        · refine ⟨(i₁.castSucc, j₁.castSucc), Or.inl rfl, ?_⟩
          rw [hv_mem]; right; right; simp [hsucc]
  · rcases lt_or_gt_of_ne hi with hlt | hgt
    · have hi1 : i₂.1 = i₁.1 + 1 := by omega
      have hisucc : i₁.succ = i₂.castSucc := Fin.ext hi1.symm
      have hxi : -R + (i₂.1 : ℝ) * h = -R + (i₁.1 : ℝ) * h + h := by
        have : (i₂.1 : ℝ) = (i₁.1 : ℝ) + 1 := by exact_mod_cast hi1
        rw [this]; ring
      have hzre : z.re = -R + (i₂.1 : ℝ) * h := by linarith [hbox1.2.1, hbox2.1]
      by_cases hj : j₁.1 = j₂.1
      · have hj' : j₁ = j₂ := Fin.ext hj; subst hj'
        cases b₁ <;> cases b₂
        · refine ⟨(i₁.succ, j₁.castSucc), Or.inr (Or.inl rfl), ?_⟩
          rw [hv_mem]; left; simp [hisucc]
        · refine ⟨(i₁.succ, j₁.castSucc), Or.inr (Or.inl rfl), ?_⟩
          rw [hv_mem]; left; simp [hisucc]
        · simp only [Bool.false_eq_true, ↓reduceIte] at hz1 hz2
          linarith
        · refine ⟨(i₁.succ, j₁.succ), Or.inr (Or.inl rfl), ?_⟩
          rw [hv_mem]; right; right; simp [hisucc]
      · rcases lt_or_gt_of_ne hj with hjlt | hjgt
        · have hj1 : j₂.1 = j₁.1 + 1 := by omega
          have hjsucc : j₁.succ = j₂.castSucc := Fin.ext hj1.symm
          refine ⟨(i₁.succ, j₁.succ), ?_, ?_⟩
          · rw [hv_mem]; right; left; rfl
          · rw [hv_mem]; left; simp [hisucc, hjsucc]
        · have hj2 : j₁.1 = j₂.1 + 1 := by omega
          have hjsucc : j₂.succ = j₁.castSucc := Fin.ext hj2.symm
          have hyj : -R + (j₁.1 : ℝ) * h = -R + (j₂.1 : ℝ) * h + h := by
            have : (j₁.1 : ℝ) = (j₂.1 : ℝ) + 1 := by exact_mod_cast hj2
            rw [this]; ring
          have hzim : z.im = -R + (j₁.1 : ℝ) * h := by linarith [hbox2.2.2.2, hbox1.2.2.1]
          cases b₁ <;> cases b₂
          · simp only [Bool.false_eq_true, ↓reduceIte] at hz2
            linarith
          · refine ⟨(i₁.succ, j₁.castSucc), Or.inr (Or.inl rfl), ?_⟩
            rw [hv_mem]; right; right; simp [hisucc, hjsucc]
          · simp only [Bool.false_eq_true, ↓reduceIte] at hz1
            linarith
          · simp only [Bool.false_eq_true, ↓reduceIte] at hz1
            linarith
    · have hi2 : i₁.1 = i₂.1 + 1 := by omega
      have hisucc : i₂.succ = i₁.castSucc := Fin.ext hi2.symm
      have hxi : -R + (i₁.1 : ℝ) * h = -R + (i₂.1 : ℝ) * h + h := by
        have : (i₁.1 : ℝ) = (i₂.1 : ℝ) + 1 := by exact_mod_cast hi2
        rw [this]; ring
      have hzre : z.re = -R + (i₁.1 : ℝ) * h := by linarith [hbox2.2.1, hbox1.1]
      by_cases hj : j₁.1 = j₂.1
      · have hj' : j₁ = j₂ := Fin.ext hj; subst hj'
        cases b₁ <;> cases b₂
        · refine ⟨(i₁.castSucc, j₁.castSucc), Or.inl rfl, ?_⟩
          rw [hv_mem]; right; right; simp [hisucc]
        · simp only [Bool.false_eq_true, ↓reduceIte] at hz1 hz2
          linarith
        · refine ⟨(i₁.castSucc, j₁.castSucc), Or.inl rfl, ?_⟩
          rw [hv_mem]; right; right; simp [hisucc]
        · refine ⟨(i₁.castSucc, j₁.succ), Or.inr (Or.inr rfl), ?_⟩
          rw [hv_mem]; right; left; simp [hisucc]
      · rcases lt_or_gt_of_ne hj with hjlt | hjgt
        · have hj1 : j₂.1 = j₁.1 + 1 := by omega
          have hjsucc : j₁.succ = j₂.castSucc := Fin.ext hj1.symm
          have hyj : -R + (j₂.1 : ℝ) * h = -R + (j₁.1 : ℝ) * h + h := by
            have : (j₂.1 : ℝ) = (j₁.1 : ℝ) + 1 := by exact_mod_cast hj1
            rw [this]; ring
          have hzim : z.im = -R + (j₂.1 : ℝ) * h := by linarith [hbox1.2.2.2, hbox2.2.2.1]
          cases b₁ <;> cases b₂
          · simp only [Bool.false_eq_true, ↓reduceIte] at hz1
            linarith
          · simp only [Bool.false_eq_true, ↓reduceIte] at hz1
            linarith
          · refine ⟨(i₁.castSucc, j₁.succ), Or.inr (Or.inr rfl), ?_⟩
            rw [hv_mem]; right; right; simp [hisucc, hjsucc]
          · simp only [Bool.false_eq_true, ↓reduceIte] at hz2
            linarith
        · have hj2 : j₁.1 = j₂.1 + 1 := by omega
          have hjsucc : j₂.succ = j₁.castSucc := Fin.ext hj2.symm
          refine ⟨(i₁.castSucc, j₁.castSucc), Or.inl rfl, ?_⟩
          rw [hv_mem]; right; left; simp [hisucc, hjsucc]

/-- Every point of `[-R, R]²` belongs to some grid triangle `T`. -/
lemma mem_some_gridTri_of_mem_box {R : ℝ} (hR : 0 < R) {N : ℕ} (hN : 0 < N)
    {z : ℂ} (hre1 : -R ≤ z.re) (hre2 : z.re ≤ R) (him1 : -R ≤ z.im) (him2 : z.im ≤ R) :
    ∃ T : GridTri N,
      z ∈ triSet (gridPt R N (triV1 T)) (gridPt R N (triV2 T)) (gridPt R N (triV3 T)) := by
  set h := 2 * R / (N : ℝ)
  have hh : 0 < h := div_pos (by linarith) (Nat.cast_pos.mpr hN)
  have hNh : (N : ℝ) * h = 2 * R := by
    simp only [h]; field_simp [(Nat.cast_pos.mpr hN).ne']
  let ix : ℕ := min (N - 1) ⌊(z.re + R) / h⌋₊
  let iy : ℕ := min (N - 1) ⌊(z.im + R) / h⌋₊
  have hix_lt : ix < N := lt_of_le_of_lt (min_le_left _ _) (Nat.sub_lt hN one_pos)
  have hiy_lt : iy < N := lt_of_le_of_lt (min_le_left _ _) (Nat.sub_lt hN one_pos)
  have hix_lo : -R + (ix : ℝ) * h ≤ z.re := by
    have hle : (ix : ℝ) ≤ (z.re + R) / h := by
      have h1 : (ix : ℝ) ≤ (⌊(z.re + R) / h⌋₊ : ℝ) := Nat.cast_le.mpr (min_le_right _ _)
      have h2 : (⌊(z.re + R) / h⌋₊ : ℝ) ≤ (z.re + R) / h := Nat.floor_le (div_nonneg (by linarith) hh.le)
      linarith
    have := (le_div_iff₀ hh).mp hle
    linarith
  have hix_hi : z.re ≤ -R + ((ix : ℝ) + 1) * h := by
    by_cases hfl : ⌊(z.re + R) / h⌋₊ < N
    · have hix_eq : ix = ⌊(z.re + R) / h⌋₊ := min_eq_right (Nat.le_sub_one_of_lt hfl)
      rw [hix_eq]
      have hlt : (z.re + R) / h < (⌊(z.re + R) / h⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
      have := (div_lt_iff₀ hh).mp hlt
      linarith
    · have hix_eq : ix = N - 1 := min_eq_left (by omega)
      rw [hix_eq]
      have hN1 : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by
        rw [Nat.cast_sub hN]; simp
      rw [hN1, hNh]; linarith
  have hiy_lo : -R + (iy : ℝ) * h ≤ z.im := by
    have hle : (iy : ℝ) ≤ (z.im + R) / h := by
      have h1 : (iy : ℝ) ≤ (⌊(z.im + R) / h⌋₊ : ℝ) := Nat.cast_le.mpr (min_le_right _ _)
      have h2 : (⌊(z.im + R) / h⌋₊ : ℝ) ≤ (z.im + R) / h := Nat.floor_le (div_nonneg (by linarith) hh.le)
      linarith
    have := (le_div_iff₀ hh).mp hle
    linarith
  have hiy_hi : z.im ≤ -R + ((iy : ℝ) + 1) * h := by
    by_cases hfl : ⌊(z.im + R) / h⌋₊ < N
    · have hiy_eq : iy = ⌊(z.im + R) / h⌋₊ := min_eq_right (Nat.le_sub_one_of_lt hfl)
      rw [hiy_eq]
      have hlt : (z.im + R) / h < (⌊(z.im + R) / h⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
      have := (div_lt_iff₀ hh).mp hlt
      linarith
    · have hiy_eq : iy = N - 1 := min_eq_left (by omega)
      rw [hiy_eq]
      have hN1 : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by
        rw [Nat.cast_sub hN]; simp
      rw [hN1, hNh]; linarith
  by_cases hdiag : z.re - (-R + (ix : ℝ) * h) ≤ z.im - (-R + (iy : ℝ) * h)
  · refine ⟨(⟨ix, hix_lt⟩, ⟨iy, hiy_lt⟩, true), ?_⟩
    rw [mem_gridTri_iff hR hN]
    simp only [↓reduceIte]
    exact ⟨hix_lo, hdiag, by linarith⟩
  · refine ⟨(⟨ix, hix_lt⟩, ⟨iy, hiy_lt⟩, false), ?_⟩
    rw [mem_gridTri_iff hR hN]
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact ⟨hiy_lo, le_of_not_ge hdiag, by linarith⟩

/-- Piecewise-affine interpolation on each grid triangle `T`. -/
noncomputable def gridInterp (R : ℝ) (N : ℕ) (w : GridVtx N → ℂ) (T : GridTri N) (z : ℂ) : ℂ :=
  let h := 2 * R / (N : ℝ)
  let x₀ := -R + (T.1.1 : ℝ) * h
  let y₀ := -R + (T.2.1.1 : ℝ) * h
  let u := (z.re - x₀) / h
  let v := (z.im - y₀) / h
  if T.2.2 then
    (1 - v) • w (triV1 T) + u • w (triV2 T) + (v - u) • w (triV3 T)
  else
    (1 - u) • w (triV1 T) + (u - v) • w (triV2 T) + v • w (triV3 T)

lemma gridInterp_cont (R : ℝ) (N : ℕ) (w : GridVtx N → ℂ) (T : GridTri N) :
    Continuous (gridInterp R N w T) := by
  unfold gridInterp
  split_ifs <;> fun_prop

lemma gridInterp_bary {R : ℝ} (hR : 0 < R) {N : ℕ} (hN : 0 < N)
    (w : GridVtx N → ℂ) (T : GridTri N) (a b c : ℝ) (habc : a + b + c = 1) :
    gridInterp R N w T (a • gridPt R N (triV1 T) + b • gridPt R N (triV2 T) + c • gridPt R N (triV3 T)) =
      a • w (triV1 T) + b • w (triV2 T) + c • w (triV3 T) := by
  set h := 2 * R / (N : ℝ)
  have hh_pos : 0 < h := div_pos (by linarith) (Nat.cast_pos.mpr hN)
  rcases T with ⟨i, j, bT⟩
  cases bT
  · simp only [gridInterp, triV1, triV2, triV3, gridPt, Bool.false_eq_true, ↓reduceIte,
      Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero,
      Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one]
    have hu : (a * (-R + (i.1 : ℝ) * h) + b * (-R + ((i.1 : ℝ) + 1) * h) +
        c * (-R + ((i.1 : ℝ) + 1) * h) - (-R + (i.1 : ℝ) * h)) / h = b + c := by
      have hnum : a * (-R + (i.1 : ℝ) * h) + b * (-R + ((i.1 : ℝ) + 1) * h) +
          c * (-R + ((i.1 : ℝ) + 1) * h) - (-R + (i.1 : ℝ) * h) = (b + c) * h := by
        linear_combination (-R + (i.1 : ℝ) * h) * habc
      rw [hnum, mul_div_cancel_right₀ _ hh_pos.ne']
    have hv : (a * (-R + (j.1 : ℝ) * h) + b * (-R + (j.1 : ℝ) * h) +
        c * (-R + ((j.1 : ℝ) + 1) * h) - (-R + (j.1 : ℝ) * h)) / h = c := by
      have hnum : a * (-R + (j.1 : ℝ) * h) + b * (-R + (j.1 : ℝ) * h) +
          c * (-R + ((j.1 : ℝ) + 1) * h) - (-R + (j.1 : ℝ) * h) = c * h := by
        linear_combination (-R + (j.1 : ℝ) * h) * habc
      rw [hnum, mul_div_cancel_right₀ _ hh_pos.ne']
    rw [hu, hv]
    have h1 : 1 - (b + c) = a := by linarith
    have h2 : b + c - c = b := by ring
    rw [h1, h2]
  · simp only [gridInterp, triV1, triV2, triV3, gridPt, ↓reduceIte,
      Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero,
      Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one]
    have hu : (a * (-R + (i.1 : ℝ) * h) + b * (-R + ((i.1 : ℝ) + 1) * h) +
        c * (-R + (i.1 : ℝ) * h) - (-R + (i.1 : ℝ) * h)) / h = b := by
      have hnum : a * (-R + (i.1 : ℝ) * h) + b * (-R + ((i.1 : ℝ) + 1) * h) +
          c * (-R + (i.1 : ℝ) * h) - (-R + (i.1 : ℝ) * h) = b * h := by
        linear_combination (-R + (i.1 : ℝ) * h) * habc
      rw [hnum, mul_div_cancel_right₀ _ hh_pos.ne']
    have hv : (a * (-R + (j.1 : ℝ) * h) + b * (-R + ((j.1 : ℝ) + 1) * h) +
        c * (-R + ((j.1 : ℝ) + 1) * h) - (-R + (j.1 : ℝ) * h)) / h = b + c := by
      have hnum : a * (-R + (j.1 : ℝ) * h) + b * (-R + ((j.1 : ℝ) + 1) * h) +
          c * (-R + ((j.1 : ℝ) + 1) * h) - (-R + (j.1 : ℝ) * h) = (b + c) * h := by
        linear_combination (-R + (j.1 : ℝ) * h) * habc
      rw [hnum, mul_div_cancel_right₀ _ hh_pos.ne']
    rw [hu, hv]
    have h1 : 1 - (b + c) = a := by linarith
    have h2 : b + c - b = c := by ring
    rw [h1, h2]

lemma gridInterp_v1 {R : ℝ} (hR : 0 < R) {N : ℕ} (hN : 0 < N)
    (w : GridVtx N → ℂ) (T : GridTri N) :
    gridInterp R N w T (gridPt R N (triV1 T)) = w (triV1 T) := by
  simpa using gridInterp_bary hR hN w T 1 0 0 (by ring)

lemma gridInterp_v2 {R : ℝ} (hR : 0 < R) {N : ℕ} (hN : 0 < N)
    (w : GridVtx N → ℂ) (T : GridTri N) :
    gridInterp R N w T (gridPt R N (triV2 T)) = w (triV2 T) := by
  simpa using gridInterp_bary hR hN w T 0 1 0 (by ring)

lemma gridInterp_v3 {R : ℝ} (hR : 0 < R) {N : ℕ} (hN : 0 < N)
    (w : GridVtx N → ℂ) (T : GridTri N) :
    gridInterp R N w T (gridPt R N (triV3 T)) = w (triV3 T) := by
  simpa using gridInterp_bary hR hN w T 0 0 1 (by ring)

lemma gridInterp_seg {R : ℝ} (hR : 0 < R) {N : ℕ} (hN : 0 < N)
    (w : GridVtx N → ℂ) (T : GridTri N) (p q : GridVtx N)
    (hp : p = triV1 T ∨ p = triV2 T ∨ p = triV3 T)
    (hq : q = triV1 T ∨ q = triV2 T ∨ q = triV3 T) (t : Icc (0 : ℝ) 1) :
    gridInterp R N w T (segPath (gridPt R N p) (gridPt R N q) t) = segPath (w p) (w q) t := by
  have hlin : ∀ z₁ z₂ : ℂ, gridInterp R N w T ((1 - (t : ℝ)) • z₁ + (t : ℝ) • z₂) =
      (1 - (t : ℝ)) • gridInterp R N w T z₁ + (t : ℝ) • gridInterp R N w T z₂ := by
    intro z₁ z₂
    unfold gridInterp
    split_ifs <;>
    · apply Complex.ext <;>
      · simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
          Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero, add_zero]
        ring
  rw [segPath, ContinuousMap.coe_mk, hlin]
  have hwp : gridInterp R N w T (gridPt R N p) = w p := by
    rcases hp with rfl | rfl | rfl <;>
      [exact gridInterp_v1 hR hN w T; exact gridInterp_v2 hR hN w T; exact gridInterp_v3 hR hN w T]
  have hwq : gridInterp R N w T (gridPt R N q) = w q := by
    rcases hq with rfl | rfl | rfl <;>
      [exact gridInterp_v1 hR hN w T; exact gridInterp_v2 hR hN w T; exact gridInterp_v3 hR hN w T]
  rw [hwp, hwq]; rfl

private lemma gridInterp_agree_le {R : ℝ} (hR : 0 < R) {N : ℕ} (hN : 0 < N)
    (w : GridVtx N → ℂ) (T₁ T₂ : GridTri N) (z : ℂ)
    (hz1 : z ∈ triSet (gridPt R N (triV1 T₁)) (gridPt R N (triV2 T₁)) (gridPt R N (triV3 T₁)))
    (hz2 : z ∈ triSet (gridPt R N (triV1 T₂)) (gridPt R N (triV2 T₂)) (gridPt R N (triV3 T₂)))
    (hle : T₁.1.1 ≤ T₂.1.1) :
    gridInterp R N w T₁ z = gridInterp R N w T₂ z := by
  have hm1 := (mem_gridTri_iff hR hN T₁ z).mp hz1
  have hm2 := (mem_gridTri_iff hR hN T₂ z).mp hz2
  rcases T₁ with ⟨i₁, j₁, b₁⟩; rcases T₂ with ⟨i₂, j₂, b₂⟩
  dsimp only at hle
  set h := 2 * R / (N : ℝ)
  have hh_eq : 2 * R / (N : ℝ) = h := rfl
  have hh_pos : 0 < h := div_pos (by linarith) (Nat.cast_pos.mpr hN)
  have hb1 : -R + (i₁.1 : ℝ) * h ≤ z.re ∧ z.re ≤ -R + (i₁.1 : ℝ) * h + h ∧
      -R + (j₁.1 : ℝ) * h ≤ z.im ∧ z.im ≤ -R + (j₁.1 : ℝ) * h + h := by
    cases b₁ <;> simp only [Bool.false_eq_true, ↓reduceIte] at hm1 <;>
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hb2 : -R + (i₂.1 : ℝ) * h ≤ z.re ∧ z.re ≤ -R + (i₂.1 : ℝ) * h + h ∧
      -R + (j₂.1 : ℝ) * h ≤ z.im ∧ z.im ≤ -R + (j₂.1 : ℝ) * h + h := by
    cases b₂ <;> simp only [Bool.false_eq_true, ↓reduceIte] at hm2 <;>
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hi_le2 : i₂.1 ≤ i₁.1 + 1 := by exact_mod_cast (show (i₂.1 : ℝ) ≤ (i₁.1 : ℝ) + 1 by nlinarith)
  have hj_le1 : j₁.1 ≤ j₂.1 + 1 := by exact_mod_cast (show (j₁.1 : ℝ) ≤ (j₂.1 : ℝ) + 1 by nlinarith)
  have hj_le2 : j₂.1 ≤ j₁.1 + 1 := by exact_mod_cast (show (j₂.1 : ℝ) ≤ (j₁.1 : ℝ) + 1 by nlinarith)
  by_cases hi : i₁.1 = i₂.1
  · have hi' : i₁ = i₂ := Fin.ext hi; subst hi'
    by_cases hj : j₁.1 = j₂.1
    · have hj' : j₁ = j₂ := Fin.ext hj; subst hj'
      cases b₁ <;> cases b₂
      · rfl
      · simp only [Bool.false_eq_true, ↓reduceIte] at hm1 hm2
        have hdiag : z.re - (-R + (i₁.1 : ℝ) * h) = z.im - (-R + (j₁.1 : ℝ) * h) := by linarith
        simp only [gridInterp, hh_eq, triV1, triV2, triV3, Bool.false_eq_true, ↓reduceIte, hdiag, sub_self,
          zero_smul, add_zero]
      · simp only [Bool.false_eq_true, ↓reduceIte] at hm1 hm2
        have hdiag : z.re - (-R + (i₁.1 : ℝ) * h) = z.im - (-R + (j₁.1 : ℝ) * h) := by linarith
        simp only [gridInterp, hh_eq, triV1, triV2, triV3, Bool.false_eq_true, ↓reduceIte, hdiag, sub_self,
          zero_smul, add_zero]
      · rfl
    · rcases lt_or_gt_of_ne hj with hjlt | hjgt
      · have hj1 : j₂.1 = j₁.1 + 1 := by omega
        have hjsucc : j₁.succ = j₂.castSucc := Fin.ext hj1.symm
        have hyj : -R + (j₂.1 : ℝ) * h = -R + (j₁.1 : ℝ) * h + h := by
          have : (j₂.1 : ℝ) = (j₁.1 : ℝ) + 1 := by exact_mod_cast hj1
          rw [this]; ring
        have hzim : z.im = -R + (j₂.1 : ℝ) * h := by linarith
        have hv1 : (z.im - (-R + (j₁.1 : ℝ) * h)) / h = 1 := by
          rw [hzim, hyj]; field_simp [hh_pos.ne']; ring
        have hv2 : (z.im - (-R + (j₂.1 : ℝ) * h)) / h = 0 := by rw [hzim, sub_self, zero_div]
        cases b₁ <;> cases b₂
        · simp only [Bool.false_eq_true, ↓reduceIte] at hm1
          have hu1 : (z.re - (-R + (i₁.1 : ℝ) * h)) / h = 1 := by
            have : z.re = -R + (i₁.1 : ℝ) * h + h := by linarith
            rw [this]; field_simp [hh_pos.ne']; ring
          simp [gridInterp, hh_eq, triV1, triV2, triV3, hv1, hv2, hu1, hjsucc]
        · simp only [Bool.false_eq_true, ↓reduceIte] at hm1 hm2; linarith
        · simp [gridInterp, hh_eq, triV1, triV2, triV3, hv1, hv2, hjsucc]; abel
        · simp only [Bool.false_eq_true, ↓reduceIte] at hm2
          have hu0 : (z.re - (-R + (i₁.1 : ℝ) * h)) / h = 0 := by
            have : z.re = -R + (i₁.1 : ℝ) * h := by linarith
            rw [this, sub_self, zero_div]
          simp [gridInterp, hh_eq, triV1, triV2, triV3, hv1, hv2, hu0, hjsucc]
      · have hj2 : j₁.1 = j₂.1 + 1 := by omega
        have hjsucc : j₂.succ = j₁.castSucc := Fin.ext hj2.symm
        have hyj : -R + (j₁.1 : ℝ) * h = -R + (j₂.1 : ℝ) * h + h := by
          have : (j₁.1 : ℝ) = (j₂.1 : ℝ) + 1 := by exact_mod_cast hj2
          rw [this]; ring
        have hzim : z.im = -R + (j₁.1 : ℝ) * h := by linarith
        have hv2 : (z.im - (-R + (j₂.1 : ℝ) * h)) / h = 1 := by
          rw [hzim, hyj]; field_simp [hh_pos.ne']; ring
        have hv1 : (z.im - (-R + (j₁.1 : ℝ) * h)) / h = 0 := by rw [hzim, sub_self, zero_div]
        cases b₁ <;> cases b₂
        · simp only [Bool.false_eq_true, ↓reduceIte] at hm2
          have hu1 : (z.re - (-R + (i₁.1 : ℝ) * h)) / h = 1 := by
            have : z.re = -R + (i₁.1 : ℝ) * h + h := by linarith
            rw [this]; field_simp [hh_pos.ne']; ring
          simp [gridInterp, hh_eq, triV1, triV2, triV3, hv1, hv2, hu1, hjsucc]
        · simp [gridInterp, hh_eq, triV1, triV2, triV3, hv1, hv2, hjsucc]; abel
        · simp only [Bool.false_eq_true, ↓reduceIte] at hm1 hm2; linarith
        · simp only [Bool.false_eq_true, ↓reduceIte] at hm1
          have hu0 : (z.re - (-R + (i₁.1 : ℝ) * h)) / h = 0 := by
            have : z.re = -R + (i₁.1 : ℝ) * h := by linarith
            rw [this, sub_self, zero_div]
          simp [gridInterp, hh_eq, triV1, triV2, triV3, hv1, hv2, hu0, hjsucc]
  · have hi1 : i₂.1 = i₁.1 + 1 := by omega
    have hisucc : i₁.succ = i₂.castSucc := Fin.ext hi1.symm
    have hxi : -R + (i₂.1 : ℝ) * h = -R + (i₁.1 : ℝ) * h + h := by
      have : (i₂.1 : ℝ) = (i₁.1 : ℝ) + 1 := by exact_mod_cast hi1
      rw [this]; ring
    have hzre : z.re = -R + (i₂.1 : ℝ) * h := by linarith
    have hu1 : (z.re - (-R + (i₁.1 : ℝ) * h)) / h = 1 := by
      rw [hzre, hxi]; field_simp [hh_pos.ne']; ring
    have hu2 : (z.re - (-R + (i₂.1 : ℝ) * h)) / h = 0 := by rw [hzre, sub_self, zero_div]
    by_cases hj : j₁.1 = j₂.1
    · have hj' : j₁ = j₂ := Fin.ext hj; subst hj'
      cases b₁ <;> cases b₂
      · simp only [Bool.false_eq_true, ↓reduceIte] at hm2
        have hv0 : (z.im - (-R + (j₁.1 : ℝ) * h)) / h = 0 := by
          have : z.im = -R + (j₁.1 : ℝ) * h := by linarith
          rw [this, sub_self, zero_div]
        simp [gridInterp, hh_eq, triV1, triV2, triV3, hu1, hu2, hv0, hisucc]
      · simp [gridInterp, hh_eq, triV1, triV2, triV3, hu1, hu2, hisucc]
      · simp only [Bool.false_eq_true, ↓reduceIte] at hm1 hm2; linarith
      · simp only [Bool.false_eq_true, ↓reduceIte] at hm1
        have hv1 : (z.im - (-R + (j₁.1 : ℝ) * h)) / h = 1 := by
          have : z.im = -R + (j₁.1 : ℝ) * h + h := by linarith
          rw [this]; field_simp [hh_pos.ne']; ring
        simp [gridInterp, hh_eq, triV1, triV2, triV3, hu1, hu2, hv1, hisucc]
    · rcases lt_or_gt_of_ne hj with hjlt | hjgt
      · have hj1 : j₂.1 = j₁.1 + 1 := by omega
        have hjsucc : j₁.succ = j₂.castSucc := Fin.ext hj1.symm
        have hyj : -R + (j₂.1 : ℝ) * h = -R + (j₁.1 : ℝ) * h + h := by
          have : (j₂.1 : ℝ) = (j₁.1 : ℝ) + 1 := by exact_mod_cast hj1
          rw [this]; ring
        have hzim : z.im = -R + (j₂.1 : ℝ) * h := by linarith
        have hv1 : (z.im - (-R + (j₁.1 : ℝ) * h)) / h = 1 := by
          rw [hzim, hyj]; field_simp [hh_pos.ne']; ring
        have hv2 : (z.im - (-R + (j₂.1 : ℝ) * h)) / h = 0 := by rw [hzim, sub_self, zero_div]
        cases b₁ <;> cases b₂ <;> simp [gridInterp, hh_eq, triV1, triV2, triV3, hu1, hu2, hv1, hv2, hisucc, hjsucc]
      · have hj2 : j₁.1 = j₂.1 + 1 := by omega
        have hjsucc : j₂.succ = j₁.castSucc := Fin.ext hj2.symm
        have hyj : -R + (j₁.1 : ℝ) * h = -R + (j₂.1 : ℝ) * h + h := by
          have : (j₁.1 : ℝ) = (j₂.1 : ℝ) + 1 := by exact_mod_cast hj2
          rw [this]; ring
        have hzim : z.im = -R + (j₁.1 : ℝ) * h := by linarith
        have hv2 : (z.im - (-R + (j₂.1 : ℝ) * h)) / h = 1 := by
          rw [hzim, hyj]; field_simp [hh_pos.ne']; ring
        have hv1 : (z.im - (-R + (j₁.1 : ℝ) * h)) / h = 0 := by rw [hzim, sub_self, zero_div]
        cases b₁ <;> cases b₂
        · simp only [Bool.false_eq_true, ↓reduceIte] at hm2; linarith
        · simp [gridInterp, hh_eq, triV1, triV2, triV3, hu1, hu2, hv1, hv2, hisucc, hjsucc]
        · simp only [Bool.false_eq_true, ↓reduceIte] at hm1; linarith
        · simp only [Bool.false_eq_true, ↓reduceIte] at hm1; linarith

/-- Continuity from a finite closed cover (avoids heavy dependent-subtype elaboration). -/
lemma continuous_of_finset_closed_cover {X Y ι : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (s : Finset ι) (S : ι → Set X) (hS : ∀ i ∈ s, IsClosed (S i))
    (hcov : ∀ x : X, ∃ i ∈ s, x ∈ S i)
    (f : X → Y) (hf : ∀ i ∈ s, ContinuousOn f (S i)) : Continuous f := by
  classical
  have hcover : ∀ t : Finset ι, (∀ i ∈ t, IsClosed (S i)) → (∀ i ∈ t, ContinuousOn f (S i)) →
      ContinuousOn f (⋃ i ∈ t, S i) := by
    intro t
    induction t using Finset.induction_on with
    | empty => intro _ _; simp
    | insert a t hat ih =>
      intro hcl hcont
      rw [Finset.set_biUnion_insert]
      exact (hcont a (Finset.mem_insert_self a t)).union_of_isClosed
        (ih (fun i hi => hcl i (Finset.mem_insert_of_mem hi))
          (fun i hi => hcont i (Finset.mem_insert_of_mem hi)))
        (hcl a (Finset.mem_insert_self a t))
        (t.finite_toSet.isClosed_biUnion fun i hi => hcl i (Finset.mem_insert_of_mem hi))
  rw [← continuousOn_univ]
  exact (hcover s hS hf).mono fun x _ => by
    obtain ⟨i, hi, hxi⟩ := hcov x
    exact Set.mem_biUnion hi hxi

lemma gridInterp_agree {R : ℝ} (hR : 0 < R) {N : ℕ} (hN : 0 < N)
    (w : GridVtx N → ℂ) (T₁ T₂ : GridTri N) (z : ℂ)
    (hz1 : z ∈ triSet (gridPt R N (triV1 T₁)) (gridPt R N (triV2 T₁)) (gridPt R N (triV3 T₁)))
    (hz2 : z ∈ triSet (gridPt R N (triV1 T₂)) (gridPt R N (triV2 T₂)) (gridPt R N (triV3 T₂))) :
    gridInterp R N w T₁ z = gridInterp R N w T₂ z := by
  rcases le_total T₁.1.1 T₂.1.1 with h | h
  · exact gridInterp_agree_le hR hN w T₁ T₂ z hz1 hz2 h
  · exact (gridInterp_agree_le hR hN w T₂ T₁ z hz2 hz1 h).symm

/-- Grid exactness: if edge changes vanish around every grid triangle, there is a vertex potential. -/
lemma exists_grid_potential {N : ℕ}
    (ΔH : Fin N → Fin (N + 1) → ℝ) (ΔV : Fin (N + 1) → Fin N → ℝ) (ΔD : Fin N → Fin N → ℝ)
    (htri_L : ∀ i j : Fin N, ΔH i j.castSucc + ΔV i.succ j - ΔD i j = 0)
    (htri_U : ∀ i j : Fin N, ΔD i j - ΔH i j.succ - ΔV i.castSucc j = 0) :
    ∃ ψ : GridVtx N → ℝ,
      ψ (0, 0) = 0 ∧
      (∀ (j : Fin (N + 1)) (i : Fin N), ψ (i.succ, j) - ψ (i.castSucc, j) = ΔH i j) ∧
      (∀ (i : Fin (N + 1)) (j : Fin N), ψ (i, j.succ) - ψ (i, j.castSucc) = ΔV i j) ∧
      (∀ i j : Fin N, ψ (i.succ, j.succ) - ψ (i.castSucc, j.castSucc) = ΔD i j) := by
  let ψ (p : GridVtx N) : ℝ :=
    (∑ k : Fin N, if k.1 < p.1.1 then ΔH k 0 else 0) +
    (∑ l : Fin N, if l.1 < p.2.1 then ΔV p.1 l else 0)
  have hψ0 : ψ (0, 0) = 0 := by
    simp only [ψ, Fin.val_zero, Nat.not_lt_zero, ↓reduceIte, Finset.sum_const_zero, add_zero]
  have hψ_V : ∀ (i : Fin (N + 1)) (j : Fin N), ψ (i, j.succ) - ψ (i, j.castSucc) = ΔV i j := by
    intro i j
    simp only [ψ, Fin.val_succ, Fin.val_castSucc]
    have hdiff : (∑ l : Fin N, if l.1 < j.1 + 1 then ΔV i l else 0) -
        (∑ l : Fin N, if l.1 < j.1 then ΔV i l else 0) = ΔV i j := by
      rw [← Finset.sum_sub_distrib]
      have hpt : ∀ l : Fin N,
          (if l.1 < j.1 + 1 then ΔV i l else 0) - (if l.1 < j.1 then ΔV i l else 0) =
            if l = j then ΔV i j else 0 := by
        intro l
        by_cases hlt : l.1 < j.1
        · have hne : l ≠ j := fun h => by subst h; exact Nat.lt_irrefl _ hlt
          simp [hlt, Nat.lt_succ_of_lt hlt, hne]
        · by_cases heq : l.1 = j.1
          · have hlj : l = j := Fin.ext heq; subst hlj; simp
          · have hlt1 : ¬ l.1 < j.1 + 1 := by omega
            have hne : l ≠ j := fun h => heq (congrArg Fin.val h)
            simp [hlt, hlt1, hne]
      simp_rw [hpt, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    linarith
  have hψ_H : ∀ (j : Fin (N + 1)) (i : Fin N), ψ (i.succ, j) - ψ (i.castSucc, j) = ΔH i j := by
    intro j
    rcases j with ⟨jv, hjv⟩
    induction jv with
    | zero =>
      intro i
      have hj0 : (⟨0, hjv⟩ : Fin (N + 1)) = 0 := rfl
      simp only [ψ, hj0, Fin.val_zero, Nat.not_lt_zero, ↓reduceIte, Finset.sum_const_zero, add_zero,
        Fin.val_succ, Fin.val_castSucc]
      rw [← Finset.sum_sub_distrib]
      have hpt : ∀ k : Fin N,
          (if k.1 < i.1 + 1 then ΔH k 0 else 0) - (if k.1 < i.1 then ΔH k 0 else 0) =
            if k = i then ΔH i 0 else 0 := by
        intro k
        by_cases hlt : k.1 < i.1
        · have hne : k ≠ i := fun h => by subst h; exact Nat.lt_irrefl _ hlt
          simp [hlt, Nat.lt_succ_of_lt hlt, hne]
        · by_cases heq : k.1 = i.1
          · have hki : k = i := Fin.ext heq; subst hki; simp
          · have hlt1 : ¬ k.1 < i.1 + 1 := by omega
            have hne : k ≠ i := fun h => heq (congrArg Fin.val h)
            simp [hlt, hlt1, hne]
      simp_rw [hpt, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    | succ jv ih =>
      intro i
      let jF : Fin N := ⟨jv, Nat.lt_of_succ_lt_succ hjv⟩
      have h1 := ih (Nat.lt_of_succ_lt hjv) i
      have h2 := hψ_V i.succ jF
      have h3 := hψ_V i.castSucc jF
      have h4 := htri_L i jF
      have h5 := htri_U i jF
      have hj_eq : jF.succ = ⟨jv + 1, hjv⟩ := rfl
      have hj_eq0 : jF.castSucc = ⟨jv, Nat.lt_of_succ_lt hjv⟩ := rfl
      rw [hj_eq, hj_eq0] at h2 h3
      rw [hj_eq0] at h4
      rw [hj_eq] at h5
      linarith
  have hψ_D : ∀ i j : Fin N, ψ (i.succ, j.succ) - ψ (i.castSucc, j.castSucc) = ΔD i j := by
    intro i j
    linarith [hψ_H j.castSucc i, hψ_V i.succ j, htri_L i j]
  exact ⟨ψ, hψ0, hψ_H, hψ_V, hψ_D⟩

/-- Propagate `Circle.exp (θ₀ + ψ p) = Q_vtx p` across the `N × N` grid from `(0, 0)`. -/
lemma grid_exp_lift {N : ℕ} (Q_vtx : GridVtx N → Circle) (ψ : GridVtx N → ℝ) (θ₀ : ℝ)
    (h0 : Circle.exp (θ₀ + ψ (0, 0)) = Q_vtx (0, 0))
    (hH : ∀ (i : Fin N) (j : Fin (N + 1)),
      Circle.exp (ψ (i.succ, j) - ψ (i.castSucc, j)) = (Q_vtx (i.castSucc, j))⁻¹ * Q_vtx (i.succ, j))
    (hV : ∀ (i : Fin (N + 1)) (j : Fin N),
      Circle.exp (ψ (i, j.succ) - ψ (i, j.castSucc)) = (Q_vtx (i, j.castSucc))⁻¹ * Q_vtx (i, j.succ)) :
    ∀ p : GridVtx N, Circle.exp (θ₀ + ψ p) = Q_vtx p := by
  intro ⟨⟨iv, hiv⟩, ⟨jv, hjv⟩⟩
  induction jv with
  | zero =>
    induction iv with
    | zero => exact h0
    | succ iv ih =>
      let iF : Fin N := ⟨iv, Nat.lt_of_succ_lt_succ hiv⟩
      have hi1 : iF.succ = ⟨iv + 1, hiv⟩ := rfl
      have hi0 : iF.castSucc = ⟨iv, Nat.lt_of_succ_lt hiv⟩ := rfl
      have hprev := ih (Nat.lt_of_succ_lt hiv)
      have hstep := hH iF ⟨0, hjv⟩
      rw [hi1, hi0] at hstep
      have hsum : θ₀ + ψ (⟨iv + 1, hiv⟩, ⟨0, hjv⟩) =
          (θ₀ + ψ (⟨iv, Nat.lt_of_succ_lt hiv⟩, ⟨0, hjv⟩)) +
            (ψ (⟨iv + 1, hiv⟩, ⟨0, hjv⟩) - ψ (⟨iv, Nat.lt_of_succ_lt hiv⟩, ⟨0, hjv⟩)) := by ring
      rw [hsum, Circle.exp_add, hprev, hstep, mul_inv_cancel_left]
  | succ jv ih =>
    let jF : Fin N := ⟨jv, Nat.lt_of_succ_lt_succ hjv⟩
    have hj1 : jF.succ = ⟨jv + 1, hjv⟩ := rfl
    have hj0 : jF.castSucc = ⟨jv, Nat.lt_of_succ_lt hjv⟩ := rfl
    have hprev := ih (Nat.lt_of_succ_lt hjv)
    have hstep := hV ⟨iv, hiv⟩ jF
    rw [hj1, hj0] at hstep
    have hsum : θ₀ + ψ (⟨iv, hiv⟩, ⟨jv + 1, hjv⟩) =
        (θ₀ + ψ (⟨iv, hiv⟩, ⟨jv, Nat.lt_of_succ_lt hjv⟩)) +
          (ψ (⟨iv, hiv⟩, ⟨jv + 1, hjv⟩) - ψ (⟨iv, hiv⟩, ⟨jv, Nat.lt_of_succ_lt hjv⟩)) := by ring
    rw [hsum, Circle.exp_add, hprev, hstep, mul_inv_cancel_left]

/-- Pointwise value of the factored `Circle`-valued map `Q` after removing all zero-triangle factors. -/
noncomputable def gridQPt {N : ℕ} (ZeroTris : Finset (GridTri N))
    (zZero : ∀ T, T ∈ ZeroTris → ℂ) (mZero : GridTri N → ℤ)
    (z : ℂ) (wval : ℂ) (hwval : wval ≠ 0) (hz : ∀ T : ZeroTris, z ≠ zZero T.1 T.2) : Circle :=
  dirVal 0 wval hwval * ∏ T ∈ ZeroTris.attach, (dirVal (zZero T.1 T.2) z (hz T)) ^ (-mZero T.1)

/-- Edge path of the factored `Circle`-valued map `Q` along a grid segment `p → q`. -/
noncomputable def gridQEdge {R : ℝ} {N : ℕ} (w : GridVtx N → ℂ)
    (ZeroTris : Finset (GridTri N)) (zZero : ∀ T, T ∈ ZeroTris → ℂ) (mZero : GridTri N → ℤ)
    (hno_edge_zero : ∀ p q : GridVtx N, p ≠ q → ∀ t : Icc (0 : ℝ) 1, segPath (w p) (w q) t ≠ 0)
    (p q : GridVtx N) (hpq : p ≠ q)
    (hnot : ∀ T : ZeroTris, ∀ t : Icc (0 : ℝ) 1, segPath (gridPt R N p) (gridPt R N q) t ≠ zZero T.1 T.2) :
    C(Icc (0 : ℝ) 1, Circle) :=
  ⟨fun t => dirVal 0 (segPath (w p) (w q) t) (hno_edge_zero p q hpq t) *
      ∏ T ∈ ZeroTris.attach, (dirVal (zZero T.1 T.2) (segPath (gridPt R N p) (gridPt R N q) t) (hnot T t)) ^ (-mZero T.1),
    ((continuous_dirVal 0).comp
      (Continuous.subtype_mk (segPath (w p) (w q)).continuous (hno_edge_zero p q hpq))).mul
      (continuous_finsetProd _ fun T _ =>
        ((continuous_dirVal (zZero T.1 T.2)).comp
          (Continuous.subtype_mk (segPath (gridPt R N p) (gridPt R N q)).continuous (hnot T))).zpow _)⟩

/-- Steps 6–7: For any general-position grid vertex values `w`, extract all zero triangles,
their unique strict-interior zeros `zZero` and signs `mZero`, and show `Q` has zero winding
around every triangle of the grid. -/
lemma grid_zero_winding_exact {R : ℝ} (hRpos : 0 < R) {N : ℕ} (hN_pos : 0 < N)
    (w : GridVtx N → ℂ) (hw_ne0 : ∀ p, w p ≠ 0)
    (hw_cross : ∀ p q, p ≠ q → cross (w p) (w q) ≠ 0) :
    ∃ (ZeroTris : Finset (GridTri N))
      (zZero : ∀ T, T ∈ ZeroTris → ℂ)
      (mZero : GridTri N → ℤ)
      (hno_edge_zero : ∀ p q : GridVtx N, p ≠ q → ∀ t : Icc (0 : ℝ) 1, segPath (w p) (w q) t ≠ 0)
      (hzZero_not_edge : ∀ (T : GridTri N) (hT : T ∈ ZeroTris) (p q : GridVtx N) (T' : GridTri N),
        (p = triV1 T' ∨ p = triV2 T' ∨ p = triV3 T') →
        (q = triV1 T' ∨ q = triV2 T' ∨ q = triV3 T') →
        ∀ t : Icc (0 : ℝ) 1, segPath (gridPt R N p) (gridPt R N q) t ≠ zZero T hT),
      (∀ T, T ∈ ZeroTris ↔
        ∃ z ∈ triSet (gridPt R N (triV1 T)) (gridPt R N (triV2 T)) (gridPt R N (triV3 T)),
          gridInterp R N w T z = 0) ∧
      (∀ T (hT : T ∈ ZeroTris),
        zZero T hT ∈ triSet (gridPt R N (triV1 T)) (gridPt R N (triV2 T)) (gridPt R N (triV3 T)) ∧
        gridInterp R N w T (zZero T hT) = 0) ∧
      (∀ T (hT : T ∈ ZeroTris) T', T' ≠ T →
        zZero T hT ∉ triSet (gridPt R N (triV1 T')) (gridPt R N (triV2 T')) (gridPt R N (triV3 T'))) ∧
      (∀ T : GridTri N,
        pathChange (gridQEdge (R := R) w ZeroTris zZero mZero hno_edge_zero (triV1 T) (triV2 T) (triV_distinct T).1
          (fun T' t => hzZero_not_edge T'.1 T'.2 _ _ T (Or.inl rfl) (Or.inr (Or.inl rfl)) t)) +
        pathChange (gridQEdge (R := R) w ZeroTris zZero mZero hno_edge_zero (triV2 T) (triV3 T) (triV_distinct T).2.1
          (fun T' t => hzZero_not_edge T'.1 T'.2 _ _ T (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) t)) +
        pathChange (gridQEdge (R := R) w ZeroTris zZero mZero hno_edge_zero (triV3 T) (triV1 T) (triV_distinct T).2.2
          (fun T' t => hzZero_not_edge T'.1 T'.2 _ _ T (Or.inr (Or.inr rfl)) (Or.inl rfl) t)) = 0) := by
  let PT : GridTri N → ℂ → ℂ := gridInterp R N w
  have hPT_cont : ∀ T : GridTri N, Continuous (PT T) := gridInterp_cont R N w
  have hPT_bary : ∀ (T : GridTri N) (a b c : ℝ), a + b + c = 1 →
      PT T (a • gridPt R N (triV1 T) + b • gridPt R N (triV2 T) + c • gridPt R N (triV3 T)) =
        a • w (triV1 T) + b • w (triV2 T) + c • w (triV3 T) :=
    gridInterp_bary hRpos hN_pos w
  have hPT_seg : ∀ (T : GridTri N) (p q : GridVtx N),
      (p = triV1 T ∨ p = triV2 T ∨ p = triV3 T) →
      (q = triV1 T ∨ q = triV2 T ∨ q = triV3 T) →
      ∀ t : Icc (0 : ℝ) 1,
        PT T (segPath (gridPt R N p) (gridPt R N q) t) = segPath (w p) (w q) t :=
    gridInterp_seg hRpos hN_pos w
  have hno_edge_zero : ∀ p q : GridVtx N, p ≠ q → ∀ t : Icc (0 : ℝ) 1, segPath (w p) (w q) t ≠ 0 := by
    intro p q hpq t h0
    by_cases ht : (t : ℝ) = 0
    · have : w p = 0 := by simpa [segPath, ht] using h0
      exact hw_ne0 p this
    · have ht_pos : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 (Ne.symm ht)
      have hcr : cross (w p) (segPath (w p) (w q) t) = (t : ℝ) * cross (w p) (w q) := by
        simp only [segPath, ContinuousMap.coe_mk, cross_add_right, cross_smul_right, cross_self,
          mul_zero, zero_add]
      rw [h0] at hcr
      have hcr0 : cross (w p) 0 = 0 := by simp [cross]
      rw [hcr0] at hcr
      exact hw_cross p q hpq ((mul_eq_zero.mp hcr.symm).resolve_left ht_pos.ne')
  classical
  let HasZero (T : GridTri N) : Prop :=
    ∃ z ∈ triSet (gridPt R N (triV1 T)) (gridPt R N (triV2 T)) (gridPt R N (triV3 T)), PT T z = 0
  let ZeroTris : Finset (GridTri N) := Finset.univ.filter fun T => HasZero T
  have hzero_bary : ∀ T : GridTri N, HasZero T →
      ∃ a b c : ℝ, 0 < a ∧ 0 < b ∧ 0 < c ∧ a + b + c = 1 ∧
        a • w (triV1 T) + b • w (triV2 T) + c • w (triV3 T) = 0 ∧
        cross (w (triV2 T) - w (triV1 T)) (w (triV3 T) - w (triV1 T)) ≠ 0 := by
    intro T ⟨z, ⟨a, b, c, ha, hb, hc, habc, hz_eq⟩, hPT0⟩
    rw [hz_eq, hPT_bary T a b c habc] at hPT0
    have ⟨hd12, hd23, hd31⟩ := triV_distinct T
    have ha_pos : 0 < a := by
      refine lt_of_le_of_ne ha (fun h0 => ?_)
      rw [← h0, zero_smul, zero_add] at hPT0
      have hb1 : b = 1 - c := by linarith
      have hseg : segPath (w (triV2 T)) (w (triV3 T)) ⟨c, hc, by linarith⟩ = 0 := by
        simp only [segPath, ContinuousMap.coe_mk, ← hb1]; exact hPT0
      exact hno_edge_zero _ _ hd23 _ hseg
    have hb_pos : 0 < b := by
      refine lt_of_le_of_ne hb (fun h0 => ?_)
      rw [← h0, zero_smul, add_zero] at hPT0
      have ha1 : a = 1 - c := by linarith
      have hseg : segPath (w (triV1 T)) (w (triV3 T)) ⟨c, hc, by linarith⟩ = 0 := by
        simp only [segPath, ContinuousMap.coe_mk, ← ha1]; exact hPT0
      exact hno_edge_zero _ _ hd31.symm _ hseg
    have hc_pos : 0 < c := by
      refine lt_of_le_of_ne hc (fun h0 => ?_)
      rw [← h0, zero_smul, add_zero] at hPT0
      have ha1 : a = 1 - b := by linarith
      have hseg : segPath (w (triV1 T)) (w (triV2 T)) ⟨b, hb, by linarith⟩ = 0 := by
        simp only [segPath, ContinuousMap.coe_mk, ← ha1]; exact hPT0
      exact hno_edge_zero _ _ hd12 _ hseg
    have hcr_ne : cross (w (triV2 T) - w (triV1 T)) (w (triV3 T) - w (triV1 T)) ≠ 0 := by
      intro hcr0
      have h12 : cross (w (triV1 T)) (w (triV2 T)) =
          c * cross (w (triV2 T) - w (triV1 T)) (w (triV3 T) - w (triV1 T)) := by
        have hre : a * (w (triV1 T)).re + b * (w (triV2 T)).re + c * (w (triV3 T)).re = 0 := by
          have := congrArg Complex.re hPT0; simpa [Complex.real_smul] using this
        have him : a * (w (triV1 T)).im + b * (w (triV2 T)).im + c * (w (triV3 T)).im = 0 := by
          have := congrArg Complex.im hPT0; simpa [Complex.real_smul] using this
        simp only [cross, Complex.sub_re, Complex.sub_im]
        linear_combination ((w (triV2 T)).im - (w (triV1 T)).im) * hre -
          ((w (triV2 T)).re - (w (triV1 T)).re) * him -
          ((w (triV1 T)).re * (w (triV2 T)).im - (w (triV1 T)).im * (w (triV2 T)).re) * habc
      rw [hcr0, mul_zero] at h12
      exact hw_cross _ _ hd12 h12
    exact ⟨a, b, c, ha_pos, hb_pos, hc_pos, habc, hPT0, hcr_ne⟩
  let zZero : ∀ T : GridTri N, T ∈ ZeroTris → ℂ := fun T hT =>
    let h := hzero_bary T (Finset.mem_filter.mp hT).2
    let a := h.choose
    let b := h.choose_spec.choose
    let c := h.choose_spec.choose_spec.choose
    a • gridPt R N (triV1 T) + b • gridPt R N (triV2 T) + c • gridPt R N (triV3 T)
  let mZero : GridTri N → ℤ := fun T =>
    if 0 < cross (w (triV2 T) - w (triV1 T)) (w (triV3 T) - w (triV1 T)) then 1 else -1
  have hzZero_in : ∀ (T : GridTri N) (hT : T ∈ ZeroTris),
      zZero T hT ∈ triSet (gridPt R N (triV1 T)) (gridPt R N (triV2 T)) (gridPt R N (triV3 T)) ∧
      PT T (zZero T hT) = 0 := by
    intro T hT
    have hzb := hzero_bary T (Finset.mem_filter.mp hT).2
    refine ⟨⟨hzb.choose, hzb.choose_spec.choose, hzb.choose_spec.choose_spec.choose,
        hzb.choose_spec.choose_spec.choose_spec.1.le,
        hzb.choose_spec.choose_spec.choose_spec.2.1.le,
        hzb.choose_spec.choose_spec.choose_spec.2.2.1.le,
        hzb.choose_spec.choose_spec.choose_spec.2.2.2.1, rfl⟩, ?_⟩
    simp only [zZero]
    rw [hPT_bary T _ _ _ hzb.choose_spec.choose_spec.choose_spec.2.2.2.1]
    exact hzb.choose_spec.choose_spec.choose_spec.2.2.2.2.1
  have hzZero_not_other : ∀ (T : GridTri N) (hT : T ∈ ZeroTris) (T' : GridTri N),
      T' ≠ T → zZero T hT ∉ triSet (gridPt R N (triV1 T')) (gridPt R N (triV2 T')) (gridPt R N (triV3 T')) := by
    intro T hT T' hne
    have hzb := hzero_bary T (Finset.mem_filter.mp hT).2
    exact strict_interior_not_mem_other_gridTri hRpos hN_pos hne
      hzb.choose_spec.choose_spec.choose_spec.1
      hzb.choose_spec.choose_spec.choose_spec.2.1
      hzb.choose_spec.choose_spec.choose_spec.2.2.1
      hzb.choose_spec.choose_spec.choose_spec.2.2.2.1
  have hzZero_not_triLoop : ∀ (T : GridTri N) (hT : T ∈ ZeroTris) (T' : GridTri N) (t : Icc (0 : ℝ) 1),
      triLoop (gridPt R N (triV1 T')) (gridPt R N (triV2 T')) (gridPt R N (triV3 T')) t ≠ zZero T hT := by
    intro T hT T' t heq
    by_cases hTT : T' = T
    · rcases hTT with rfl
      have hPT0 : PT T' (zZero T' hT) = 0 := (hzZero_in T' hT).2
      rw [← heq] at hPT0
      have ⟨hd12, hd23, hd31⟩ := triV_distinct T'
      simp only [triLoop, ContinuousMap.coe_mk] at hPT0
      split_ifs at hPT0 with h1 h2
      · have hseg := hPT_seg T' (triV1 T') (triV2 T') (Or.inl rfl) (Or.inr (Or.inl rfl))
          ⟨3 * (t : ℝ), by linarith [t.2.1], by linarith⟩
        rw [segPath, ContinuousMap.coe_mk] at hseg
        rw [hseg] at hPT0
        exact hno_edge_zero _ _ hd12 _ hPT0
      · have harg : (2 - 3 * (t : ℝ)) • gridPt R N (triV2 T') + (3 * (t : ℝ) - 1) • gridPt R N (triV3 T') =
            segPath (gridPt R N (triV2 T')) (gridPt R N (triV3 T')) ⟨3 * (t : ℝ) - 1, by linarith, by linarith⟩ := by
          simp only [segPath, ContinuousMap.coe_mk]
          congr 2; ring
        rw [harg, hPT_seg T' (triV2 T') (triV3 T') (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl))] at hPT0
        exact hno_edge_zero _ _ hd23 _ hPT0
      · have harg : (3 - 3 * (t : ℝ)) • gridPt R N (triV3 T') + (3 * (t : ℝ) - 2) • gridPt R N (triV1 T') =
            segPath (gridPt R N (triV3 T')) (gridPt R N (triV1 T')) ⟨3 * (t : ℝ) - 2, by linarith, by linarith [t.2.2]⟩ := by
          simp only [segPath, ContinuousMap.coe_mk]
          congr 2; ring
        rw [harg, hPT_seg T' (triV3 T') (triV1 T') (Or.inr (Or.inr rfl)) (Or.inl rfl)] at hPT0
        exact hno_edge_zero _ _ hd31 _ hPT0
    · exact hzZero_not_other T hT T' hTT (heq ▸ triLoop_mem_triSet _ _ _ t)
  have hzZero_not_edge : ∀ (T : GridTri N) (hT : T ∈ ZeroTris) (p q : GridVtx N) (T' : GridTri N),
      (p = triV1 T' ∨ p = triV2 T' ∨ p = triV3 T') →
      (q = triV1 T' ∨ q = triV2 T' ∨ q = triV3 T') →
      ∀ t : Icc (0 : ℝ) 1, segPath (gridPt R N p) (gridPt R N q) t ≠ zZero T hT := by
    intro T hT p q T' hp hq t heq
    by_cases hpq : p = q
    · subst hpq
      have hv_on_loop : ∃ s : Icc (0 : ℝ) 1,
          triLoop (gridPt R N (triV1 T')) (gridPt R N (triV2 T')) (gridPt R N (triV3 T')) s = gridPt R N p := by
        rcases hp with rfl | rfl | rfl
        · exact ⟨⟨0, left_mem_Icc.mpr zero_le_one⟩, triLoop_zero _ _ _⟩
        · exact ⟨⟨1 / 3, by norm_num, by norm_num⟩, by simp [triLoop]⟩
        · exact ⟨⟨2 / 3, by norm_num, by norm_num⟩, by simp [triLoop]; norm_num⟩
      obtain ⟨s, hs⟩ := hv_on_loop
      have hseg : segPath (gridPt R N p) (gridPt R N p) t = gridPt R N p := by
        simp only [segPath, ContinuousMap.coe_mk, ← add_smul, sub_add_cancel, one_smul]
      rw [hseg] at heq
      exact hzZero_not_triLoop T hT T' s (hs.trans heq)
    · by_cases hTT : T' = T
      · rcases hTT with rfl
        have hPT0 : PT T' (zZero T' hT) = 0 := (hzZero_in T' hT).2
        rw [← heq, hPT_seg T' p q hp hq t] at hPT0
        exact hno_edge_zero p q hpq t hPT0
      · have hmem : segPath (gridPt R N p) (gridPt R N q) t ∈
            triSet (gridPt R N (triV1 T')) (gridPt R N (triV2 T')) (gridPt R N (triV3 T')) := by
          have hpM : gridPt R N p ∈ triSet (gridPt R N (triV1 T')) (gridPt R N (triV2 T')) (gridPt R N (triV3 T')) := by
            rcases hp with rfl | rfl | rfl
            · exact mem_triSet_v1 _ _ _
            · exact mem_triSet_v2 _ _ _
            · exact mem_triSet_v3 _ _ _
          have hqM : gridPt R N q ∈ triSet (gridPt R N (triV1 T')) (gridPt R N (triV2 T')) (gridPt R N (triV3 T')) := by
            rcases hq with rfl | rfl | rfl
            · exact mem_triSet_v1 _ _ _
            · exact mem_triSet_v2 _ _ _
            · exact mem_triSet_v3 _ _ _
          exact convex_triSet _ _ _ hpM hqM (sub_nonneg.mpr t.2.2) t.2.1 (by ring)
        exact hzZero_not_other T hT T' hTT (heq ▸ hmem)
  refine ⟨ZeroTris, zZero, mZero, hno_edge_zero, hzZero_not_edge,
    fun T => by simp only [ZeroTris, HasZero, PT, Finset.mem_filter, Finset.mem_univ, true_and],
    hzZero_in, hzZero_not_other, fun T => ?_⟩
  have ⟨hd12, hd23, hd31⟩ := triV_distinct T
  have hPT_loop_ne0 : ∀ t : Icc (0 : ℝ) 1, triLoop (w (triV1 T)) (w (triV2 T)) (w (triV3 T)) t ≠ 0 := by
    intro t
    simp only [triLoop, ContinuousMap.coe_mk]
    split_ifs with h1 h2
    · exact hno_edge_zero _ _ hd12 ⟨3 * (t : ℝ), by linarith [t.2.1], by linarith⟩
    · have h := hno_edge_zero _ _ hd23 ⟨3 * (t : ℝ) - 1, by linarith, by linarith⟩
      have e1 : 1 - (3 * (t : ℝ) - 1) = 2 - 3 * (t : ℝ) := by ring
      simp only [segPath, ContinuousMap.coe_mk, e1] at h
      exact h
    · have h := hno_edge_zero _ _ hd31 ⟨3 * (t : ℝ) - 2, by linarith, by linarith [t.2.2]⟩
      have e1 : 1 - (3 * (t : ℝ) - 2) = 3 - 3 * (t : ℝ) := by ring
      simp only [segPath, ContinuousMap.coe_mk, e1] at h
      exact h
  let γP : C(Icc (0 : ℝ) 1, Circle) :=
    ⟨fun t => dirVal 0 (triLoop (w (triV1 T)) (w (triV2 T)) (w (triV3 T)) t) (hPT_loop_ne0 t),
      (continuous_dirVal 0).comp
        (Continuous.subtype_mk (triLoop (w (triV1 T)) (w (triV2 T)) (w (triV3 T))).continuous hPT_loop_ne0)⟩
  let γZ : ZeroTris → C(Icc (0 : ℝ) 1, Circle) := fun T' =>
    ⟨fun t => dirVal (zZero T'.1 T'.2)
        (triLoop (gridPt R N (triV1 T)) (gridPt R N (triV2 T)) (gridPt R N (triV3 T)) t)
        (hzZero_not_triLoop T'.1 T'.2 T t),
      (continuous_dirVal (zZero T'.1 T'.2)).comp
        (Continuous.subtype_mk (triLoop _ _ _).continuous (hzZero_not_triLoop T'.1 T'.2 T))⟩
  let γQ : C(Icc (0 : ℝ) 1, Circle) := γP * ∏ T' ∈ ZeroTris.attach, (γZ T') ^ (-mZero T'.1)
  have hsplit : pathChange γQ =
      pathChange (gridQEdge (R := R) w ZeroTris zZero mZero hno_edge_zero (triV1 T) (triV2 T) hd12
        (fun T' t => hzZero_not_edge T'.1 T'.2 _ _ T (Or.inl rfl) (Or.inr (Or.inl rfl)) t)) +
      pathChange (gridQEdge (R := R) w ZeroTris zZero mZero hno_edge_zero (triV2 T) (triV3 T) hd23
        (fun T' t => hzZero_not_edge T'.1 T'.2 _ _ T (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) t)) +
      pathChange (gridQEdge (R := R) w ZeroTris zZero mZero hno_edge_zero (triV3 T) (triV1 T) hd31
        (fun T' t => hzZero_not_edge T'.1 T'.2 _ _ T (Or.inr (Or.inr rfl)) (Or.inl rfl) t)) := by
    refine pathChange_triLoop_eq_sum (p₁ := gridPt R N (triV1 T)) (p₂ := gridPt R N (triV2 T))
      (p₃ := gridPt R N (triV3 T)) γQ _ _ _ ?_ ?_ ?_
    · intro s
      have htl : ∀ a b c : ℂ,
          triLoop a b c ⟨(s : ℝ) / 3, by linarith [s.2.1], by linarith [s.2.2]⟩ = segPath a b s := by
        intro a b c
        simp only [triLoop, segPath, ContinuousMap.coe_mk, if_pos (show (s : ℝ) / 3 ≤ 1 / 3 by linarith [s.2.2])]
        have : 3 * ((s : ℝ) / 3) = (s : ℝ) := by ring
        rw [this]
      simp only [γQ, γP, γZ, gridQEdge, ContinuousMap.coe_mul, ContinuousMap.coe_prod,
        ContinuousMap.coe_zpow, Pi.mul_apply, Finset.prod_apply, Pi.pow_apply, ContinuousMap.coe_mk]
      congr 1
      · apply Subtype.ext; simp only [dirVal, sub_zero, htl]
      · refine Finset.prod_congr rfl fun T' _ => ?_
        congr 1; apply Subtype.ext; simp only [dirVal, htl]
    · intro s
      have htl : ∀ a b c : ℂ,
          triLoop a b c ⟨(1 + (s : ℝ)) / 3, by linarith [s.2.1], by linarith [s.2.2]⟩ = segPath b c s := by
        intro a b c
        simp only [triLoop, segPath, ContinuousMap.coe_mk]
        split_ifs with h1 h2
        · have hs0 : (s : ℝ) = 0 := by linarith [s.2.1]
          rw [hs0]; norm_num
        · have e1 : 2 - 3 * ((1 + (s : ℝ)) / 3) = 1 - (s : ℝ) := by ring
          have e2 : 3 * ((1 + (s : ℝ)) / 3) - 1 = (s : ℝ) := by ring
          rw [e1, e2]
        · linarith [s.2.2]
      simp only [γQ, γP, γZ, gridQEdge, ContinuousMap.coe_mul, ContinuousMap.coe_prod,
        ContinuousMap.coe_zpow, Pi.mul_apply, Finset.prod_apply, Pi.pow_apply, ContinuousMap.coe_mk]
      congr 1
      · apply Subtype.ext; simp only [dirVal, sub_zero, htl]
      · refine Finset.prod_congr rfl fun T' _ => ?_
        congr 1; apply Subtype.ext; simp only [dirVal, htl]
    · intro s
      have htl : ∀ a b c : ℂ,
          triLoop a b c ⟨(2 + (s : ℝ)) / 3, by linarith [s.2.1], by linarith [s.2.2]⟩ = segPath c a s := by
        intro a b c
        simp only [triLoop, segPath, ContinuousMap.coe_mk]
        split_ifs with h1 h2
        · linarith [s.2.1]
        · have hs0 : (s : ℝ) = 0 := by linarith [s.2.1]
          rw [hs0]; norm_num
        · have e1 : 3 - 3 * ((2 + (s : ℝ)) / 3) = 1 - (s : ℝ) := by ring
          have e2 : 3 * ((2 + (s : ℝ)) / 3) - 2 = (s : ℝ) := by ring
          rw [e1, e2]
      simp only [γQ, γP, γZ, gridQEdge, ContinuousMap.coe_mul, ContinuousMap.coe_prod,
        ContinuousMap.coe_zpow, Pi.mul_apply, Finset.prod_apply, Pi.pow_apply, ContinuousMap.coe_mk]
      congr 1
      · apply Subtype.ext; simp only [dirVal, sub_zero, htl]
      · refine Finset.prod_congr rfl fun T' _ => ?_
        congr 1; apply Subtype.ext; simp only [dirVal, htl]
  rw [← hsplit, pathChange_mul, pathChange_finset_prod]
  have hZ_val : ∀ T' : ZeroTris, pathChange (γZ T') = if T'.1 = T then 2 * Real.pi else 0 := by
    intro T'
    split_ifs with hEq
    · rcases T' with ⟨T', hT'⟩; subst hEq
      have hzb := hzero_bary T' (Finset.mem_filter.mp hT').2
      exact pathChange_dirVal_triLoop_inside
        hzb.choose_spec.choose_spec.choose_spec.1
        hzb.choose_spec.choose_spec.choose_spec.2.1
        hzb.choose_spec.choose_spec.choose_spec.2.2.1
        hzb.choose_spec.choose_spec.choose_spec.2.2.2.1
        rfl (gridTri_cross_pos hRpos hN_pos T') _
    · have hnot : zZero T'.1 T'.2 ∉ triSet (gridPt R N (triV1 T)) (gridPt R N (triV2 T)) (gridPt R N (triV3 T)) :=
        hzZero_not_other T'.1 T'.2 T (Ne.symm hEq)
      let gS : C(triSet (gridPt R N (triV1 T)) (gridPt R N (triV2 T)) (gridPt R N (triV3 T)), Circle) :=
        ⟨fun z => dirVal (zZero T'.1 T'.2) z.1 (fun h => hnot (h ▸ z.2)),
          (continuous_dirVal (zZero T'.1 T'.2)).comp
            (Continuous.subtype_mk continuous_subtype_val (fun z (h : z.1 = zZero T'.1 T'.2) => hnot (h ▸ z.2)))⟩
      let lp : C(Icc (0 : ℝ) 1, triSet (gridPt R N (triV1 T)) (gridPt R N (triV2 T)) (gridPt R N (triV3 T))) :=
        ⟨fun t => ⟨triLoop (gridPt R N (triV1 T)) (gridPt R N (triV2 T)) (gridPt R N (triV3 T)) t,
          triLoop_mem_triSet _ _ _ t⟩,
          (triLoop _ _ _).continuous.subtype_mk (triLoop_mem_triSet _ _ _)⟩
      have hloop : lp ⟨0, left_mem_Icc.mpr zero_le_one⟩ = lp ⟨1, right_mem_Icc.mpr zero_le_one⟩ := by
        apply Subtype.ext
        change triLoop _ _ _ ⟨0, _⟩ = triLoop _ _ _ ⟨1, _⟩
        rw [triLoop_zero, triLoop_one]
      have heq_c : γZ T' = gS.comp lp := by ext t; rfl
      rw [heq_c]
      exact pathChange_eq_zero_of_convex (convex_triSet _ _ _) gS lp hloop
  have hP_val : pathChange γP = if T ∈ ZeroTris then (mZero T : ℝ) * (2 * Real.pi) else 0 := by
    split_ifs with hT
    · have hzb := hzero_bary T (Finset.mem_filter.mp hT).2
      have hcr_ne := hzb.choose_spec.choose_spec.choose_spec.2.2.2.2.2
      simp only [mZero]
      split_ifs with hpos
      · simp only [Int.cast_one, one_mul]
        exact pathChange_dirVal_zero_triLoop_pos
          hzb.choose_spec.choose_spec.choose_spec.1
          hzb.choose_spec.choose_spec.choose_spec.2.1
          hzb.choose_spec.choose_spec.choose_spec.2.2.1
          hzb.choose_spec.choose_spec.choose_spec.2.2.2.1
          hzb.choose_spec.choose_spec.choose_spec.2.2.2.2.1 hpos _
      · have hneg : cross (w (triV2 T) - w (triV1 T)) (w (triV3 T) - w (triV1 T)) < 0 :=
          lt_of_le_of_ne (le_of_not_gt hpos) hcr_ne
        simp only [Int.cast_neg, Int.cast_one, neg_mul, one_mul]
        exact pathChange_dirVal_zero_triLoop_neg
          hzb.choose_spec.choose_spec.choose_spec.1
          hzb.choose_spec.choose_spec.choose_spec.2.1
          hzb.choose_spec.choose_spec.choose_spec.2.2.1
          hzb.choose_spec.choose_spec.choose_spec.2.2.2.1
          hzb.choose_spec.choose_spec.choose_spec.2.2.2.2.1 hneg _
    · have hno0 : ∀ z ∈ triSet (gridPt R N (triV1 T)) (gridPt R N (triV2 T)) (gridPt R N (triV3 T)), PT T z ≠ 0 :=
        fun z hz h0 => hT (Finset.mem_filter.mpr ⟨Finset.mem_univ T, z, hz, h0⟩)
      let gS : C(triSet (gridPt R N (triV1 T)) (gridPt R N (triV2 T)) (gridPt R N (triV3 T)), Circle) :=
        ⟨fun z => dirVal 0 (PT T z.1) (hno0 z.1 z.2),
          (continuous_dirVal 0).comp
            (Continuous.subtype_mk ((hPT_cont T).comp continuous_subtype_val) (fun z => hno0 z.1 z.2))⟩
      let lp : C(Icc (0 : ℝ) 1, triSet (gridPt R N (triV1 T)) (gridPt R N (triV2 T)) (gridPt R N (triV3 T))) :=
        ⟨fun t => ⟨triLoop (gridPt R N (triV1 T)) (gridPt R N (triV2 T)) (gridPt R N (triV3 T)) t,
          triLoop_mem_triSet _ _ _ t⟩,
          (triLoop _ _ _).continuous.subtype_mk (triLoop_mem_triSet _ _ _)⟩
      have hloop : lp ⟨0, left_mem_Icc.mpr zero_le_one⟩ = lp ⟨1, right_mem_Icc.mpr zero_le_one⟩ := by
        apply Subtype.ext
        change triLoop _ _ _ ⟨0, _⟩ = triLoop _ _ _ ⟨1, _⟩
        rw [triLoop_zero, triLoop_one]
      have heq_c : γP = gS.comp lp := by
        ext t
        change (dirVal 0 (triLoop (w (triV1 T)) (w (triV2 T)) (w (triV3 T)) t) (hPT_loop_ne0 t) : ℂ) =
          (dirVal 0 (PT T (triLoop (gridPt R N (triV1 T)) (gridPt R N (triV2 T)) (gridPt R N (triV3 T)) t))
            (hno0 _ (triLoop_mem_triSet _ _ _ t)) : ℂ)
        congr 2
        simp only [triLoop, ContinuousMap.coe_mk]
        split_ifs with h1 h2
        · have hb := hPT_bary T (1 - 3 * (t : ℝ)) (3 * (t : ℝ)) 0 (by ring)
          simp only [zero_smul, add_zero] at hb
          exact hb.symm
        · have hb := hPT_bary T 0 (2 - 3 * (t : ℝ)) (3 * (t : ℝ) - 1) (by ring)
          simp only [zero_smul, zero_add] at hb
          exact hb.symm
        · have hrew : (3 - 3 * (t : ℝ)) • gridPt R N (triV3 T) + (3 * (t : ℝ) - 2) • gridPt R N (triV1 T) =
              (3 * (t : ℝ) - 2) • gridPt R N (triV1 T) + (0 : ℝ) • gridPt R N (triV2 T) +
                (3 - 3 * (t : ℝ)) • gridPt R N (triV3 T) := by
            simp only [zero_smul, add_zero]; abel
          rw [hrew, hPT_bary T _ _ _ (by ring)]
          simp only [zero_smul, add_zero]; abel
      rw [heq_c]
      exact pathChange_eq_zero_of_convex (convex_triSet _ _ _) gS lp hloop
  rw [hP_val]
  have hsumZ : (∑ T' ∈ ZeroTris.attach, pathChange ((γZ T') ^ (-mZero T'.1))) =
      if T ∈ ZeroTris then -(mZero T : ℝ) * (2 * Real.pi) else 0 := by
    have hterm : ∀ T' ∈ ZeroTris.attach,
        pathChange ((γZ T') ^ (-mZero T'.1)) =
          if T'.1 = T then -(mZero T'.1 : ℝ) * (2 * Real.pi) else 0 := by
      intro T' _
      rw [pathChange_zpow, hZ_val T']
      split_ifs <;> simp
    rw [Finset.sum_congr rfl hterm]
    by_cases hT : T ∈ ZeroTris
    · rw [if_pos hT, Finset.sum_eq_single (⟨T, hT⟩ : ZeroTris)]
      · simp
      · intro T' _ hne
        have hne' : T'.1 ≠ T := fun h => hne (Subtype.ext h)
        simp [hne']
      · intro h; exact absurd (Finset.mem_attach _ _) h
    · rw [if_neg hT]
      refine Finset.sum_eq_zero fun T' _ => ?_
      have hne : T'.1 ≠ T := fun h => hT (h ▸ T'.2)
      simp [hne]
  rw [hsumZ]
  split_ifs <;> ring

/-- Steps 8–9: Construct the vertex potential `ψ` and coherent lifts `θ_T` on every non-zero triangle `T`. -/
lemma exists_grid_zero_factorization {R : ℝ} (hRpos : 0 < R) {N : ℕ} (hN_pos : 0 < N)
    (w : GridVtx N → ℂ) (hw_ne0 : ∀ p, w p ≠ 0)
    (hw_cross : ∀ p q, p ≠ q → cross (w p) (w q) ≠ 0) :
    ∃ (ZeroTris : Finset (GridTri N))
      (zZero : ∀ T, T ∈ ZeroTris → ℂ)
      (mZero : GridTri N → ℤ)
      (ψ : GridVtx N → ℝ)
      (θ₀ : ℝ),
      (∀ T, T ∈ ZeroTris ↔
        ∃ z ∈ triSet (gridPt R N (triV1 T)) (gridPt R N (triV2 T)) (gridPt R N (triV3 T)),
          gridInterp R N w T z = 0) ∧
      (∀ T (hT : T ∈ ZeroTris),
        zZero T hT ∈ triSet (gridPt R N (triV1 T)) (gridPt R N (triV2 T)) (gridPt R N (triV3 T)) ∧
        gridInterp R N w T (zZero T hT) = 0) ∧
      (∀ T (hT : T ∈ ZeroTris) T', T' ≠ T →
        zZero T hT ∉ triSet (gridPt R N (triV1 T')) (gridPt R N (triV2 T')) (gridPt R N (triV3 T'))) ∧
      (∀ (T : GridTri N) (hT : T ∉ ZeroTris),
        ∃ θT : C(triSet (gridPt R N (triV1 T)) (gridPt R N (triV2 T)) (gridPt R N (triV3 T)), ℝ),
          (∀ z : triSet (gridPt R N (triV1 T)) (gridPt R N (triV2 T)) (gridPt R N (triV3 T)),
            ∀ (hwz : gridInterp R N w T z.1 ≠ 0) (hzZ : ∀ T' : ZeroTris, z.1 ≠ zZero T'.1 T'.2),
              Circle.exp (θT z) = gridQPt ZeroTris zZero mZero z.1 (gridInterp R N w T z.1) hwz hzZ) ∧
          (∀ p : GridVtx N, (hp : p = triV1 T ∨ p = triV2 T ∨ p = triV3 T) →
            θT ⟨gridPt R N p, by rcases hp with rfl | rfl | rfl <;>
              [exact mem_triSet_v1 _ _ _; exact mem_triSet_v2 _ _ _; exact mem_triSet_v3 _ _ _]⟩ = θ₀ + ψ p)) := by
  obtain ⟨ZeroTris, zZero, mZero, hno_edge_zero, hzZero_not_edge,
    hZero_iff, hzZero_in, hzZero_not_other, hQ_tri_zero⟩ :=
    grid_zero_winding_exact hRpos hN_pos w hw_ne0 hw_cross
  let Q_pt := gridQPt ZeroTris zZero mZero
  let Q_edge := gridQEdge (R := R) w ZeroTris zZero mZero hno_edge_zero
  have hnot_H : ∀ (i : Fin N) (j : Fin (N + 1)) (T' : ZeroTris) (t : Icc (0 : ℝ) 1),
      segPath (gridPt R N (i.castSucc, j)) (gridPt R N (i.succ, j)) t ≠ zZero T'.1 T'.2 := by
    intro i j T' t
    by_cases hj : j.1 < N
    · exact hzZero_not_edge T'.1 T'.2 _ _ (i, ⟨j.1, hj⟩, false) (Or.inl rfl) (Or.inr (Or.inl rfl)) t
    · have hjN : j.1 = N := Nat.le_antisymm (Nat.le_of_lt_succ j.2) (Nat.not_lt.mp hj)
      let j' : Fin N := ⟨N - 1, Nat.sub_lt hN_pos one_pos⟩
      have hjs : j'.succ = j := Fin.ext ((Nat.sub_add_cancel hN_pos).trans hjN.symm)
      rw [← hjs]
      exact hzZero_not_edge T'.1 T'.2 _ _ (i, j', true) (Or.inr (Or.inr rfl)) (Or.inr (Or.inl rfl)) t
  have hnot_V : ∀ (i : Fin (N + 1)) (j : Fin N) (T' : ZeroTris) (t : Icc (0 : ℝ) 1),
      segPath (gridPt R N (i, j.castSucc)) (gridPt R N (i, j.succ)) t ≠ zZero T'.1 T'.2 := by
    intro i j T' t
    by_cases hi : i.1 < N
    · exact hzZero_not_edge T'.1 T'.2 _ _ (⟨i.1, hi⟩, j, true) (Or.inl rfl) (Or.inr (Or.inr rfl)) t
    · have hiN : i.1 = N := Nat.le_antisymm (Nat.le_of_lt_succ i.2) (Nat.not_lt.mp hi)
      let i' : Fin N := ⟨N - 1, Nat.sub_lt hN_pos one_pos⟩
      have his : i'.succ = i := Fin.ext ((Nat.sub_add_cancel hN_pos).trans hiN.symm)
      rw [← his]
      exact hzZero_not_edge T'.1 T'.2 _ _ (i', j, false) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) t
  have hnot_D : ∀ (i j : Fin N) (T' : ZeroTris) (t : Icc (0 : ℝ) 1),
      segPath (gridPt R N (i.castSucc, j.castSucc)) (gridPt R N (i.succ, j.succ)) t ≠ zZero T'.1 T'.2 :=
    fun i j T' t => hzZero_not_edge T'.1 T'.2 _ _ (i, j, true) (Or.inl rfl) (Or.inr (Or.inl rfl)) t
  have hne_H : ∀ (i : Fin N) (j : Fin (N + 1)), (i.castSucc, j) ≠ (i.succ, j) := fun i j h =>
    Nat.ne_of_lt (Nat.lt_succ_self i.1) (congrArg (fun x : GridVtx N => x.1.1) h)
  have hne_V : ∀ (i : Fin (N + 1)) (j : Fin N), (i, j.castSucc) ≠ (i, j.succ) := fun i j h =>
    Nat.ne_of_lt (Nat.lt_succ_self j.1) (congrArg (fun x : GridVtx N => x.2.1) h)
  have hne_D : ∀ (i j : Fin N), (i.castSucc, j.castSucc) ≠ (i.succ, j.succ) := fun i j h =>
    Nat.ne_of_lt (Nat.lt_succ_self i.1) (congrArg (fun x : GridVtx N => x.1.1) h)
  let ΔH (i : Fin N) (j : Fin (N + 1)) : ℝ :=
    pathChange (Q_edge (i.castSucc, j) (i.succ, j) (hne_H i j) (hnot_H i j))
  let ΔV (i : Fin (N + 1)) (j : Fin N) : ℝ :=
    pathChange (Q_edge (i, j.castSucc) (i, j.succ) (hne_V i j) (hnot_V i j))
  let ΔD (i j : Fin N) : ℝ :=
    pathChange (Q_edge (i.castSucc, j.castSucc) (i.succ, j.succ) (hne_D i j) (hnot_D i j))
  have hQ_edge_rev : ∀ (p q : GridVtx N) (hpq : p ≠ q)
      (hnot : ∀ T : ZeroTris, ∀ t : Icc (0 : ℝ) 1, segPath (gridPt R N p) (gridPt R N q) t ≠ zZero T.1 T.2)
      (hnot' : ∀ T : ZeroTris, ∀ t : Icc (0 : ℝ) 1, segPath (gridPt R N q) (gridPt R N p) t ≠ zZero T.1 T.2),
      pathChange (Q_edge q p hpq.symm hnot') = -pathChange (Q_edge p q hpq hnot) := by
    intro p q hpq hnot hnot'
    have heq : Q_edge q p hpq.symm hnot' =
        (Q_edge p q hpq hnot).comp ⟨fun t : Icc (0 : ℝ) 1 => ⟨1 - (t : ℝ), by linarith [t.2.2], by linarith [t.2.1]⟩,
          (continuous_const.sub continuous_subtype_val).subtype_mk _⟩ := by
      ext t
      have hsr : ∀ a b : ℂ, segPath b a t = segPath a b ⟨1 - (t : ℝ), by linarith [t.2.2], by linarith [t.2.1]⟩ := by
        intro a b; simp only [segPath, ContinuousMap.coe_mk, sub_sub_cancel]; abel
      change ((Q_edge q p hpq.symm hnot') t : ℂ) = ((Q_edge p q hpq hnot) ⟨1 - (t : ℝ), _⟩ : ℂ)
      congr 1
      simp only [Q_edge, gridQEdge, ContinuousMap.coe_mk]
      congr 1
      · apply Subtype.ext; simp only [dirVal, sub_zero, hsr]
      · refine Finset.prod_congr rfl fun T' _ => ?_
        congr 1; apply Subtype.ext; simp only [dirVal, hsr]
    rw [heq, pathChange_reverse]
  have htri_L : ∀ i j : Fin N, ΔH i j.castSucc + ΔV i.succ j - ΔD i j = 0 := by
    intro i j
    have h0 := hQ_tri_zero (i, j, false)
    have hrev := hQ_edge_rev (i.castSucc, j.castSucc) (i.succ, j.succ) (hne_D i j) (hnot_D i j)
      (fun T' t => hzZero_not_edge T'.1 T'.2 _ _ (i, j, false) (Or.inr (Or.inr rfl)) (Or.inl rfl) t)
    have e1 : pathChange (Q_edge (triV1 (i, j, false)) (triV2 (i, j, false)) (triV_distinct (i, j, false)).1
        (fun T' t => hzZero_not_edge T'.1 T'.2 _ _ (i, j, false) (Or.inl rfl) (Or.inr (Or.inl rfl)) t)) =
        ΔH i j.castSucc := rfl
    have e2 : pathChange (Q_edge (triV2 (i, j, false)) (triV3 (i, j, false)) (triV_distinct (i, j, false)).2.1
        (fun T' t => hzZero_not_edge T'.1 T'.2 _ _ (i, j, false) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) t)) =
        ΔV i.succ j := rfl
    have e3 : pathChange (Q_edge (triV3 (i, j, false)) (triV1 (i, j, false)) (triV_distinct (i, j, false)).2.2
        (fun T' t => hzZero_not_edge T'.1 T'.2 _ _ (i, j, false) (Or.inr (Or.inr rfl)) (Or.inl rfl) t)) =
        -ΔD i j := hrev
    change pathChange (Q_edge _ _ _ _) + pathChange (Q_edge _ _ _ _) + pathChange (Q_edge _ _ _ _) = 0 at h0
    rw [e1, e2, e3] at h0
    linarith
  have htri_U : ∀ i j : Fin N, ΔD i j - ΔH i j.succ - ΔV i.castSucc j = 0 := by
    intro i j
    have h0 := hQ_tri_zero (i, j, true)
    have hrev1 := hQ_edge_rev (i.castSucc, j.succ) (i.succ, j.succ) (hne_H i j.succ) (hnot_H i j.succ)
      (fun T' t => hzZero_not_edge T'.1 T'.2 _ _ (i, j, true) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) t)
    have hrev2 := hQ_edge_rev (i.castSucc, j.castSucc) (i.castSucc, j.succ) (hne_V i.castSucc j) (hnot_V i.castSucc j)
      (fun T' t => hzZero_not_edge T'.1 T'.2 _ _ (i, j, true) (Or.inr (Or.inr rfl)) (Or.inl rfl) t)
    have e1 : pathChange (Q_edge (triV1 (i, j, true)) (triV2 (i, j, true)) (triV_distinct (i, j, true)).1
        (fun T' t => hzZero_not_edge T'.1 T'.2 _ _ (i, j, true) (Or.inl rfl) (Or.inr (Or.inl rfl)) t)) =
        ΔD i j := rfl
    have e2 : pathChange (Q_edge (triV2 (i, j, true)) (triV3 (i, j, true)) (triV_distinct (i, j, true)).2.1
        (fun T' t => hzZero_not_edge T'.1 T'.2 _ _ (i, j, true) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) t)) =
        -ΔH i j.succ := hrev1
    have e3 : pathChange (Q_edge (triV3 (i, j, true)) (triV1 (i, j, true)) (triV_distinct (i, j, true)).2.2
        (fun T' t => hzZero_not_edge T'.1 T'.2 _ _ (i, j, true) (Or.inr (Or.inr rfl)) (Or.inl rfl) t)) =
        -ΔV i.castSucc j := hrev2
    change pathChange (Q_edge _ _ _ _) + pathChange (Q_edge _ _ _ _) + pathChange (Q_edge _ _ _ _) = 0 at h0
    rw [e1, e2, e3] at h0
    linarith
  obtain ⟨ψ, hψ0, hψ_H, hψ_V, hψ_D⟩ := exists_grid_potential ΔH ΔV ΔD htri_L htri_U
  have hnot_vtx : ∀ (p : GridVtx N) (T' : ZeroTris), gridPt R N p ≠ zZero T'.1 T'.2 := by
    intro p T'
    by_cases hp : p.1.1 < N
    · have h := hnot_H ⟨p.1.1, hp⟩ p.2 T' ⟨0, left_mem_Icc.mpr zero_le_one⟩
      rw [segPath_zero] at h
      exact h
    · have hpN : p.1.1 = N := Nat.le_antisymm (Nat.le_of_lt_succ p.1.2) (Nat.not_lt.mp hp)
      let i' : Fin N := ⟨N - 1, Nat.sub_lt hN_pos one_pos⟩
      have his : i'.succ = p.1 := Fin.ext ((Nat.sub_add_cancel hN_pos).trans hpN.symm)
      have h := hnot_H i' p.2 T' ⟨1, right_mem_Icc.mpr zero_le_one⟩
      rw [segPath_one, his] at h
      exact h
  let Q_vtx (p : GridVtx N) : Circle := Q_pt (gridPt R N p) (w p) (hw_ne0 p) (hnot_vtx p)
  let θ₀ : ℝ := Complex.arg (Q_vtx (0, 0) : ℂ)
  have hψ_exp : ∀ p : GridVtx N, Circle.exp (θ₀ + ψ p) = Q_vtx p := by
    refine grid_exp_lift Q_vtx ψ θ₀ (by rw [hψ0, add_zero]; exact circle_exp_arg_eq) (fun i j => ?_) (fun i j => ?_)
    · rw [hψ_H j i]
      have hce := circle_exp_pathChange (Q_edge (i.castSucc, j) (i.succ, j) (hne_H i j) (hnot_H i j))
      have h0e : Q_edge (i.castSucc, j) (i.succ, j) (hne_H i j) (hnot_H i j) ⟨0, left_mem_Icc.mpr zero_le_one⟩ =
          Q_vtx (i.castSucc, j) := by
        apply Subtype.ext
        simp only [Q_edge, gridQEdge, Q_vtx, Q_pt, gridQPt, ContinuousMap.coe_mk, Circle.coe_mul, segPath_zero]
      have h1e : Q_edge (i.castSucc, j) (i.succ, j) (hne_H i j) (hnot_H i j) ⟨1, right_mem_Icc.mpr zero_le_one⟩ =
          Q_vtx (i.succ, j) := by
        apply Subtype.ext
        simp only [Q_edge, gridQEdge, Q_vtx, Q_pt, gridQPt, ContinuousMap.coe_mk, Circle.coe_mul, segPath_one]
      rw [h0e, h1e] at hce
      exact hce
    · rw [hψ_V i j]
      have hce := circle_exp_pathChange (Q_edge (i, j.castSucc) (i, j.succ) (hne_V i j) (hnot_V i j))
      have h0e : Q_edge (i, j.castSucc) (i, j.succ) (hne_V i j) (hnot_V i j) ⟨0, left_mem_Icc.mpr zero_le_one⟩ =
          Q_vtx (i, j.castSucc) := by
        apply Subtype.ext
        simp only [Q_edge, gridQEdge, Q_vtx, Q_pt, gridQPt, ContinuousMap.coe_mk, Circle.coe_mul, segPath_zero]
      have h1e : Q_edge (i, j.castSucc) (i, j.succ) (hne_V i j) (hnot_V i j) ⟨1, right_mem_Icc.mpr zero_le_one⟩ =
          Q_vtx (i, j.succ) := by
        apply Subtype.ext
        simp only [Q_edge, gridQEdge, Q_vtx, Q_pt, gridQPt, ContinuousMap.coe_mk, Circle.coe_mul, segPath_one]
      rw [h0e, h1e] at hce
      exact hce
  refine ⟨ZeroTris, zZero, mZero, ψ, θ₀, hZero_iff, hzZero_in, hzZero_not_other, fun T hT => ?_⟩
  have hno0 : ∀ z : triSet (gridPt R N (triV1 T)) (gridPt R N (triV2 T)) (gridPt R N (triV3 T)),
      gridInterp R N w T z.1 ≠ 0 :=
    fun z h0 => hT ((hZero_iff T).mpr ⟨z.1, z.2, h0⟩)
  have hnoZ : ∀ (T' : ZeroTris) (z : triSet (gridPt R N (triV1 T)) (gridPt R N (triV2 T)) (gridPt R N (triV3 T))),
      z.1 ≠ zZero T'.1 T'.2 :=
    fun T' z heq => hzZero_not_other T'.1 T'.2 T (fun h => hT (h ▸ T'.2)) (heq ▸ z.2)
  let QT : C(triSet (gridPt R N (triV1 T)) (gridPt R N (triV2 T)) (gridPt R N (triV3 T)), Circle) :=
    ⟨fun z => Q_pt z.1 (gridInterp R N w T z.1) (hno0 z) (fun T' => hnoZ T' z),
      ((continuous_dirVal 0).comp
        (Continuous.subtype_mk ((gridInterp_cont R N w T).comp continuous_subtype_val) hno0)).mul
        (continuous_finsetProd _ fun T' _ =>
          ((continuous_dirVal (zZero T'.1 T'.2)).comp
            (Continuous.subtype_mk continuous_subtype_val (hnoZ T'))).zpow _)⟩
  have hv1_exp : Circle.exp (θ₀ + ψ (triV1 T)) = QT ⟨gridPt R N (triV1 T), mem_triSet_v1 _ _ _⟩ := by
    rw [hψ_exp]
    apply Subtype.ext
    simp only [Q_vtx, QT, Q_pt, gridQPt, ContinuousMap.coe_mk, Circle.coe_mul, gridInterp_v1 hRpos hN_pos w T]
  obtain ⟨θT, hθT1, hθT_exp⟩ :=
    exists_lift_of_compact_convex (isCompact_triSet _ _ _) (convex_triSet _ _ _)
      (mem_triSet_v1 _ _ _) QT hv1_exp
  refine ⟨θT, fun z hwz hzZ => hθT_exp z, fun p hp => ?_⟩
  rcases hp with rfl | rfl | rfl
  · exact hθT1
  · have hseg_mem : ∀ t : Icc (0 : ℝ) 1,
        segPath (gridPt R N (triV1 T)) (gridPt R N (triV2 T)) t ∈
          triSet (gridPt R N (triV1 T)) (gridPt R N (triV2 T)) (gridPt R N (triV3 T)) := fun t =>
      convex_triSet _ _ _ (mem_triSet_v1 _ _ _) (mem_triSet_v2 _ _ _) (sub_nonneg.mpr t.2.2) t.2.1 (by ring)
    let segT : C(Icc (0 : ℝ) 1, triSet (gridPt R N (triV1 T)) (gridPt R N (triV2 T)) (gridPt R N (triV3 T))) :=
      ⟨fun t => ⟨segPath (gridPt R N (triV1 T)) (gridPt R N (triV2 T)) t, hseg_mem t⟩,
        (segPath _ _).continuous.subtype_mk hseg_mem⟩
    have hcomp_eq : QT.comp segT = Q_edge (triV1 T) (triV2 T) (triV_distinct T).1
        (fun T' t => hzZero_not_edge T'.1 T'.2 _ _ T (Or.inl rfl) (Or.inr (Or.inl rfl)) t) := by
      ext t
      change (QT (segT t) : ℂ) = ((Q_edge _ _ _ _) t : ℂ)
      congr 1
      simp only [QT, Q_edge, gridQEdge, Q_pt, gridQPt, segT, ContinuousMap.coe_mk]
      congr 1
      apply Subtype.ext
      simp only [dirVal, sub_zero, gridInterp_seg hRpos hN_pos w T (triV1 T) (triV2 T) (Or.inl rfl) (Or.inr (Or.inl rfl)) t]
    have hpc := pathChange_eq_of_lift (γ := QT.comp segT) (θ := θT.comp segT) (fun t => hθT_exp (segT t))
    rw [hcomp_eq] at hpc
    have h0 : segT ⟨0, left_mem_Icc.mpr zero_le_one⟩ = ⟨gridPt R N (triV1 T), mem_triSet_v1 _ _ _⟩ := by
      apply Subtype.ext; exact segPath_zero _ _
    have h1 : segT ⟨1, right_mem_Icc.mpr zero_le_one⟩ = ⟨gridPt R N (triV2 T), mem_triSet_v2 _ _ _⟩ := by
      apply Subtype.ext; exact segPath_one _ _
    simp only [ContinuousMap.comp_apply, h0, h1, hθT1] at hpc
    rcases T with ⟨i, j, b⟩
    cases b
    · have hΔ := hψ_H j.castSucc i
      have heq : pathChange (Q_edge (triV1 (i, j, false)) (triV2 (i, j, false)) (triV_distinct (i, j, false)).1
          (fun T' t => hzZero_not_edge T'.1 T'.2 _ _ (i, j, false) (Or.inl rfl) (Or.inr (Or.inl rfl)) t)) =
          ΔH i j.castSucc := rfl
      rw [heq] at hpc; simp only [triV1, triV2, Bool.false_eq_true, ↓reduceIte] at hpc ⊢; linarith
    · have hΔ := hψ_D i j
      have heq : pathChange (Q_edge (triV1 (i, j, true)) (triV2 (i, j, true)) (triV_distinct (i, j, true)).1
          (fun T' t => hzZero_not_edge T'.1 T'.2 _ _ (i, j, true) (Or.inl rfl) (Or.inr (Or.inl rfl)) t)) =
          ΔD i j := rfl
      rw [heq] at hpc; simp only [triV1, triV2, ↓reduceIte] at hpc ⊢; linarith
  · have hseg_mem : ∀ t : Icc (0 : ℝ) 1,
        segPath (gridPt R N (triV1 T)) (gridPt R N (triV3 T)) t ∈
          triSet (gridPt R N (triV1 T)) (gridPt R N (triV2 T)) (gridPt R N (triV3 T)) := fun t =>
      convex_triSet _ _ _ (mem_triSet_v1 _ _ _) (mem_triSet_v3 _ _ _) (sub_nonneg.mpr t.2.2) t.2.1 (by ring)
    let segT : C(Icc (0 : ℝ) 1, triSet (gridPt R N (triV1 T)) (gridPt R N (triV2 T)) (gridPt R N (triV3 T))) :=
      ⟨fun t => ⟨segPath (gridPt R N (triV1 T)) (gridPt R N (triV3 T)) t, hseg_mem t⟩,
        (segPath _ _).continuous.subtype_mk hseg_mem⟩
    have hcomp_eq : QT.comp segT = Q_edge (triV1 T) (triV3 T) (triV_distinct T).2.2.symm
        (fun T' t => hzZero_not_edge T'.1 T'.2 _ _ T (Or.inl rfl) (Or.inr (Or.inr rfl)) t) := by
      ext t
      change (QT (segT t) : ℂ) = ((Q_edge _ _ _ _) t : ℂ)
      congr 1
      simp only [QT, Q_edge, gridQEdge, Q_pt, gridQPt, segT, ContinuousMap.coe_mk]
      congr 1
      apply Subtype.ext
      simp only [dirVal, sub_zero, gridInterp_seg hRpos hN_pos w T (triV1 T) (triV3 T) (Or.inl rfl) (Or.inr (Or.inr rfl)) t]
    have hpc := pathChange_eq_of_lift (γ := QT.comp segT) (θ := θT.comp segT) (fun t => hθT_exp (segT t))
    rw [hcomp_eq] at hpc
    have h0 : segT ⟨0, left_mem_Icc.mpr zero_le_one⟩ = ⟨gridPt R N (triV1 T), mem_triSet_v1 _ _ _⟩ := by
      apply Subtype.ext; exact segPath_zero _ _
    have h1 : segT ⟨1, right_mem_Icc.mpr zero_le_one⟩ = ⟨gridPt R N (triV3 T), mem_triSet_v3 _ _ _⟩ := by
      apply Subtype.ext; exact segPath_one _ _
    simp only [ContinuousMap.comp_apply, h0, h1, hθT1] at hpc
    rcases T with ⟨i, j, b⟩
    cases b
    · have hΔ := hψ_D i j
      have heq : pathChange (Q_edge (triV1 (i, j, false)) (triV3 (i, j, false)) (triV_distinct (i, j, false)).2.2.symm
          (fun T' t => hzZero_not_edge T'.1 T'.2 _ _ (i, j, false) (Or.inl rfl) (Or.inr (Or.inr rfl)) t)) =
          ΔD i j := rfl
      rw [heq] at hpc; simp only [triV1, triV3, Bool.false_eq_true, ↓reduceIte] at hpc ⊢; linarith
    · have hΔ := hψ_V i.castSucc j
      have heq : pathChange (Q_edge (triV1 (i, j, true)) (triV3 (i, j, true)) (triV_distinct (i, j, true)).2.2.symm
          (fun T' t => hzZero_not_edge T'.1 T'.2 _ _ (i, j, true) (Or.inl rfl) (Or.inr (Or.inr rfl)) t)) =
          ΔV i.castSucc j := rfl
      rw [heq] at hpc; simp only [triV1, triV3, ↓reduceIte] at hpc ⊢; linarith

/-- Surjectivity of `Φ : (BddComp hK →₀ ℤ) →+ Additive (Bruschlinsky K)`. -/
theorem phi_surjective {K : Set ℂ} (hK : IsCompact K) : Function.Surjective (phi hK) := by
  intro y
  obtain ⟨f, hf_eq⟩ := QuotientGroup.mk_surjective (Additive.toMul y)
  -- Step 1: Tietze extend (f : K → ℂ) to F : C(ℂ, ℂ)
  let fC : C(K, ℂ) := ⟨fun z => (f z : ℂ), continuous_subtype_val.comp f.continuous⟩
  obtain ⟨F, hF_ext⟩ := ContinuousMap.exists_restrict_eq hK.isClosed fC
  have hF_on_K : ∀ z : K, F z.1 = (f z : ℂ) := fun z => by
    have := congrArg (fun (m : C(K, ℂ)) => m z) hF_ext
    simpa [fC] using this
  -- Step 2: Enclose K in (-R, R)²
  obtain ⟨R, hRpos, hKR⟩ := exists_pos_ball_superset hK
  -- Step 3: Uniform continuity of F on compact [-R, R]²
  let Box : Set ℂ := {z : ℂ | -R ≤ z.re ∧ z.re ≤ R ∧ -R ≤ z.im ∧ z.im ≤ R}
  have hBox_cpt : IsCompact Box := by
    have heq : Box = Complex.equivRealProdCLM ⁻¹' (Icc (-R) R ×ˢ Icc (-R) R) := by
      ext z; simp [Box, Complex.equivRealProdCLM_apply]; tauto
    rw [heq]
    exact Complex.equivRealProdCLM.toHomeomorph.isCompact_preimage.mpr (isCompact_Icc.prod isCompact_Icc)
  have huc : UniformContinuousOn F Box := hBox_cpt.uniformContinuousOn_of_continuous F.continuous.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδpos, hδ⟩ := huc (1 / 4) (by norm_num)
  obtain ⟨N, hN_gt⟩ := exists_nat_gt (4 * R / δ)
  have hN_pos : 0 < N := by
    by_contra h0
    have hN0 : N = 0 := Nat.eq_zero_of_not_pos h0
    subst hN0; linarith [div_pos (by linarith : (0 : ℝ) < 4 * R) hδpos]
  set h := 2 * R / (N : ℝ)
  have hh_pos : 0 < h := div_pos (by linarith) (Nat.cast_pos.mpr hN_pos)
  have hh_lt : 2 * h < δ := by
    have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
    have h1 := (div_lt_iff₀ hδpos).mp hN_gt
    have : 2 * h = 4 * R / (N : ℝ) := by simp only [h]; ring
    rw [this, div_lt_iff₀ hNR]
    linarith
  -- Step 4: General-position perturbation of F on grid vertices
  obtain ⟨w, hw_dist, hw_ne0, hw_cross⟩ :=
    exists_general_position_perturbation (fun p : GridVtx N => F (gridPt R N p)) (ε := 1 / 4) (by norm_num)
  -- Helper: gridPt lies in Box
  have hgrid_box : ∀ p : GridVtx N, gridPt R N p ∈ Box := fun p => by
    have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
    have hNh : (N : ℝ) * h = 2 * R := by simp only [h]; field_simp [hNR.ne']
    have h1 : (p.1.1 : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (Nat.le_of_lt_succ p.1.2)
    have h2 : (p.2.1 : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (Nat.le_of_lt_succ p.2.2)
    refine ⟨by simp [gridPt]; nlinarith [Nat.cast_nonneg (α := ℝ) p.1.1],
      by simp [gridPt]; nlinarith,
      by simp [gridPt]; nlinarith [Nat.cast_nonneg (α := ℝ) p.2.1],
      by simp [gridPt]; nlinarith⟩
  -- Helper: diameter of every grid triangle is < δ
  have htri_diam : ∀ (T : GridTri N) (z : ℂ),
      z ∈ triSet (gridPt R N (triV1 T)) (gridPt R N (triV2 T)) (gridPt R N (triV3 T)) →
      z ∈ Box ∧ ∀ p, (p = triV1 T ∨ p = triV2 T ∨ p = triV3 T) → ‖z - gridPt R N p‖ < δ := by
    intro T z hz
    have hmem := (mem_gridTri_iff hRpos hN_pos T z).mp hz
    rcases T with ⟨i, j, b⟩
    have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
    have hNh : (N : ℝ) * h = 2 * R := by simp only [h]; field_simp [hNR.ne']
    have hi1 : (i.1 : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast i.2
    have hj1 : (j.1 : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast j.2
    have hbox_z : -R + (i.1 : ℝ) * h ≤ z.re ∧ z.re ≤ -R + ((i.1 : ℝ) + 1) * h ∧
        -R + (j.1 : ℝ) * h ≤ z.im ∧ z.im ≤ -R + ((j.1 : ℝ) + 1) * h := by
      cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at hmem <;>
        exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    refine ⟨⟨by nlinarith [Nat.cast_nonneg (α := ℝ) i.1], by nlinarith,
      by nlinarith [Nat.cast_nonneg (α := ℝ) j.1], by nlinarith⟩, fun p hp => ?_⟩
    have hbox_p : -R + (i.1 : ℝ) * h ≤ (gridPt R N p).re ∧ (gridPt R N p).re ≤ -R + ((i.1 : ℝ) + 1) * h ∧
        -R + (j.1 : ℝ) * h ≤ (gridPt R N p).im ∧ (gridPt R N p).im ≤ -R + ((j.1 : ℝ) + 1) * h := by
      rcases hp with rfl | rfl | rfl <;> cases b <;>
        simp only [triV1, triV2, triV3, gridPt, Bool.false_eq_true, ↓reduceIte,
          Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one] <;>
        exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    have hre : |z.re - (gridPt R N p).re| ≤ h := abs_le.mpr ⟨by linarith, by linarith⟩
    have him : |z.im - (gridPt R N p).im| ≤ h := abs_le.mpr ⟨by linarith, by linarith⟩
    have hnorm : ‖z - gridPt R N p‖ ≤ |z.re - (gridPt R N p).re| + |z.im - (gridPt R N p).im| := by
      simpa [Complex.sub_re, Complex.sub_im] using Complex.norm_le_abs_re_add_abs_im (z - gridPt R N p)
    linarith
  -- Step 5: Affine interpolation P_T on each grid triangle T
  let PT : GridTri N → ℂ → ℂ := gridInterp R N w
  have hPT_cont : ∀ T : GridTri N, Continuous (PT T) := gridInterp_cont R N w
  have hPT_bary : ∀ (T : GridTri N) (a b c : ℝ), a + b + c = 1 →
      PT T (a • gridPt R N (triV1 T) + b • gridPt R N (triV2 T) + c • gridPt R N (triV3 T)) =
        a • w (triV1 T) + b • w (triV2 T) + c • w (triV3 T) :=
    gridInterp_bary hRpos hN_pos w
  have hPT_v1 : ∀ T, PT T (gridPt R N (triV1 T)) = w (triV1 T) := gridInterp_v1 hRpos hN_pos w
  have hPT_v2 : ∀ T, PT T (gridPt R N (triV2 T)) = w (triV2 T) := gridInterp_v2 hRpos hN_pos w
  have hPT_v3 : ∀ T, PT T (gridPt R N (triV3 T)) = w (triV3 T) := gridInterp_v3 hRpos hN_pos w
  have hPT_seg : ∀ (T : GridTri N) (p q : GridVtx N),
      (p = triV1 T ∨ p = triV2 T ∨ p = triV3 T) →
      (q = triV1 T ∨ q = triV2 T ∨ q = triV3 T) →
      ∀ t : Icc (0 : ℝ) 1,
        PT T (segPath (gridPt R N p) (gridPt R N q) t) = segPath (w p) (w q) t :=
    gridInterp_seg hRpos hN_pos w
  have hPT_agree : ∀ (T₁ T₂ : GridTri N) (z : ℂ),
      z ∈ triSet (gridPt R N (triV1 T₁)) (gridPt R N (triV2 T₁)) (gridPt R N (triV3 T₁)) →
      z ∈ triSet (gridPt R N (triV1 T₂)) (gridPt R N (triV2 T₂)) (gridPt R N (triV3 T₂)) →
      PT T₁ z = PT T₂ z :=
    gridInterp_agree hRpos hN_pos w
  -- Step 6–9: Extract zero triangles, zeros, signs, potential, and coherent triangle lifts!
  classical
  obtain ⟨ZeroTris, zZero, mZero, ψ, θ₀, hZero_iff, hzZero_in, hzZero_not_other, hQ_good_lift⟩ :=
    exists_grid_zero_factorization hRpos hN_pos w hw_ne0 hw_cross
  -- Every triangle meeting K has ‖PT T z' - f z‖ < 1/2 for all z' ∈ T, so T ∉ ZeroTris!
  have hT_near_K : ∀ (T : GridTri N) (z : K),
      z.1 ∈ triSet (gridPt R N (triV1 T)) (gridPt R N (triV2 T)) (gridPt R N (triV3 T)) →
      ∀ z' ∈ triSet (gridPt R N (triV1 T)) (gridPt R N (triV2 T)) (gridPt R N (triV3 T)),
        ‖PT T z' - (f z : ℂ)‖ < 1 / 2 := by
    intro T z hz z' ⟨a, b, c, ha, hb, hc, habc, hz'_eq⟩
    rw [hz'_eq, hPT_bary T a b c habc]
    have ⟨hzBox, hz_dist⟩ := htri_diam T z.1 hz
    have htri_v : ∀ p, (p = triV1 T ∨ p = triV2 T ∨ p = triV3 T) → ‖w p - (f z : ℂ)‖ < 1 / 2 := by
      intro p hp
      have hFp : ‖F (gridPt R N p) - F z.1‖ < 1 / 4 := by
        have hd : dist (gridPt R N p) z.1 < δ := by
          rw [dist_eq_norm, norm_sub_rev]; exact hz_dist p hp
        simpa [dist_eq_norm] using hδ (gridPt R N p) (hgrid_box p) z.1 hzBox hd
      rw [hF_on_K z] at hFp
      calc ‖w p - (f z : ℂ)‖ = ‖(w p - F (gridPt R N p)) + (F (gridPt R N p) - (f z : ℂ))‖ := by ring_nf
        _ ≤ ‖w p - F (gridPt R N p)‖ + ‖F (gridPt R N p) - (f z : ℂ)‖ := norm_add_le _ _
        _ < 1 / 4 + 1 / 4 := add_lt_add (hw_dist p) hFp
        _ = 1 / 2 := by norm_num
    have hrew : a • w (triV1 T) + b • w (triV2 T) + c • w (triV3 T) - (f z : ℂ) =
        a • (w (triV1 T) - (f z : ℂ)) + b • (w (triV2 T) - (f z : ℂ)) + c • (w (triV3 T) - (f z : ℂ)) := by
      simp only [Complex.real_smul]
      linear_combination (f z : ℂ) * (by exact_mod_cast habc : (a : ℂ) + b + c = 1)
    rw [hrew]
    have hle : ‖a • (w (triV1 T) - (f z : ℂ)) + b • (w (triV2 T) - (f z : ℂ)) + c • (w (triV3 T) - (f z : ℂ))‖ ≤
        a * ‖w (triV1 T) - (f z : ℂ)‖ + b * ‖w (triV2 T) - (f z : ℂ)‖ + c * ‖w (triV3 T) - (f z : ℂ)‖ := by
      calc _ ≤ ‖a • (w (triV1 T) - (f z : ℂ)) + b • (w (triV2 T) - (f z : ℂ))‖ +
              ‖c • (w (triV3 T) - (f z : ℂ))‖ := norm_add_le _ _
        _ ≤ ‖a • (w (triV1 T) - (f z : ℂ))‖ + ‖b • (w (triV2 T) - (f z : ℂ))‖ +
              ‖c • (w (triV3 T) - (f z : ℂ))‖ := add_le_add (norm_add_le _ _) le_rfl
        _ = a * ‖w (triV1 T) - (f z : ℂ)‖ + b * ‖w (triV2 T) - (f z : ℂ)‖ + c * ‖w (triV3 T) - (f z : ℂ)‖ := by
            simp only [norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb, Real.norm_of_nonneg hc]
    have h1 := htri_v _ (Or.inl rfl)
    have h2 := htri_v _ (Or.inr (Or.inl rfl))
    have h3 := htri_v _ (Or.inr (Or.inr rfl))
    have hstrict : a * ‖w (triV1 T) - (f z : ℂ)‖ + b * ‖w (triV2 T) - (f z : ℂ)‖ +
        c * ‖w (triV3 T) - (f z : ℂ)‖ < (a + b + c) * (1 / 2) := by
      have ha1 : a * ‖w (triV1 T) - (f z : ℂ)‖ ≤ a * (1 / 2) := mul_le_mul_of_nonneg_left h1.le ha
      have hb1 : b * ‖w (triV2 T) - (f z : ℂ)‖ ≤ b * (1 / 2) := mul_le_mul_of_nonneg_left h2.le hb
      have hc1 : c * ‖w (triV3 T) - (f z : ℂ)‖ ≤ c * (1 / 2) := mul_le_mul_of_nonneg_left h3.le hc
      rcases lt_or_eq_of_le ha with hap | ha0
      · have := mul_lt_mul_of_pos_left h1 hap; linarith
      · rcases lt_or_eq_of_le hb with hbp | hb0
        · have := mul_lt_mul_of_pos_left h2 hbp; linarith
        · have hcp : 0 < c := by linarith
          have := mul_lt_mul_of_pos_left h3 hcp; linarith
    rw [habc, one_mul] at hstrict
    linarith
  have hzZero_not_K : ∀ (T : GridTri N) (hT : T ∈ ZeroTris), zZero T hT ∉ K := by
    intro T hT hKmem
    have ⟨hmemT, hPT0⟩ := hzZero_in T hT
    have hlt := hT_near_K T ⟨zZero T hT, hKmem⟩ hmemT (zZero T hT) hmemT
    rw [show PT T (zZero T hT) = 0 from hPT0, zero_sub, norm_neg, Circle.norm_coe] at hlt
    norm_num at hlt
  let GoodTri (T : GridTri N) : Prop := T ∉ ZeroTris
  -- Step 10: Glue {θ_T : T ∉ ZeroTris} into a continuous Θ : C(K, ℝ) and P_K : C(K, Circle)!
  let GoodTris : Finset (GridTri N) := Finset.univ.filter fun T => GoodTri T
  have hK_cov : ∀ z : K, ∃ T ∈ GoodTris,
      z.1 ∈ triSet (gridPt R N (triV1 T)) (gridPt R N (triV2 T)) (gridPt R N (triV3 T)) := by
    intro z
    have hzR : ‖z.1‖ < R := hKR z.1 z.2
    have hre1 : -R ≤ z.1.re := by linarith [(abs_le.mp (le_trans (Complex.abs_re_le_norm z.1) hzR.le)).1]
    have hre2 : z.1.re ≤ R := (abs_le.mp (le_trans (Complex.abs_re_le_norm z.1) hzR.le)).2
    have him1 : -R ≤ z.1.im := by linarith [(abs_le.mp (le_trans (Complex.abs_im_le_norm z.1) hzR.le)).1]
    have him2 : z.1.im ≤ R := (abs_le.mp (le_trans (Complex.abs_im_le_norm z.1) hzR.le)).2
    obtain ⟨T, hT⟩ := mem_some_gridTri_of_mem_box hRpos hN_pos hre1 hre2 him1 him2
    have hgood : GoodTri T := by
      intro hZ
      obtain ⟨z', hz', hPT0⟩ := (hZero_iff T).mp hZ
      have hlt := hT_near_K T z hT z' hz'
      rw [show PT T z' = 0 from hPT0, zero_sub, norm_neg, Circle.norm_coe] at hlt
      norm_num at hlt
    exact ⟨T, Finset.mem_filter.mpr ⟨Finset.mem_univ T, hgood⟩, hT⟩
  -- Agreement of lifts θT₁ and θT₂ on T₁ ∩ T₂
  have hθ_agree : ∀ (T₁ : GridTri N) (h₁ : GoodTri T₁) (T₂ : GridTri N) (h₂ : GoodTri T₂)
      (z : ℂ) (hz1 : z ∈ triSet (gridPt R N (triV1 T₁)) (gridPt R N (triV2 T₁)) (gridPt R N (triV3 T₁)))
      (hz2 : z ∈ triSet (gridPt R N (triV1 T₂)) (gridPt R N (triV2 T₂)) (gridPt R N (triV3 T₂))),
      (hQ_good_lift T₁ h₁).choose ⟨z, hz1⟩ = (hQ_good_lift T₂ h₂).choose ⟨z, hz2⟩ := by
    intro T₁ h₁ T₂ h₂ z hz1 hz2
    let I := triSet (gridPt R N (triV1 T₁)) (gridPt R N (triV2 T₁)) (gridPt R N (triV3 T₁)) ∩
      triSet (gridPt R N (triV1 T₂)) (gridPt R N (triV2 T₂)) (gridPt R N (triV3 T₂))
    have hI_conn : ConnectedSpace I :=
      isConnected_iff_connectedSpace.mp
        ((convex_triSet _ _ _).inter (convex_triSet _ _ _) |>.isConnected ⟨z, hz1, hz2⟩)
    let θ1 : C(I, ℝ) := (hQ_good_lift T₁ h₁).choose.comp
      ⟨fun u => ⟨u.1, u.2.1⟩, continuous_subtype_val.subtype_mk _⟩
    let θ2 : C(I, ℝ) := (hQ_good_lift T₂ h₂).choose.comp
      ⟨fun u => ⟨u.1, u.2.2⟩, continuous_subtype_val.subtype_mk _⟩
    have hexp_eq : ∀ u : I, Circle.exp (θ1 u) = Circle.exp (θ2 u) := by
      intro u
      have hw1 : gridInterp R N w T₁ u.1 ≠ 0 := fun h0 => h₁ ((hZero_iff T₁).mpr ⟨u.1, u.2.1, h0⟩)
      have hw2 : gridInterp R N w T₂ u.1 ≠ 0 := fun h0 => h₂ ((hZero_iff T₂).mpr ⟨u.1, u.2.2, h0⟩)
      have hZ1 : ∀ T' : ZeroTris, u.1 ≠ zZero T'.1 T'.2 :=
        fun T' heq => hzZero_not_other T'.1 T'.2 T₁ (fun h => h₁ (h ▸ T'.2)) (heq ▸ u.2.1)
      simp only [θ1, θ2, ContinuousMap.comp_apply, ContinuousMap.coe_mk]
      rw [(hQ_good_lift T₁ h₁).choose_spec.1 ⟨u.1, u.2.1⟩ hw1 hZ1,
          (hQ_good_lift T₂ h₂).choose_spec.1 ⟨u.1, u.2.2⟩ hw2 hZ1]
      apply Subtype.ext
      simp only [gridQPt, Circle.coe_mul]
      congr 1
      simp only [dirVal, sub_zero, gridInterp_agree hRpos hN_pos w T₁ T₂ u.1 u.2.1 u.2.2]
    obtain ⟨k, hk⟩ := lift_sub_eq_const_of_connected hexp_eq
    obtain ⟨p, hp1, hp2⟩ := exists_common_vertex_of_inter_gridTri hRpos hN_pos T₁ T₂ ⟨z, hz1, hz2⟩
    have hp1' : gridPt R N p ∈ triSet (gridPt R N (triV1 T₁)) (gridPt R N (triV2 T₁)) (gridPt R N (triV3 T₁)) := by
      rcases hp1 with rfl | rfl | rfl <;> [exact mem_triSet_v1 _ _ _; exact mem_triSet_v2 _ _ _; exact mem_triSet_v3 _ _ _]
    have hp2' : gridPt R N p ∈ triSet (gridPt R N (triV1 T₂)) (gridPt R N (triV2 T₂)) (gridPt R N (triV3 T₂)) := by
      rcases hp2 with rfl | rfl | rfl <;> [exact mem_triSet_v1 _ _ _; exact mem_triSet_v2 _ _ _; exact mem_triSet_v3 _ _ _]
    have hkp := hk ⟨gridPt R N p, hp1', hp2'⟩
    have hv1 := (hQ_good_lift T₁ h₁).choose_spec.2 p hp1
    have hv2 := (hQ_good_lift T₂ h₂).choose_spec.2 p hp2
    have hkz := hk ⟨z, hz1, hz2⟩
    simp only [θ1, θ2, ContinuousMap.comp_apply, ContinuousMap.coe_mk] at hkp hkz
    linarith
  -- Glue Θ : K → ℝ and P_K : K → Circle over the finite closed cover of K by GoodTris
  let Θ_fn : K → ℝ := fun z =>
    let T := (hK_cov z).choose
    let hT := (hK_cov z).choose_spec
    (hQ_good_lift T (Finset.mem_filter.mp hT.1).2).choose ⟨z.1, hT.2⟩
  let PK_fn : K → Circle := fun z =>
    let T := (hK_cov z).choose
    let hT := (hK_cov z).choose_spec
    dirVal 0 (PT T z.1)
      (fun h0 => (Finset.mem_filter.mp hT.1).2 ((hZero_iff T).mpr ⟨z.1, hT.2, h0⟩))
  have hΘ_cont : Continuous Θ_fn := by
    refine continuous_of_finset_closed_cover GoodTris
      (fun T => {z : K | z.1 ∈ triSet (gridPt R N (triV1 T)) (gridPt R N (triV2 T)) (gridPt R N (triV3 T))})
      (fun T _ => (isCompact_triSet _ _ _).isClosed.preimage continuous_subtype_val)
      hK_cov Θ_fn (fun T hTG => ?_)
    have hT_good : GoodTri T := (Finset.mem_filter.mp hTG).2
    rw [continuousOn_iff_continuous_restrict]
    have hc : Continuous (fun z : {z : K | z.1 ∈ triSet (gridPt R N (triV1 T)) (gridPt R N (triV2 T)) (gridPt R N (triV3 T))} =>
        (hQ_good_lift T hT_good).choose ⟨z.1.1, z.2⟩) :=
      (hQ_good_lift T hT_good).choose.continuous.comp
        (Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) (fun z => z.2))
    exact hc.congr fun z =>
      (hθ_agree (hK_cov z.1).choose (Finset.mem_filter.mp (hK_cov z.1).choose_spec.1).2
        T hT_good z.1.1 (hK_cov z.1).choose_spec.2 z.2).symm
  have hPK_cont : Continuous PK_fn := by
    refine continuous_of_finset_closed_cover GoodTris
      (fun T => {z : K | z.1 ∈ triSet (gridPt R N (triV1 T)) (gridPt R N (triV2 T)) (gridPt R N (triV3 T))})
      (fun T _ => (isCompact_triSet _ _ _).isClosed.preimage continuous_subtype_val)
      hK_cov PK_fn (fun T hTG => ?_)
    have hT_good : GoodTri T := (Finset.mem_filter.mp hTG).2
    rw [continuousOn_iff_continuous_restrict]
    have hno0 : ∀ z : {z : K | z.1 ∈ triSet (gridPt R N (triV1 T)) (gridPt R N (triV2 T)) (gridPt R N (triV3 T))},
        PT T z.1.1 ≠ 0 :=
      fun z h0 => hT_good ((hZero_iff T).mpr ⟨z.1.1, z.2, h0⟩)
    have hc : Continuous (fun z : {z : K | z.1 ∈ triSet (gridPt R N (triV1 T)) (gridPt R N (triV2 T)) (gridPt R N (triV3 T))} =>
        dirVal 0 (PT T z.1.1) (hno0 z)) :=
      (continuous_dirVal 0).comp
        (Continuous.subtype_mk ((hPT_cont T).comp (continuous_subtype_val.comp continuous_subtype_val)) hno0)
    exact hc.congr fun z => by
      apply Subtype.ext
      change (dirVal 0 (PT T z.1.1) (hno0 z) : ℂ) = (PK_fn z.1 : ℂ)
      simp only [PK_fn, dirVal, sub_zero, (hPT_agree _ T z.1.1 (hK_cov z.1).choose_spec.2 z.2).symm]
  let Θ : C(K, ℝ) := ⟨Θ_fn, hΘ_cont⟩
  let PK : C(K, Circle) := ⟨PK_fn, hPK_cont⟩
  -- Step 11: [f] = [PK] in Bruschlinsky K (since ‖PK z - f z‖ < 2 for all z ∈ K)!
  have hf_eq_PK : (QuotientGroup.mk f : Bruschlinsky K) = QuotientGroup.mk PK := by
    apply circle_eq_of_norm_sub_lt_two
    intro z
    have hlt := hT_near_K (hK_cov z).choose z (hK_cov z).choose_spec.2 z.1 (hK_cov z).choose_spec.2
    set wval := PT (hK_cov z).choose z.1
    have hw_norm_gt : 1 / 2 < ‖wval‖ := by
      have htri : ‖(f z : ℂ)‖ - ‖wval‖ ≤ ‖wval - (f z : ℂ)‖ := by
        rw [norm_sub_rev]; exact norm_sub_norm_le _ _
      rw [Circle.norm_coe] at htri; linarith
    have hw_ne : wval ≠ 0 := norm_pos_iff.mp (by linarith)
    have hdiff : ‖(PK z : ℂ) - wval‖ = |1 - ‖wval‖| := by
      change ‖(wval - 0) / (‖wval - 0‖ : ℂ) - wval‖ = _
      rw [sub_zero]
      have heq : wval / (‖wval‖ : ℂ) - wval = ((1 - ‖wval‖ : ℝ) : ℂ) * (wval / (‖wval‖ : ℂ)) := by
        push_cast; field_simp [Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hw_ne)]
      rw [heq, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_div, Complex.norm_real,
        Real.norm_of_nonneg (norm_nonneg _), div_self (norm_ne_zero_iff.mpr hw_ne), mul_one]
    have habs_lt : |1 - ‖wval‖| < 1 / 2 := by
      rw [abs_lt]
      have h1 := norm_sub_norm_le wval (f z : ℂ)
      have h2 := norm_sub_norm_le (f z : ℂ) wval
      rw [Circle.norm_coe] at h1 h2
      rw [norm_sub_rev] at h2
      constructor <;> linarith
    calc ‖(f z : ℂ) - (PK z : ℂ)‖ = ‖((f z : ℂ) - wval) + (wval - (PK z : ℂ))‖ := by ring_nf
      _ ≤ ‖(f z : ℂ) - wval‖ + ‖wval - (PK z : ℂ)‖ := norm_add_le _ _
      _ = ‖wval - (f z : ℂ)‖ + ‖(PK z : ℂ) - wval‖ := by
          rw [norm_sub_rev (f z : ℂ) wval, norm_sub_rev wval (PK z : ℂ)]
      _ < 1 / 2 + 1 / 2 := by rw [hdiff]; linarith
      _ < 2 := by norm_num
  -- Step 12: PK = (Circle.exp ∘ Θ) * ∏_{T ∈ ZeroTris} (dirMap zZero T)^(mZero T)
  have hPK_prod : (QuotientGroup.mk PK : Bruschlinsky K) =
      ∏ T ∈ ZeroTris.attach, (dirClass K (zZero T.1 T.2) (hzZero_not_K T.1 T.2)) ^ (mZero T.1) := by
    let prodMap : C(K, Circle) :=
      ∏ T ∈ ZeroTris.attach, (dirMap K (zZero T.1 T.2) (hzZero_not_K T.1 T.2)) ^ (mZero T.1)
    have hprod_mk : QuotientGroup.mk' (NullHomotopic K) prodMap =
        ∏ T ∈ ZeroTris.attach, (dirClass K (zZero T.1 T.2) (hzZero_not_K T.1 T.2)) ^ (mZero T.1) := by
      simp only [prodMap, dirClass, map_prod, map_zpow]; rfl
    rw [← hprod_mk]
    change QuotientGroup.mk PK = QuotientGroup.mk prodMap
    rw [QuotientGroup.eq]
    change PK⁻¹ * prodMap ∈ NullHomotopic K
    refine ⟨-Θ, fun z => ?_⟩
    have hTgood := (Finset.mem_filter.mp (hK_cov z).choose_spec.1).2
    have hwz : gridInterp R N w (hK_cov z).choose z.1 ≠ 0 :=
      fun h0 => hTgood ((hZero_iff _).mpr ⟨z.1, (hK_cov z).choose_spec.2, h0⟩)
    have hzZ : ∀ T' : ZeroTris, z.1 ≠ zZero T'.1 T'.2 :=
      fun T' heq => hzZero_not_K T'.1 T'.2 (heq ▸ z.2)
    have hΘz := (hQ_good_lift (hK_cov z).choose hTgood).choose_spec.1
      ⟨z.1, (hK_cov z).choose_spec.2⟩ hwz hzZ
    change Circle.exp (Θ z) = PK z * ∏ T ∈ ZeroTris.attach, (dirMap K (zZero T.1 T.2) (hzZero_not_K T.1 T.2) z) ^ (-mZero T.1) at hΘz
    have hinv_prod : (∏ T ∈ ZeroTris.attach, (dirMap K (zZero T.1 T.2) (hzZero_not_K T.1 T.2) z) ^ (-mZero T.1)) =
        (prodMap z)⁻¹ := by
      simp only [prodMap, ContinuousMap.coe_prod, ContinuousMap.coe_zpow, Finset.prod_apply,
        Pi.pow_apply, Finset.prod_inv_distrib, zpow_neg]
    rw [hinv_prod] at hΘz
    simp only [ContinuousMap.coe_mul, ContinuousMap.coe_inv, Pi.mul_apply, Pi.inv_apply,
      ContinuousMap.coe_neg, Pi.neg_apply, Circle.exp_neg, hΘz, mul_inv_rev, inv_inv]
    rw [mul_comm]
  -- Step 13: Map each T ∈ ZeroTris to its bounded component (or 0 if in unboundedComp)!
  let g : BddComp hK →₀ ℤ :=
    ∑ T ∈ ZeroTris.attach,
      if hc : ConnectedComponents.mk (⟨zZero T.1 T.2, hzZero_not_K T.1 T.2⟩ : ↥(Kᶜ)) = unboundedComp hK
      then 0
      else Finsupp.single ⟨ConnectedComponents.mk ⟨zZero T.1 T.2, hzZero_not_K T.1 T.2⟩, hc⟩ (mZero T.1)
  refine ⟨g, ?_⟩
  apply Additive.toMul.injective
  rw [← hf_eq, hf_eq_PK, hPK_prod]
  simp only [g, map_sum]
  have htoMul_sum : ∀ (s : Finset ZeroTris) (F : ZeroTris → Additive (Bruschlinsky K)),
      Additive.toMul (∑ T ∈ s, F T) = ∏ T ∈ s, Additive.toMul (F T) := by
    intro s F
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, toMul_add, ih]
  rw [htoMul_sum]
  refine Finset.prod_congr rfl fun T _ => ?_
  split_ifs with hc
  · simp only [map_zero, toMul_zero]
    rw [dirClass_eq_one_of_unboundedComp hK (hzZero_not_K T.1 T.2) hc, one_zpow]
  · rw [phi_apply_single]
    congr 1
    exact dirClass_eq_of_same_comp hK _ (hzZero_not_K T.1 T.2) (compRep_mk _)

/-! ### Part 8: Cardinality characterization and main theorem -/

/-- `Bruschlinsky K ≃* Multiplicative (BddComp hK →₀ ℤ)`. -/
noncomputable def bruschlinskyEquivFinsupp {K : Set ℂ} (hK : IsCompact K) :
    Multiplicative (BddComp hK →₀ ℤ) ≃* Bruschlinsky K :=
  (AddEquiv.ofBijective (phi hK) ⟨phi_injective hK, phi_surjective hK⟩).toMultiplicative

/-- `(α →₀ ℤ) ≃+ ℤ` iff `Nat.card α = 1`. -/
lemma nonempty_finsupp_int_equiv_int_iff {α : Type*} :
    Nonempty ((α →₀ ℤ) ≃+ ℤ) ↔ Nat.card α = 1 := by
  constructor
  · rintro ⟨e⟩
    have hne : Nonempty α := by
      by_contra h
      rw [not_nonempty_iff] at h
      have hsub : Subsingleton (α →₀ ℤ) := inferInstance
      have h10 : (1 : ℤ) = 0 := by
        have := congrArg e (Subsingleton.elim (e.symm 1) (e.symm 0))
        simpa using this
      omega
    have hsub : Subsingleton α := by
      refine ⟨fun a b => ?_⟩
      by_contra hab
      let m := e (Finsupp.single a (1 : ℤ))
      let n := e (Finsupp.single b (1 : ℤ))
      have hn0 : n ≠ 0 := by
        intro h0
        have := e.injective (h0.trans (map_zero e).symm)
        have h10 := congrArg (fun (f : α →₀ ℤ) => f b) this
        simp at h10
      have hlin : e (n • Finsupp.single a (1 : ℤ) - m • Finsupp.single b (1 : ℤ)) = 0 := by
        rw [map_sub, map_zsmul, map_zsmul]
        change n * m - m * n = 0; ring
      have h0 : n • Finsupp.single a (1 : ℤ) - m • Finsupp.single b (1 : ℤ) = 0 :=
        e.injective (hlin.trans (map_zero e).symm)
      have ha_eval := congrArg (fun (f : α →₀ ℤ) => f a) h0
      simp only [Finsupp.coe_sub, Finsupp.coe_smul, Pi.sub_apply, Pi.smul_apply,
        Finsupp.single_eq_same, Finsupp.single_eq_of_ne hab, smul_eq_mul,
        mul_one, mul_zero, sub_zero, Finsupp.coe_zero, Pi.zero_apply] at ha_eval
      exact hn0 ha_eval
    haveI : Unique α := uniqueOfSubsingleton (Classical.choice hne)
    exact Nat.card_unique
  · intro h1
    rw [Nat.card_eq_one_iff_unique] at h1
    obtain ⟨hsub, hne⟩ := h1
    haveI : Unique α := uniqueOfSubsingleton (Classical.choice hne)
    exact ⟨{ toFun := fun f => f default
             invFun := fun n => Finsupp.single default n
             left_inv := fun f => by apply Finsupp.ext; intro x; rw [Subsingleton.elim x default]; simp
             right_inv := fun n => by simp
             map_add' := fun f g => rfl }⟩

/-- For compact `K ⊆ ℂ`, `Nat.card (ConnectedComponents ↥(Kᶜ)) = 2 ↔ Nonempty (Bruschlinsky K ≃* Multiplicative ℤ)`. -/
lemma card_comp_eq_two_iff {K : Set ℂ} (hK : IsCompact K) :
    Nat.card (ConnectedComponents ↥(Kᶜ)) = 2 ↔ Nonempty (Bruschlinsky K ≃* Multiplicative ℤ) := by
  classical
  have hcard_split : Nat.card (ConnectedComponents ↥(Kᶜ)) = 2 ↔ Nat.card (BddComp hK) = 1 := by
    have heq : ConnectedComponents ↥(Kᶜ) ≃ Option (BddComp hK) :=
      { toFun := fun c => if h : c = unboundedComp hK then none else some ⟨c, h⟩
        invFun := fun o => o.elim (unboundedComp hK) Subtype.val
        left_inv := fun c => by by_cases h : c = unboundedComp hK <;> simp [h]
        right_inv := fun o => by cases o with
          | none => simp
          | some x => simp [x.2] }
    rw [Nat.card_congr heq]
    by_cases hfin : Finite (BddComp hK)
    · haveI := Fintype.ofFinite (BddComp hK)
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
      simp [Fintype.card_option]
    · have hinf1 : Infinite (BddComp hK) := not_finite_iff_infinite.mp hfin
      have hinf2 : Infinite (Option (BddComp hK)) := inferInstance
      rw [Nat.card_eq_zero_of_infinite, Nat.card_eq_zero_of_infinite]
      norm_num
  rw [hcard_split, ← nonempty_finsupp_int_equiv_int_iff]
  constructor
  · rintro ⟨e⟩
    exact ⟨(bruschlinskyEquivFinsupp hK).symm.trans e.toMultiplicative⟩
  · rintro ⟨e⟩
    exact ⟨((bruschlinskyEquivFinsupp hK).trans e).toAdditive⟩

/-- Equivalence between `ℝ × ℝ` and `ℂ` preserves `Nat.card (ConnectedComponents ↥(αᶜ)) = 2`. -/
lemma main_proof (α β : Set (ℝ × ℝ))
    (hα_cpt : IsCompact α) (_hα_conn : IsConnected α)
    (hβ_cpt : IsCompact β) (_hβ_conn : IsConnected β)
    (hhomeo : Nonempty (↥α ≃ₜ ↥β)) :
    Nat.card (ConnectedComponents ↥(αᶜ)) = 2 ↔
      Nat.card (ConnectedComponents ↥(βᶜ)) = 2 := by
  let eC : ℝ × ℝ ≃ₜ ℂ := Complex.equivRealProdCLM.symm.toHomeomorph
  let Kα : Set ℂ := eC '' α
  let Kβ : Set ℂ := eC '' β
  have hKα_cpt : IsCompact Kα := hα_cpt.image eC.continuous
  have hKβ_cpt : IsCompact Kβ := hβ_cpt.image eC.continuous
  have hcomp_eq : ∀ S : Set (ℝ × ℝ),
      Nat.card (ConnectedComponents ↥(Sᶜ)) = Nat.card (ConnectedComponents ↥((eC '' S)ᶜ)) := by
    intro S
    have hcompl : eC '' (Sᶜ) = (eC '' S)ᶜ := Set.image_compl_eq eC.bijective
    let hHomeo : ↥(Sᶜ) ≃ₜ ↥((eC '' S)ᶜ) :=
      (eC.image (Sᶜ)).trans (Homeomorph.setCongr hcompl)
    have hcongr : ConnectedComponents ↥(Sᶜ) ≃ ConnectedComponents ↥((eC '' S)ᶜ) :=
      { toFun := Quotient.lift (fun x => ConnectedComponents.mk (hHomeo x))
          (fun x y hxy => by
            rw [ConnectedComponents.coe_eq_coe]
            have hxy' : connectedComponent x = connectedComponent y := hxy
            have hmem : y ∈ connectedComponent x := by rw [hxy']; exact mem_connectedComponent
            have himg : hHomeo '' connectedComponent x ⊆ connectedComponent (hHomeo x) :=
              (isPreconnected_connectedComponent.image hHomeo hHomeo.continuous.continuousOn).subset_connectedComponent
                ⟨x, mem_connectedComponent, rfl⟩
            exact connectedComponent_eq (himg ⟨y, hmem, rfl⟩))
        invFun := Quotient.lift (fun x => ConnectedComponents.mk (hHomeo.symm x))
          (fun x y hxy => by
            rw [ConnectedComponents.coe_eq_coe]
            have hxy' : connectedComponent x = connectedComponent y := hxy
            have hmem : y ∈ connectedComponent x := by rw [hxy']; exact mem_connectedComponent
            have himg : hHomeo.symm '' connectedComponent x ⊆ connectedComponent (hHomeo.symm x) :=
              (isPreconnected_connectedComponent.image hHomeo.symm hHomeo.symm.continuous.continuousOn).subset_connectedComponent
                ⟨x, mem_connectedComponent, rfl⟩
            exact connectedComponent_eq (himg ⟨y, hmem, rfl⟩))
        left_inv := fun c => by
          obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
          change ConnectedComponents.mk (hHomeo.symm (hHomeo x)) = ConnectedComponents.mk x
          rw [hHomeo.symm_apply_apply]
        right_inv := fun c => by
          obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
          change ConnectedComponents.mk (hHomeo (hHomeo.symm x)) = ConnectedComponents.mk x
          rw [hHomeo.apply_symm_apply] }
    exact Nat.card_congr hcongr
  rw [hcomp_eq α, hcomp_eq β, card_comp_eq_two_iff hKα_cpt, card_comp_eq_two_iff hKβ_cpt]
  obtain ⟨hαβ⟩ := hhomeo
  let hKαβ : ↥Kα ≃ₜ ↥Kβ := (eC.image α).symm.trans (hαβ.trans (eC.image β))
  let hBr := bruschlinskyEquivOfHomeomorph hKαβ
  exact ⟨fun ⟨e⟩ => ⟨hBr.trans e⟩, fun ⟨e⟩ => ⟨hBr.symm.trans e⟩⟩

end OMA.P_mo_188420

theorem OMA.solution : type_of% @OMA.S_mo_188420.main :=
  OMA.P_mo_188420.main_proof
