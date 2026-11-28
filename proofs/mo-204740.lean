import OMAStatements.S_mo_204740
open scoped ENNReal InnerProductSpace

namespace C204740

abbrev E := lp (fun _ : ℕ => ℝ) 2

noncomputable def ev (k : ℕ) : E →L[ℝ] ℝ := lp.evalCLM ℝ (fun _ : ℕ => ℝ) 2 k

lemma ev_apply (k : ℕ) (x : E) : ev k x = (x : ℕ → ℝ) k := rfl

noncomputable def w (n : ℕ) : ℝ := (1 / 2 : ℝ) ^ (2 * n + 1)

noncomputable def K1 : Submodule ℝ E := ⨅ n : ℕ, LinearMap.ker (ev (2 * n + 1)).toLinearMap

noncomputable def K2 : Submodule ℝ E :=
  ⨅ n : ℕ, LinearMap.ker (ev (2 * n + 1) - w n • ev (2 * n)).toLinearMap

lemma mem_K1 (x : E) : x ∈ K1 ↔ ∀ n, (x : ℕ → ℝ) (2 * n + 1) = 0 := by
  simp [K1, Submodule.mem_iInf, ev_apply]

lemma mem_K2 (x : E) : x ∈ K2 ↔ ∀ n, (x : ℕ → ℝ) (2 * n + 1) = w n * (x : ℕ → ℝ) (2 * n) := by
  simp [K2, Submodule.mem_iInf, ev_apply, sub_eq_zero]

lemma closed_K1 : IsClosed (K1 : Set E) := by
  have : (K1 : Set E) = ⋂ n : ℕ, (LinearMap.ker (ev (2 * n + 1)).toLinearMap : Set E) := by
    simp [K1, Submodule.coe_iInf]
  rw [this]
  exact isClosed_iInter fun n => (ev (2 * n + 1)).isClosed_ker

lemma closed_K2 : IsClosed (K2 : Set E) := by
  have : (K2 : Set E) =
      ⋂ n : ℕ, (LinearMap.ker (ev (2 * n + 1) - w n • ev (2 * n)).toLinearMap : Set E) := by
    simp [K2, Submodule.coe_iInf]
  rw [this]
  exact isClosed_iInter fun n => (ev (2 * n + 1) - w n • ev (2 * n)).isClosed_ker

noncomputable def e (k : ℕ) : E := lp.single 2 k (1 : ℝ)

lemma e_apply (k j : ℕ) : (e k : ℕ → ℝ) j = if j = k then 1 else 0 := by
  by_cases h : j = k
  · subst h; simp [e]
  · simp [e, h]

lemma inner_e (y : E) (k : ℕ) : ⟪y, e k⟫_ℝ = (y : ℕ → ℝ) k := by
  rw [e, lp.inner_single_right]; simp

lemma inter_eq_bot : K1ᗮ ⊓ K2ᗮ = ⊥ := by
  rw [eq_bot_iff]
  intro y hy
  obtain ⟨h1, h2⟩ := Submodule.mem_inf.1 hy
  have heven : ∀ n, (y : ℕ → ℝ) (2 * n) = 0 := by
    intro n
    have hmem : e (2 * n) ∈ K1 := by
      rw [mem_K1]; intro m; rw [e_apply, if_neg (by omega)]
    have := (Submodule.mem_orthogonal' K1 y).1 h1 _ hmem
    rwa [inner_e] at this
  have hodd : ∀ n, (y : ℕ → ℝ) (2 * n + 1) = 0 := by
    intro n
    have hw : w n ≠ 0 := by unfold w; positivity
    have hmem2 : w n • e (2 * n + 1) + e (2 * n) ∈ K2 := by
      rw [mem_K2]; intro m
      simp only [lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, e_apply, smul_eq_mul]
      by_cases hm : m = n
      · subst hm; simp
      · have a1 : 2 * m + 1 ≠ 2 * n + 1 := by omega
        have a2 : 2 * m + 1 ≠ 2 * n := by omega
        have a3 : 2 * m ≠ 2 * n + 1 := by omega
        have a4 : 2 * m ≠ 2 * n := by omega
        simp [a1, a2, a3, a4]
    have := (Submodule.mem_orthogonal' K2 y).1 h2 _ hmem2
    rw [inner_add_right, inner_smul_right, inner_e, inner_e, heven n, add_zero] at this
    exact (mul_eq_zero.1 this).resolve_left hw
  rw [Submodule.mem_bot]
  ext k
  rcases Nat.even_or_odd' k with ⟨n, rfl | rfl⟩
  · simpa using heven n
  · simpa using hodd n

noncomputable def y0 : E :=
  ⟨fun k => if k % 2 = 1 then (1 / 2 : ℝ) ^ k else 0, by
    apply memℓp_gen
    refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_)
      (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num))
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    split_ifs
    · rw [Real.norm_eq_abs, sq_abs, ← pow_mul, mul_comm, pow_mul]; norm_num
    · simp⟩

lemma y0_odd (n : ℕ) : (y0 : ℕ → ℝ) (2 * n + 1) = w n := by
  change (if (2 * n + 1) % 2 = 1 then (1 / 2 : ℝ) ^ (2 * n + 1) else 0) = w n
  rw [if_pos (by omega)]; rfl

lemma y0_not_mem : y0 ∉ K1 ⊔ K2 := by
  intro h
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 h
  rw [mem_K1] at ha
  rw [mem_K2] at hb
  have hb1 : ∀ n, (b : ℕ → ℝ) (2 * n) = 1 := by
    intro n
    have h1 : (a : ℕ → ℝ) (2 * n + 1) + (b : ℕ → ℝ) (2 * n + 1) = (y0 : ℕ → ℝ) (2 * n + 1) := by
      rw [← hab]; rfl
    rw [ha n, zero_add, hb n, y0_odd] at h1
    have hw : w n ≠ 0 := by unfold w; positivity
    exact mul_left_cancel₀ hw (by rw [h1, mul_one])
  have hs : Summable fun k => ‖(b : ℕ → ℝ) k‖ ^ (2 : ℝ≥0∞).toReal := (lp.memℓp b).summable (by norm_num)
  have ht := hs.tendsto_atTop_zero.comp (Filter.tendsto_id.const_mul_atTop' (by norm_num : 0 < 2))
  have hconst : (fun n : ℕ => ‖(b : ℕ → ℝ) (2 * n)‖ ^ (2 : ℝ≥0∞).toReal) = fun _ => (1 : ℝ) := by
    funext n; rw [hb1 n]; simp
  have : Filter.Tendsto (fun _ : ℕ => (1 : ℝ)) Filter.atTop (nhds 0) := by
    rw [← hconst]; exact ht
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds this)

theorem disproof : ¬ ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (n : ℕ) (K : Fin n → Submodule ℝ H), (∀ i, IsClosed (K i : Set H)) →
      (⨅ i, K i)ᗮ = ⨆ i, (K i)ᗮ := by
  intro hall
  have h := hall E 2 ![K1ᗮ, K2ᗮ] (by
    intro i; fin_cases i
    · exact Submodule.isClosed_orthogonal K1
    · exact Submodule.isClosed_orthogonal K2)
  have hinf : (⨅ i, (![K1ᗮ, K2ᗮ] : Fin 2 → Submodule ℝ E) i) = ⊥ := by
    rw [eq_bot_iff, ← inter_eq_bot]
    exact le_inf (iInf_le _ 0) (iInf_le _ 1)
  have hsup : (⨆ i, ((![K1ᗮ, K2ᗮ] : Fin 2 → Submodule ℝ E) i)ᗮ) ≤ K1 ⊔ K2 := by
    refine iSup_le fun i => ?_
    have : CompleteSpace K1 := closed_K1.completeSpace_coe
    have : CompleteSpace K2 := closed_K2.completeSpace_coe
    fin_cases i
    · change (K1ᗮ)ᗮ ≤ K1 ⊔ K2
      rw [Submodule.orthogonal_orthogonal]; exact le_sup_left
    · change (K2ᗮ)ᗮ ≤ K1 ⊔ K2
      rw [Submodule.orthogonal_orthogonal]; exact le_sup_right
  rw [hinf, Submodule.bot_orthogonal_eq_top] at h
  exact y0_not_mem (hsup (h ▸ Submodule.mem_top))

end C204740

theorem OMA.solution : type_of% @OMA.S_mo_204740.main := C204740.disproof
