import OMAStatements.S_mo_385731



namespace Helper_mo_385731

open OMA.S_mo_385731


def g (n : ℕ) : ℕ :=
  if n - Nat.sqrt n * Nat.sqrt n = 0 then n + Nat.sqrt n
  else if n - Nat.sqrt n * Nat.sqrt n = Nat.sqrt n then n - Nat.sqrt n else n

lemma gval (s r : ℕ) (hr : r ≤ 2 * s) :
    g (s * s + r) = if r = 0 then s * s + s else if r = s then s * s else s * s + r := by
  have h1 : Nat.sqrt (s * s + r) = s := Nat.sqrt_add_eq s (by omega)
  unfold g
  rw [h1]
  have h2 : s * s + r - s * s = r := by omega
  rw [h2]
  split_ifs <;> omega

lemma decomp (n : ℕ) : ∃ s r, r ≤ 2 * s ∧ n = s * s + r := by
  refine ⟨Nat.sqrt n, n - Nat.sqrt n * Nat.sqrt n, ?_, ?_⟩
  · have h1 := Nat.sqrt_le n
    have h2 := Nat.lt_succ_sqrt n
    simp only [Nat.succ_eq_add_one] at h2
    have h3 : n < Nat.sqrt n * Nat.sqrt n + 2 * Nat.sqrt n + 1 := by nlinarith
    omega
  · have h1 := Nat.sqrt_le n
    omega

lemma ginv (n : ℕ) : g (g n) = n := by
  obtain ⟨s, r, hr, rfl⟩ := decomp n
  rw [gval s r hr]
  by_cases h0 : r = 0
  · subst h0
    by_cases hs : s = 0
    · subst hs; simp [g]
    · rw [if_pos rfl, gval s s (by omega)]
      simp [hs]
  · by_cases hrs : r = s
    · subst hrs
      rw [if_neg h0, if_pos rfl]
      have := gval r 0 (by omega)
      simpa using this
    · rw [if_neg h0, if_neg hrs, gval s r hr, if_neg h0, if_neg hrs]

def σ : ℕ ≃ ℕ := Function.Involutive.toPerm g ginv

lemma σ_apply (n : ℕ) : σ n = g n := rfl

theorem sonnet_result : ¬ (∀ σ : ℕ ≃ ℕ, ∀ n : ℕ → ℕ,
    Filter.Tendsto (fun k => |((σ (n k) : ℤ) - (n k : ℤ))|) Filter.atTop Filter.atTop →
    ∃ (a : ℕ → ℝ) (L L' : ℝ),
      Filter.Tendsto (fun N => ∑ i ∈ Finset.range N, a i) Filter.atTop (nhds L) ∧
      Filter.Tendsto (fun N => ∑ i ∈ Finset.range N, a (σ i)) Filter.atTop (nhds L') ∧
      L ≠ L') := by
  intro H
  obtain ⟨a, L, L', hL, hL', hne⟩ := H σ (fun k => k * k) (by
    have : (fun k : ℕ => |((σ (k * k) : ℤ) - ((k * k : ℕ) : ℤ))|) = fun k : ℕ => (k : ℤ) := by
      funext k
      have hg := gval k 0 (by omega)
      rw [add_zero] at hg
      rw [σ_apply, hg]
      by_cases hk : k = 0
      · subst hk; simp
      · simp
    rw [this]
    exact tendsto_natCast_atTop_atTop)
  apply hne
  -- partial sum difference
  set d : ℕ → ℝ := fun M => ∑ i ∈ Finset.range M, a (σ i) - ∑ i ∈ Finset.range M, a i with hd
  have hstep : ∀ M, d (M + 1) = d M + (a (g M) - a M) := by
    intro M
    simp only [hd, Finset.sum_range_succ, σ_apply]
    ring
  have key : ∀ s, ∀ r, r ≤ 2 * s →
      d (s * s + r) = if 0 < r ∧ r ≤ s then a (s * s + s) - a (s * s) else 0 := by
    intro s
    induction s with
    | zero =>
      intro r hr
      have : r = 0 := by omega
      subst this
      simp [hd]
    | succ s ih =>
      have h0 : d ((s + 1) * (s + 1)) = 0 := by
        have e : (s + 1) * (s + 1) = (s * s + 2 * s) + 1 := by ring
        rw [e, hstep, ih (2 * s) le_rfl, gval s (2 * s) le_rfl]
        by_cases hs : s = 0
        · subst hs; simp
        · rw [if_neg (by omega), if_neg (by omega)]
          rw [if_neg (by omega)]; simp
      intro r
      induction r with
      | zero => intro _; simp [h0]
      | succ r ihr =>
        intro hr
        have e : (s + 1) * (s + 1) + (r + 1) = ((s + 1) * (s + 1) + r) + 1 := by ring
        rw [e, hstep, ihr (by omega), gval (s + 1) r (by omega)]
        by_cases h1 : r = 0
        · subst h1
          simp
        · by_cases h2 : r = s + 1
          · subst h2
            rw [if_neg h1, if_pos rfl, if_pos ⟨by omega, le_rfl⟩, if_neg (by omega)]
            ring
          · rw [if_neg h1, if_neg h2]
            simp only [sub_self, add_zero]
            by_cases h3 : r ≤ s
            · rw [if_pos ⟨by omega, by omega⟩, if_pos ⟨by omega, by omega⟩]
            · rw [if_neg (by omega), if_neg (by omega)]
  -- terms tend to zero
  have ha : Filter.Tendsto a Filter.atTop (nhds 0) := by
    have h1 := (hL.comp (Filter.tendsto_add_atTop_nat 1)).sub hL
    simp only [sub_self] at h1
    refine h1.congr (fun n => ?_)
    simp [Function.comp, Finset.sum_range_succ]
  have hd0 : Filter.Tendsto d Filter.atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.1 ha) (ε / 2) (by positivity)
    refine ⟨K * K, fun M hM => ?_⟩
    obtain ⟨s, r, hr, rfl⟩ := decomp M
    have hs : K ≤ s := by
      by_contra hlt
      rw [not_le] at hlt
      nlinarith
    rw [key s r hr, Real.dist_eq, sub_zero]
    split_ifs
    · have h1 := hK (s * s + s) (by nlinarith)
      have h2 := hK (s * s) (by nlinarith)
      rw [Real.dist_eq, sub_zero] at h1 h2
      calc |a (s * s + s) - a (s * s)| ≤ |a (s * s + s)| + |a (s * s)| := abs_sub _ _
        _ < ε := by linarith
    · simpa using hε
  have h := hL.add hd0
  have h2 : Filter.Tendsto (fun N => ∑ i ∈ Finset.range N, a (σ i)) Filter.atTop (nhds (L + 0)) :=
    h.congr (fun N => by simp [hd])
  have h3 := tendsto_nhds_unique hL' h2
  rw [h3]; simp


end Helper_mo_385731

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_385731.main) := Helper_mo_385731.sonnet_result
