import OMAStatements.S_arxiv_2110_10294
import Mathlib

open Filter MeasureTheory
open scoped BigOperators Topology

namespace OMA.R_arxiv_2110_10294_R1

open OMA.S_arxiv_2110_10294

private noncomputable def occupation {d : ℕ} (i : Fin d) (N : ℕ)
    (S : Finset (Site d)) (a : Heights d) : ℝ :=
  ((N : ℝ) + 1)⁻¹ * ∫ t in (0 : ℝ)..((N : ℝ) + 1),
    finiteBoxProbability (Measure.dirac (fun x : Site d ↦ x i)) t S a ((N + 1)^2)

private noncomputable def dependency {d : ℕ} (R : ℕ) (S : Finset (Site d)) : Finset (Site d) := by
  classical
  exact S ∪ {0} ∪ (Finset.univ : Finset (Box d R)).biUnion fun b ↦
    insert (location b) ((Finset.univ : Finset (Fin d)).biUnion fun i ↦
      {location b + unitSite i, location b - unitSite i})

/-- A reference stationary law has a symmetric first edge marginal. -/
def H1 : Prop :=
  ∀ (d : ℕ) (hd : 0 < d), ∃ μ : Measure (Heights d), IsInvariant μ ∧ ∀ k : ℤ,
    μ {h | agrees {unitSite ⟨0, hd⟩} h (fun _ ↦ k)} =
      μ {h | agrees {unitSite ⟨0, hd⟩} h (fun _ ↦ -k)}

/-- Finite-box cylinder probabilities stabilize uniformly over initial probability laws. -/
def H2 : Prop :=
  ∀ (d : ℕ), 0 < d → ∀ (t : ℝ), 0 ≤ t → ∀ (S : Finset (Site d)) (a : Heights d),
    ∀ ε : ℝ, 0 < ε → ∃ R₀ : ℕ, ∀ R R' : ℕ, R₀ ≤ R → R₀ ≤ R' →
    ∀ μ : Measure (Heights d), IsProbabilityMeasure μ →
      |finiteBoxProbability μ t S a R - finiteBoxProbability μ t S a R'| ≤ ε

/-- Tilted finite-box occupation laws are locally precompact and asymptotically invariant. -/
def H3 : Prop :=
  ∀ (d : ℕ) (hd : 0 < d) (u : ℕ → ℕ), Tendsto u atTop atTop →
    ∃ (j : ℕ → ℕ) (ν : ℕ → Measure (Heights d)) (μ : Measure (Heights d)),
      Tendsto j atTop atTop ∧ IsProbabilityMeasure μ ∧ μ {h | h 0 = 0} = 1 ∧
      (∀ n, IsProbabilityMeasure (ν n)) ∧
      (∀ n S a, (ν n {h | agrees S h a}).toReal = occupation ⟨0, hd⟩ (u (j n)) S a) ∧
      (∀ (T : Finset (Site d)) (ε : ℝ), 0 < ε → ∀ᶠ n in atTop,
        ∀ E : Set (Heights d),
          (∀ h h', agrees T h h' → (h ∈ E ↔ h' ∈ E)) →
          |(ν n E).toReal - (μ E).toReal| ≤ ε) ∧
      (∀ (t : ℝ), 0 ≤ t → ∀ (S : Finset (Site d)) (a : Heights d),
        Tendsto (fun n ↦ finiteBoxProbability (ν n) t S a ((u (j n) + 1)^2) -
          (ν n {h | agrees S h a}).toReal) atTop (𝓝 0))

/-- Some fixed signed edge value keeps a nonvanishing probability imbalance. -/
def H4 : Prop :=
  ∀ (d : ℕ) (hd : 0 < d), ∃ (k : ℤ) (ε : ℝ) (u : ℕ → ℕ),
    0 < ε ∧ Tendsto u atTop atTop ∧
      ∀ n, ε ≤ |occupation ⟨0, hd⟩ (u n) {unitSite ⟨0, hd⟩} (fun _ ↦ k) -
        occupation ⟨0, hd⟩ (u n) {unitSite ⟨0, hd⟩} (fun _ ↦ -k)|

theorem dependency_origin {d R : ℕ} (S : Finset (Site d)) : 0 ∈ dependency R S := by
  classical
  simp [dependency]

theorem dependency_observed {d R : ℕ} (S : Finset (Site d)) {x : Site d} (hx : x ∈ S) :
    x ∈ dependency R S := by
  classical
  simp [dependency, hx]

theorem dependency_site {d R : ℕ} (S : Finset (Site d)) (b : Box d R) :
    location b ∈ dependency R S := by
  classical
  simp only [dependency, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and,
    Finset.mem_insert, Finset.mem_singleton]
  exact Or.inr ⟨b, Or.inl rfl⟩

theorem dependency_plus {d R : ℕ} (S : Finset (Site d)) (b : Box d R) (i : Fin d) :
    location b + unitSite i ∈ dependency R S := by
  classical
  simp only [dependency, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and,
    Finset.mem_insert, Finset.mem_singleton]
  exact Or.inr ⟨b, Or.inr ⟨i, Or.inl rfl⟩⟩

theorem dependency_minus {d R : ℕ} (S : Finset (Site d)) (b : Box d R) (i : Fin d) :
    location b - unitSite i ∈ dependency R S := by
  classical
  simp only [dependency, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and,
    Finset.mem_insert, Finset.mem_singleton]
  exact Or.inr ⟨b, Or.inr ⟨i, Or.inr rfl⟩⟩

theorem deposit_agrees {d R : ℕ} (S : Finset (Site d)) (b : Box d R)
    (h h' : Heights d) (heq : agrees (dependency R S) h h') :
    agrees (dependency R S) (deposit h (location b)) (deposit h' (location b)) := by
  classical
  intro x hx
  by_cases hx' : x = location b
  · subst x
    have hc : (fun i : Fin d ↦ max (h (location b + unitSite i))
        (h (location b - unitSite i))) =
        (fun i : Fin d ↦ max (h' (location b + unitSite i))
        (h' (location b - unitSite i))) := by
      funext i
      rw [heq _ (dependency_plus S b i), heq _ (dependency_minus S b i)]
    simp only [deposit, Function.update_self]
    simp only [heq _ (dependency_site S b), hc]
  · simp [deposit, hx', heq x hx]

theorem fold_agrees {d R : ℕ} (S : Finset (Site d)) (l : List (Box d R))
    (h h' : Heights d) (heq : agrees (dependency R S) h h') :
    agrees (dependency R S) (l.foldl (fun z b ↦ deposit z (location b)) h)
      (l.foldl (fun z b ↦ deposit z (location b)) h') := by
  induction l generalizing h h' with
  | nil => exact heq
  | cons b l ih => exact ih _ _ (deposit_agrees S b h h' heq)

theorem sampleWord_locality {d R m : ℕ} (S : Finset (Site d)) (a h h' : Heights d)
    (w : Fin m → Box d R) (heq : agrees (dependency R S) h h') :
    agrees S (sampleWord h w) a ↔ agrees S (sampleWord h' w) a := by
  have hf := fold_agrees S (List.ofFn w) h h' heq
  have h0 := hf 0 (dependency_origin S)
  have he : ∀ x ∈ S, sampleWord h w x = sampleWord h' w x := by
    intro x hx
    simp only [sampleWord, pinned]
    rw [hf x (dependency_observed S hx), h0]
  unfold agrees
  exact forall_congr' fun x ↦ forall_congr' fun hx ↦ by rw [he x hx]

theorem exists_word_locality {d : ℕ} (R : ℕ) (S : Finset (Site d)) :
    ∃ T : Finset (Site d), ∀ (m : ℕ) (w : Fin m → Box d R) (a h h' : Heights d),
      agrees T h h' → (agrees S (sampleWord h w) a ↔ agrees S (sampleWord h' w) a) := by
  exact ⟨dependency R S, fun _ w a h h' heq ↦ sampleWord_locality S a h h' w heq⟩

theorem finite_box_bound {d R : ℕ} (μ ν : Measure (Heights d))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (t : ℝ) (ht : 0 ≤ t) (S : Finset (Site d)) (a : Heights d)
    (ε : ℝ)
    (hword : ∀ (m : ℕ) (w : Fin m → Box d R),
      |(μ {h | agrees S (sampleWord h w) a}).toReal -
        (ν {h | agrees S (sampleWord h w) a}).toReal| ≤ ε) :
    |finiteBoxProbability μ t S a R - finiteBoxProbability ν t S a R| ≤ ε := by
  let c : ℝ := Fintype.card (Box d R)
  let p (η : Measure (Heights d)) (m : ℕ) :=
    t ^ m / (m.factorial : ℝ) *
      ∑ w : Fin m → Box d R, (η {h | agrees S (sampleWord h w) a}).toReal
  let q (m : ℕ) := (c * t) ^ m / (m.factorial : ℝ)
  have hw (m : ℕ) : 0 ≤ t ^ m / (m.factorial : ℝ) := by positivity
  have hq (m : ℕ) :
      q m = t ^ m / (m.factorial : ℝ) * (Fintype.card (Fin m → Box d R) : ℝ) := by
    dsimp [q, c]
    rw [Fintype.card_fun (α := Fin m) (β := Box d R), Fintype.card_fin, Nat.cast_pow, mul_pow]
    ring
  have hqs : Summable q := Real.summable_pow_div_factorial (c * t)
  have hsum (η : Measure (Heights d)) [IsProbabilityMeasure η] : Summable (p η) := by
    apply Summable.of_nonneg_of_le _ _ hqs
    · intro m
      dsimp [p]
      exact mul_nonneg (hw m) (Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)
    · intro m
      rw [hq]
      apply mul_le_mul_of_nonneg_left _ (hw m)
      calc
        ∑ w : Fin m → Box d R, (η {h | agrees S (sampleWord h w) a}).toReal
            ≤ ∑ _w : Fin m → Box d R, (1 : ℝ) := by
                exact Finset.sum_le_sum fun _ _ ↦ measureReal_le_one
        _ = _ := by simp
  have hdiff (m : ℕ) : |p μ m - p ν m| ≤ ε * q m := by
    simp only [p, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg (hw m)]
    rw [hq]
    calc
      _ ≤ (t ^ m / (m.factorial : ℝ)) * ∑ w : Fin m → Box d R,
          |(μ {h | agrees S (sampleWord h w) a}).toReal -
            (ν {h | agrees S (sampleWord h w) a}).toReal| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (hw m)
      _ ≤ (t ^ m / (m.factorial : ℝ)) * ∑ _w : Fin m → Box d R, ε :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun w _ ↦ hword m w) (hw m)
      _ = _ := by simp; ring
  have he := hqs.mul_left ε
  have habs : Summable (fun m ↦ |p μ m - p ν m|) :=
    Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) hdiff he
  have htotal : |(∑' m, p μ m) - ∑' m, p ν m| ≤ ε * Real.exp (c * t) := by
    rw [← (hsum μ).tsum_sub (hsum ν), Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div, ← tsum_mul_left]
    have htriangle : |(∑' m, (p μ m - p ν m))| ≤ ∑' m, |p μ m - p ν m| := by
      simpa only [Real.norm_eq_abs] using
        (norm_tsum_le_tsum_norm (f := fun m ↦ p μ m - p ν m)
          (by simpa only [Real.norm_eq_abs] using habs))
    exact htriangle.trans (habs.tsum_le_tsum hdiff he)
  change |Real.exp (-c * t) * (∑' m, p μ m) -
    Real.exp (-c * t) * (∑' m, p ν m)| ≤ ε
  rw [← mul_sub, abs_mul, abs_of_nonneg (Real.exp_pos _).le]
  calc
    _ ≤ Real.exp (-c * t) * (ε * Real.exp (c * t)) :=
      mul_le_mul_of_nonneg_left htotal (Real.exp_pos _).le
    _ = ε := by
      rw [show -c * t = -(c * t) by ring, Real.exp_neg]
      field_simp [Real.exp_ne_zero]

theorem cylinder_locality {d : ℕ} (S : Finset (Site d)) (a h h' : Heights d)
    (hagree : agrees S h h') : agrees S h a ↔ agrees S h' a := by
  unfold agrees
  exact forall_congr' fun x ↦ forall_congr' fun hx ↦ by rw [hagree x hx]

theorem stationary_limit (h2 : H2) {d : ℕ} (hd : 0 < d)
    (ν : ℕ → Measure (Heights d)) (μ : Measure (Heights d)) (r : ℕ → ℕ)
    (hr : Tendsto r atTop atTop) (hp : IsProbabilityMeasure μ)
    (hz : μ {h | h 0 = 0} = 1) (hn : ∀ n, IsProbabilityMeasure (ν n))
    (hconv : ∀ (T : Finset (Site d)) (ε : ℝ), 0 < ε → ∀ᶠ n in atTop,
      ∀ E : Set (Heights d), (∀ h h', agrees T h h' → (h ∈ E ↔ h' ∈ E)) →
        |(ν n E).toReal - (μ E).toReal| ≤ ε)
    (hres : ∀ (t : ℝ), 0 ≤ t → ∀ (S : Finset (Site d)) (a : Heights d),
      Tendsto (fun n ↦ finiteBoxProbability (ν n) t S a (r n) -
        (ν n {h | agrees S h a}).toReal) atTop (𝓝 0)) :
    IsInvariant μ := by
  refine ⟨hp, hz, ?_⟩
  intro t ht S a
  refine Metric.tendsto_atTop.2 fun ε hε ↦ ?_
  let δ := ε / 6
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨R₀, hR₀⟩ := h2 d hd t ht S a δ hδ
  let T := dependency R₀ S
  have hbox := hconv T δ hδ
  have hcyl := hconv S δ hδ
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 (hres t ht S a) δ hδ
  have hex : ∀ᶠ n in atTop, R₀ ≤ r n ∧ N ≤ n := by
    exact ((tendsto_atTop.1 hr) R₀).and (eventually_ge_atTop N)
  obtain ⟨n, ⟨hrn, hnN⟩, hlocal, hmass⟩ := (hex.and (hbox.and hcyl)).exists
  have hprob := hn n
  have hb₁ := hR₀ R₀ (r n) le_rfl hrn (ν n) (hn n)
  have hb₂ := finite_box_bound (R := R₀) (ν n) μ t ht S a δ
    (fun m w ↦ hlocal _ fun h h' heq ↦ sampleWord_locality S a h h' w heq)
  have hb₃ : |(ν n {h | agrees S h a}).toReal - (μ {h | agrees S h a}).toReal| ≤ δ :=
    hmass _ fun h h' heq ↦ cylinder_locality S a h h' heq
  have hb₄ := hN n hnN
  rw [Real.dist_eq, sub_zero] at hb₄
  refine ⟨R₀, fun R hR ↦ ?_⟩
  have hb₀ := hR₀ R R₀ hR le_rfl μ hp
  rw [Real.dist_eq]
  obtain ⟨hl₀, hu₀⟩ := abs_le.mp hb₀
  obtain ⟨hl₁, hu₁⟩ := abs_le.mp hb₁
  obtain ⟨hl₂, hu₂⟩ := abs_le.mp hb₂
  obtain ⟨hl₃, hu₃⟩ := abs_le.mp hb₃
  obtain ⟨hl₄, hu₄⟩ := abs_lt.mp hb₄
  dsimp only [δ] at hl₀ hu₀ hl₁ hu₁ hl₂ hu₂ hl₃ hu₃ hl₄ hu₄
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_arxiv_2110_10294.main := by
  intro h1 h2 h3 h4 d hd
  obtain ⟨μ₀, hμ₀, hsym⟩ := h1 d hd
  obtain ⟨k, ε, u, hε, hu, hbias⟩ := h4 d hd
  obtain ⟨j, ν, μ, hj, hp, hz, hn, hocc, hconv, hres⟩ := h3 d hd u hu
  have hr : Tendsto (fun n ↦ (u (j n) + 1)^2) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [(tendsto_atTop.1 (hu.comp hj)) b] with n hn'
    change b ≤ u (j n) at hn'
    nlinarith
  refine ⟨μ₀, μ, hμ₀, stationary_limit h2 hd ν μ _ hr hp hz hn hconv hres, ?_⟩
  intro heq
  let S : Finset (Site d) := {unitSite ⟨0, hd⟩}
  have hlocal := hconv S (ε / 3) (by positivity)
  obtain ⟨n, hn'⟩ := hlocal.exists
  have hk := hn' {h | agrees S h (fun _ ↦ k)}
    (fun h h' hs ↦ cylinder_locality S _ h h' hs)
  have hk' := hn' {h | agrees S h (fun _ ↦ -k)}
    (fun h h' hs ↦ cylinder_locality S _ h h' hs)
  have hb := hbias (j n)
  change ε ≤ |occupation ⟨0, hd⟩ (u (j n)) S (fun _ ↦ k) -
    occupation ⟨0, hd⟩ (u (j n)) S (fun _ ↦ -k)| at hb
  rw [← hocc n S (fun _ ↦ k), ← hocc n S (fun _ ↦ -k)] at hb
  have hsym' : (μ {h | agrees S h (fun _ ↦ k)}).toReal =
      (μ {h | agrees S h (fun _ ↦ -k)}).toReal := by
    rw [← heq, hsym k]
  have hk₁ := abs_le.mp hk
  have hk₂ := abs_le.mp hk'
  have hsmall : |(ν n {h | agrees S h (fun _ ↦ k)}).toReal -
      (ν n {h | agrees S h (fun _ ↦ -k)}).toReal| < ε := by
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  exact (not_lt_of_ge hb) hsmall

end OMA.R_arxiv_2110_10294_R1
