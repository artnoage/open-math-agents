import OMAStatements.S_oeis_a028342
import Mathlib

namespace Gemini3OeisA028342

open PowerSeries

def d (m : ℕ) : ℕ := m.divisors.card

lemma d_zero : d 0 = 0 := by simp [d]

lemma d_one : d 1 = 1 := by simp [d]

lemma d_prime {p : ℕ} (hp : p.Prime) : d p = 2 := by
  simp [d, hp.divisors, Finset.card_pair hp.ne_one.symm]

lemma d_le_self {m : ℕ} : d m ≤ m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [d]
  · have hsub : m.divisors ⊆ Finset.Icc 1 m := by
      intro x hx
      rw [Finset.mem_Icc]
      exact ⟨Nat.pos_of_mem_divisors hx, Nat.divisor_le hx⟩
    calc d m = m.divisors.card := rfl
      _ ≤ (Finset.Icc 1 m).card := Finset.card_le_card hsub
      _ = m := by simp

def b : ℕ → ℕ
  | 0 => 1
  | n + 1 => ∑ k : Fin (n + 1), n.choose k.1 * k.1.factorial * d (k.1 + 1) * b (n - k.1)

lemma b_zero : b 0 = 1 := by simp [b]

lemma b_succ (n : ℕ) :
    b (n + 1) = ∑ k : Fin (n + 1), n.choose k.1 * k.1.factorial * d (k.1 + 1) * b (n - k.1) := by
  rw [b]

private lemma constantCoeff_L : PowerSeries.constantCoeff OMA.S_oeis_a028342.L = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, OMA.S_oeis_a028342.L, PowerSeries.coeff_mk]
  simp

private lemma coeff_derivative_L (m : ℕ) :
    PowerSeries.coeff m (PowerSeries.derivative ℚ OMA.S_oeis_a028342.L) = (d (m + 1) : ℚ) := by
  rw [PowerSeries.coeff_derivative, OMA.S_oeis_a028342.L, PowerSeries.coeff_mk]
  simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
  have hm : ((m + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  field_simp [hm]
  simp [d, mul_comm]

private lemma deriv_subst_exp :
    PowerSeries.derivative ℚ (PowerSeries.subst OMA.S_oeis_a028342.L (PowerSeries.exp ℚ)) =
      PowerSeries.subst OMA.S_oeis_a028342.L (PowerSeries.exp ℚ) *
        PowerSeries.derivative ℚ OMA.S_oeis_a028342.L := by
  have hL : PowerSeries.HasSubst OMA.S_oeis_a028342.L :=
    PowerSeries.HasSubst.of_constantCoeff_zero' constantCoeff_L
  rw [PowerSeries.derivative_subst hL, PowerSeries.derivative_exp]

theorem a_eq_b (n : ℕ) : OMA.S_oeis_a028342.a n = (b n : ℚ) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero =>
      rw [OMA.S_oeis_a028342.a, b_zero]
      have hL : PowerSeries.HasSubst OMA.S_oeis_a028342.L :=
        PowerSeries.HasSubst.of_constantCoeff_zero' constantCoeff_L
      have h0 : PowerSeries.coeff 0 (PowerSeries.subst OMA.S_oeis_a028342.L (PowerSeries.exp ℚ)) = 1 := by
        rw [PowerSeries.coeff_zero_eq_constantCoeff]
        change MvPowerSeries.constantCoeff (PowerSeries.subst OMA.S_oeis_a028342.L (PowerSeries.exp ℚ)) = 1
        rw [PowerSeries.constantCoeff_subst hL, finsum_eq_single _ 0]
        · simp
        · intro m hm
          rw [map_pow]
          change PowerSeries.coeff m (PowerSeries.exp ℚ) •
            (PowerSeries.constantCoeff OMA.S_oeis_a028342.L) ^ m = 0
          rw [constantCoeff_L, zero_pow hm, smul_zero]
      simp [h0]
    | succ n =>
      let F := PowerSeries.subst OMA.S_oeis_a028342.L (PowerSeries.exp ℚ)
      have hcoeff : PowerSeries.coeff n (PowerSeries.derivative ℚ F) =
          PowerSeries.coeff n (F * PowerSeries.derivative ℚ OMA.S_oeis_a028342.L) := by
        rw [deriv_subst_exp]
      rw [PowerSeries.coeff_derivative, PowerSeries.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => PowerSeries.coeff i F *
          PowerSeries.coeff j (PowerSeries.derivative ℚ OMA.S_oeis_a028342.L))] at hcoeff
      have ha : OMA.S_oeis_a028342.a (n + 1) =
          (n.factorial : ℚ) * (PowerSeries.coeff (n + 1) F * ((n : ℚ) + 1)) := by
        rw [OMA.S_oeis_a028342.a, Nat.factorial_succ]
        push_cast
        ring
      rw [ha, hcoeff, Finset.mul_sum, b_succ]
      push_cast
      rw [Fin.sum_univ_eq_sum_range (fun k =>
        (n.choose k : ℚ) * (k.factorial : ℚ) * (d (k + 1) : ℚ) * (b (n - k) : ℚ))]
      rw [← Finset.sum_range_reflect (fun j =>
        (n.factorial : ℚ) * (PowerSeries.coeff j F *
          PowerSeries.coeff (n - j) (PowerSeries.derivative ℚ OMA.S_oeis_a028342.L))) (n + 1)]
      rw [← Fin.sum_univ_eq_sum_range, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hk : k.1 ≤ n := Nat.le_of_lt_succ k.2
      simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero, Nat.sub_sub_self hk, coeff_derivative_L]
      have hih : OMA.S_oeis_a028342.a (n - k.1) = (b (n - k.1) : ℚ) := ih (n - k.1) (by omega)
      rw [← hih, OMA.S_oeis_a028342.a]
      have hfac := Nat.choose_mul_factorial_mul_factorial hk
      have hfacq : (n.factorial : ℚ) =
          (n.choose k.1 : ℚ) * (k.1.factorial : ℚ) * ((n - k.1).factorial : ℚ) := by
        exact_mod_cast hfac.symm
      rw [hfacq]
      ring

structure ColoredPerm (α : Type*) where
  perm : Equiv.Perm α
  color : α → ℕ
  color_inv : ∀ x, color (perm x) = color x
  color_lt : ∀ x, color x < d (Function.minimalPeriod perm x)

lemma ColoredPerm.ext {α : Type*} {p q : ColoredPerm α}
    (hp : p.perm = q.perm) (hc : p.color = q.color) : p = q := by
  cases p; cases q; simp_all

lemma perm_mem_periodicPts {α : Type*} [Fintype α] (σ : Equiv.Perm α) (x : α) :
    x ∈ Function.periodicPts σ := by
  refine ⟨orderOf σ, orderOf_pos σ, ?_⟩
  rw [Function.IsPeriodicPt, Function.IsFixedPt, ← Equiv.Perm.coe_pow, pow_orderOf_eq_one]
  rfl

lemma minimalPeriod_perm_pos {α : Type*} [Fintype α] (σ : Equiv.Perm α) (x : α) :
    0 < Function.minimalPeriod σ x :=
  Function.minimalPeriod_pos_of_mem_periodicPts (perm_mem_periodicPts σ x)

noncomputable instance {α : Type*} [Fintype α] [DecidableEq α] : Fintype (ColoredPerm α) := by
  have hinj : Function.Injective (fun p : ColoredPerm α =>
      (p.perm, fun x => (⟨p.color x, lt_of_lt_of_le (p.color_lt x)
        (d_le_self.trans Function.minimalPeriod_le_card)⟩ : Fin (Fintype.card α)))) := by
    intro p q h
    have hp : p.perm = q.perm := congrArg Prod.fst h
    have hc : p.color = q.color := by
      ext x
      have hx := congrFun (congrArg Prod.snd h) x
      exact congrArg Fin.val hx
    exact ColoredPerm.ext hp hc
  haveI : Finite (ColoredPerm α) := Finite.of_injective _ hinj
  exact Fintype.ofFinite _

lemma minimalPeriod_permCongr {α β : Type*} (e : α ≃ β) (σ : Equiv.Perm α) (y : β) :
    Function.minimalPeriod (e.permCongr σ) y = Function.minimalPeriod σ (e.symm y) := by
  have hper : ∀ m : ℕ, Function.IsPeriodicPt (e.permCongr σ) m y ↔
      Function.IsPeriodicPt σ m (e.symm y) := by
    intro m
    have hit : (e.permCongr σ)^[m] y = e (σ^[m] (e.symm y)) := by
      induction m generalizing y with
      | zero => simp
      | succ m ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
        simp [Equiv.permCongr_apply]
    simp only [Function.IsPeriodicPt, Function.IsFixedPt, hit]
    exact ⟨fun h => by simpa using congrArg e.symm h, fun h => by rw [h]; simp⟩
  simp only [Function.minimalPeriod_eq_sInf_n_pos_IsPeriodicPt, hper]

def ColoredPerm.congr {α β : Type*} (e : α ≃ β) : ColoredPerm α ≃ ColoredPerm β where
  toFun p :=
    { perm := e.permCongr p.perm
      color := fun y => p.color (e.symm y)
      color_inv := fun y => by simp [Equiv.permCongr_apply, p.color_inv]
      color_lt := fun y => by
        rw [minimalPeriod_permCongr]
        exact p.color_lt (e.symm y) }
  invFun q :=
    { perm := e.symm.permCongr q.perm
      color := fun x => q.color (e x)
      color_inv := fun x => by simp [Equiv.permCongr_apply, q.color_inv]
      color_lt := fun x => by
        rw [minimalPeriod_permCongr]
        simpa using q.color_lt (e x) }
  left_inv p := ColoredPerm.ext (by ext x; simp [Equiv.permCongr_apply]) (by ext x; simp)
  right_inv q := ColoredPerm.ext (by ext y; simp [Equiv.permCongr_apply]) (by ext y; simp)

lemma card_coloredPerm_congr {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (e : α ≃ β) : Fintype.card (ColoredPerm α) = Fintype.card (ColoredPerm β) :=
  Fintype.card_congr (ColoredPerm.congr e)

private lemma perm_iterate_inj {α : Type*} [Fintype α] (σ : Equiv.Perm α) (x : α)
    {i j : ℕ} (hi : i < Function.minimalPeriod σ x) (hj : j < Function.minimalPeriod σ x)
    (hij : σ^[i] x = σ^[j] x) : i = j := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · have hper : Function.IsPeriodicPt σ (j - i) x := by
      rw [Function.IsPeriodicPt, Function.IsFixedPt]
      have h1 : σ^[i] (σ^[j - i] x) = σ^[j] x := by
        rw [← Function.iterate_add_apply, Nat.add_sub_cancel' h.le]
      exact (σ.injective.iterate i) (h1.trans hij.symm)
    have hle := Nat.le_of_dvd (Nat.sub_pos_of_lt h) hper.minimalPeriod_dvd
    omega
  · have hper : Function.IsPeriodicPt σ (i - j) x := by
      rw [Function.IsPeriodicPt, Function.IsFixedPt]
      have h1 : σ^[j] (σ^[i - j] x) = σ^[i] x := by
        rw [← Function.iterate_add_apply, Nat.add_sub_cancel' h.le]
      exact (σ.injective.iterate j) (h1.trans hij)
    have hle := Nat.le_of_dvd (Nat.sub_pos_of_lt h) hper.minimalPeriod_dvd
    omega

private lemma perm_iterate_mod_minimalPeriod {α : Type*} [Fintype α] (σ : Equiv.Perm α) (x : α)
    (m : ℕ) : σ^[m] x = σ^[m % Function.minimalPeriod σ x] x := by
  have hper : σ^[Function.minimalPeriod σ x] x = x := Function.isPeriodicPt_minimalPeriod σ x
  have hq : ∀ q : ℕ, σ^[q * Function.minimalPeriod σ x] x = x := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.succ_mul, Nat.add_comm, Function.iterate_add_apply, ih, hper]
  conv_lhs => rw [← Nat.div_add_mod m (Function.minimalPeriod σ x), Nat.add_comm,
    Function.iterate_add_apply, mul_comm, hq]

private lemma perm_color_iterate {α : Type*} (p : ColoredPerm α) (x : α) (m : ℕ) :
    p.color (p.perm^[m] x) = p.color x := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', p.color_inv, ih]

private noncomputable def orbitList {n : ℕ} (σ : Equiv.Perm (Fin (n + 1)))
    (i : Fin (Function.minimalPeriod σ (Fin.last n) - 1)) : Fin n :=
  (σ^[i.1 + 1] (Fin.last n)).castPred (by
    intro h
    have hpos := minimalPeriod_perm_pos σ (Fin.last n)
    have hi : i.1 + 1 < Function.minimalPeriod σ (Fin.last n) := by omega
    have heq := perm_iterate_inj σ (Fin.last n) hi hpos (by simpa using h)
    omega)

private lemma orbitList_castSucc {n : ℕ} (σ : Equiv.Perm (Fin (n + 1)))
    (i : Fin (Function.minimalPeriod σ (Fin.last n) - 1)) :
    (orbitList σ i).castSucc = σ^[i.1 + 1] (Fin.last n) :=
  Fin.castSucc_castPred _ _

private lemma orbitList_inj {n : ℕ} (σ : Equiv.Perm (Fin (n + 1))) :
    Function.Injective (orbitList σ) := fun i j hij => by
  have hpos := minimalPeriod_perm_pos σ (Fin.last n)
  have h1 : σ^[i.1 + 1] (Fin.last n) = σ^[j.1 + 1] (Fin.last n) := by
    rw [← orbitList_castSucc, ← orbitList_castSucc, hij]
  have h2 := perm_iterate_inj σ (Fin.last n) (by omega) (by omega) h1
  exact Fin.ext (by omega)

private noncomputable def orbitSubset {n : ℕ} (p : ColoredPerm (Fin (n + 1))) : Finset (Fin n) :=
  Finset.univ.image (orbitList p.perm)

private lemma orbitSubset_card {n : ℕ} (p : ColoredPerm (Fin (n + 1))) :
    (orbitSubset p).card + 1 = Function.minimalPeriod p.perm (Fin.last n) := by
  have hpos := minimalPeriod_perm_pos p.perm (Fin.last n)
  rw [orbitSubset, Finset.card_image_of_injective _ (orbitList_inj p.perm), Finset.card_fin]
  omega

private def succFwd {n : ℕ} (T : Finset (Fin n)) (e : Fin T.card ≃ T)
    (q : ColoredPerm {x : Fin n // x ∉ T}) : Fin (n + 1) → Fin (n + 1) :=
  Fin.lastCases
    (if hT : T.card = 0 then Fin.last n else (e ⟨0, Nat.pos_of_ne_zero hT⟩).1.castSucc)
    (fun x => if hx : x ∈ T then
      if _hi : (e.symm ⟨x, hx⟩).1 + 1 < T.card then
        (e ⟨(e.symm ⟨x, hx⟩).1 + 1, _hi⟩).1.castSucc
      else Fin.last n
    else (q.perm ⟨x, hx⟩).1.castSucc)

private def succBwd {n : ℕ} (T : Finset (Fin n)) (e : Fin T.card ≃ T)
    (q : ColoredPerm {x : Fin n // x ∉ T}) : Fin (n + 1) → Fin (n + 1) :=
  Fin.lastCases
    (if hT : T.card = 0 then Fin.last n else
      (e ⟨T.card - 1, Nat.sub_lt (Nat.pos_of_ne_zero hT) Nat.one_pos⟩).1.castSucc)
    (fun x => if hx : x ∈ T then
      if _hi : (e.symm ⟨x, hx⟩).1 = 0 then Fin.last n
      else (e ⟨(e.symm ⟨x, hx⟩).1 - 1,
        Nat.lt_of_le_of_lt (Nat.sub_le _ 1) (e.symm ⟨x, hx⟩).2⟩).1.castSucc
    else (q.perm.symm ⟨x, hx⟩).1.castSucc)

private lemma succFwd_last {n : ℕ} (T : Finset (Fin n)) (e : Fin T.card ≃ T)
    (q : ColoredPerm {x : Fin n // x ∉ T}) :
    succFwd T e q (Fin.last n) =
      if hT : T.card = 0 then Fin.last n else (e ⟨0, Nat.pos_of_ne_zero hT⟩).1.castSucc := by
  simp [succFwd]

private lemma succFwd_castSucc {n : ℕ} (T : Finset (Fin n)) (e : Fin T.card ≃ T)
    (q : ColoredPerm {x : Fin n // x ∉ T}) (x : Fin n) :
    succFwd T e q x.castSucc =
      if hx : x ∈ T then
        if hi : (e.symm ⟨x, hx⟩).1 + 1 < T.card then
          (e ⟨(e.symm ⟨x, hx⟩).1 + 1, hi⟩).1.castSucc
        else Fin.last n
      else (q.perm ⟨x, hx⟩).1.castSucc := by
  simp [succFwd]

private lemma succBwd_last {n : ℕ} (T : Finset (Fin n)) (e : Fin T.card ≃ T)
    (q : ColoredPerm {x : Fin n // x ∉ T}) :
    succBwd T e q (Fin.last n) =
      if hT : T.card = 0 then Fin.last n else
        (e ⟨T.card - 1, Nat.sub_lt (Nat.pos_of_ne_zero hT) Nat.one_pos⟩).1.castSucc := by
  simp [succBwd]

private lemma succBwd_castSucc {n : ℕ} (T : Finset (Fin n)) (e : Fin T.card ≃ T)
    (q : ColoredPerm {x : Fin n // x ∉ T}) (x : Fin n) :
    succBwd T e q x.castSucc =
      if hx : x ∈ T then
        if hi : (e.symm ⟨x, hx⟩).1 = 0 then Fin.last n
        else (e ⟨(e.symm ⟨x, hx⟩).1 - 1,
          Nat.lt_of_le_of_lt (Nat.sub_le _ 1) (e.symm ⟨x, hx⟩).2⟩).1.castSucc
      else (q.perm.symm ⟨x, hx⟩).1.castSucc := by
  simp [succBwd]

private def succPerm {n : ℕ} (T : Finset (Fin n)) (e : Fin T.card ≃ T)
    (q : ColoredPerm {x : Fin n // x ∉ T}) : Equiv.Perm (Fin (n + 1)) where
  toFun := succFwd T e q
  invFun := succBwd T e q
  left_inv y := by
    induction y using Fin.lastCases with
    | last =>
      rw [succFwd_last]
      by_cases hT : T.card = 0
      · rw [dif_pos hT, succBwd_last, dif_pos hT]
      · rw [dif_neg hT, succBwd_castSucc]
        set z := e ⟨0, Nat.pos_of_ne_zero hT⟩
        rw [dif_pos z.2, dif_pos (by simp [z])]
    | cast x =>
      rw [succFwd_castSucc]
      by_cases hx : x ∈ T
      · rw [dif_pos hx]
        set i := e.symm ⟨x, hx⟩
        by_cases hi : i.1 + 1 < T.card
        · rw [dif_pos hi, succBwd_castSucc]
          set z := e ⟨i.1 + 1, hi⟩
          rw [dif_pos z.2]
          have he : e.symm z = ⟨i.1 + 1, hi⟩ := e.symm_apply_apply _
          rw [dif_neg (by simp [he])]
          have hsub : (⟨(e.symm z).1 - 1,
              Nat.lt_of_le_of_lt (Nat.sub_le _ 1) (e.symm z).2⟩ : Fin T.card) = i :=
            Fin.ext (by simp [he])
          rw [hsub]
          exact congrArg (fun u : T => u.1.castSucc) (e.apply_symm_apply ⟨x, hx⟩)
        · have hT0 : T.card ≠ 0 := by omega
          rw [dif_neg hi, succBwd_last, dif_neg hT0]
          have he : (⟨T.card - 1, Nat.sub_lt (Nat.pos_of_ne_zero hT0) Nat.one_pos⟩ : Fin T.card) = i :=
            Fin.ext (by dsimp; omega)
          rw [he]
          exact congrArg (fun u : T => u.1.castSucc) (e.apply_symm_apply ⟨x, hx⟩)
      · rw [dif_neg hx, succBwd_castSucc]
        set z := q.perm ⟨x, hx⟩
        rw [dif_neg z.2, q.perm.symm_apply_apply]
  right_inv y := by
    induction y using Fin.lastCases with
    | last =>
      rw [succBwd_last]
      by_cases hT : T.card = 0
      · rw [dif_pos hT, succFwd_last, dif_pos hT]
      · rw [dif_neg hT, succFwd_castSucc]
        set z := e ⟨T.card - 1, Nat.sub_lt (Nat.pos_of_ne_zero hT) Nat.one_pos⟩
        rw [dif_pos z.2]
        have he : e.symm z = ⟨T.card - 1, Nat.sub_lt (Nat.pos_of_ne_zero hT) Nat.one_pos⟩ :=
          e.symm_apply_apply _
        rw [dif_neg (by simp [he]; omega)]
    | cast x =>
      rw [succBwd_castSucc]
      by_cases hx : x ∈ T
      · rw [dif_pos hx]
        set i := e.symm ⟨x, hx⟩
        by_cases hi : i.1 = 0
        · have hT0 : T.card ≠ 0 := by omega
          rw [dif_pos hi, succFwd_last, dif_neg hT0]
          have he : (⟨0, Nat.pos_of_ne_zero hT0⟩ : Fin T.card) = i := Fin.ext (by dsimp; omega)
          rw [he]
          exact congrArg (fun u : T => u.1.castSucc) (e.apply_symm_apply ⟨x, hx⟩)
        · rw [dif_neg hi, succFwd_castSucc]
          set z := e ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ 1) i.2⟩
          rw [dif_pos z.2]
          have he : e.symm z = ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ 1) i.2⟩ :=
            e.symm_apply_apply _
          have hi_lt : (e.symm z).1 + 1 < T.card := by simp [he]; omega
          rw [dif_pos hi_lt]
          have hadd : (⟨(e.symm z).1 + 1, hi_lt⟩ : Fin T.card) = i :=
            Fin.ext (by simp [he]; omega)
          rw [hadd]
          exact congrArg (fun u : T => u.1.castSucc) (e.apply_symm_apply ⟨x, hx⟩)
      · rw [dif_neg hx, succFwd_castSucc]
        set z := q.perm.symm ⟨x, hx⟩
        rw [dif_neg z.2, q.perm.apply_symm_apply]

private lemma succPerm_iter_orb {n : ℕ} (T : Finset (Fin n)) (e : Fin T.card ≃ T)
    (q : ColoredPerm {x : Fin n // x ∉ T}) (m : ℕ) (hm : m ≤ T.card) :
    (succPerm T e q)^[m] (Fin.last n) =
      if hm0 : m = 0 then Fin.last n else (e ⟨m - 1, by omega⟩).1.castSucc := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih (Nat.le_of_succ_le hm)]
    change succFwd T e q _ = _
    rw [dif_neg (Nat.succ_ne_zero m)]
    by_cases hm0 : m = 0
    · rw [dif_pos hm0, succFwd_last, dif_neg (by omega)]
      subst hm0; rfl
    · rw [dif_neg hm0, succFwd_castSucc]
      set z := e ⟨m - 1, by omega⟩
      rw [dif_pos z.2]
      have he : e.symm z = ⟨m - 1, by omega⟩ := e.symm_apply_apply _
      have hlt : (e.symm z).1 + 1 < T.card := by simp [he]; omega
      rw [dif_pos hlt]
      have hidx : (⟨(e.symm z).1 + 1, hlt⟩ : Fin T.card) = ⟨m, hm⟩ := Fin.ext (by simp [he]; omega)
      rw [hidx]
      rfl

private lemma succPerm_period_last {n : ℕ} (T : Finset (Fin n)) (e : Fin T.card ≃ T)
    (q : ColoredPerm {x : Fin n // x ∉ T}) :
    Function.minimalPeriod (succPerm T e q) (Fin.last n) = T.card + 1 := by
  set σ := succPerm T e q
  have hper : Function.IsPeriodicPt σ (T.card + 1) (Fin.last n) := by
    rw [Function.IsPeriodicPt, Function.IsFixedPt, Function.iterate_succ_apply',
      succPerm_iter_orb T e q T.card le_rfl]
    change succFwd T e q _ = Fin.last n
    by_cases hT0 : T.card = 0
    · rw [dif_pos hT0, succFwd_last, dif_pos hT0]
    · rw [dif_neg hT0, succFwd_castSucc]
      set z := e ⟨T.card - 1, by omega⟩
      rw [dif_pos z.2]
      have he : e.symm z = ⟨T.card - 1, by omega⟩ := e.symm_apply_apply _
      rw [dif_neg (by simp [he]; omega)]
  apply Nat.dvd_antisymm hper.minimalPeriod_dvd
  by_contra hlt
  have hpos := minimalPeriod_perm_pos σ (Fin.last n)
  have hle : Function.minimalPeriod σ (Fin.last n) ≤ T.card := by
    have hdvd := hper.minimalPeriod_dvd
    have hne : Function.minimalPeriod σ (Fin.last n) ≠ T.card + 1 := fun h => hlt (by rw [h])
    have := Nat.le_of_dvd (Nat.succ_pos T.card) hdvd
    omega
  have hfix : σ^[Function.minimalPeriod σ (Fin.last n)] (Fin.last n) = Fin.last n :=
    Function.isPeriodicPt_minimalPeriod σ (Fin.last n)
  rw [succPerm_iter_orb T e q _ hle, dif_neg hpos.ne'] at hfix
  exact Fin.castSucc_ne_last _ hfix

private lemma succPerm_iter_out {n : ℕ} (T : Finset (Fin n)) (e : Fin T.card ≃ T)
    (q : ColoredPerm {x : Fin n // x ∉ T}) (m : ℕ) (x : {x : Fin n // x ∉ T}) :
    (succPerm T e q)^[m] x.1.castSucc = (q.perm^[m] x).1.castSucc := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    change succFwd T e q (q.perm^[m] x).1.castSucc = (q.perm (q.perm^[m] x)).1.castSucc
    rw [succFwd_castSucc, dif_neg (q.perm^[m] x).2]

private lemma succPerm_mp_out {n : ℕ} (T : Finset (Fin n)) (e : Fin T.card ≃ T)
    (q : ColoredPerm {x : Fin n // x ∉ T}) (x : {x : Fin n // x ∉ T}) :
    Function.minimalPeriod (succPerm T e q) x.1.castSucc = Function.minimalPeriod q.perm x := by
  have hper : ∀ m : ℕ, Function.IsPeriodicPt (succPerm T e q) m x.1.castSucc ↔
      Function.IsPeriodicPt q.perm m x := by
    intro m
    simp only [Function.IsPeriodicPt, Function.IsFixedPt, succPerm_iter_out]
    constructor
    · intro hm; exact Subtype.ext (Fin.castSucc_inj.mp hm)
    · intro hm; rw [hm]
  simp only [Function.minimalPeriod_eq_sInf_n_pos_IsPeriodicPt, hper]

private noncomputable def fiberToProd {n : ℕ} (T : Finset (Fin n))
    (fp : {p : ColoredPerm (Fin (n + 1)) // orbitSubset p = T}) :
    (Fin T.card ≃ T) × Fin (d (T.card + 1)) × ColoredPerm {x : Fin n // x ∉ T} :=
  let p := fp.1
  have hT : orbitSubset p = T := fp.2
  have hcard : Function.minimalPeriod p.perm (Fin.last n) - 1 = T.card := by
    have := orbitSubset_card p
    rw [hT] at this
    omega
  let e₀ : Fin (Function.minimalPeriod p.perm (Fin.last n) - 1) ≃ T :=
    { toFun := fun i =>
        ⟨orbitList p.perm i, hT ▸ Finset.mem_image_of_mem (orbitList p.perm) (Finset.mem_univ i)⟩
      invFun := fun y =>
        Classical.choose (Finset.mem_image.mp (show y.1 ∈ orbitSubset p from hT.symm ▸ y.2))
      left_inv := fun i =>
        orbitList_inj p.perm
          (Classical.choose_spec (Finset.mem_image.mp
            (show orbitList p.perm i ∈ orbitSubset p from
              Finset.mem_image_of_mem (orbitList p.perm) (Finset.mem_univ i)))).2
      right_inv := fun y => Subtype.ext
        (Classical.choose_spec (Finset.mem_image.mp
          (show y.1 ∈ orbitSubset p from hT.symm ▸ y.2))).2 }
  let e : Fin T.card ≃ T := (finCongr hcard.symm).trans e₀
  let c : Fin (d (T.card + 1)) := ⟨p.color (Fin.last n), by
    have hlt := p.color_lt (Fin.last n)
    rwa [← orbitSubset_card p, hT] at hlt⟩
  have hnot_orb : ∀ x : Fin n, x ∉ T → ∀ m : ℕ, x.castSucc ≠ p.perm^[m] (Fin.last n) := by
    intro x hx m hm
    rw [perm_iterate_mod_minimalPeriod] at hm
    have hpos := minimalPeriod_perm_pos p.perm (Fin.last n)
    have hmod := Nat.mod_lt m hpos
    rcases Nat.eq_zero_or_pos (m % Function.minimalPeriod p.perm (Fin.last n)) with h0 | hmp
    · rw [h0] at hm
      exact Fin.castSucc_ne_last x hm
    · have hi : m % Function.minimalPeriod p.perm (Fin.last n) - 1 <
          Function.minimalPeriod p.perm (Fin.last n) - 1 := by omega
      have hmem : orbitList p.perm ⟨m % Function.minimalPeriod p.perm (Fin.last n) - 1, hi⟩ = x := by
        apply Fin.castSucc_injective
        rw [orbitList_castSucc]
        simp only [Nat.sub_add_cancel hmp]
        exact hm.symm
      rw [← hT] at hx
      exact hx (hmem ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _))
  have hperm_out : ∀ x : Fin n, x ∉ T → p.perm x.castSucc ≠ Fin.last n := fun x hx h =>
    hnot_orb x hx (Function.minimalPeriod p.perm (Fin.last n) - 1) (by
      have hpos := minimalPeriod_perm_pos p.perm (Fin.last n)
      have h1 : p.perm (p.perm^[Function.minimalPeriod p.perm (Fin.last n) - 1] (Fin.last n)) = Fin.last n := by
        rw [← Function.iterate_succ_apply' p.perm _ (Fin.last n), Nat.succ_eq_add_one,
          Nat.sub_add_cancel hpos]
        exact Function.isPeriodicPt_minimalPeriod p.perm (Fin.last n)
      exact p.perm.injective (h.trans h1.symm))
  have hperm_not_T : ∀ x : Fin n, ∀ hx : x ∉ T,
      (p.perm x.castSucc).castPred (hperm_out x hx) ∉ T := fun x hx hmem => by
    rw [← hT] at hmem
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hmem
    have h1 : p.perm x.castSucc = p.perm^[i.1 + 1] (Fin.last n) := by
      rw [← orbitList_castSucc, hi, Fin.castSucc_castPred]
    have h2 : x.castSucc = p.perm^[i.1] (Fin.last n) := by
      apply p.perm.injective
      rw [h1, Function.iterate_succ_apply']
    exact hnot_orb x hx i.1 h2
  have hsymm_out : ∀ x : Fin n, x ∉ T → p.perm.symm x.castSucc ≠ Fin.last n := fun x hx h =>
    hnot_orb x hx 1 (by simpa using (Equiv.symm_apply_eq p.perm).mp h)
  have hsymm_not_T : ∀ x : Fin n, ∀ hx : x ∉ T,
      (p.perm.symm x.castSucc).castPred (hsymm_out x hx) ∉ T := fun x hx hmem => by
    rw [← hT] at hmem
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hmem
    have h1 : p.perm.symm x.castSucc = p.perm^[i.1 + 1] (Fin.last n) := by
      rw [← orbitList_castSucc, hi, Fin.castSucc_castPred]
    have h2 : x.castSucc = p.perm^[i.1 + 2] (Fin.last n) := by
      have := (Equiv.symm_apply_eq p.perm).mp h1
      simpa [Function.iterate_succ_apply'] using this
    exact hnot_orb x hx (i.1 + 2) h2
  let q_perm : Equiv.Perm {x : Fin n // x ∉ T} :=
    { toFun := fun x => ⟨(p.perm x.1.castSucc).castPred (hperm_out x.1 x.2), hperm_not_T x.1 x.2⟩
      invFun := fun x => ⟨(p.perm.symm x.1.castSucc).castPred (hsymm_out x.1 x.2), hsymm_not_T x.1 x.2⟩
      left_inv := fun x => Subtype.ext (Fin.castSucc_inj.mp (by
        simp only [Fin.castSucc_castPred, Equiv.symm_apply_apply]))
      right_inv := fun x => Subtype.ext (Fin.castSucc_inj.mp (by
        simp only [Fin.castSucc_castPred, Equiv.apply_symm_apply])) }
  have hq_iter : ∀ m : ℕ, ∀ x : {x : Fin n // x ∉ T},
      ((q_perm^[m] x).1).castSucc = p.perm^[m] x.1.castSucc := fun m x => by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
      simp [q_perm]
  have hq_mp : ∀ x : {x : Fin n // x ∉ T},
      Function.minimalPeriod q_perm x = Function.minimalPeriod p.perm x.1.castSucc := fun x => by
    have hper : ∀ m : ℕ, Function.IsPeriodicPt q_perm m x ↔
        Function.IsPeriodicPt p.perm m x.1.castSucc := fun m => by
      simp only [Function.IsPeriodicPt, Function.IsFixedPt]
      constructor
      · intro hm
        have := congrArg (fun z : {x : Fin n // x ∉ T} => z.1.castSucc) hm
        rwa [hq_iter] at this
      · intro hm
        apply Subtype.ext
        apply Fin.castSucc_inj.mp
        rw [hq_iter, hm]
    simp only [Function.minimalPeriod_eq_sInf_n_pos_IsPeriodicPt, hper]
  let q : ColoredPerm {x : Fin n // x ∉ T} :=
    { perm := q_perm
      color := fun x => p.color x.1.castSucc
      color_inv := fun x => by simp [q_perm, p.color_inv]
      color_lt := fun x => by rw [hq_mp]; exact p.color_lt x.1.castSucc }
  (e, c, q)

private noncomputable def prodToFiber {n : ℕ} (T : Finset (Fin n))
    (s : (Fin T.card ≃ T) × Fin (d (T.card + 1)) × ColoredPerm {x : Fin n // x ∉ T}) :
    {p : ColoredPerm (Fin (n + 1)) // orbitSubset p = T} :=
  let e := s.1
  let c := s.2.1
  let q := s.2.2
  let σ := succPerm T e q
  let col : Fin (n + 1) → ℕ := Fin.lastCases c.1
    (fun x => if hx : x ∈ T then c.1 else q.color ⟨x, hx⟩)
  have hcol_inv : ∀ y : Fin (n + 1), col (σ y) = col y := by
    intro y
    change col (succFwd T e q y) = col y
    induction y using Fin.lastCases with
    | last =>
      rw [succFwd_last]
      dsimp [col]
      rw [Fin.lastCases_last]
      by_cases hT : T.card = 0
      · rw [dif_pos hT, Fin.lastCases_last]
      · rw [dif_neg hT, Fin.lastCases_castSucc]
        set z := e ⟨0, Nat.pos_of_ne_zero hT⟩
        rw [dif_pos z.2]
    | cast x =>
      rw [succFwd_castSucc]
      dsimp [col]
      rw [Fin.lastCases_castSucc]
      by_cases hx : x ∈ T
      · rw [dif_pos hx, dif_pos hx]
        by_cases hi : (e.symm ⟨x, hx⟩).1 + 1 < T.card
        · rw [dif_pos hi, Fin.lastCases_castSucc]
          set z := e ⟨(e.symm ⟨x, hx⟩).1 + 1, hi⟩
          rw [dif_pos z.2]
        · rw [dif_neg hi, Fin.lastCases_last]
      · rw [dif_neg hx, dif_neg hx, Fin.lastCases_castSucc]
        set z := q.perm ⟨x, hx⟩
        rw [dif_neg z.2]
        exact q.color_inv ⟨x, hx⟩
  have hcol_lt : ∀ y : Fin (n + 1), col y < d (Function.minimalPeriod σ y) := by
    intro y
    induction y using Fin.lastCases with
    | last =>
      dsimp [col]
      rw [Fin.lastCases_last, succPerm_period_last]
      exact c.2
    | cast x =>
      dsimp [col]
      rw [Fin.lastCases_castSucc]
      by_cases hx : x ∈ T
      · rw [dif_pos hx]
        set i := e.symm ⟨x, hx⟩
        have hx_eq : x.castSucc = σ^[i.1 + 1] (Fin.last n) := by
          rw [succPerm_iter_orb T e q (i.1 + 1) (by omega), dif_neg (Nat.succ_ne_zero i.1)]
          have he : (⟨i.1 + 1 - 1, by omega⟩ : Fin T.card) = i := Fin.ext (by simp)
          rw [he]
          exact (congrArg (fun u : T => u.1.castSucc) (e.apply_symm_apply ⟨x, hx⟩)).symm
        rw [hx_eq, Function.minimalPeriod_apply_iterate (perm_mem_periodicPts σ _) _,
          succPerm_period_last]
        exact c.2
      · rw [dif_neg hx, succPerm_mp_out T e q ⟨x, hx⟩]
        exact q.color_lt ⟨x, hx⟩
  let p : ColoredPerm (Fin (n + 1)) :=
    { perm := σ, color := col, color_inv := hcol_inv, color_lt := hcol_lt }
  have horb : orbitSubset p = T := by
    have hper_last : Function.minimalPeriod p.perm (Fin.last n) = T.card + 1 :=
      succPerm_period_last T e q
    ext x
    simp only [orbitSubset, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, hi⟩
      have hi_lt : i.1 < T.card := by have := i.2; omega
      have hi' : (e ⟨i.1, hi_lt⟩).1 = x := by
        apply Fin.castSucc_inj.mp
        rw [← hi, orbitList_castSucc]
        have h1 : p.perm^[i.1 + 1] (Fin.last n) = (e ⟨i.1, hi_lt⟩).1.castSucc := by
          change σ^[i.1 + 1] (Fin.last n) = (e ⟨i.1, hi_lt⟩).1.castSucc
          rw [succPerm_iter_orb T e q (i.1 + 1) (by omega), dif_neg (Nat.succ_ne_zero i.1)]
          rfl
        exact h1.symm
      rw [← hi']
      exact (e ⟨i.1, hi_lt⟩).2
    · intro hx
      set j := e.symm ⟨x, hx⟩
      refine ⟨⟨j.1, by omega⟩, ?_⟩
      apply Fin.castSucc_inj.mp
      rw [orbitList_castSucc]
      change σ^[j.1 + 1] (Fin.last n) = x.castSucc
      rw [succPerm_iter_orb T e q (j.1 + 1) (by omega), dif_neg (Nat.succ_ne_zero j.1)]
      exact congrArg (fun u : T => u.1.castSucc) (e.apply_symm_apply ⟨x, hx⟩)
  ⟨p, horb⟩

private noncomputable def coloredPermFiberEquiv {n : ℕ} (T : Finset (Fin n)) :
    {p : ColoredPerm (Fin (n + 1)) // orbitSubset p = T} ≃
      (Fin T.card ≃ T) × Fin (d (T.card + 1)) × ColoredPerm {x : Fin n // x ∉ T} where
  toFun := fiberToProd T
  invFun := prodToFiber T
  left_inv fp := by
    rcases fp with ⟨p, hp⟩
    apply Subtype.ext
    set s := fiberToProd T ⟨p, hp⟩
    set e := s.1
    set c := s.2.1
    set q := s.2.2
    have hcard : Function.minimalPeriod p.perm (Fin.last n) - 1 = T.card := by
      have := orbitSubset_card p; rw [hp] at this; omega
    have he_val : ∀ i : Fin T.card,
        (e i).1.castSucc = p.perm^[i.1 + 1] (Fin.last n) := fun i => by
      dsimp [e, s, fiberToProd]
      exact orbitList_castSucc p.perm ⟨i.1, by omega⟩
    have hperm : (prodToFiber T s).1.perm = p.perm := by
      unfold prodToFiber
      dsimp only
      refine Equiv.ext fun y => ?_
      have hcoe : (succPerm T s.1 s.2.2) y = succFwd T e q y := rfl
      rw [hcoe]
      induction y using Fin.lastCases with
      | last =>
        rw [succFwd_last]
        by_cases hT : T.card = 0
        · rw [dif_pos hT]
          have hpos := minimalPeriod_perm_pos p.perm (Fin.last n)
          have h1 : Function.minimalPeriod p.perm (Fin.last n) = 1 := by omega
          have hper : Function.IsFixedPt p.perm (Fin.last n) :=
            Function.minimalPeriod_eq_one_iff_isFixedPt.mp h1
          exact hper.symm
        · rw [dif_neg hT]
          rw [he_val ⟨0, Nat.pos_of_ne_zero hT⟩]
          rfl
      | cast x =>
        rw [succFwd_castSucc]
        by_cases hx : x ∈ T
        · rw [dif_pos hx]
          set i := e.symm ⟨x, hx⟩
          have hxi : x.castSucc = p.perm^[i.1 + 1] (Fin.last n) := by
            have := congrArg (fun u : T => u.1.castSucc) (e.apply_symm_apply ⟨x, hx⟩)
            exact this.symm.trans (he_val i)
          by_cases hi : i.1 + 1 < T.card
          · rw [dif_pos hi, he_val ⟨i.1 + 1, hi⟩, hxi,
              ← Function.iterate_succ_apply' p.perm (i.1 + 1) (Fin.last n)]
          · rw [dif_neg hi, hxi,
              ← Function.iterate_succ_apply' p.perm (i.1 + 1) (Fin.last n)]
            have hℓ : i.1 + 2 = Function.minimalPeriod p.perm (Fin.last n) := by omega
            change Fin.last n = p.perm^[i.1 + 2] (Fin.last n)
            rw [hℓ]
            exact (Function.isPeriodicPt_minimalPeriod p.perm (Fin.last n)).symm
        · rw [dif_neg hx]
          change (q.perm ⟨x, hx⟩).1.castSucc = p.perm x.castSucc
          have hne : p.perm x.castSucc ≠ Fin.last n := by
            intro h
            by_cases hT : T.card = 0
            · have hpos := minimalPeriod_perm_pos p.perm (Fin.last n)
              have h1 : Function.minimalPeriod p.perm (Fin.last n) = 1 := by omega
              have hper : p.perm (Fin.last n) = Fin.last n :=
                Function.minimalPeriod_eq_one_iff_isFixedPt.mp h1
              exact Fin.castSucc_ne_last x (p.perm.injective (h.trans hper.symm))
            · set i0 : Fin T.card := ⟨T.card - 1, Nat.sub_lt (Nat.pos_of_ne_zero hT) Nat.one_pos⟩
              have hi0 : (e i0).1.castSucc = p.perm^[T.card] (Fin.last n) := by
                rw [he_val i0]
                have : i0.1 + 1 = T.card := by dsimp [i0]; omega
                rw [this]
              have hper : p.perm (e i0).1.castSucc = Fin.last n := by
                rw [hi0, ← Function.iterate_succ_apply' p.perm T.card (Fin.last n),
                  Nat.succ_eq_add_one]
                have hℓ : T.card + 1 = Function.minimalPeriod p.perm (Fin.last n) := by omega
                rw [hℓ]
                exact Function.isPeriodicPt_minimalPeriod p.perm (Fin.last n)
              have hxeq : x = (e i0).1 :=
                Fin.castSucc_inj.mp (p.perm.injective (h.trans hper.symm))
              exact hx (hxeq ▸ (e i0).2)
          unfold q s fiberToProd
          dsimp only
          exact Fin.castSucc_castPred (p.perm x.castSucc) hne
    refine ColoredPerm.ext hperm ?_
    ext y
    unfold prodToFiber
    dsimp only
    induction y using Fin.lastCases with
    | last =>
      rw [Fin.lastCases_last]
      rfl
    | cast x =>
      rw [Fin.lastCases_castSucc]
      by_cases hx : x ∈ T
      · rw [dif_pos hx]
        set i := e.symm ⟨x, hx⟩
        have hxi : x.castSucc = p.perm^[i.1 + 1] (Fin.last n) := by
          have := congrArg (fun u : T => u.1.castSucc) (e.apply_symm_apply ⟨x, hx⟩)
          exact this.symm.trans (he_val i)
        change s.2.1.1 = p.color x.castSucc
        have hc : s.2.1.1 = p.color (Fin.last n) := rfl
        rw [hc, hxi, perm_color_iterate]
      · rw [dif_neg hx]; rfl
  right_inv s := by
    rcases s with ⟨e, c, q⟩
    set fp := prodToFiber T (e, c, q)
    set s' := fiberToProd T fp
    have hper_last : Function.minimalPeriod fp.1.perm (Fin.last n) = T.card + 1 :=
      succPerm_period_last T e q
    have he_val : ∀ i : Fin T.card,
        (s'.1 i).1.castSucc = fp.1.perm^[i.1 + 1] (Fin.last n) := fun i => by
      dsimp [s', fiberToProd]
      exact orbitList_castSucc fp.1.perm ⟨i.1, by omega⟩
    have he_eq : s'.1 = e := by
      refine Equiv.ext fun i => Subtype.ext (Fin.castSucc_inj.mp ?_)
      rw [he_val i]
      change (succPerm T e q)^[i.1 + 1] (Fin.last n) = (e i).1.castSucc
      rw [succPerm_iter_orb T e q (i.1 + 1) (by omega), dif_neg (Nat.succ_ne_zero i.1)]
      rfl
    have hc_eq : s'.2.1 = c := Fin.ext (by
      have h1 : s'.2.1.1 = fp.1.color (Fin.last n) := rfl
      rw [h1]
      unfold fp prodToFiber
      dsimp only
      rw [Fin.lastCases_last])
    have hq_perm : s'.2.2.perm = q.perm := by
      refine Equiv.ext fun x => Subtype.ext (Fin.castSucc_inj.mp ?_)
      have hfp : fp.1.perm x.1.castSucc = (q.perm x).1.castSucc := by
        change succFwd T e q x.1.castSucc = (q.perm x).1.castSucc
        rw [succFwd_castSucc, dif_neg x.2]
      have hne : fp.1.perm x.1.castSucc ≠ Fin.last n := by
        rw [hfp]; exact Fin.castSucc_ne_last _
      have h1 : (s'.2.2.perm x).1.castSucc = fp.1.perm x.1.castSucc := by
        unfold s' fiberToProd
        dsimp only
        exact Fin.castSucc_castPred (fp.1.perm x.1.castSucc) hne
      exact h1.trans hfp
    have hq_col : s'.2.2.color = q.color := by
      ext x
      have h1 : s'.2.2.color x = fp.1.color x.1.castSucc := rfl
      rw [h1]
      unfold fp prodToFiber
      dsimp only
      rw [Fin.lastCases_castSucc, dif_neg x.2]
    exact Prod.ext he_eq (Prod.ext hc_eq (ColoredPerm.ext hq_perm hq_col))

theorem card_coloredPerm_fin (n : ℕ) : Fintype.card (ColoredPerm (Fin n)) = b n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero =>
      rw [b_zero]
      have h : Unique (ColoredPerm (Fin 0)) :=
        { default :=
            { perm := 1
              color := Fin.elim0
              color_inv := fun x => Fin.elim0 x
              color_lt := fun x => Fin.elim0 x }
          uniq := fun p => ColoredPerm.ext (Subsingleton.elim _ _) (funext fun x => Fin.elim0 x) }
      letI := h
      exact Fintype.card_unique
    | succ n =>
      rw [b_succ]
      have hpart : Fintype.card (ColoredPerm (Fin (n + 1))) =
          ∑ T : Finset (Fin n), Fintype.card {p : ColoredPerm (Fin (n + 1)) // orbitSubset p = T} := by
        rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := orbitSubset)
          (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
        refine Finset.sum_congr rfl fun T _ => ?_
        rw [Fintype.card_subtype]
      rw [hpart]
      have hterm : ∀ T : Finset (Fin n),
          Fintype.card {p : ColoredPerm (Fin (n + 1)) // orbitSubset p = T} =
            T.card.factorial * d (T.card + 1) * b (n - T.card) := by
        intro T
        rw [Fintype.card_congr (coloredPermFiberEquiv T), Fintype.card_prod, Fintype.card_prod]
        have he1 : Fintype.card (Fin T.card ≃ T) = T.card.factorial := by
          let eqT : T ≃ Fin T.card := Fintype.equivFinOfCardEq (Fintype.card_coe T)
          rw [Fintype.card_congr (Equiv.equivCongr (Equiv.refl (Fin T.card)) eqT),
            Fintype.card_perm, Fintype.card_fin]
        have he2 : Fintype.card (ColoredPerm {x : Fin n // x ∉ T}) = b (n - T.card) := by
          have hcard : Fintype.card {x : Fin n // x ∉ T} = n - T.card := by
            rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]
          rw [card_coloredPerm_congr (Fintype.equivFinOfCardEq hcard)]
          exact ih (n - T.card) (by omega)
        rw [he1, Fintype.card_fin, he2, mul_assoc]
      simp_rw [hterm]
      rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
          (g := fun T : Finset (Fin n) =>
            (⟨T.card, Nat.lt_succ_of_le (Finset.card_le_univ T |>.trans_eq (Fintype.card_fin n))⟩ :
              Fin (n + 1))) (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hsum : ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin n) =>
          (⟨T.card, Nat.lt_succ_of_le (Finset.card_le_univ T |>.trans_eq (Fintype.card_fin n))⟩ :
            Fin (n + 1)) = k), T.card.factorial * d (T.card + 1) * b (n - T.card) =
          (Finset.univ.filter (fun T : Finset (Fin n) => T.card = k.1)).card *
            (k.1.factorial * d (k.1 + 1) * b (n - k.1)) := by
        have hconst : ∀ T ∈ Finset.univ.filter (fun T : Finset (Fin n) =>
            (⟨T.card, Nat.lt_succ_of_le (Finset.card_le_univ T |>.trans_eq (Fintype.card_fin n))⟩ :
              Fin (n + 1)) = k),
            T.card.factorial * d (T.card + 1) * b (n - T.card) =
              k.1.factorial * d (k.1 + 1) * b (n - k.1) := by
          intro T hT
          rw [Finset.mem_filter] at hT
          have hTk : T.card = k.1 := congrArg Fin.val hT.2
          rw [hTk]
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
        congr 2
        ext T
        simp [Fin.ext_iff]
      rw [hsum]
      have hchoose : (Finset.univ.filter (fun T : Finset (Fin n) => T.card = k.1)).card = n.choose k.1 := by
        have heq : Finset.univ.filter (fun T : Finset (Fin n) => T.card = k.1) =
            Finset.powersetCard k.1 (Finset.univ : Finset (Fin n)) := by
          ext T; simp [Finset.mem_powersetCard]
        rw [heq, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
      rw [hchoose]
      ring

section GroupAction

private def shiftPerm (n q : ℕ) [NeZero q] (k : ZMod q) : Equiv.Perm (Fin n ⊕ ZMod q) where
  toFun := Sum.map id (· + k)
  invFun := Sum.map id (· - k)
  left_inv x := by cases x <;> simp
  right_inv x := by cases x <;> simp

@[simp] private lemma shiftPerm_inl (n q : ℕ) [NeZero q] (k : ZMod q) (i : Fin n) :
    shiftPerm n q k (Sum.inl i) = Sum.inl i := rfl

@[simp] private lemma shiftPerm_inr (n q : ℕ) [NeZero q] (k : ZMod q) (z : ZMod q) :
    shiftPerm n q k (Sum.inr z) = Sum.inr (z + k) := rfl

private lemma shiftPerm_zero (n q : ℕ) [NeZero q] : shiftPerm n q 0 = 1 := by
  ext x; cases x <;> simp

private lemma shiftPerm_vadd_perm (n q : ℕ) [NeZero q] (k₁ k₂ : ZMod q)
    (σ : Equiv.Perm (Fin n ⊕ ZMod q)) :
    (shiftPerm n q k₁).permCongr ((shiftPerm n q k₂).permCongr σ) =
      (shiftPerm n q (k₁ + k₂)).permCongr σ := by
  ext x
  simp only [Equiv.permCongr_apply]
  cases x <;> simp [shiftPerm, sub_eq_add_neg, add_assoc, add_comm, add_left_comm]

private def shiftVAdd (n q : ℕ) [NeZero q] :
    AddAction (ZMod q) (ColoredPerm (Fin n ⊕ ZMod q)) where
  vadd k p := ColoredPerm.congr (shiftPerm n q k) p
  zero_vadd p := by
    apply ColoredPerm.ext
    · ext x
      change (shiftPerm n q 0).permCongr p.perm x = p.perm x
      simp [shiftPerm_zero, Equiv.permCongr_apply]
    · ext x
      change p.color ((shiftPerm n q 0).symm x) = p.color x
      rw [shiftPerm_zero]
      rfl
  add_vadd k₁ k₂ p := by
    apply ColoredPerm.ext
    · exact (shiftPerm_vadd_perm n q k₁ k₂ p.perm).symm
    · ext x
      change p.color ((shiftPerm n q (k₁ + k₂)).symm x) =
        p.color ((shiftPerm n q k₂).symm ((shiftPerm n q k₁).symm x))
      cases x with
      | inl i => rfl
      | inr z =>
        change p.color (Sum.inr (z - (k₁ + k₂))) = p.color (Sum.inr (z - k₁ - k₂))
        rw [sub_sub]

private lemma shiftVAdd_perm {n q : ℕ} [NeZero q] (k : ZMod q)
    (p : ColoredPerm (Fin n ⊕ ZMod q)) :
    (letI := shiftVAdd n q; (k +ᵥ p).perm) = (shiftPerm n q k).permCongr p.perm := rfl

private lemma shiftVAdd_color {n q : ℕ} [NeZero q] (k : ZMod q)
    (p : ColoredPerm (Fin n ⊕ ZMod q)) (y : Fin n ⊕ ZMod q) :
    (letI := shiftVAdd n q; (k +ᵥ p).color y) = p.color ((shiftPerm n q k).symm y) := rfl

private lemma vadd_nsmul_eq {α G : Type*} [AddMonoid G] [AddAction G α]
    (m : ℕ) (k : G) (x : α) : (m • k) +ᵥ x = (fun y => k +ᵥ y)^[m] x := by
  induction m with
  | zero => simp
  | succ m ih => rw [succ_nsmul', add_vadd, Function.iterate_succ_apply', ih]

private lemma vadd_fix_of_nsmul {α G : Type*} [AddMonoid G] [AddAction G α]
    (m : ℕ) (k : G) (x : α) (hx : k +ᵥ x = x) : (m • k) +ᵥ x = x := by
  rw [vadd_nsmul_eq]
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', ih, hx]

def Fix₀ (q r : ℕ) [NeZero q] :=
  { p : ColoredPerm (ZMod q) //
    (∀ z, p.perm (z + r) = p.perm z + r) ∧ (∀ z, p.color (z + r) = p.color z) }

noncomputable instance (q r : ℕ) [NeZero q] : Fintype (Fix₀ q r) := by
  unfold Fix₀
  infer_instance

private lemma shift_r_ne_zero {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) :
    ((p ^ (e - 1) : ℕ) : ZMod (p ^ e)) ≠ 0 := by
  have hpos : 0 < p ^ (e - 1) := pow_pos hp.pos _
  have hlt : p ^ (e - 1) < p ^ e := by
    apply Nat.pow_lt_pow_right hp.one_lt
    omega
  intro h
  rw [ZMod.natCast_eq_zero_iff] at h
  have hle := Nat.le_of_dvd hpos h
  omega

private lemma minimalPeriod_sum_inr {n q : ℕ} [NeZero q]
    (σL : Equiv.Perm (Fin n)) (σR : Equiv.Perm (ZMod q)) (z : ZMod q) :
    Function.minimalPeriod (Equiv.Perm.sumCongr σL σR) (Sum.inr z) =
      Function.minimalPeriod σR z := by
  have hit : ∀ m : ℕ, (Equiv.Perm.sumCongr σL σR)^[m] (Sum.inr z) = Sum.inr (σR^[m] z) := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      rfl
  have hper : ∀ m : ℕ, Function.IsPeriodicPt (Equiv.Perm.sumCongr σL σR) m (Sum.inr z) ↔
      Function.IsPeriodicPt σR m z := by
    intro m
    simp [Function.IsPeriodicPt, Function.IsFixedPt, hit]
  simp only [Function.minimalPeriod_eq_sInf_n_pos_IsPeriodicPt, hper]

private lemma minimalPeriod_sum_inl {n q : ℕ} [NeZero q]
    (σL : Equiv.Perm (Fin n)) (σR : Equiv.Perm (ZMod q)) (i : Fin n) :
    Function.minimalPeriod (Equiv.Perm.sumCongr σL σR) (Sum.inl i) =
      Function.minimalPeriod σL i := by
  have hit : ∀ m : ℕ, (Equiv.Perm.sumCongr σL σR)^[m] (Sum.inl i) = Sum.inl (σL^[m] i) := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      rfl
  have hper : ∀ m : ℕ, Function.IsPeriodicPt (Equiv.Perm.sumCongr σL σR) m (Sum.inl i) ↔
      Function.IsPeriodicPt σL m i := by
    intro m
    simp [Function.IsPeriodicPt, Function.IsFixedPt, hit]
  simp only [Function.minimalPeriod_eq_sInf_n_pos_IsPeriodicPt, hper]

private lemma fixSplit_hcomm {n q r : ℕ} [NeZero q]
    (fp : { x : ColoredPerm (Fin n ⊕ ZMod q) //
      (letI := shiftVAdd n q; (r : ZMod q) +ᵥ x = x) }) (y : Fin n ⊕ ZMod q) :
    fp.1.perm (shiftPerm n q r y) = shiftPerm n q r (fp.1.perm y) := by
  have hperm := congrArg ColoredPerm.perm fp.2
  have hy := Equiv.Perm.congr_fun hperm (shiftPerm n q r y)
  rw [shiftVAdd_perm, Equiv.permCongr_apply] at hy
  change shiftPerm n q r (fp.1.perm ((shiftPerm n q r).symm (shiftPerm n q r y))) =
    fp.1.perm (shiftPerm n q r y) at hy
  rw [Equiv.symm_apply_apply] at hy
  exact hy.symm

private lemma fixSplit_hinl {n q r : ℕ} [NeZero q] (hr : (r : ZMod q) ≠ 0)
    (fp : { x : ColoredPerm (Fin n ⊕ ZMod q) //
      (letI := shiftVAdd n q; (r : ZMod q) +ᵥ x = x) }) (i : Fin n) :
    ∃ j : Fin n, fp.1.perm (Sum.inl i) = Sum.inl j := by
  cases h : fp.1.perm (Sum.inl i) with
  | inl j => exact ⟨j, rfl⟩
  | inr w =>
    have h1 := fixSplit_hcomm fp (Sum.inl i)
    rw [shiftPerm_inl, h, shiftPerm_inr] at h1
    exfalso
    have h2 : w = w + (r : ZMod q) := by simpa using h1
    exact hr (by linear_combination -h2)

private lemma fixSplit_hinl_symm {n q r : ℕ} [NeZero q] (hr : (r : ZMod q) ≠ 0)
    (fp : { x : ColoredPerm (Fin n ⊕ ZMod q) //
      (letI := shiftVAdd n q; (r : ZMod q) +ᵥ x = x) }) (i : Fin n) :
    ∃ j : Fin n, fp.1.perm.symm (Sum.inl i) = Sum.inl j := by
  cases h : fp.1.perm.symm (Sum.inl i) with
  | inl j => exact ⟨j, rfl⟩
  | inr w =>
    have hsymm : fp.1.perm.symm (shiftPerm n q r (Sum.inl i)) =
        shiftPerm n q r (fp.1.perm.symm (Sum.inl i)) := by
      apply fp.1.perm.injective
      rw [Equiv.apply_symm_apply, fixSplit_hcomm, Equiv.apply_symm_apply]
    rw [shiftPerm_inl, h, shiftPerm_inr] at hsymm
    exfalso
    have h2 : w = w + (r : ZMod q) := by simpa using hsymm
    exact hr (by linear_combination -h2)

private lemma fixSplit_hinr {n q r : ℕ} [NeZero q] (hr : (r : ZMod q) ≠ 0)
    (fp : { x : ColoredPerm (Fin n ⊕ ZMod q) //
      (letI := shiftVAdd n q; (r : ZMod q) +ᵥ x = x) }) (z : ZMod q) :
    ∃ w : ZMod q, fp.1.perm (Sum.inr z) = Sum.inr w := by
  cases h : fp.1.perm (Sum.inr z) with
  | inr w => exact ⟨w, rfl⟩
  | inl i =>
    exfalso
    obtain ⟨j, hj⟩ := fixSplit_hinl_symm hr fp i
    have h2 : Sum.inr z = fp.1.perm.symm (Sum.inl i) := by rw [← h, Equiv.symm_apply_apply]
    rw [hj] at h2
    cases h2

private lemma fixSplit_hinr_symm {n q r : ℕ} [NeZero q] (hr : (r : ZMod q) ≠ 0)
    (fp : { x : ColoredPerm (Fin n ⊕ ZMod q) //
      (letI := shiftVAdd n q; (r : ZMod q) +ᵥ x = x) }) (z : ZMod q) :
    ∃ w : ZMod q, fp.1.perm.symm (Sum.inr z) = Sum.inr w := by
  cases h : fp.1.perm.symm (Sum.inr z) with
  | inr w => exact ⟨w, rfl⟩
  | inl i =>
    exfalso
    obtain ⟨j, hj⟩ := fixSplit_hinl hr fp i
    have h2 : Sum.inr z = fp.1.perm (Sum.inl i) := by rw [← h, Equiv.apply_symm_apply]
    rw [hj] at h2
    cases h2

private noncomputable def fixSplitFwd {n q r : ℕ} [NeZero q] (hr : (r : ZMod q) ≠ 0)
    (fp : { x : ColoredPerm (Fin n ⊕ ZMod q) //
      (letI := shiftVAdd n q; (r : ZMod q) +ᵥ x = x) }) :
    ColoredPerm (Fin n) × Fix₀ q r :=
  letI := shiftVAdd n q
  let p := fp.1
  have hcol_inv : ∀ y, p.color (shiftPerm n q r y) = p.color y := by
    intro y
    have hc := congrFun (congrArg ColoredPerm.color fp.2) (shiftPerm n q r y)
    rw [shiftVAdd_color, Equiv.symm_apply_apply] at hc
    exact hc.symm
  let σL : Equiv.Perm (Fin n) :=
    { toFun := fun i => Classical.choose (fixSplit_hinl hr fp i)
      invFun := fun i => Classical.choose (fixSplit_hinl_symm hr fp i)
      left_inv := fun i => by
        apply Sum.inl.inj
        have h1 := Classical.choose_spec (fixSplit_hinl hr fp i)
        have h2 := Classical.choose_spec (fixSplit_hinl_symm hr fp (Classical.choose (fixSplit_hinl hr fp i)))
        rw [← h2, ← h1, Equiv.symm_apply_apply]
      right_inv := fun i => by
        apply Sum.inl.inj
        have h1 := Classical.choose_spec (fixSplit_hinl_symm hr fp i)
        have h2 := Classical.choose_spec (fixSplit_hinl hr fp (Classical.choose (fixSplit_hinl_symm hr fp i)))
        rw [← h2, ← h1, Equiv.apply_symm_apply] }
  let σR : Equiv.Perm (ZMod q) :=
    { toFun := fun z => Classical.choose (fixSplit_hinr hr fp z)
      invFun := fun z => Classical.choose (fixSplit_hinr_symm hr fp z)
      left_inv := fun z => by
        apply Sum.inr.inj
        have h1 := Classical.choose_spec (fixSplit_hinr hr fp z)
        have h2 := Classical.choose_spec (fixSplit_hinr_symm hr fp (Classical.choose (fixSplit_hinr hr fp z)))
        rw [← h2, ← h1, Equiv.symm_apply_apply]
      right_inv := fun z => by
        apply Sum.inr.inj
        have h1 := Classical.choose_spec (fixSplit_hinr_symm hr fp z)
        have h2 := Classical.choose_spec (fixSplit_hinr hr fp (Classical.choose (fixSplit_hinr_symm hr fp z)))
        rw [← h2, ← h1, Equiv.apply_symm_apply] }
  have hperm_eq : p.perm = Equiv.Perm.sumCongr σL σR := by
    ext x
    cases x with
    | inl i => exact Classical.choose_spec (fixSplit_hinl hr fp i)
    | inr z => exact Classical.choose_spec (fixSplit_hinr hr fp z)
  let pL : ColoredPerm (Fin n) :=
    { perm := σL
      color := fun i => p.color (Sum.inl i)
      color_inv := fun i => by
        have h1 : Sum.inl (σL i) = p.perm (Sum.inl i) :=
          (Classical.choose_spec (fixSplit_hinl hr fp i)).symm
        rw [h1, p.color_inv]
      color_lt := fun i => by
        have hlt := p.color_lt (Sum.inl i)
        rwa [hperm_eq, minimalPeriod_sum_inl] at hlt }
  let pR : ColoredPerm (ZMod q) :=
    { perm := σR
      color := fun z => p.color (Sum.inr z)
      color_inv := fun z => by
        have h1 : Sum.inr (σR z) = p.perm (Sum.inr z) :=
          (Classical.choose_spec (fixSplit_hinr hr fp z)).symm
        rw [h1, p.color_inv]
      color_lt := fun z => by
        have hlt := p.color_lt (Sum.inr z)
        rwa [hperm_eq, minimalPeriod_sum_inr] at hlt }
  have hpR_comm : ∀ z, pR.perm (z + r) = pR.perm z + r := fun z => by
    apply Sum.inr.inj
    have h1 : Sum.inr (σR (z + r)) = p.perm (Sum.inr (z + r)) :=
      (Classical.choose_spec (fixSplit_hinr hr fp (z + r))).symm
    have h2 : Sum.inr (σR z + r) = shiftPerm n q r (p.perm (Sum.inr z)) := by
      rw [show p.perm (Sum.inr z) = Sum.inr (σR z) from
        Classical.choose_spec (fixSplit_hinr hr fp z)]
      rfl
    rw [h1, h2]
    exact fixSplit_hcomm fp (Sum.inr z)
  have hpR_col : ∀ z, pR.color (z + r) = pR.color z := fun z => hcol_inv (Sum.inr z)
  (pL, ⟨pR, hpR_comm, hpR_col⟩)

private lemma fixSplitFwd_perm_inl {n q r : ℕ} [NeZero q] (hr : (r : ZMod q) ≠ 0)
    (fp : { x : ColoredPerm (Fin n ⊕ ZMod q) //
      (letI := shiftVAdd n q; (r : ZMod q) +ᵥ x = x) }) (i : Fin n) :
    Sum.inl ((fixSplitFwd hr fp).1.perm i) = fp.1.perm (Sum.inl i) :=
  (Classical.choose_spec (fixSplit_hinl hr fp i)).symm

private lemma fixSplitFwd_perm_inr {n q r : ℕ} [NeZero q] (hr : (r : ZMod q) ≠ 0)
    (fp : { x : ColoredPerm (Fin n ⊕ ZMod q) //
      (letI := shiftVAdd n q; (r : ZMod q) +ᵥ x = x) }) (z : ZMod q) :
    Sum.inr ((fixSplitFwd hr fp).2.1.perm z) = fp.1.perm (Sum.inr z) :=
  (Classical.choose_spec (fixSplit_hinr hr fp z)).symm

private noncomputable def fixSplitBwd {n q r : ℕ} [NeZero q]
    (s : ColoredPerm (Fin n) × Fix₀ q r) :
    { x : ColoredPerm (Fin n ⊕ ZMod q) //
      (letI := shiftVAdd n q; (r : ZMod q) +ᵥ x = x) } :=
  letI := shiftVAdd n q
  let pL := s.1
  let pR := s.2.1
  let hpR_comm := s.2.2.1
  let hpR_col := s.2.2.2
  let p : ColoredPerm (Fin n ⊕ ZMod q) :=
    { perm := Equiv.Perm.sumCongr pL.perm pR.perm
      color := Sum.elim pL.color pR.color
      color_inv := fun y => by
        cases y with
        | inl i => exact pL.color_inv i
        | inr z => exact pR.color_inv z
      color_lt := fun y => by
        cases y with
        | inl i => rw [minimalPeriod_sum_inl]; exact pL.color_lt i
        | inr z => rw [minimalPeriod_sum_inr]; exact pR.color_lt z }
  ⟨p, by
    apply ColoredPerm.ext
    · rw [shiftVAdd_perm]
      ext y
      rw [Equiv.permCongr_apply]
      cases y with
      | inl i => rfl
      | inr z =>
        change shiftPerm n q r (p.perm (Sum.inr (z - r))) = p.perm (Sum.inr z)
        simp only [p, Equiv.Perm.sumCongr_apply, Sum.map_inr, shiftPerm_inr]
        have hz := hpR_comm (z - r)
        rw [sub_add_cancel] at hz
        rw [hz]
    · ext y
      rw [shiftVAdd_color]
      cases y with
      | inl i => rfl
      | inr z =>
        change pR.color (z - r) = pR.color z
        have hz := hpR_col (z - r)
        rw [sub_add_cancel] at hz
        exact hz.symm⟩

private noncomputable def fixSplitEquiv (n q r : ℕ) [NeZero q] (hr : (r : ZMod q) ≠ 0) :
    { x : ColoredPerm (Fin n ⊕ ZMod q) //
      (letI := shiftVAdd n q; (r : ZMod q) +ᵥ x = x) } ≃
      ColoredPerm (Fin n) × Fix₀ q r where
  toFun := fixSplitFwd hr
  invFun := fixSplitBwd
  left_inv fp := by
    apply Subtype.ext
    apply ColoredPerm.ext
    · refine Equiv.ext fun y => ?_
      change (Equiv.Perm.sumCongr (fixSplitFwd hr fp).1.perm (fixSplitFwd hr fp).2.1.perm) y = fp.1.perm y
      cases y with
      | inl i => exact fixSplitFwd_perm_inl hr fp i
      | inr z => exact fixSplitFwd_perm_inr hr fp z
    · ext y
      cases y <;> rfl
  right_inv s := by
    rcases s with ⟨pL, pR⟩
    refine Prod.ext (ColoredPerm.ext ?_ ?_) (Subtype.ext (ColoredPerm.ext ?_ ?_))
    · refine Equiv.ext fun i => Sum.inl.inj (β := ZMod q) ?_
      rw [fixSplitFwd_perm_inl]
      rfl
    · ext i; rfl
    · refine Equiv.ext fun z => Sum.inr.inj (α := Fin n) ?_
      rw [fixSplitFwd_perm_inr]
      rfl
    · ext z; rfl

theorem b_add_prime_pow_modEq (n p e : ℕ) [hpFact : Fact p.Prime] (he : 1 ≤ e) :
    b (n + p ^ e) ≡ b n * Fintype.card (Fix₀ (p ^ e) (p ^ (e - 1))) [MOD p ^ e] := by
  classical
  have hp : p.Prime := hpFact.out
  set q := p ^ e
  set r := p ^ (e - 1)
  have hcard_dom : Fintype.card (Fin n ⊕ ZMod q) = n + q := by
    rw [Fintype.card_sum, Fintype.card_fin, ZMod.card]
  have hb_lhs : b (n + q) = Fintype.card (ColoredPerm (Fin n ⊕ ZMod q)) := by
    rw [← card_coloredPerm_fin (n + q), card_coloredPerm_congr (Fintype.equivFinOfCardEq hcard_dom)]
  rw [hb_lhs]
  letI : AddAction (ZMod q) (ColoredPerm (Fin n ⊕ ZMod q)) := shiftVAdd n q
  let Fix := { x : ColoredPerm (Fin n ⊕ ZMod q) // (r : ZMod q) +ᵥ x = x }
  let NonFix := { x : ColoredPerm (Fin n ⊕ ZMod q) // (r : ZMod q) +ᵥ x ≠ x }
  have hsplit : Fintype.card (ColoredPerm (Fin n ⊕ ZMod q)) =
      Fintype.card Fix + Fintype.card NonFix := by
    rw [Fintype.card_subtype, Fintype.card_subtype]
    exact (Finset.card_filter_add_card_filter_not _).symm
  have hr_ne : (r : ZMod q) ≠ 0 := shift_r_ne_zero hp he
  have hfix_card : Fintype.card Fix = b n * Fintype.card (Fix₀ q r) := by
    rw [Fintype.card_congr (fixSplitEquiv n q r hr_ne), Fintype.card_prod, card_coloredPerm_fin]
  have hdvd : q ∣ Fintype.card NonFix := by
    letI : AddAction (ZMod q) NonFix :=
      { vadd := fun k x => ⟨k +ᵥ x.1, by
          intro h
          apply x.2
          have h1 : k +ᵥ ((r : ZMod q) +ᵥ x.1) = k +ᵥ x.1 := by
            rw [← add_vadd, add_comm, add_vadd, h]
          have h2 : (-k) +ᵥ (k +ᵥ ((r : ZMod q) +ᵥ x.1)) = (-k) +ᵥ (k +ᵥ x.1) :=
            congrArg ((-k) +ᵥ ·) h1
          simpa [← add_vadd] using h2⟩
        zero_vadd := fun x => Subtype.ext (zero_vadd _ _)
        add_vadd := fun k₁ k₂ x => Subtype.ext (add_vadd _ _ _) }
    have hstab : ∀ x : NonFix, AddAction.stabilizer (ZMod q) x = ⊥ := by
      intro x
      rw [eq_bot_iff]
      intro k hk
      rw [AddAction.mem_stabilizer_iff] at hk
      by_contra hk0
      have hk_val_pos : 0 < k.val := Nat.pos_of_ne_zero (fun h => hk0 (ZMod.val_injective q (by simpa using h)))
      have hk_val_lt : k.val < p ^ e := ZMod.val_lt k
      have hk_ndvd : ¬ p ^ e ∣ k.val := Nat.not_dvd_of_pos_of_lt hk_val_pos hk_val_lt
      let v := k.val.factorization p
      have hv_lt : v < e := by
        by_contra hge
        have hle : e ≤ v := Nat.le_of_not_lt hge
        have hdvd_v : p ^ v ∣ k.val := Nat.ordProj_dvd k.val p
        exact hk_ndvd (dvd_trans (Nat.pow_dvd_pow p hle) hdvd_v)
      let u := k.val / p ^ v
      have hu_ndvd : ¬ p ∣ u := Nat.not_dvd_ordCompl hp hk_val_pos.ne'
      have hu_cop : Nat.Coprime u p := hp.coprime_iff_not_dvd.mpr hu_ndvd |>.symm
      have hu_cop_q : Nat.Coprime u q := hu_cop.pow_right e
      let u_inv : ZMod q := (ZMod.unitOfCoprime u hu_cop_q)⁻¹
      have hu_mul : (u : ZMod q) * u_inv = 1 := by
        change (ZMod.unitOfCoprime u hu_cop_q : ZMod q) * (ZMod.unitOfCoprime u hu_cop_q)⁻¹ = 1
        simp
      let m : ℕ := p ^ (e - 1 - v) * u_inv.val
      have hm_mul : m • k = (r : ZMod q) := by
        rw [nsmul_eq_mul]
        have hk_eq : k = (p ^ v : ZMod q) * (u : ZMod q) := by
          have hnat : k.val = p ^ v * u := (Nat.mul_div_cancel' (Nat.ordProj_dvd k.val p)).symm
          calc k = (k.val : ZMod q) := (ZMod.natCast_zmod_val k).symm
            _ = ((p ^ v * u : ℕ) : ZMod q) := by rw [hnat]
            _ = (p ^ v : ZMod q) * (u : ZMod q) := by push_cast; rfl
        have hu_inv_cast : (u_inv.val : ZMod q) = u_inv := ZMod.natCast_zmod_val u_inv
        calc (m : ZMod q) * k
            = (p ^ (e - 1 - v) : ZMod q) * (u_inv.val : ZMod q) * ((p ^ v : ZMod q) * (u : ZMod q)) := by
                dsimp [m]; rw [hk_eq]; push_cast; ring
          _ = (p ^ (e - 1 - v) : ZMod q) * (p ^ v : ZMod q) * ((u : ZMod q) * u_inv) := by
                rw [hu_inv_cast]; ring
          _ = ((p ^ (e - 1 - v + v) : ℕ) : ZMod q) * 1 := by
                rw [hu_mul, pow_add]; push_cast; rfl
          _ = (r : ZMod q) := by
                rw [Nat.sub_add_cancel (by omega), mul_one]
      have hfix_r : (r : ZMod q) +ᵥ x = x := by
        rw [← hm_mul]
        exact vadd_fix_of_nsmul m k x hk
      exact x.2 (congrArg Subtype.val hfix_r)
    have horbit_card : ∀ x : NonFix, Fintype.card (AddAction.orbit (ZMod q) x) = q := by
      intro x
      have h := AddAction.card_orbit_mul_card_stabilizer_eq_card_addGroup (G := ZMod q) x
      have h1 : Fintype.card (AddAction.stabilizer (ZMod q) x) = 1 :=
        Fintype.card_eq_one_iff.mpr ⟨0, fun ⟨k, hk⟩ => Subtype.ext (by
          have hs := hstab x
          rw [eq_bot_iff] at hs
          exact hs hk)⟩
      rw [h1, mul_one, ZMod.card] at h
      exact h
    have hq_eq : Fintype.card NonFix =
        ∑ c : AddAction.orbitRel.Quotient (ZMod q) NonFix,
          Fintype.card { x : NonFix // Quotient.mk (AddAction.orbitRel (ZMod q) NonFix) x = c } := by
      rw [← Fintype.card_sigma]
      refine Fintype.card_congr ?_
      exact
        { toFun := fun x => ⟨Quotient.mk _ x, ⟨x, rfl⟩⟩
          invFun := fun ⟨_, ⟨x, _⟩⟩ => x
          left_inv := fun _ => rfl
          right_inv := fun ⟨_, ⟨_, hx⟩⟩ => by subst hx; rfl }
    have hconst : ∀ c : AddAction.orbitRel.Quotient (ZMod q) NonFix,
        Fintype.card { x : NonFix // Quotient.mk (AddAction.orbitRel (ZMod q) NonFix) x = c } = q := by
      intro c
      induction c using Quotient.inductionOn with
      | h x₀ =>
        have heq : { x : NonFix // Quotient.mk (AddAction.orbitRel (ZMod q) NonFix) x =
            Quotient.mk (AddAction.orbitRel (ZMod q) NonFix) x₀ } ≃
              AddAction.orbit (ZMod q) x₀ :=
          { toFun := fun ⟨x, hx⟩ => ⟨x, (Quotient.eq (r := AddAction.orbitRel (ZMod q) NonFix)).mp hx⟩
            invFun := fun ⟨x, hx⟩ => ⟨x, (Quotient.eq (r := AddAction.orbitRel (ZMod q) NonFix)).mpr hx⟩
            left_inv := fun ⟨_, _⟩ => rfl
            right_inv := fun ⟨_, _⟩ => rfl }
        rw [Fintype.card_congr heq, horbit_card x₀]
    rw [hq_eq]
    simp_rw [hconst, Finset.sum_const, smul_eq_mul]
    exact dvd_mul_left q _
  rw [hsplit, hfix_card]
  obtain ⟨t, ht⟩ := hdvd
  rw [ht]
  change (b n * Fintype.card (Fix₀ q r) + q * t) % q = (b n * Fintype.card (Fix₀ q r)) % q
  simp

end GroupAction

section OrbitEval

noncomputable def permOrbit {α : Type*} [Fintype α] [DecidableEq α]
    (π : Equiv.Perm α) (x : α) : Finset α :=
  Finset.univ.image (fun k : Fin (Function.minimalPeriod π x) => π^[k.1] x)

lemma mem_permOrbit_self {α : Type*} [Fintype α] [DecidableEq α]
    (π : Equiv.Perm α) (x : α) : x ∈ permOrbit π x := by
  rw [permOrbit, Finset.mem_image]
  have hpos := minimalPeriod_perm_pos π x
  exact ⟨⟨0, hpos⟩, Finset.mem_univ _, rfl⟩

lemma mem_permOrbit_iff {α : Type*} [Fintype α] [DecidableEq α]
    (π : Equiv.Perm α) (x y : α) : y ∈ permOrbit π x ↔ ∃ m : ℕ, π^[m] x = y := by
  rw [permOrbit, Finset.mem_image]
  constructor
  · rintro ⟨k, _, hk⟩
    exact ⟨k.1, hk⟩
  · rintro ⟨m, hm⟩
    have hpos := minimalPeriod_perm_pos π x
    refine ⟨⟨m % Function.minimalPeriod π x, Nat.mod_lt m hpos⟩, Finset.mem_univ _, ?_⟩
    rw [← perm_iterate_mod_minimalPeriod, hm]

lemma card_permOrbit {α : Type*} [Fintype α] [DecidableEq α]
    (π : Equiv.Perm α) (x : α) : (permOrbit π x).card = Function.minimalPeriod π x := by
  rw [permOrbit, Finset.card_image_of_injective]
  · simp
  · intro i j hij
    exact Fin.ext (perm_iterate_inj π x i.2 j.2 hij)

lemma permOrbit_apply {α : Type*} [Fintype α] [DecidableEq α]
    (π : Equiv.Perm α) (x : α) : permOrbit π (π x) = permOrbit π x := by
  ext y
  rw [mem_permOrbit_iff, mem_permOrbit_iff]
  constructor
  · rintro ⟨m, hm⟩
    exact ⟨m + 1, by rw [Function.iterate_succ_apply, hm]⟩
  · rintro ⟨m, hm⟩
    cases m with
    | zero =>
      have hpos := minimalPeriod_perm_pos π x
      refine ⟨Function.minimalPeriod π x - 1, ?_⟩
      rw [← Function.iterate_succ_apply, Nat.succ_eq_add_one, Nat.sub_add_cancel hpos]
      exact (Function.isPeriodicPt_minimalPeriod π x).trans hm
    | succ m =>
      exact ⟨m, by rw [← Function.iterate_succ_apply]; exact hm⟩

lemma permOrbit_eq_of_mem {α : Type*} [Fintype α] [DecidableEq α]
    (π : Equiv.Perm α) {x y : α} (hy : y ∈ permOrbit π x) : permOrbit π y = permOrbit π x := by
  rw [mem_permOrbit_iff] at hy
  obtain ⟨m, hm⟩ := hy
  subst hm
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', permOrbit_apply, ih]

lemma permOrbit_nonempty {α : Type*} [Fintype α] [DecidableEq α]
    (π : Equiv.Perm α) (x : α) : (permOrbit π x).Nonempty :=
  ⟨x, mem_permOrbit_self π x⟩

noncomputable def permOrbits {α : Type*} [Fintype α] [DecidableEq α]
    (π : Equiv.Perm α) : Finset (Finset α) :=
  Finset.univ.image (permOrbit π)

lemma permOrbit_mem_permOrbits {α : Type*} [Fintype α] [DecidableEq α]
    (π : Equiv.Perm α) (x : α) : permOrbit π x ∈ permOrbits π :=
  Finset.mem_image_of_mem _ (Finset.mem_univ x)

lemma permOrbits_nonempty {α : Type*} [Fintype α] [DecidableEq α]
    {π : Equiv.Perm α} {O : Finset α} (hO : O ∈ permOrbits π) : O.Nonempty := by
  rw [permOrbits, Finset.mem_image] at hO
  obtain ⟨x, _, rfl⟩ := hO
  exact permOrbit_nonempty π x

lemma permOrbits_pairwiseDisjoint {α : Type*} [Fintype α] [DecidableEq α]
    (π : Equiv.Perm α) : (permOrbits π : Set (Finset α)).PairwiseDisjoint id := by
  intro O₁ hO₁ O₂ hO₂ hne
  rw [Finset.mem_coe, permOrbits, Finset.mem_image] at hO₁ hO₂
  obtain ⟨x₁, _, rfl⟩ := hO₁
  obtain ⟨x₂, _, rfl⟩ := hO₂
  rw [Function.onFun, Finset.disjoint_left]
  intro z hz₁ hz₂
  apply hne
  rw [← permOrbit_eq_of_mem π hz₁, ← permOrbit_eq_of_mem π hz₂]

lemma permOrbits_biUnion {α : Type*} [Fintype α] [DecidableEq α]
    (π : Equiv.Perm α) : (permOrbits π).biUnion id = Finset.univ := by
  ext x
  simp only [Finset.mem_biUnion, id_eq, Finset.mem_univ, iff_true]
  exact ⟨permOrbit π x, permOrbit_mem_permOrbits π x, mem_permOrbit_self π x⟩

lemma sum_card_permOrbits {α : Type*} [Fintype α] [DecidableEq α]
    (π : Equiv.Perm α) : ∑ O ∈ permOrbits π, O.card = Fintype.card α := by
  rw [← Finset.card_univ, ← permOrbits_biUnion π, Finset.card_biUnion (permOrbits_pairwiseDisjoint π)]
  rfl

private lemma zmod_add_mul_mod_eq {p r : ℕ} (hp : 0 < p) (hr : 0 < r) (j : ZMod p) :
    ((r * (j + 1).val : ℕ) : ZMod (r * p)) = ((r * (j.val + 1) : ℕ) : ZMod (r * p)) := by
  haveI : NeZero p := ⟨hp.ne'⟩
  have hj : (j + 1).val = (j.val + 1) % p := by
    rw [ZMod.val_add, ZMod.val_one_eq_one_mod]
    simp [Nat.add_mod_mod]
  rw [hj]
  have hdvd : r * p ∣ r * (j.val + 1) - r * ((j.val + 1) % p) := by
    rw [← Nat.mul_sub_left_distrib]
    exact Nat.mul_dvd_mul_left r ⟨(j.val + 1) / p, by
      have hda := Nat.div_add_mod (j.val + 1) p
      rw [Nat.sub_eq_iff_eq_add (Nat.mod_le _ _)]
      linarith⟩
  have hle : r * ((j.val + 1) % p) ≤ r * (j.val + 1) := Nat.mul_le_mul_left r (Nat.mod_le _ _)
  rw [ZMod.natCast_eq_natCast_iff, Nat.modEq_iff_dvd' hle]
  exact_mod_cast hdvd

private def zmodEquivFinProd (p e : ℕ) [hp : Fact p.Prime] (he : 1 ≤ e) :
    ZMod (p ^ e) ≃ Fin (p ^ (e - 1)) × ZMod p :=
  let r := p ^ (e - 1)
  have hp_pos : 0 < p := hp.out.pos
  have hr_pos : 0 < r := pow_pos hp_pos _
  have hq_eq : p ^ e = r * p := by
    conv_lhs => rw [show e = e - 1 + 1 from (Nat.sub_add_cancel he).symm, pow_succ]
  { toFun := fun z => (⟨z.val % r, Nat.mod_lt _ hr_pos⟩, ((z.val / r : ℕ) : ZMod p))
    invFun := fun (i, j) => ((i.1 + r * j.val : ℕ) : ZMod (p ^ e))
    left_inv := fun z => by
      dsimp only
      have hz : z.val < r * p := hq_eq ▸ ZMod.val_lt z
      have hdiv_lt : z.val / r < p := Nat.div_lt_of_lt_mul hz
      have hval : ((z.val / r : ℕ) : ZMod p).val = z.val / r := ZMod.val_cast_of_lt hdiv_lt
      rw [hval, Nat.mod_add_div, ZMod.natCast_zmod_val]
    right_inv := fun (i, j) => by
      dsimp only
      have hj_lt : j.val < p := ZMod.val_lt j
      have hlt : i.1 + r * j.val < p ^ e := by
        rw [hq_eq]
        have h1 : r * j.val + r ≤ r * p := by
          rw [← Nat.mul_succ]
          exact Nat.mul_le_mul_left r hj_lt
        omega
      have hval : ((i.1 + r * j.val : ℕ) : ZMod (p ^ e)).val = i.1 + r * j.val :=
        ZMod.val_cast_of_lt hlt
      rw [hval]
      refine Prod.ext ?_ ?_
      · apply Fin.ext
        dsimp only
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i.2]
      · rw [Nat.add_mul_div_left _ _ hr_pos, Nat.div_eq_of_lt i.2, zero_add, ZMod.natCast_zmod_val] }

private lemma zmodEquivFinProd_add_r (p e : ℕ) [hp : Fact p.Prime] (he : 1 ≤ e)
    (i : Fin (p ^ (e - 1))) (j : ZMod p) :
    (zmodEquivFinProd p e he).symm (i, j + 1) =
      (zmodEquivFinProd p e he).symm (i, j) + (p ^ (e - 1) : ℕ) := by
  have hp_pos : 0 < p := hp.out.pos
  have hr_pos : 0 < p ^ (e - 1) := pow_pos hp_pos _
  have hq_eq : p ^ e = p ^ (e - 1) * p := by
    conv_lhs => rw [show e = e - 1 + 1 from (Nat.sub_add_cancel he).symm, pow_succ]
  change ((i.1 + p ^ (e - 1) * (j + 1).val : ℕ) : ZMod (p ^ e)) =
    ((i.1 + p ^ (e - 1) * j.val : ℕ) : ZMod (p ^ e)) + ((p ^ (e - 1) : ℕ) : ZMod (p ^ e))
  have hmod := zmod_add_mul_mod_eq hp_pos hr_pos j
  rw [← hq_eq] at hmod
  have h1 : ((p ^ (e - 1) * (j + 1).val : ℕ) : ZMod (p ^ e)) =
      ((p ^ (e - 1) * (j.val + 1) : ℕ) : ZMod (p ^ e)) := hmod
  push_cast at h1 ⊢
  linear_combination h1

def FixProd (p r : ℕ) [Fact p.Prime] :=
  { cp : ColoredPerm (Fin r × ZMod p) //
    (∀ i j, cp.perm (i, j + 1) = ((cp.perm (i, j)).1, (cp.perm (i, j)).2 + 1)) ∧
    (∀ i j, cp.color (i, j + 1) = cp.color (i, j)) }

noncomputable instance (p r : ℕ) [Fact p.Prime] : Fintype (FixProd p r) := by
  unfold FixProd
  infer_instance

private noncomputable def fix₀EquivFixProd (p e : ℕ) [hp : Fact p.Prime] (he : 1 ≤ e) :
    Fix₀ (p ^ e) (p ^ (e - 1)) ≃ FixProd p (p ^ (e - 1)) :=
  let eqv := zmodEquivFinProd p e he
  { toFun := fun ⟨cp, hperm, hcol⟩ =>
      ⟨ColoredPerm.congr eqv cp,
        ⟨fun i j => by
          change (eqv (cp.perm (eqv.symm (i, j + 1)))) =
            ((eqv (cp.perm (eqv.symm (i, j)))).1, (eqv (cp.perm (eqv.symm (i, j)))).2 + 1)
          rw [zmodEquivFinProd_add_r p e he i j, hperm]
          have hadd : ∀ z : ZMod (p ^ e),
              eqv (z + (p ^ (e - 1) : ℕ)) = ((eqv z).1, (eqv z).2 + 1) := fun z => by
            apply eqv.symm.injective
            rw [eqv.symm_apply_apply, zmodEquivFinProd_add_r p e he, eqv.symm_apply_apply]
          exact hadd _,
        fun i j => by
          change cp.color (eqv.symm (i, j + 1)) = cp.color (eqv.symm (i, j))
          rw [zmodEquivFinProd_add_r p e he i j, hcol]⟩⟩
    invFun := fun ⟨cp, hperm, hcol⟩ =>
      ⟨ColoredPerm.congr eqv.symm cp,
        ⟨fun z => by
          change eqv.symm (cp.perm (eqv (z + (p ^ (e - 1) : ℕ)))) =
            eqv.symm (cp.perm (eqv z)) + (p ^ (e - 1) : ℕ)
          have hadd : ∀ z : ZMod (p ^ e),
              eqv (z + (p ^ (e - 1) : ℕ)) = ((eqv z).1, (eqv z).2 + 1) := fun z => by
            apply eqv.symm.injective
            rw [eqv.symm_apply_apply, zmodEquivFinProd_add_r p e he, eqv.symm_apply_apply]
          rw [hadd z]
          change eqv.symm (cp.perm ((eqv z).1, (eqv z).2 + 1)) = _
          rw [hperm]
          exact zmodEquivFinProd_add_r p e he _ _,
        fun z => by
          change cp.color (eqv (z + (p ^ (e - 1) : ℕ))) = cp.color (eqv z)
          have hadd : ∀ z : ZMod (p ^ e),
              eqv (z + (p ^ (e - 1) : ℕ)) = ((eqv z).1, (eqv z).2 + 1) := fun z => by
            apply eqv.symm.injective
            rw [eqv.symm_apply_apply, zmodEquivFinProd_add_r p e he, eqv.symm_apply_apply]
          rw [hadd z]
          exact hcol _ _⟩⟩
    left_inv := fun ⟨cp, _, _⟩ => Subtype.ext ((ColoredPerm.congr eqv).left_inv cp)
    right_inv := fun ⟨cp, _, _⟩ => Subtype.ext ((ColoredPerm.congr eqv).right_inv cp) }

private def pairPerm {r p : ℕ} (π : Equiv.Perm (Fin r)) (t : Fin r → ZMod p) :
    Equiv.Perm (Fin r × ZMod p) where
  toFun := fun (i, j) => (π i, j + t i)
  invFun := fun (i, j) => (π.symm i, j - t (π.symm i))
  left_inv := fun (i, j) => by simp
  right_inv := fun (i, j) => by simp

private lemma pairPerm_iterate {r p : ℕ} (π : Equiv.Perm (Fin r)) (t : Fin r → ZMod p)
    (m : ℕ) (i : Fin r) (j : ZMod p) :
    (pairPerm π t)^[m] (i, j) = (π^[m] i, j + ∑ k ∈ Finset.range m, t (π^[k] i)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, Finset.sum_range_succ]
    change (π (π^[m] i), j + ∑ k ∈ Finset.range m, t (π^[k] i) + t (π^[m] i)) = _
    rw [← Function.iterate_succ_apply' π m i, add_assoc]

private lemma sum_range_minimalPeriod_eq_permOrbit {r p : ℕ} (π : Equiv.Perm (Fin r))
    (t : Fin r → ZMod p) (i : Fin r) :
    ∑ k ∈ Finset.range (Function.minimalPeriod π i), t (π^[k] i) =
      ∑ x ∈ permOrbit π i, t x := by
  rw [← Fin.sum_univ_eq_sum_range, permOrbit, Finset.sum_image]
  intro a _ b _ hab
  exact Fin.ext (perm_iterate_inj π i a.2 b.2 hab)

private lemma minimalPeriod_pairPerm {r p : ℕ} [hp : Fact p.Prime]
    (π : Equiv.Perm (Fin r)) (t : Fin r → ZMod p) (i : Fin r) (j : ZMod p) :
    Function.minimalPeriod (pairPerm π t) (i, j) =
      if ∑ x ∈ permOrbit π i, t x = 0 then (permOrbit π i).card else p * (permOrbit π i).card := by
  set ℓ := Function.minimalPeriod π i
  set S := ∑ x ∈ permOrbit π i, t x
  have hp_pos : 0 < p := hp.out.pos
  have hℓ_pos : 0 < ℓ := minimalPeriod_perm_pos π i
  have hℓ_card : (permOrbit π i).card = ℓ := card_permOrbit π i
  rw [hℓ_card]
  have hπ_pow : ∀ u : ℕ, π^[u * ℓ] i = i := fun u => by
    induction u with
    | zero => simp
    | succ u ih =>
      rw [Nat.succ_mul, Nat.add_comm, Function.iterate_add_apply, ih]
      exact Function.isPeriodicPt_minimalPeriod π i
  have hper_mul : ∀ u : ℕ,
      (pairPerm π t)^[u * ℓ] (i, j) = (i, j + (u : ZMod p) * S) := by
    intro u
    rw [pairPerm_iterate]
    have hsum : ∑ k ∈ Finset.range (u * ℓ), t (π^[k] i) = (u : ZMod p) * S := by
      induction u with
      | zero => simp
      | succ u ih =>
        rw [Nat.succ_mul, Finset.sum_range_add, ih]
        have hshift : ∑ k ∈ Finset.range ℓ, t (π^[u * ℓ + k] i) = S := by
          have h1 : ∀ k : ℕ, π^[u * ℓ + k] i = π^[k] i := fun k => by
            rw [Nat.add_comm, Function.iterate_add_apply, hπ_pow u]
          simp_rw [h1]
          exact sum_range_minimalPeriod_eq_permOrbit π t i
        rw [hshift]
        push_cast
        ring
    rw [hπ_pow u, hsum]
  have hper_iff : ∀ m : ℕ, Function.IsPeriodicPt (pairPerm π t) m (i, j) ↔
      (if S = 0 then ℓ else p * ℓ) ∣ m := by
    intro m
    constructor
    · intro hm
      rw [Function.IsPeriodicPt, Function.IsFixedPt, pairPerm_iterate] at hm
      have hπm : Function.IsPeriodicPt π m i := congrArg Prod.fst hm
      obtain ⟨u, rfl⟩ := hπm.minimalPeriod_dvd
      have hm' : (pairPerm π t)^[u * ℓ] (i, j) = (i, j) := by
        rw [pairPerm_iterate, mul_comm]
        exact hm
      rw [hper_mul] at hm'
      have hj : j + (u : ZMod p) * S = j := congrArg Prod.snd hm'
      have huS : (u : ZMod p) * S = 0 := by linear_combination hj
      split_ifs with hS0
      · exact dvd_mul_right ℓ u
      · have hu0 : (u : ZMod p) = 0 := (mul_eq_zero.mp huS).resolve_right hS0
        rw [ZMod.natCast_eq_zero_iff] at hu0
        rw [mul_comm ℓ u]
        exact mul_dvd_mul_right hu0 ℓ
    · intro hdvd
      rw [Function.IsPeriodicPt, Function.IsFixedPt]
      split_ifs at hdvd with hS0
      · obtain ⟨u, rfl⟩ := hdvd
        rw [mul_comm, hper_mul, hS0, mul_zero, add_zero]
      · obtain ⟨u, rfl⟩ := hdvd
        rw [show p * ℓ * u = (p * u) * ℓ from by ring, hper_mul]
        push_cast
        simp
  apply Nat.dvd_antisymm
  · exact ((hper_iff _).mpr dvd_rfl).minimalPeriod_dvd
  · exact (hper_iff _).mp (Function.isPeriodicPt_minimalPeriod _ _)

private lemma fixProd_perm_eq {p r : ℕ} [hp : Fact p.Prime] (cp : FixProd p r) :
    ∃ (π : Equiv.Perm (Fin r)) (t : Fin r → ZMod p), cp.1.perm = pairPerm π t := by
  have hp_pos : 0 < p := hp.out.pos
  haveI : NeZero p := ⟨hp_pos.ne'⟩
  have hperm := cp.2.1
  have hadd : ∀ (i : Fin r) (j : ZMod p),
      cp.1.perm (i, j) = ((cp.1.perm (i, 0)).1, j + (cp.1.perm (i, 0)).2) := by
    intro i j
    have hind : ∀ k : ℕ, cp.1.perm (i, (k : ZMod p)) =
        ((cp.1.perm (i, 0)).1, (k : ZMod p) + (cp.1.perm (i, 0)).2) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        push_cast
        rw [hperm, ih]
        ext <;> simp [add_assoc, add_comm, add_left_comm]
    simpa [ZMod.natCast_zmod_val] using hind j.val
  have hsymm_perm : ∀ i j, cp.1.perm.symm (i, j + 1) =
      ((cp.1.perm.symm (i, j)).1, (cp.1.perm.symm (i, j)).2 + 1) := by
    intro i j
    apply cp.1.perm.injective
    rw [Equiv.apply_symm_apply]
    have := hperm (cp.1.perm.symm (i, j)).1 (cp.1.perm.symm (i, j)).2
    rw [Prod.mk.eta, Equiv.apply_symm_apply] at this
    exact this.symm
  have hsymm_add : ∀ (i : Fin r) (j : ZMod p),
      cp.1.perm.symm (i, j) = ((cp.1.perm.symm (i, 0)).1, j + (cp.1.perm.symm (i, 0)).2) := by
    intro i j
    have hind : ∀ k : ℕ, cp.1.perm.symm (i, (k : ZMod p)) =
        ((cp.1.perm.symm (i, 0)).1, (k : ZMod p) + (cp.1.perm.symm (i, 0)).2) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        push_cast
        rw [hsymm_perm, ih]
        ext <;> simp [add_assoc, add_comm, add_left_comm]
    simpa [ZMod.natCast_zmod_val] using hind j.val
  let π : Equiv.Perm (Fin r) :=
    { toFun := fun i => (cp.1.perm (i, 0)).1
      invFun := fun i => (cp.1.perm.symm (i, 0)).1
      left_inv := fun i => by
        have h1 := hsymm_add (cp.1.perm (i, 0)).1 (cp.1.perm (i, 0)).2
        rw [Prod.mk.eta, Equiv.symm_apply_apply] at h1
        exact (congrArg Prod.fst h1).symm
      right_inv := fun i => by
        have h1 := hadd (cp.1.perm.symm (i, 0)).1 (cp.1.perm.symm (i, 0)).2
        rw [Prod.mk.eta, Equiv.apply_symm_apply] at h1
        exact (congrArg Prod.fst h1).symm }
  refine ⟨π, fun i => (cp.1.perm (i, 0)).2, ?_⟩
  refine Equiv.ext fun x => Prod.ext ?_ ?_
  · exact congrArg Prod.fst (hadd x.1 x.2)
  · exact congrArg Prod.snd (hadd x.1 x.2)

private lemma fixProd_color_eq {p r : ℕ} [hp : Fact p.Prime] (cp : FixProd p r)
    (i : Fin r) (j : ZMod p) : cp.1.color (i, j) = cp.1.color (i, 0) := by
  haveI : NeZero p := ⟨hp.out.pos.ne'⟩
  have hind : ∀ k : ℕ, cp.1.color (i, (k : ZMod p)) = cp.1.color (i, 0) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => push_cast; rw [cp.2.2, ih]
  simpa [ZMod.natCast_zmod_val] using hind j.val

private lemma pairPerm_inj_params {r p : ℕ} {π₁ π₂ : Equiv.Perm (Fin r)}
    {t₁ t₂ : Fin r → ZMod p} (h : pairPerm π₁ t₁ = pairPerm π₂ t₂) :
    π₁ = π₂ ∧ t₁ = t₂ := by
  have h1 : ∀ i : Fin r, (π₁ i, (0 : ZMod p) + t₁ i) = (π₂ i, 0 + t₂ i) := fun i =>
    Equiv.Perm.congr_fun h (i, 0)
  refine ⟨Equiv.ext fun i => congrArg Prod.fst (h1 i), funext fun i => ?_⟩
  simpa using congrArg Prod.snd (h1 i)

private noncomputable def fixProdFwd {p r : ℕ} [hp : Fact p.Prime] (cp : FixProd p r) :
    Σ (π : Equiv.Perm (Fin r)),
      (O : permOrbits π) →
        Σ (t_O : O.1 → ZMod p),
          Fin (d (if ∑ x : O.1, t_O x = 0 then O.1.card else p * O.1.card)) :=
  let π := Classical.choose (fixProd_perm_eq cp)
  let t := Classical.choose (Classical.choose_spec (fixProd_perm_eq cp))
  have hperm : cp.1.perm = pairPerm π t :=
    Classical.choose_spec (Classical.choose_spec (fixProd_perm_eq cp))
  ⟨π, fun O =>
    let x₀ := Classical.choose (permOrbits_nonempty O.2)
    let t_O : O.1 → ZMod p := fun x => t x.1
    have hx₀ : x₀ ∈ O.1 := Classical.choose_spec (permOrbits_nonempty O.2)
    have hO_eq : O.1 = permOrbit π x₀ := by
      obtain ⟨y, _, hy⟩ := Finset.mem_image.mp O.2
      rw [← hy] at hx₀ ⊢
      exact (permOrbit_eq_of_mem π hx₀).symm
    have hsum : ∑ x : O.1, t_O x = ∑ x ∈ permOrbit π x₀, t x := by
      change ∑ x : O.1, t x.1 = ∑ x ∈ permOrbit π x₀, t x
      rw [Finset.univ_eq_attach, Finset.sum_attach O.1 t, hO_eq]
    have hlt : cp.1.color (x₀, 0) <
        d (if ∑ x : O.1, t_O x = 0 then O.1.card else p * O.1.card) := by
      have hlt0 := cp.1.color_lt (x₀, 0)
      rw [hperm, minimalPeriod_pairPerm π t x₀ 0, ← hsum, ← hO_eq] at hlt0
      exact hlt0
    ⟨t_O, ⟨cp.1.color (x₀, 0), hlt⟩⟩⟩

private noncomputable def fixProdBwd {p r : ℕ} [hp : Fact p.Prime]
    (s : Σ (π : Equiv.Perm (Fin r)),
      (O : permOrbits π) →
        Σ (t_O : O.1 → ZMod p),
          Fin (d (if ∑ x : O.1, t_O x = 0 then O.1.card else p * O.1.card))) :
    FixProd p r :=
  let π := s.1
  let g := s.2
  let t : Fin r → ZMod p := fun i =>
    (g ⟨permOrbit π i, permOrbit_mem_permOrbits π i⟩).1 ⟨i, mem_permOrbit_self π i⟩
  let col : Fin r × ZMod p → ℕ := fun (i, _) =>
    (g ⟨permOrbit π i, permOrbit_mem_permOrbits π i⟩).2.1
  have hcol_inv : ∀ x, col (pairPerm π t x) = col x := fun (i, j) => by
    dsimp [col, pairPerm]
    exact congrArg (fun O : permOrbits π => (g O).2.1) (Subtype.ext (permOrbit_apply π i))
  have hcol_lt : ∀ x, col x < d (Function.minimalPeriod (pairPerm π t) x) := fun (i, j) => by
    dsimp [col]
    rw [minimalPeriod_pairPerm π t i j]
    set O : permOrbits π := ⟨permOrbit π i, permOrbit_mem_permOrbits π i⟩
    have hpt : ∀ x : O.1, t x.1 = (g O).1 x := fun x => by
      have hx_eq : permOrbit π x.1 = permOrbit π i := permOrbit_eq_of_mem π x.2
      have htrans : ∀ (O' : permOrbits π) (h : O' = O) (hx : x.1 ∈ O'.1),
          (g O').1 ⟨x.1, hx⟩ = (g O).1 x := by
        rintro O' rfl hx; rfl
      exact htrans ⟨permOrbit π x.1, permOrbit_mem_permOrbits π x.1⟩ (Subtype.ext hx_eq) _
    have hsum : ∑ x ∈ permOrbit π i, t x = ∑ x : O.1, (g O).1 x := by
      rw [← Finset.sum_coe_sort (permOrbit π i)]
      exact Finset.sum_congr rfl fun x _ => hpt x
    rw [hsum]
    exact (g O).2.2
  ⟨{ perm := pairPerm π t, color := col, color_inv := hcol_inv, color_lt := hcol_lt },
    ⟨fun i j => by simp [pairPerm, add_assoc, add_comm, add_left_comm], fun i j => rfl⟩⟩

private lemma fixProd_sigma_ext {p r : ℕ}
    {π₁ π₂ : Equiv.Perm (Fin r)}
    {g₁ : (O : permOrbits π₁) → Σ (t_O : O.1 → ZMod p),
      Fin (d (if ∑ x : O.1, t_O x = 0 then O.1.card else p * O.1.card))}
    {g₂ : (O : permOrbits π₂) → Σ (t_O : O.1 → ZMod p),
      Fin (d (if ∑ x : O.1, t_O x = 0 then O.1.card else p * O.1.card))}
    (hπ : π₁ = π₂)
    (ht : ∀ (O : permOrbits π₁) (x : O.1),
      (g₁ O).1 x = (g₂ ⟨O.1, hπ ▸ O.2⟩).1 ⟨x.1, x.2⟩)
    (hc : ∀ (O : permOrbits π₁), (g₁ O).2.1 = (g₂ ⟨O.1, hπ ▸ O.2⟩).2.1) :
    (⟨π₁, g₁⟩ : Σ (π : Equiv.Perm (Fin r)), (O : permOrbits π) →
      Σ (t_O : O.1 → ZMod p), Fin (d (if ∑ x : O.1, t_O x = 0 then O.1.card else p * O.1.card))) =
      ⟨π₂, g₂⟩ := by
  subst hπ
  congr 1
  funext O
  have h1 : (g₁ O).1 = (g₂ O).1 := funext (ht O)
  have h2 : (g₁ O).2.1 = (g₂ O).2.1 := hc O
  rcases hg₁ : g₁ O with ⟨t₁, c₁⟩
  rcases hg₂ : g₂ O with ⟨t₂, c₂⟩
  have h1' : t₁ = t₂ := by rwa [hg₁, hg₂] at h1
  have h2' : c₁.1 = c₂.1 := by rwa [hg₁, hg₂] at h2
  subst h1'
  congr 1
  exact Fin.ext h2'

private noncomputable def fixProdEquiv (p r : ℕ) [hp : Fact p.Prime] :
    FixProd p r ≃
      Σ (π : Equiv.Perm (Fin r)),
        (O : permOrbits π) →
          Σ (t_O : O.1 → ZMod p),
            Fin (d (if ∑ x : O.1, t_O x = 0 then O.1.card else p * O.1.card)) where
  toFun := fixProdFwd
  invFun := fixProdBwd
  left_inv cp := by
    apply Subtype.ext
    apply ColoredPerm.ext
    · unfold fixProdBwd fixProdFwd
      dsimp only
      set π := Classical.choose (fixProd_perm_eq cp)
      set t := Classical.choose (Classical.choose_spec (fixProd_perm_eq cp))
      have hperm : cp.1.perm = pairPerm π t :=
        Classical.choose_spec (Classical.choose_spec (fixProd_perm_eq cp))
      have ht_eq : (fun i => t i) = t := rfl
      rw [ht_eq]
      exact hperm.symm
    · ext ⟨i, j⟩
      rw [fixProd_color_eq cp i j]
      unfold fixProdBwd fixProdFwd
      dsimp only
      set π := Classical.choose (fixProd_perm_eq cp)
      set t := Classical.choose (Classical.choose_spec (fixProd_perm_eq cp))
      have hperm := Classical.choose_spec (Classical.choose_spec (fixProd_perm_eq cp))
      set O : permOrbits π := ⟨permOrbit π i, permOrbit_mem_permOrbits π i⟩
      set x₀ := Classical.choose (permOrbits_nonempty O.2)
      have hx₀ : x₀ ∈ O.1 := Classical.choose_spec (permOrbits_nonempty O.2)
      have hcol_inv : ∀ y, cp.1.color (π y, 0) = cp.1.color (y, 0) := fun y => by
        have h1 := cp.1.color_inv (y, 0)
        rw [hperm] at h1
        change cp.1.color (π y, 0 + _) = cp.1.color (y, 0) at h1
        rw [fixProd_color_eq cp (π y) _] at h1
        exact h1
      have hcol_orb : ∀ {a b : Fin r}, b ∈ permOrbit π a →
          cp.1.color (b, 0) = cp.1.color (a, 0) := by
        intro a b hb
        rw [mem_permOrbit_iff] at hb
        obtain ⟨m, rfl⟩ := hb
        induction m with
        | zero => rfl
        | succ m ih => rw [Function.iterate_succ_apply', hcol_inv, ih]
      exact hcol_orb hx₀
  right_inv s := by
    rcases s with ⟨π, g⟩
    set cp := fixProdBwd ⟨π, g⟩
    set π' := Classical.choose (fixProd_perm_eq cp)
    set t' := Classical.choose (Classical.choose_spec (fixProd_perm_eq cp))
    have hperm' : cp.1.perm = pairPerm π' t' :=
      Classical.choose_spec (Classical.choose_spec (fixProd_perm_eq cp))
    have hcp_perm : cp.1.perm = pairPerm π (fun i =>
        (g ⟨permOrbit π i, permOrbit_mem_permOrbits π i⟩).1 ⟨i, mem_permOrbit_self π i⟩) := rfl
    obtain ⟨hπ_eq, ht_eq⟩ := pairPerm_inj_params (hperm'.symm.trans hcp_perm)
    have horb_fun : permOrbit π' = permOrbit π := congrArg permOrbit hπ_eq
    refine fixProd_sigma_ext hπ_eq ?_ ?_
    · intro O x
      have hx_eq' : permOrbit π' x.1 = O.1 := by
        obtain ⟨y, _, hy⟩ := Finset.mem_image.mp O.2
        have hx' : x.1 ∈ permOrbit π' y := by rw [hy]; exact x.2
        exact (permOrbit_eq_of_mem π' hx').trans hy
      have hx_eq : permOrbit π x.1 = O.1 := by
        rw [← horb_fun]; exact hx_eq'
      have ht_x : t' x.1 = (g ⟨permOrbit π x.1, permOrbit_mem_permOrbits π x.1⟩).1
          ⟨x.1, mem_permOrbit_self π x.1⟩ := congrFun ht_eq x.1
      change t' x.1 = _
      rw [ht_x]
      have htrans : ∀ (O₁ O₂ : permOrbits π) (hO : O₁ = O₂) (hx₁ : x.1 ∈ O₁.1) (hx₂ : x.1 ∈ O₂.1),
          (g O₁).1 ⟨x.1, hx₁⟩ = (g O₂).1 ⟨x.1, hx₂⟩ := by
        rintro O₁ O₂ rfl _ _; rfl
      exact htrans _ _ (Subtype.ext hx_eq) _ _
    · intro O
      set x₀ := Classical.choose (permOrbits_nonempty O.2)
      have hx₀ : x₀ ∈ O.1 := Classical.choose_spec (permOrbits_nonempty O.2)
      have hx₀_eq' : permOrbit π' x₀ = O.1 := by
        obtain ⟨y, _, hy⟩ := Finset.mem_image.mp O.2
        have hx' : x₀ ∈ permOrbit π' y := by rw [hy]; exact hx₀
        exact (permOrbit_eq_of_mem π' hx').trans hy
      have hx₀_eq : permOrbit π x₀ = O.1 := by
        rw [← horb_fun]; exact hx₀_eq'
      change cp.1.color (x₀, 0) = _
      have hcol0 : cp.1.color (x₀, 0) = (g ⟨permOrbit π x₀, permOrbit_mem_permOrbits π x₀⟩).2.1 := rfl
      rw [hcol0]
      exact congrArg (fun O' : permOrbits π => (g O').2.1) (Subtype.ext hx₀_eq)

private lemma card_orbit_fiber {r p : ℕ} [hp : Fact p.Prime] {O : Finset (Fin r)} (hO : O.Nonempty) :
    Fintype.card (Σ (t_O : O → ZMod p),
        Fin (d (if ∑ x : O, t_O x = 0 then O.card else p * O.card))) =
      p ^ (O.card - 1) * (d O.card + (p - 1) * d (p * O.card)) := by
  classical
  have hp_pos : 0 < p := hp.out.pos
  haveI : NeZero p := ⟨hp_pos.ne'⟩
  let x₀ : O := ⟨Classical.choose hO, Classical.choose_spec hO⟩
  let eqO : (O → ZMod p) ≃ ZMod p × ({x : O // x ≠ x₀} → ZMod p) :=
    { toFun := fun f => (∑ x : O, f x, fun x => f x.1)
      invFun := fun (s, f') x =>
        if hx : x = x₀ then s - ∑ y : {x : O // x ≠ x₀}, f' y else f' ⟨x, hx⟩
      left_inv := fun f => by
        ext x
        dsimp only
        by_cases hx : x = x₀
        · subst hx
          rw [dif_pos rfl]
          have hsplit := Fintype.sum_eq_add_sum_subtype_ne f x₀
          exact (eq_sub_iff_add_eq.mpr hsplit.symm).symm
        · rw [dif_neg hx]
      right_inv := fun (s, f') => by
        refine Prod.ext ?_ (funext fun x => by dsimp only; rw [dif_neg x.2])
        dsimp only
        rw [Fintype.sum_eq_add_sum_subtype_ne _ x₀, dif_pos rfl]
        have hsub : ∑ x : {x : O // x ≠ x₀},
            (if hx : x.1 = x₀ then s - ∑ y, f' y else f' ⟨x.1, hx⟩) = ∑ y, f' y :=
          Finset.sum_congr rfl fun x _ => dif_neg x.2
        rw [hsub]
        ring }
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [Fintype.sum_equiv eqO
    (fun t_O => d (if ∑ x : O, t_O x = 0 then O.card else p * O.card))
    (fun p' => d (if p'.1 = 0 then O.card else p * O.card)) (fun _ => rfl)]
  rw [Fintype.sum_prod_type]
  have hcard_rest : Fintype.card ({x : O // x ≠ x₀} → ZMod p) = p ^ (O.card - 1) := by
    rw [Fintype.card_fun, ZMod.card, Fintype.card_subtype_compl, Fintype.card_coe]
    simp
  have hterm : ∀ s : ZMod p,
      (∑ _ : {x : O // x ≠ x₀} → ZMod p,
        d (if s = 0 then O.card else p * O.card)) =
        p ^ (O.card - 1) * d (if s = 0 then O.card else p * O.card) := fun s => by
    rw [Finset.sum_const, Finset.card_univ, hcard_rest, smul_eq_mul]
  simp_rw [hterm]
  rw [← Finset.add_sum_erase Finset.univ
    (fun s : ZMod p => p ^ (O.card - 1) * d (if s = 0 then O.card else p * O.card))
    (Finset.mem_univ (0 : ZMod p))]
  simp only [↓reduceIte]
  have hrest : ∑ s ∈ Finset.univ.erase (0 : ZMod p),
      p ^ (O.card - 1) * d (if s = 0 then O.card else p * O.card) =
      (p - 1) * (p ^ (O.card - 1) * d (p * O.card)) := by
    have hconst : ∀ s ∈ Finset.univ.erase (0 : ZMod p),
        p ^ (O.card - 1) * d (if s = 0 then O.card else p * O.card) =
          p ^ (O.card - 1) * d (p * O.card) := fun s hs => by
      have hs0 : s ≠ 0 := (Finset.mem_erase.mp hs).1
      rw [if_neg hs0]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ (0 : ZMod p)), Finset.card_univ, ZMod.card,
      smul_eq_mul]
  rw [hrest]
  ring

theorem card_fix₀_eq (p e : ℕ) [hp : Fact p.Prime] (he : 1 ≤ e) :
    Fintype.card (Fix₀ (p ^ e) (p ^ (e - 1))) =
      ∑ π : Equiv.Perm (Fin (p ^ (e - 1))),
        ∏ O ∈ permOrbits π, p ^ (O.card - 1) * (d O.card + (p - 1) * d (p * O.card)) := by
  rw [Fintype.card_congr (fix₀EquivFixProd p e he), Fintype.card_congr (fixProdEquiv p (p ^ (e - 1))),
    Fintype.card_sigma]
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [Fintype.card_pi, Finset.prod_coe_sort (permOrbits π) (fun O =>
    Fintype.card (Σ (t_O : O → ZMod p),
      Fin (d (if ∑ x : O, t_O x = 0 then O.card else p * O.card))))]
  refine Finset.prod_congr rfl fun O hO => ?_
  exact card_orbit_fiber (permOrbits_nonempty hO)

end OrbitEval

section WeightCongruence

def Derangement (α : Type*) := { σ : Equiv.Perm α // ∀ x : α, σ x ≠ x }

instance {α : Type*} [Fintype α] [DecidableEq α] : Fintype (Derangement α) := by
  unfold Derangement
  infer_instance

noncomputable def permWeight (p : ℕ) {α : Type*} [Fintype α] [DecidableEq α]
    (π : Equiv.Perm α) : ℕ :=
  ∏ O ∈ permOrbits π, p ^ (O.card - 1) * (d O.card + (p - 1) * d (p * O.card))

noncomputable def derangementWeightSum (p K : ℕ) : ℕ :=
  ∑ σ : Derangement (Fin K), permWeight p σ.1

private lemma permOrbits_permCongr {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (e : α ≃ β) (π : Equiv.Perm α) :
    permOrbits (e.permCongr π) = (permOrbits π).image (Finset.map e.toEmbedding) := by
  have hit : ∀ (x : α) (m : ℕ), (e.permCongr π)^[m] (e x) = e (π^[m] x) := fun x m => by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      simp [Equiv.permCongr_apply]
  have horb : ∀ x : α, permOrbit (e.permCongr π) (e x) = (permOrbit π x).map e.toEmbedding := by
    intro x
    ext y
    simp only [mem_permOrbit_iff, Finset.mem_map, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨m, hm⟩
      exact ⟨π^[m] x, ⟨m, rfl⟩, by rw [← hit, hm]⟩
    · rintro ⟨z, ⟨m, rfl⟩, rfl⟩
      exact ⟨m, hit x m⟩
  ext O
  simp only [permOrbits, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨permOrbit π (e.symm y), ⟨e.symm y, rfl⟩, by rw [← horb (e.symm y), e.apply_symm_apply]⟩
  · rintro ⟨O₀, ⟨x, rfl⟩, rfl⟩
    exact ⟨e x, horb x⟩

private lemma permWeight_permCongr (p : ℕ) {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (e : α ≃ β) (π : Equiv.Perm α) :
    permWeight p (e.permCongr π) = permWeight p π := by
  rw [permWeight, permWeight, permOrbits_permCongr e π, Finset.prod_image]
  · refine Finset.prod_congr rfl fun O _ => ?_
    simp [Finset.card_map]
  · intro O₁ _ O₂ _ h
    exact Finset.map_injective e.toEmbedding h

private def derangement_congr {α β : Type*} (e : α ≃ β) :
    Derangement α ≃ Derangement β where
  toFun σ := ⟨e.permCongr σ.1, fun y hy => by
    apply σ.2 (e.symm y)
    apply e.injective
    simpa [Equiv.permCongr_apply] using hy⟩
  invFun σ := ⟨e.symm.permCongr σ.1, fun x hx => by
    apply σ.2 (e x)
    apply e.symm.injective
    simpa [Equiv.permCongr_apply] using hx⟩
  left_inv σ := Subtype.ext (by ext x; simp [Equiv.permCongr_apply])
  right_inv σ := Subtype.ext (by ext y; simp [Equiv.permCongr_apply])

private lemma sum_derangementWeight_congr (p : ℕ) {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (e : α ≃ β) :
    ∑ σ : Derangement α, permWeight p σ.1 = ∑ σ : Derangement β, permWeight p σ.1 := by
  rw [Fintype.sum_equiv (derangement_congr e) _ (fun σ => permWeight p σ.1)]
  intro σ
  exact (permWeight_permCongr p e σ.1).symm

private lemma support_perm_mem {r : ℕ} (π : Equiv.Perm (Fin r)) {x : Fin r}
    (hx : x ∈ π.support) : π x ∈ π.support := by
  rw [Equiv.Perm.mem_support] at hx ⊢
  intro h
  exact hx (π.injective h)

private lemma support_perm_symm_mem {r : ℕ} (π : Equiv.Perm (Fin r)) {x : Fin r}
    (hx : x ∈ π.support) : π.symm x ∈ π.support := by
  rw [Equiv.Perm.mem_support] at hx ⊢
  intro h
  rw [π.apply_symm_apply] at h
  exact hx ((congrArg π h).trans (π.apply_symm_apply x))

private def supportFiberToFun {r : ℕ} (S : Finset (Fin r))
    (fp : { π : Equiv.Perm (Fin r) // π.support = S }) : Derangement S :=
  ⟨{ toFun := fun x => ⟨fp.1 x.1, by
       have hx : x.1 ∈ fp.1.support := (Finset.ext_iff.mp fp.2 x.1).mpr x.2
       exact (Finset.ext_iff.mp fp.2 (fp.1 x.1)).mp (support_perm_mem fp.1 hx)⟩
     invFun := fun x => ⟨fp.1.symm x.1, by
       have hx : x.1 ∈ fp.1.support := (Finset.ext_iff.mp fp.2 x.1).mpr x.2
       exact (Finset.ext_iff.mp fp.2 (fp.1.symm x.1)).mp (support_perm_symm_mem fp.1 hx)⟩
     left_inv := fun x => Subtype.ext (fp.1.symm_apply_apply x.1)
     right_inv := fun x => Subtype.ext (fp.1.apply_symm_apply x.1) },
   fun x hx => by
     have hmem : x.1 ∈ fp.1.support := (Finset.ext_iff.mp fp.2 x.1).mpr x.2
     rw [Equiv.Perm.mem_support] at hmem
     exact hmem (congrArg Subtype.val hx)⟩

private def supportFiberInvFun {r : ℕ} (S : Finset (Fin r))
    (σ : Derangement S) : { π : Equiv.Perm (Fin r) // π.support = S } :=
  ⟨{ toFun := fun x => if hx : x ∈ S then (σ.1 ⟨x, hx⟩).1 else x
     invFun := fun x => if hx : x ∈ S then (σ.1.symm ⟨x, hx⟩).1 else x
     left_inv := fun x => by
       dsimp only
       by_cases hx : x ∈ S
       · rw [dif_pos hx, dif_pos (σ.1 ⟨x, hx⟩).2]
         exact congrArg Subtype.val (σ.1.symm_apply_apply ⟨x, hx⟩)
       · rw [dif_neg hx, dif_neg hx]
     right_inv := fun x => by
       dsimp only
       by_cases hx : x ∈ S
       · rw [dif_pos hx, dif_pos (σ.1.symm ⟨x, hx⟩).2]
         exact congrArg Subtype.val (σ.1.apply_symm_apply ⟨x, hx⟩)
       · rw [dif_neg hx, dif_neg hx] },
   by
     ext x
     rw [Equiv.Perm.mem_support]
     change (if hx : x ∈ S then (σ.1 ⟨x, hx⟩).1 else x) ≠ x ↔ x ∈ S
     by_cases hx : x ∈ S
     · rw [dif_pos hx]
       exact iff_of_true (fun h => σ.2 ⟨x, hx⟩ (Subtype.ext h)) hx
     · rw [dif_neg hx]
       exact iff_of_false (fun h => h rfl) hx⟩

private def supportFiberEquiv {r : ℕ} (S : Finset (Fin r)) :
    { π : Equiv.Perm (Fin r) // π.support = S } ≃ Derangement S where
  toFun := supportFiberToFun S
  invFun := supportFiberInvFun S
  left_inv fp := by
    apply Subtype.ext
    refine Equiv.ext fun x => ?_
    change (if hx : x ∈ S then fp.1 x else x) = fp.1 x
    by_cases hx : x ∈ S
    · rw [dif_pos hx]
    · rw [dif_neg hx]
      have hnot : x ∉ fp.1.support := by rw [fp.2]; exact hx
      rw [Equiv.Perm.notMem_support] at hnot
      exact hnot.symm
  right_inv σ := by
    apply Subtype.ext
    refine Equiv.ext fun x => ?_
    apply Subtype.ext
    change (if hx : x.1 ∈ S then (σ.1 ⟨x.1, hx⟩).1 else x.1) = (σ.1 x).1
    rw [dif_pos x.2]

private lemma permOrbits_of_support {r : ℕ} (S : Finset (Fin r))
    (fp : { π : Equiv.Perm (Fin r) // π.support = S }) :
    permOrbits fp.1 =
      (Sᶜ.image (fun x => ({x} : Finset (Fin r)))) ∪
        ((permOrbits (supportFiberEquiv S fp).1).image
          (Finset.map ⟨Subtype.val, Subtype.coe_injective⟩)) := by
  set π := fp.1
  set σ := (supportFiberEquiv S fp).1
  have hS : π.support = S := fp.2
  have hfix : ∀ x : Fin r, x ∉ S → permOrbit π x = {x} := fun x hx => by
    have hfp : π x = x := by
      have : x ∉ π.support := hS.symm ▸ hx
      rwa [Equiv.Perm.notMem_support] at this
    have hmp : Function.minimalPeriod π x = 1 :=
      Function.minimalPeriod_eq_one_iff_isFixedPt.mpr hfp
    ext y
    simp only [mem_permOrbit_iff, Finset.mem_singleton]
    constructor
    · rintro ⟨m, rfl⟩
      induction m with
      | zero => rfl
      | succ m ih => rw [Function.iterate_succ_apply', ih, hfp]
    · rintro rfl; exact ⟨0, rfl⟩
  have hin : ∀ (x : S) (m : ℕ), π^[m] x.1 = (σ^[m] x).1 := fun x m => by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      rfl
  have horb_in : ∀ x : S,
      permOrbit π x.1 = (permOrbit σ x).map ⟨Subtype.val, Subtype.coe_injective⟩ := fun x => by
    ext y
    simp only [mem_permOrbit_iff, Finset.mem_map, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨m, rfl⟩
      exact ⟨σ^[m] x, ⟨m, rfl⟩, (hin x m).symm⟩
    · rintro ⟨z, ⟨m, rfl⟩, rfl⟩
      exact ⟨m, hin x m⟩
  ext O
  simp only [permOrbits, Finset.mem_union, Finset.mem_image, Finset.mem_univ, Finset.mem_compl,
    true_and]
  constructor
  · rintro ⟨x, rfl⟩
    by_cases hx : x ∈ S
    · right
      refine ⟨permOrbit σ ⟨x, hx⟩, ⟨⟨x, hx⟩, rfl⟩, (horb_in ⟨x, hx⟩).symm⟩
    · left
      exact ⟨x, hx, (hfix x hx).symm⟩
  · rintro (⟨x, hx, rfl⟩ | ⟨O₀, ⟨x, rfl⟩, rfl⟩)
    · exact ⟨x, hfix x hx⟩
    · exact ⟨x.1, horb_in x⟩

private lemma permWeight_of_support {r p : ℕ} (hp : p.Prime) (S : Finset (Fin r))
    (fp : { π : Equiv.Perm (Fin r) // π.support = S }) :
    permWeight p fp.1 = (2 * p - 1) ^ (r - S.card) * permWeight p (supportFiberEquiv S fp).1 := by
  set σ := (supportFiberEquiv S fp).1
  rw [permWeight, permOrbits_of_support S fp, Finset.prod_union]
  · have hleft : ∏ O ∈ Sᶜ.image (fun x => ({x} : Finset (Fin r))),
        p ^ (O.card - 1) * (d O.card + (p - 1) * d (p * O.card)) = (2 * p - 1) ^ (r - S.card) := by
      rw [Finset.prod_image]
      · have hterm : ∀ x ∈ Sᶜ, p ^ (({x} : Finset (Fin r)).card - 1) *
            (d ({x} : Finset (Fin r)).card + (p - 1) * d (p * ({x} : Finset (Fin r)).card)) =
            2 * p - 1 := fun x _ => by
          simp only [Finset.card_singleton, Nat.sub_self, pow_zero, one_mul, d_one, mul_one,
            d_prime hp]
          have := hp.two_le
          omega
        rw [Finset.prod_congr rfl hterm, Finset.prod_const, Finset.card_compl, Fintype.card_fin]
      · intro x _ y _ hxy
        exact Finset.singleton_injective hxy
    have hright : ∏ O ∈ (permOrbits σ).image (Finset.map ⟨Subtype.val, Subtype.coe_injective⟩),
        p ^ (O.card - 1) * (d O.card + (p - 1) * d (p * O.card)) = permWeight p σ := by
      rw [Finset.prod_image, permWeight]
      · refine Finset.prod_congr rfl fun O _ => ?_
        simp [Finset.card_map]
      · intro O₁ _ O₂ _ h
        exact Finset.map_injective ⟨Subtype.val, Subtype.coe_injective⟩ h
    rw [hleft, hright]
  · rw [Finset.disjoint_left]
    intro O hO₁ hO₂
    rw [Finset.mem_image] at hO₁ hO₂
    obtain ⟨x, hx, rfl⟩ := hO₁
    obtain ⟨O₀, _, hO₀⟩ := hO₂
    have hxS : x ∈ ({x} : Finset (Fin r)) := Finset.mem_singleton_self x
    rw [← hO₀, Finset.mem_map] at hxS
    obtain ⟨y, _, hy⟩ := hxS
    rw [Finset.mem_compl] at hx
    exact hx (hy ▸ y.2)

private lemma card_fix₀_eq_choose_sum (p e : ℕ) [hp : Fact p.Prime] (he : 1 ≤ e) :
    Fintype.card (Fix₀ (p ^ e) (p ^ (e - 1))) =
      ∑ K ∈ Finset.range (p ^ (e - 1) + 1),
        (p ^ (e - 1)).choose K * (2 * p - 1) ^ (p ^ (e - 1) - K) * derangementWeightSum p K := by
  set r := p ^ (e - 1)
  rw [card_fix₀_eq p e he]
  change ∑ π : Equiv.Perm (Fin r), permWeight p π = _
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
    (g := Equiv.Perm.support) (fun _ _ => Finset.mem_univ _)]
  have hS_sum : ∀ S : Finset (Fin r),
      ∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin r) => π.support = S), permWeight p π =
        (2 * p - 1) ^ (r - S.card) * derangementWeightSum p S.card := fun S => by
    have hsub : ∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin r) => π.support = S), permWeight p π =
        ∑ fp : { π : Equiv.Perm (Fin r) // π.support = S }, permWeight p fp.1 :=
      Finset.sum_subtype (Finset.univ.filter (fun π : Equiv.Perm (Fin r) => π.support = S))
        (p := fun π => π.support = S) (fun _ => by simp) (fun π => permWeight p π)
    rw [hsub]
    have hpt : ∀ fp : { π : Equiv.Perm (Fin r) // π.support = S },
        permWeight p fp.1 = (2 * p - 1) ^ (r - S.card) * permWeight p (supportFiberEquiv S fp).1 :=
      fun fp => permWeight_of_support hp.out S fp
    simp_rw [hpt, ← Finset.mul_sum]
    congr 1
    rw [Fintype.sum_equiv (supportFiberEquiv S) _ (fun σ => permWeight p σ.1) (fun _ => rfl)]
    exact sum_derangementWeight_congr p (Fintype.equivFinOfCardEq (Fintype.card_coe S))
  have h1 : ∑ S : Finset (Fin r),
      ∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin r) => π.support = S), permWeight p π =
      ∑ S : Finset (Fin r), (2 * p - 1) ^ (r - S.card) * derangementWeightSum p S.card :=
    Finset.sum_congr rfl fun S _ => hS_sum S
  rw [h1]
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.range (r + 1))
    (g := Finset.card) (fun S _ => Finset.mem_range.mpr (Nat.lt_succ_of_le
      (Finset.card_le_univ S |>.trans_eq (Fintype.card_fin r))))]
  refine Finset.sum_congr rfl fun K _ => ?_
  have hconst : ∀ S ∈ Finset.univ.filter (fun S : Finset (Fin r) => S.card = K),
      (2 * p - 1) ^ (r - S.card) * derangementWeightSum p S.card =
        (2 * p - 1) ^ (r - K) * derangementWeightSum p K := by
    intro S hS
    rw [Finset.mem_filter] at hS
    rw [hS.2]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
  have hchoose : (Finset.univ.filter (fun S : Finset (Fin r) => S.card = K)).card = r.choose K := by
    have heq : Finset.univ.filter (fun S : Finset (Fin r) => S.card = K) =
        Finset.powersetCard K (Finset.univ : Finset (Fin r)) := by
      ext S; simp [Finset.mem_powersetCard]
    rw [heq, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  rw [hchoose]
  ring

private lemma derangementWeightSum_zero (p : ℕ) : derangementWeightSum p 0 = 1 := by
  have h : Unique (Derangement (Fin 0)) :=
    { default := ⟨1, fun x => Fin.elim0 x⟩
      uniq := fun σ => Subtype.ext (Subsingleton.elim _ _) }
  letI := h
  rw [derangementWeightSum, Fintype.sum_unique]
  simp [permWeight, permOrbits]

private lemma derangementWeightSum_one (p : ℕ) : derangementWeightSum p 1 = 0 := by
  have h : IsEmpty (Derangement (Fin 1)) :=
    ⟨fun σ => σ.2 0 (Subsingleton.elim _ _)⟩
  letI := h
  simp [derangementWeightSum]

private lemma two_le_card_permOrbit_of_derangement {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Derangement α) {O : Finset α} (hO : O ∈ permOrbits σ.1) : 2 ≤ O.card := by
  rw [permOrbits, Finset.mem_image] at hO
  obtain ⟨x, _, rfl⟩ := hO
  rw [card_permOrbit]
  have hpos := minimalPeriod_perm_pos σ.1 x
  have hne : Function.minimalPeriod σ.1 x ≠ 1 := fun h => by
    rw [Function.minimalPeriod_eq_one_iff_isFixedPt] at h
    exact σ.2 x h
  omega

private lemma pow_dvd_permWeight_of_derangement {p K : ℕ} (σ : Derangement (Fin K)) :
    p ^ ((K + 1) / 2) ∣ permWeight p σ.1 := by
  have hsum : ∑ O ∈ permOrbits σ.1, O.card = K := by
    simpa using sum_card_permOrbits σ.1
  have h2le : ∀ O ∈ permOrbits σ.1, 2 ≤ O.card := fun O hO =>
    two_le_card_permOrbit_of_derangement σ hO
  have h2c : 2 * (permOrbits σ.1).card ≤ K := by
    calc 2 * (permOrbits σ.1).card
        = ∑ _ ∈ permOrbits σ.1, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ O ∈ permOrbits σ.1, O.card := Finset.sum_le_sum h2le
      _ = K := hsum
  have hsum_sub : ∑ O ∈ permOrbits σ.1, (O.card - 1) + (permOrbits σ.1).card = K := by
    rw [Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
    calc ∑ O ∈ permOrbits σ.1, (O.card - 1 + 1)
        = ∑ O ∈ permOrbits σ.1, O.card := Finset.sum_congr rfl fun O hO => by
          have := h2le O hO; omega
      _ = K := hsum
  have hexp : (K + 1) / 2 ≤ ∑ O ∈ permOrbits σ.1, (O.card - 1) := by omega
  have hdvd1 : p ^ ((K + 1) / 2) ∣ ∏ O ∈ permOrbits σ.1, p ^ (O.card - 1) := by
    rw [Finset.prod_pow_eq_pow_sum]
    exact Nat.pow_dvd_pow p hexp
  have hdvd2 : (∏ O ∈ permOrbits σ.1, p ^ (O.card - 1)) ∣ permWeight p σ.1 := by
    rw [permWeight]
    exact Finset.prod_dvd_prod_of_dvd _ _ fun O _ => dvd_mul_right _ _
  exact dvd_trans hdvd1 hdvd2

private lemma pow_dvd_derangementWeightSum (p K : ℕ) :
    p ^ ((K + 1) / 2) ∣ derangementWeightSum p K :=
  Finset.dvd_sum fun σ _ => pow_dvd_permWeight_of_derangement σ

private lemma mul_choose_eq_choose_pred {r K : ℕ} (hr : 1 ≤ r) (hK : 1 ≤ K) (hKr : K ≤ r) :
    r * (r - 1).choose (K - 1) = K * r.choose K := by
  have h1 := Nat.choose_mul_factorial_mul_factorial hKr
  have h2 := Nat.choose_mul_factorial_mul_factorial (show K - 1 ≤ r - 1 by omega)
  have hr_fac : r.factorial = r * (r - 1).factorial := by
    conv_lhs => rw [show r = (r - 1) + 1 from (Nat.sub_add_cancel hr).symm, Nat.factorial_succ,
      Nat.sub_add_cancel hr]
  have hK_fac : K.factorial = K * (K - 1).factorial := by
    conv_lhs => rw [show K = (K - 1) + 1 from (Nat.sub_add_cancel hK).symm, Nat.factorial_succ,
      Nat.sub_add_cancel hK]
  have hsub : r - 1 - (K - 1) = r - K := by omega
  rw [hsub] at h2
  have hpos : 0 < (K - 1).factorial * (r - K).factorial := by positivity
  apply Nat.mul_right_cancel hpos
  calc (r * (r - 1).choose (K - 1)) * ((K - 1).factorial * (r - K).factorial)
      = r * ((r - 1).choose (K - 1) * (K - 1).factorial * (r - K).factorial) := by ring
    _ = r * (r - 1).factorial := by rw [h2]
    _ = r.factorial := hr_fac.symm
    _ = r.choose K * K.factorial * (r - K).factorial := h1.symm
    _ = (K * r.choose K) * ((K - 1).factorial * (r - K).factorial) := by rw [hK_fac]; ring

private lemma prime_pow_dvd_choose {p e K : ℕ} (hp : p.Prime) (he : 1 ≤ e)
    (hK1 : 1 ≤ K) (hK2 : K ≤ p ^ (e - 1)) :
    p ^ (e - 1 - K.factorization p) ∣ (p ^ (e - 1)).choose K := by
  set r := p ^ (e - 1)
  set v := K.factorization p
  by_cases hv : e - 1 ≤ v
  · rw [Nat.sub_eq_zero_of_le hv, pow_zero]
    exact one_dvd _
  · have hv_lt : v < e - 1 := Nat.lt_of_not_le hv
    have hr_pos : 0 < r := pow_pos hp.pos _
    have hmul : r * (r - 1).choose (K - 1) = K * r.choose K :=
      mul_choose_eq_choose_pred hr_pos hK1 hK2
    set u := K / p ^ v
    have hK_eq : K = p ^ v * u := (Nat.mul_div_cancel' (Nat.ordProj_dvd K p)).symm
    have hu_ndvd : ¬ p ∣ u := Nat.not_dvd_ordCompl hp (by omega)
    have hcop : Nat.Coprime (p ^ (e - 1 - v)) u :=
      (hp.coprime_iff_not_dvd.mpr hu_ndvd).pow_left _
    have hr_eq : r = p ^ v * p ^ (e - 1 - v) := by
      change p ^ (e - 1) = p ^ v * p ^ (e - 1 - v)
      rw [← pow_add, Nat.add_sub_cancel' hv_lt.le]
    have hmul2 : p ^ v * (p ^ (e - 1 - v) * (r - 1).choose (K - 1)) =
        p ^ v * (u * r.choose K) := by
      calc p ^ v * (p ^ (e - 1 - v) * (r - 1).choose (K - 1))
          = r * (r - 1).choose (K - 1) := by rw [← mul_assoc, ← hr_eq]
        _ = K * r.choose K := hmul
        _ = p ^ v * (u * r.choose K) := by rw [hK_eq, mul_assoc]
    have hcancel := Nat.mul_left_cancel (pow_pos hp.pos v) hmul2
    have hdvd : p ^ (e - 1 - v) ∣ u * r.choose K := ⟨(r - 1).choose (K - 1), hcancel.symm⟩
    exact hcop.dvd_of_dvd_mul_left hdvd

private lemma prime_pow_dvd_choose_mul_derangement {p e K : ℕ} (hp : p.Prime) (he : 1 ≤ e)
    (hK1 : 1 ≤ K) (hK_bound : 2 * K.factorization p + 1 ≤ K) :
    p ^ e ∣ (p ^ (e - 1)).choose K * (2 * p - 1) ^ (p ^ (e - 1) - K) * derangementWeightSum p K := by
  by_cases hK2 : K ≤ p ^ (e - 1)
  · have h1 := prime_pow_dvd_choose hp he hK1 hK2
    have h2 := pow_dvd_derangementWeightSum p K
    have hexp : e ≤ (e - 1 - K.factorization p) + (K + 1) / 2 := by omega
    have h3 : p ^ e ∣ (p ^ (e - 1)).choose K * derangementWeightSum p K :=
      dvd_trans (Nat.pow_dvd_pow p hexp) (by rw [pow_add]; exact mul_dvd_mul h1 h2)
    rw [mul_right_comm]
    exact dvd_mul_of_dvd_left h3 _
  · rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_le hK2)]
    simp

private lemma odd_prime_factorization_bound {p K : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hK : 2 ≤ K) : 2 * K.factorization p + 1 ≤ K := by
  set v := K.factorization p
  rcases Nat.eq_zero_or_pos v with hv0 | hv_pos
  · omega
  · have hp3 : 3 ≤ p := by have := hp.two_le; omega
    have hpow_le : p ^ v ≤ K := Nat.le_of_dvd (by omega) (Nat.ordProj_dvd K p)
    have h3_le : 3 ^ v ≤ p ^ v := Nat.pow_le_pow_left hp3 v
    have hlin : ∀ m : ℕ, 2 * m + 1 ≤ 3 ^ m := fun m => by
      induction m with
      | zero => simp
      | succ m ih => rw [pow_succ]; omega
    exact (hlin v).trans (h3_le.trans hpow_le)

private lemma odd_prime_pow_add_one_dvd (p e : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (he : 1 ≤ e) :
    p ^ e ∣ (2 * p - 1) ^ (p ^ (e - 1)) + 1 := by
  have hp_odd : Odd p := hp.odd_of_ne_two hp2
  have hz : ((p ^ e : ℕ) : ℤ) ∣ (((2 * p - 1 : ℕ) : ℤ) ^ (p ^ (e - 1)) + 1) := by
    induction e, he using Nat.le_induction with
    | base =>
      simp only [Nat.sub_self, pow_zero, pow_one]
      have h2 : (2 * p - 1 : ℕ) + 1 = 2 * p := by have := hp.two_le; omega
      exact_mod_cast (⟨2, by rw [h2, mul_comm]⟩ : p ∣ (2 * p - 1) + 1)
    | succ e he' ih =>
      set x : ℤ := ((2 * p - 1 : ℕ) : ℤ) ^ (p ^ (e - 1))
      have hpow : ((2 * p - 1 : ℕ) : ℤ) ^ (p ^ e) = x ^ p := by
        rw [show e = e - 1 + 1 from (Nat.sub_add_cancel he').symm, pow_succ, pow_mul]
      rw [show e + 1 - 1 = e from rfl, hpow]
      have hx_neg1 : x ^ p + 1 = (x + 1) * ∑ j ∈ Finset.range p, x ^ j * (-1 : ℤ) ^ (p - 1 - j) := by
        have hgeom := geom_sum₂_mul x (-1 : ℤ) p
        have hodd_neg : (-1 : ℤ) ^ p = -1 := Odd.neg_one_pow hp_odd
        rw [hodd_neg, sub_neg_eq_add, sub_neg_eq_add] at hgeom
        rw [← hgeom, mul_comm]
      have hp_even : Even (p - 1) := by
        obtain ⟨k, rfl⟩ := hp_odd
        exact ⟨k, by omega⟩
      have hp_dvd_sum : (p : ℤ) ∣ ∑ j ∈ Finset.range p, x ^ j * (-1 : ℤ) ^ (p - 1 - j) := by
        have hpx : (p : ℤ) ∣ x + 1 :=
          dvd_trans (by exact_mod_cast dvd_pow_self p (by omega : e ≠ 0)) ih
        have hmod : ((∑ j ∈ Finset.range p, x ^ j * (-1 : ℤ) ^ (p - 1 - j) : ℤ) : ZMod p) = 0 := by
          have hx_zmod : (x : ZMod p) = -1 := by
            have h0 : ((x + 1 : ℤ) : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd (x + 1) p).mpr hpx
            push_cast at h0
            exact eq_neg_of_add_eq_zero_left h0
          push_cast
          simp_rw [hx_zmod]
          have hterm : ∀ j ∈ Finset.range p,
              ((-1 : ZMod p) ^ j * (-1 : ZMod p) ^ (p - 1 - j)) = 1 := fun j hj => by
            rw [Finset.mem_range] at hj
            rw [← pow_add, Nat.add_sub_cancel' (by omega), Even.neg_one_pow hp_even]
          rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
            mul_one, ZMod.natCast_self]
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hmod
      rw [hx_neg1, pow_succ]
      exact mul_dvd_mul ih hp_dvd_sum
  exact_mod_cast hz

theorem b_add_odd_prime_pow_dvd (n p e : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (he : 1 ≤ e) :
    (p ^ e : ℤ) ∣ (b (n + p ^ e) : ℤ) + (b n : ℤ) := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hr_pos : 0 < p ^ (e - 1) := pow_pos hp.pos _
  have hsub : p ^ (e - 1) = (p ^ (e - 1) - 1) + 1 := (Nat.sub_add_cancel hr_pos).symm
  have hsum_split :
      (∑ K ∈ Finset.range (p ^ (e - 1) + 1),
        (p ^ (e - 1)).choose K * (2 * p - 1) ^ (p ^ (e - 1) - K) * derangementWeightSum p K) =
      (2 * p - 1) ^ (p ^ (e - 1)) +
        ∑ k ∈ Finset.range (p ^ (e - 1) - 1),
          (p ^ (e - 1)).choose (k + 2) * (2 * p - 1) ^ (p ^ (e - 1) - (k + 2)) *
            derangementWeightSum p (k + 2) := by
    rw [Finset.sum_range_succ', Nat.choose_zero_right, Nat.sub_zero, one_mul,
      derangementWeightSum_zero, mul_one]
    conv_lhs => lhs; rw [hsub, Finset.sum_range_succ']
    simp only [zero_add, derangementWeightSum_one, mul_zero, add_zero, ← hsub]
    rw [add_comm]
  have hdvd_tail : p ^ e ∣
      ∑ k ∈ Finset.range (p ^ (e - 1) - 1),
        (p ^ (e - 1)).choose (k + 2) * (2 * p - 1) ^ (p ^ (e - 1) - (k + 2)) *
          derangementWeightSum p (k + 2) := by
    refine Finset.dvd_sum fun k _ => ?_
    exact prime_pow_dvd_choose_mul_derangement hp he (by omega)
      (odd_prime_factorization_bound hp hp2 (by omega))
  have hM_nat : p ^ e ∣ Fintype.card (Fix₀ (p ^ e) (p ^ (e - 1))) + 1 := by
    rw [card_fix₀_eq_choose_sum p e he, hsum_split]
    have h1 := odd_prime_pow_add_one_dvd p e hp hp2 he
    have hadd : (2 * p - 1) ^ p ^ (e - 1) +
        (∑ k ∈ Finset.range (p ^ (e - 1) - 1),
          (p ^ (e - 1)).choose (k + 2) * (2 * p - 1) ^ (p ^ (e - 1) - (k + 2)) *
            derangementWeightSum p (k + 2)) + 1 =
        ((2 * p - 1) ^ p ^ (e - 1) + 1) +
        (∑ k ∈ Finset.range (p ^ (e - 1) - 1),
          (p ^ (e - 1)).choose (k + 2) * (2 * p - 1) ^ (p ^ (e - 1) - (k + 2)) *
            derangementWeightSum p (k + 2)) := by ring
    rw [hadd]
    exact dvd_add h1 hdvd_tail
  have hM_dvd : ((p ^ e : ℕ) : ℤ) ∣ (Fintype.card (Fix₀ (p ^ e) (p ^ (e - 1))) : ℤ) + 1 := by
    exact_mod_cast hM_nat
  have hmod_z : ((p ^ e : ℕ) : ℤ) ∣
      (b (n + p ^ e) : ℤ) - (b n : ℤ) * (Fintype.card (Fix₀ (p ^ e) (p ^ (e - 1))) : ℤ) := by
    have hmod' : (b (n + p ^ e) : ℤ) ≡
        ((b n * Fintype.card (Fix₀ (p ^ e) (p ^ (e - 1))) : ℕ) : ℤ) [ZMOD p ^ e] := by
      exact_mod_cast (b_add_prime_pow_modEq n p e he)
    rw [Int.ModEq, Int.emod_eq_emod_iff_emod_sub_eq_zero, ← Int.dvd_iff_emod_eq_zero] at hmod'
    push_cast at hmod'
    exact hmod'
  have hsum_id : (b (n + p ^ e) : ℤ) + (b n : ℤ) =
      ((b (n + p ^ e) : ℤ) - (b n : ℤ) * (Fintype.card (Fix₀ (p ^ e) (p ^ (e - 1))) : ℤ)) +
      (b n : ℤ) * ((Fintype.card (Fix₀ (p ^ e) (p ^ (e - 1))) : ℤ) + 1) := by ring
  push_cast at hmod_z hM_dvd ⊢
  rw [hsum_id]
  exact dvd_add hmod_z (dvd_mul_of_dvd_right hM_dvd _)

theorem b_add_two_dvd (n : ℕ) : (2 : ℤ) ∣ (b (n + 2) : ℤ) - (b n : ℤ) := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hmod := b_add_prime_pow_modEq n 2 1 le_rfl
  have hM : Fintype.card (Fix₀ (2 ^ 1) (2 ^ (1 - 1))) = 3 := by
    rw [card_fix₀_eq_choose_sum 2 1 le_rfl]
    simp [Finset.sum_range_succ, derangementWeightSum_zero, derangementWeightSum_one]
  rw [hM] at hmod
  have hmod' : (b (n + 2) : ℤ) ≡ ((b n * 3 : ℕ) : ℤ) [ZMOD 2] := by
    simpa using (Int.natCast_modEq_iff.mpr hmod)
  rw [Int.ModEq, Int.emod_eq_emod_iff_emod_sub_eq_zero, ← Int.dvd_iff_emod_eq_zero] at hmod'
  push_cast at hmod'
  have hid : (b (n + 2) : ℤ) - (b n : ℤ) = ((b (n + 2) : ℤ) - (b n : ℤ) * 3) + 2 * (b n : ℤ) := by
    ring
  rw [hid]
  exact dvd_add hmod' (dvd_mul_right 2 _)

private lemma two_factorization_bound {K : ℕ} (hK : 2 ≤ K) (hK2 : K ≠ 2) (hK4 : K ≠ 4) :
    2 * K.factorization 2 + 1 ≤ K := by
  set v := K.factorization 2
  set u := K / 2 ^ v
  have hK_eq : K = 2 ^ v * u := (Nat.mul_div_cancel' (Nat.ordProj_dvd K 2)).symm
  have hu_ndvd : ¬ 2 ∣ u := Nat.not_dvd_ordCompl Nat.prime_two (by omega)
  have hu_pos : 0 < u :=
    Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.ordProj_dvd K 2)) (pow_pos (by omega) v)
  have hv_cases : v = 0 ∨ v = 1 ∨ v = 2 ∨ 3 ≤ v := by omega
  rcases hv_cases with hv0 | hv1 | hv2 | hv3
  · rw [hv0]; omega
  · have hu1 : u ≠ 1 := fun h => hK2 (by rw [hK_eq, hv1, h]; norm_num)
    have hu3 : 3 ≤ u := by omega
    rw [hv1]
    have : K = 2 * u := by rw [hK_eq, hv1]; ring
    omega
  · have hu1 : u ≠ 1 := fun h => hK4 (by rw [hK_eq, hv2, h]; norm_num)
    have hu3 : 3 ≤ u := by omega
    rw [hv2]
    have : K = 4 * u := by rw [hK_eq, hv2]; ring
    omega
  · have hlin : ∀ m : ℕ, 3 ≤ m → 2 * m + 1 ≤ 2 ^ m := fun m hm => by
      induction m, hm using Nat.le_induction with
      | base => norm_num
      | succ m hm ih => rw [pow_succ]; omega
    exact (hlin v hv3).trans (Nat.le_of_dvd (by omega) (Nat.ordProj_dvd K 2))

private lemma derangementWeightSum_two_two : derangementWeightSum 2 2 = 10 := by
  have huniq : Unique (Derangement (Fin 2)) :=
    { default := ⟨Equiv.swap 0 1, fun x => by fin_cases x <;> decide⟩
      uniq := fun σ => by
        apply Subtype.ext
        ext x
        have h0 : σ.1 0 ≠ 0 := σ.2 0
        have h1 : σ.1 1 ≠ 1 := σ.2 1
        have h01 : σ.1 0 = 1 := by omega
        have h10 : σ.1 1 = 0 := by omega
        fin_cases x
        · simpa using congrArg Fin.val h01
        · simpa using congrArg Fin.val h10 }
  letI := huniq
  rw [derangementWeightSum, Fintype.sum_unique]
  have hdef : (default : Derangement (Fin 2)).1 = Equiv.swap (0 : Fin 2) 1 := by
    apply Equiv.ext
    intro x
    have h0 : (default : Derangement (Fin 2)).1 0 = 1 := by
      have hne := (default : Derangement (Fin 2)).2 0
      omega
    have h1 : (default : Derangement (Fin 2)).1 1 = 0 := by
      have hne := (default : Derangement (Fin 2)).2 1
      omega
    fin_cases x
    · change (default : Derangement (Fin 2)).1 0 = Equiv.swap (0 : Fin 2) 1 0
      rw [h0]; decide
    · change (default : Derangement (Fin 2)).1 1 = Equiv.swap (0 : Fin 2) 1 1
      rw [h1]; decide
  rw [hdef]
  have horb0 : permOrbit (Equiv.swap (0 : Fin 2) 1) 0 = Finset.univ := by
    ext x
    simp only [Finset.mem_univ, iff_true]
    fin_cases x
    · exact mem_permOrbit_self _ _
    · rw [mem_permOrbit_iff]; exact ⟨1, by decide⟩
  have horb1 : permOrbit (Equiv.swap (0 : Fin 2) 1) 1 = Finset.univ := by
    rw [permOrbit_eq_of_mem _ (by rw [horb0]; exact Finset.mem_univ 1), horb0]
  have horbits : permOrbits (Equiv.swap (0 : Fin 2) 1) = {Finset.univ} := by
    ext O
    simp only [permOrbits, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨x, rfl⟩
      fin_cases x
      · simpa using horb0
      · simpa using horb1
    · rintro rfl; exact ⟨0, horb0⟩
  rw [permWeight, horbits, Finset.prod_singleton, Finset.card_univ, Fintype.card_fin]
  have hd2 : d 2 = 2 := by decide
  have hd4 : d 4 = 3 := by decide
  rw [hd2, hd4]
  norm_num

private lemma four_derangement_orbits_card (σ : Derangement (Fin 4)) :
    (permOrbits σ.1).card = 1 ∨ (permOrbits σ.1).card = 2 := by
  have hpos : 0 < (permOrbits σ.1).card :=
    Finset.card_pos.mpr ⟨permOrbit σ.1 0, permOrbit_mem_permOrbits σ.1 0⟩
  have h2le : ∀ O ∈ permOrbits σ.1, 2 ≤ O.card := fun O hO =>
    two_le_card_permOrbit_of_derangement σ hO
  have hsum : ∑ O ∈ permOrbits σ.1, O.card = 4 := by
    simpa using sum_card_permOrbits σ.1
  have h2c : 2 * (permOrbits σ.1).card ≤ 4 := by
    calc 2 * (permOrbits σ.1).card
        = ∑ _ ∈ permOrbits σ.1, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ O ∈ permOrbits σ.1, O.card := Finset.sum_le_sum h2le
      _ = 4 := hsum
  omega

private lemma four_derangement_one_orbit_dvd (σ : Derangement (Fin 4))
    (h1 : (permOrbits σ.1).card = 1) : 8 ∣ permWeight 2 σ.1 := by
  have hsum : ∑ O ∈ permOrbits σ.1, O.card = 4 := by
    simpa using sum_card_permOrbits σ.1
  have h2le : ∀ O ∈ permOrbits σ.1, 2 ≤ O.card := fun O hO =>
    two_le_card_permOrbit_of_derangement σ hO
  have hsum_sub : ∑ O ∈ permOrbits σ.1, (O.card - 1) + (permOrbits σ.1).card = 4 := by
    rw [Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
    calc ∑ O ∈ permOrbits σ.1, (O.card - 1 + 1)
        = ∑ O ∈ permOrbits σ.1, O.card := Finset.sum_congr rfl fun O hO => by
          have := h2le O hO; omega
      _ = 4 := hsum
  have hexp : ∑ O ∈ permOrbits σ.1, (O.card - 1) = 3 := by omega
  have hdvd : (∏ O ∈ permOrbits σ.1, 2 ^ (O.card - 1)) ∣ permWeight 2 σ.1 := by
    rw [permWeight]
    exact Finset.prod_dvd_prod_of_dvd _ _ fun O _ => dvd_mul_right _ _
  rw [Finset.prod_pow_eq_pow_sum, hexp] at hdvd
  simpa using hdvd

private lemma four_derangement_two_orbits_weight (σ : Derangement (Fin 4))
    (h2 : (permOrbits σ.1).card = 2) :
    (∀ O ∈ permOrbits σ.1, O.card = 2) ∧ permWeight 2 σ.1 = 100 := by
  have hsum : ∑ O ∈ permOrbits σ.1, O.card = 4 := by
    simpa using sum_card_permOrbits σ.1
  have h2le : ∀ O ∈ permOrbits σ.1, 2 ≤ O.card := fun O hO =>
    two_le_card_permOrbit_of_derangement σ hO
  have hcard2 : ∀ O ∈ permOrbits σ.1, O.card = 2 := by
    intro O hO
    by_contra hne
    have h3 : 3 ≤ O.card := by have := h2le O hO; omega
    have hsum2 := Finset.add_sum_erase (permOrbits σ.1) Finset.card hO
    have herase_card : ((permOrbits σ.1).erase O).card = 1 := by
      rw [Finset.card_erase_of_mem hO, h2]
    rw [Finset.card_eq_one] at herase_card
    obtain ⟨O₁, hO₁⟩ := herase_card
    have hO₁_mem : O₁ ∈ permOrbits σ.1 :=
      Finset.mem_of_mem_erase (hO₁ ▸ Finset.mem_singleton_self O₁)
    rw [hO₁, Finset.sum_singleton] at hsum2
    have := h2le O₁ hO₁_mem
    omega
  refine ⟨hcard2, ?_⟩
  rw [permWeight]
  have hterm : ∀ O ∈ permOrbits σ.1, 2 ^ (O.card - 1) * (d O.card + (2 - 1) * d (2 * O.card)) = 10 := by
    intro O hO
    rw [hcard2 O hO]
    have hd2 : d 2 = 2 := by decide
    have hd4 : d 4 = 3 := by decide
    rw [hd2, hd4]
    norm_num
  rw [Finset.prod_congr rfl hterm, Finset.prod_const, h2]
  norm_num

private def fourInvOfFin (y : Fin 4) : Equiv.Perm (Fin 4) :=
  match y with
  | 1 => Equiv.swap 0 1 * Equiv.swap 2 3
  | 2 => Equiv.swap 0 2 * Equiv.swap 1 3
  | 3 => Equiv.swap 0 3 * Equiv.swap 1 2
  | 0 => 1

private lemma fourInvOfFin_hne (y : Fin 4) (hy : y ≠ 0) (x : Fin 4) :
    fourInvOfFin y x ≠ x := by
  fin_cases y
  · contradiction
  · fin_cases x <;> decide
  · fin_cases x <;> decide
  · fin_cases x <;> decide

private lemma fourInvOfFin_inv (y : Fin 4) (hy : y ≠ 0) (x : Fin 4) :
    fourInvOfFin y (fourInvOfFin y x) = x := by
  fin_cases y
  · contradiction
  · fin_cases x <;> decide
  · fin_cases x <;> decide
  · fin_cases x <;> decide

private noncomputable def fourTwoOrbitsEquiv :
    { σ : Derangement (Fin 4) // (permOrbits σ.1).card = 2 } ≃ { y : Fin 4 // y ≠ 0 } where
  toFun s := ⟨s.1.1 0, s.1.2 0⟩
  invFun y :=
    let π := fourInvOfFin y.1
    have hne : ∀ x : Fin 4, π x ≠ x := fourInvOfFin_hne y.1 y.2
    have hinv : ∀ x : Fin 4, π (π x) = x := fourInvOfFin_inv y.1 y.2
    have hmp : ∀ x : Fin 4, Function.minimalPeriod π x = 2 := by
      intro x
      have hper : Function.IsPeriodicPt π 2 x := hinv x
      have hdvd := hper.minimalPeriod_dvd
      have hpos := minimalPeriod_perm_pos π x
      have hne1 : Function.minimalPeriod π x ≠ 1 := fun h =>
        hne x (Function.minimalPeriod_eq_one_iff_isFixedPt.mp h)
      have := Nat.le_of_dvd (by omega) hdvd
      omega
    have hcard : (permOrbits π).card = 2 := by
      have h2 : ∀ O ∈ permOrbits π, O.card = 2 := fun O hO => by
        rw [permOrbits, Finset.mem_image] at hO
        obtain ⟨x, _, rfl⟩ := hO
        rw [card_permOrbit, hmp x]
      have hsum : ∑ O ∈ permOrbits π, O.card = 4 := by
        simpa using sum_card_permOrbits π
      rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul] at hsum
      omega
    ⟨⟨π, hne⟩, hcard⟩
  left_inv s := by
    rcases s with ⟨σ, h2⟩
    apply Subtype.ext; apply Subtype.ext
    have horb2 := (four_derangement_two_orbits_weight σ h2).1
    have hinv : ∀ x : Fin 4, σ.1 (σ.1 x) = x := fun x => by
      have hmp : Function.minimalPeriod σ.1 x = 2 := by
        rw [← card_permOrbit]
        exact horb2 (permOrbit σ.1 x) (permOrbit_mem_permOrbits σ.1 x)
      have hper : Function.IsPeriodicPt σ.1 2 x := by
        rw [← hmp]; exact Function.isPeriodicPt_minimalPeriod σ.1 x
      exact hper
    refine Equiv.ext fun x => ?_
    have hy0 : σ.1 0 ≠ 0 := σ.2 0
    have hy_val : (σ.1 0).1 = 1 ∨ (σ.1 0).1 = 2 ∨ (σ.1 0).1 = 3 := by omega
    have hinj : ∀ a b : Fin 4, σ.1 a = σ.1 b → a = b := fun a b h => σ.1.injective h
    have hfix : ∀ a : Fin 4, σ.1 a ≠ a := σ.2
    rcases hy_val with h0 | h0 | h0
    · have hs0 : σ.1 0 = 1 := Fin.ext h0
      have hs1 : σ.1 1 = 0 := by rw [← hs0, hinv 0]
      have hs2 : σ.1 2 = 3 := by
        have ha := hfix 2
        have hb : σ.1 2 ≠ 0 := fun h => absurd (hinj 2 1 (h.trans hs1.symm)) (by decide)
        have hc : σ.1 2 ≠ 1 := fun h => absurd (hinj 2 0 (h.trans hs0.symm)) (by decide)
        omega
      have hs3 : σ.1 3 = 2 := by rw [← hs2, hinv 2]
      change fourInvOfFin (σ.1 0) x = σ.1 x
      rw [hs0]
      fin_cases x <;> simp [fourInvOfFin, hs0, hs1, hs2, hs3] <;> decide
    · have hs0 : σ.1 0 = 2 := Fin.ext h0
      have hs2 : σ.1 2 = 0 := by rw [← hs0, hinv 0]
      have hs1 : σ.1 1 = 3 := by
        have ha := hfix 1
        have hb : σ.1 1 ≠ 0 := fun h => absurd (hinj 1 2 (h.trans hs2.symm)) (by decide)
        have hc : σ.1 1 ≠ 2 := fun h => absurd (hinj 1 0 (h.trans hs0.symm)) (by decide)
        omega
      have hs3 : σ.1 3 = 1 := by rw [← hs1, hinv 1]
      change fourInvOfFin (σ.1 0) x = σ.1 x
      rw [hs0]
      fin_cases x <;> simp [fourInvOfFin, hs0, hs1, hs2, hs3] <;> decide
    · have hs0 : σ.1 0 = 3 := Fin.ext h0
      have hs3 : σ.1 3 = 0 := by rw [← hs0, hinv 0]
      have hs1 : σ.1 1 = 2 := by
        have ha := hfix 1
        have hb : σ.1 1 ≠ 0 := fun h => absurd (hinj 1 3 (h.trans hs3.symm)) (by decide)
        have hc : σ.1 1 ≠ 3 := fun h => absurd (hinj 1 0 (h.trans hs0.symm)) (by decide)
        omega
      have hs2 : σ.1 2 = 1 := by rw [← hs1, hinv 1]
      change fourInvOfFin (σ.1 0) x = σ.1 x
      rw [hs0]
      fin_cases x <;> simp [fourInvOfFin, hs0, hs1, hs2, hs3] <;> decide
  right_inv y := by
    rcases y with ⟨y, hy⟩
    apply Subtype.ext
    change fourInvOfFin y 0 = y
    fin_cases y
    · contradiction
    · decide
    · decide
    · decide

private lemma derangementWeightSum_two_four_decomp :
    ∃ m : ℕ, derangementWeightSum 2 4 = 8 * m + 300 := by
  classical
  rw [derangementWeightSum]
  have hsplit : ∑ σ : Derangement (Fin 4), permWeight 2 σ.1 =
      (∑ σ ∈ Finset.univ.filter (fun σ : Derangement (Fin 4) => (permOrbits σ.1).card = 1),
        permWeight 2 σ.1) +
      (∑ σ ∈ Finset.univ.filter (fun σ : Derangement (Fin 4) => (permOrbits σ.1).card ≠ 1),
        permWeight 2 σ.1) :=
    (Finset.sum_filter_add_sum_filter_not Finset.univ _ _).symm
  have h1 : 8 ∣ ∑ σ ∈ Finset.univ.filter (fun σ : Derangement (Fin 4) =>
      (permOrbits σ.1).card = 1), permWeight 2 σ.1 := by
    refine Finset.dvd_sum fun σ hσ => ?_
    exact four_derangement_one_orbit_dvd σ (Finset.mem_filter.mp hσ).2
  have h2 : ∑ σ ∈ Finset.univ.filter (fun σ : Derangement (Fin 4) =>
      (permOrbits σ.1).card ≠ 1), permWeight 2 σ.1 = 300 := by
    have hconst : ∀ σ ∈ Finset.univ.filter (fun σ : Derangement (Fin 4) =>
        (permOrbits σ.1).card ≠ 1), permWeight 2 σ.1 = 100 := fun σ hσ => by
      have hne := (Finset.mem_filter.mp hσ).2
      rcases four_derangement_orbits_card σ with h | h
      · contradiction
      · exact (four_derangement_two_orbits_weight σ h).2
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
    have hcard : (Finset.univ.filter (fun σ : Derangement (Fin 4) =>
        (permOrbits σ.1).card ≠ 1)).card = 3 := by
      have hsub : (Finset.univ.filter (fun σ : Derangement (Fin 4) =>
          (permOrbits σ.1).card ≠ 1)).card =
          Fintype.card { σ : Derangement (Fin 4) // (permOrbits σ.1).card = 2 } := by
        rw [Fintype.card_subtype]
        congr 1
        ext σ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have := four_derangement_orbits_card σ
        omega
      rw [hsub, Fintype.card_congr fourTwoOrbitsEquiv, Fintype.card_subtype_compl,
        Fintype.card_fin]
      simp
    rw [hcard]
  obtain ⟨m, hm⟩ := h1
  exact ⟨m, by rw [hsplit, hm, h2]⟩

private lemma three_pow_two_pow_modEq_one (e : ℕ) (he : 3 ≤ e) :
    2 ^ e ∣ 3 ^ (2 ^ (e - 1)) - 1 ∧ 1 ≤ 3 ^ (2 ^ (e - 1)) := by
  refine ⟨?_, Nat.one_le_pow _ _ (by omega)⟩
  have hz : ((2 ^ e : ℕ) : ℤ) ∣ (3 : ℤ) ^ (2 ^ (e - 1)) - 1 := by
    induction e, he using Nat.le_induction with
    | base => norm_num
    | succ e he' ih =>
      set x : ℤ := (3 : ℤ) ^ (2 ^ (e - 1))
      have hpow : (3 : ℤ) ^ (2 ^ (e + 1 - 1)) = x ^ 2 := by
        rw [show e + 1 - 1 = e from rfl,
          show e = e - 1 + 1 from (Nat.sub_add_cancel (by omega : 1 ≤ e)).symm, pow_succ, pow_mul]
      rw [hpow]
      have hfac : x ^ 2 - 1 = (x - 1) * (x + 1) := by ring
      have hx_odd : (2 : ℤ) ∣ x + 1 := by
        have h2 : (2 : ℤ) ∣ x - 1 :=
          dvd_trans (by exact_mod_cast dvd_pow_self 2 (by omega : e ≠ 0)) ih
        have heq : x + 1 = (x - 1) + 2 := by ring
        rw [heq]
        exact dvd_add h2 (dvd_refl 2)
      rw [hfac, pow_succ]
      exact mul_dvd_mul ih hx_odd
  have hle : 1 ≤ 3 ^ (2 ^ (e - 1)) := Nat.one_le_pow _ _ (by omega)
  exact_mod_cast (by rwa [Nat.cast_sub hle] : ((2 ^ e : ℕ) : ℤ) ∣ ((3 ^ (2 ^ (e - 1)) - 1 : ℕ) : ℤ))

theorem b_add_two_pow_dvd (n e : ℕ) (he : 3 ≤ e) :
    (2 ^ e : ℤ) ∣ (b (n + 2 ^ e) : ℤ) - (b n : ℤ) := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  set r := 2 ^ (e - 1)
  have hr_ge4 : 4 ≤ r := by
    have : 2 ^ 2 ≤ 2 ^ (e - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    simpa using this
  have hsum_split :
      (∑ K ∈ Finset.range (r + 1), r.choose K * (2 * 2 - 1) ^ (r - K) * derangementWeightSum 2 K) =
      3 ^ r + r.choose 2 * 3 ^ (r - 2) * derangementWeightSum 2 2 +
        r.choose 4 * 3 ^ (r - 4) * derangementWeightSum 2 4 +
        ∑ K ∈ (Finset.range (r + 1)).filter (fun K => K ≠ 0 ∧ K ≠ 1 ∧ K ≠ 2 ∧ K ≠ 4),
          r.choose K * 3 ^ (r - K) * derangementWeightSum 2 K := by
    have h0 : 0 ∈ Finset.range (r + 1) := Finset.mem_range.mpr (by omega)
    have h1 : 1 ∈ (Finset.range (r + 1)).erase 0 :=
      Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩
    have h2 : 2 ∈ ((Finset.range (r + 1)).erase 0).erase 1 :=
      Finset.mem_erase.mpr ⟨by omega, Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩⟩
    have h4 : 4 ∈ (((Finset.range (r + 1)).erase 0).erase 1).erase 2 :=
      Finset.mem_erase.mpr ⟨by omega, Finset.mem_erase.mpr ⟨by omega,
        Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩⟩⟩
    rw [← Finset.add_sum_erase _ _ h0, ← Finset.add_sum_erase _ _ h1,
      ← Finset.add_sum_erase _ _ h2, ← Finset.add_sum_erase _ _ h4]
    have hfilt : ((((Finset.range (r + 1)).erase 0).erase 1).erase 2).erase 4 =
        (Finset.range (r + 1)).filter (fun K => K ≠ 0 ∧ K ≠ 1 ∧ K ≠ 2 ∧ K ≠ 4) := by
      ext K; simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_range]; tauto
    rw [hfilt]
    simp only [Nat.choose_zero_right, Nat.sub_zero, one_mul, derangementWeightSum_zero, mul_one,
      Nat.choose_one_right, derangementWeightSum_one, mul_zero,
      show 2 * 2 - 1 = 3 from rfl]
    ring
  have hdvd_tail : 2 ^ e ∣
      ∑ K ∈ (Finset.range (r + 1)).filter (fun K => K ≠ 0 ∧ K ≠ 1 ∧ K ≠ 2 ∧ K ≠ 4),
        r.choose K * 3 ^ (r - K) * derangementWeightSum 2 K := by
    refine Finset.dvd_sum fun K hK => ?_
    rw [Finset.mem_filter] at hK
    have hK2 : 2 ≤ K := by omega
    have h := prime_pow_dvd_choose_mul_derangement Nat.prime_two (by omega : 1 ≤ e) (by omega : 1 ≤ K)
      (two_factorization_bound hK2 hK.2.2.2.1 hK.2.2.2.2)
    simpa [show 2 * 2 - 1 = 3 from rfl] using h
  have hK2_mod : r.choose 2 * 3 ^ (r - 2) * derangementWeightSum 2 2 ≡ 2 ^ (e - 1) [MOD 2 ^ e] := by
    rw [derangementWeightSum_two_two]
    have hdesc := Nat.descFactorial_eq_factorial_mul_choose r 2
    have hc2 : 2 * r.choose 2 = r * (r - 1) := by
      simpa [Nat.descFactorial_succ, Nat.descFactorial_one, Nat.factorial_two, mul_comm] using hdesc.symm
    have heq : r.choose 2 * 3 ^ (r - 2) * 10 = r * (5 * (r - 1) * 3 ^ (r - 2)) := by
      have : r.choose 2 * 10 = 5 * (2 * r.choose 2) := by ring
      rw [mul_right_comm, this, hc2]; ring
    rw [heq]
    have hodd : (5 * (r - 1) * 3 ^ (r - 2)) % 2 = 1 := by
      have hr_even : 2 ∣ r := dvd_pow_self 2 (by omega : e - 1 ≠ 0)
      have h1 : (r - 1) % 2 = 1 := by omega
      have h2 : (3 ^ (r - 2)) % 2 = 1 := by
        rw [Nat.pow_mod]; norm_num
      rw [Nat.mul_mod, Nat.mul_mod 5, h1, h2]
    have he_eq : 2 ^ e = 2 ^ (e - 1) * 2 := by
      conv_lhs => rw [show e = e - 1 + 1 from (Nat.sub_add_cancel (by omega : 1 ≤ e)).symm, pow_succ]
    change (r * (5 * (r - 1) * 3 ^ (r - 2))) % (2 ^ e) = r % (2 ^ e)
    rw [he_eq, Nat.mul_mod_mul_left, hodd, mul_one]
    exact (Nat.mod_eq_of_lt (lt_mul_of_one_lt_right (pow_pos (by omega) _) (by omega))).symm
  obtain ⟨m, hm⟩ := derangementWeightSum_two_four_decomp
  have hK4_mod : r.choose 4 * 3 ^ (r - 4) * derangementWeightSum 2 4 ≡ 2 ^ (e - 1) [MOD 2 ^ e] := by
    rw [hm, mul_add]
    have h4_fac : (4 : ℕ).factorization 2 = 2 := by
      rw [show (4 : ℕ) = 2 ^ 2 from rfl, Nat.Prime.factorization_pow Nat.prime_two]
      simp
    have hchoose4 : 2 ^ (e - 3) ∣ r.choose 4 := by
      have h := prime_pow_dvd_choose Nat.prime_two (by omega : 1 ≤ e) (by omega : 1 ≤ 4) hr_ge4
      rw [h4_fac, show e - 1 - 2 = e - 3 from by omega] at h
      exact h
    have hpart1 : 2 ^ e ∣ r.choose 4 * 3 ^ (r - 4) * (8 * m) := by
      have he_eq : 2 ^ e = 2 ^ (e - 3) * 8 := by
        conv_lhs => rw [show e = e - 3 + 3 from (Nat.sub_add_cancel he).symm, pow_add]
        norm_num
      rw [he_eq]
      have h8 : 8 ∣ 3 ^ (r - 4) * (8 * m) := ⟨3 ^ (r - 4) * m, by ring⟩
      rw [mul_assoc]
      exact mul_dvd_mul hchoose4 h8
    have hpart2 : r.choose 4 * 3 ^ (r - 4) * 300 ≡ 2 ^ (e - 1) [MOD 2 ^ e] := by
      have hdesc := Nat.descFactorial_eq_factorial_mul_choose r 4
      have hc4 : 24 * r.choose 4 = r * (r - 1) * (r - 2) * (r - 3) := by
        have hf : Nat.factorial 4 = 24 := by decide
        have hd : r.descFactorial 4 = r * (r - 1) * (r - 2) * (r - 3) := by
          simp [Nat.descFactorial_succ, Nat.descFactorial_zero]
          ring
        rw [hf, hd] at hdesc
        exact hdesc.symm
      have hr2_eq : r - 2 = 2 * (2 ^ (e - 2) - 1) := by
        have : r = 2 * 2 ^ (e - 2) := by
          change 2 ^ (e - 1) = 2 * 2 ^ (e - 2)
          rw [show e - 1 = (e - 2) + 1 from by omega, pow_succ, mul_comm]
        have hpos2 : 1 ≤ 2 ^ (e - 2) := Nat.one_le_pow _ _ (by omega)
        omega
      have hmul8 : 8 * (r.choose 4 * 300) =
          8 * (2 ^ (e - 1) * ((2 ^ (e - 2) - 1) * (r - 1) * (r - 3) * 25)) := by
        have h1 : 8 * (r.choose 4 * 300) = (24 * r.choose 4) * 100 := by ring
        rw [h1, hc4, hr2_eq]
        change r * (r - 1) * (2 * (2 ^ (e - 2) - 1)) * (r - 3) * 100 = _
        have h2 : r * (r - 1) * (2 * (2 ^ (e - 2) - 1)) * (r - 3) * 100 =
            (2 ^ (e - 1) * 8) * ((2 ^ (e - 2) - 1) * (r - 1) * (r - 3) * 25) := by
          change 2 ^ (e - 1) * (r - 1) * (2 * (2 ^ (e - 2) - 1)) * (r - 3) * 100 = _
          ring
        rw [h2]; ring
      have hval := Nat.mul_left_cancel (by omega : 0 < 8) hmul8
      have hprod : r.choose 4 * 3 ^ (r - 4) * 300 =
          r * ((2 ^ (e - 2) - 1) * (r - 1) * (r - 3) * 25 * 3 ^ (r - 4)) := by
        rw [mul_right_comm, hval]; ring
      rw [hprod]
      have hodd : ((2 ^ (e - 2) - 1) * (r - 1) * (r - 3) * 25 * 3 ^ (r - 4)) % 2 = 1 := by
        have h2e2 : 2 ∣ 2 ^ (e - 2) := dvd_pow_self 2 (by omega : e - 2 ≠ 0)
        have h2r : 2 ∣ r := dvd_pow_self 2 (by omega : e - 1 ≠ 0)
        have ha : (2 ^ (e - 2) - 1) % 2 = 1 := by omega
        have hb : (r - 1) % 2 = 1 := by omega
        have hc : (r - 3) % 2 = 1 := by omega
        have hd : (3 ^ (r - 4)) % 2 = 1 := by rw [Nat.pow_mod]; norm_num
        rw [Nat.mul_mod, Nat.mul_mod _ 25, Nat.mul_mod _ (r - 3), Nat.mul_mod _ (r - 1),
          ha, hb, hc, hd]
      have he_eq : 2 ^ e = 2 ^ (e - 1) * 2 := by
        conv_lhs => rw [show e = e - 1 + 1 from (Nat.sub_add_cancel (by omega : 1 ≤ e)).symm, pow_succ]
      change (r * ((2 ^ (e - 2) - 1) * (r - 1) * (r - 3) * 25 * 3 ^ (r - 4))) % (2 ^ e) =
        r % (2 ^ e)
      rw [he_eq, Nat.mul_mod_mul_left, hodd, mul_one]
      exact (Nat.mod_eq_of_lt (lt_mul_of_one_lt_right (pow_pos (by omega) _) (by omega))).symm
    have h0_mod : r.choose 4 * 3 ^ (r - 4) * (8 * m) ≡ 0 [MOD 2 ^ e] :=
      Nat.modEq_zero_iff_dvd.mpr hpart1
    simpa using h0_mod.add hpart2
  have hK24 : 2 ^ e ∣
      r.choose 2 * 3 ^ (r - 2) * derangementWeightSum 2 2 +
        r.choose 4 * 3 ^ (r - 4) * derangementWeightSum 2 4 := by
    rw [← Nat.modEq_zero_iff_dvd]
    have hsum24 := hK2_mod.add hK4_mod
    have h2e : 2 ^ (e - 1) + 2 ^ (e - 1) = 2 ^ e := by
      conv_rhs => rw [show e = e - 1 + 1 from (Nat.sub_add_cancel (by omega : 1 ≤ e)).symm, pow_succ]
      ring
    rw [h2e] at hsum24
    exact hsum24.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl _))
  have hM_nat : 2 ^ e ∣ Fintype.card (Fix₀ (2 ^ e) (2 ^ (e - 1))) - 1 ∧
      1 ≤ Fintype.card (Fix₀ (2 ^ e) (2 ^ (e - 1))) := by
    rw [card_fix₀_eq_choose_sum 2 e (by omega), hsum_split]
    obtain ⟨h3_dvd, h3_le⟩ := three_pow_two_pow_modEq_one e he
    change 1 ≤ 3 ^ r at h3_le
    refine ⟨?_, by omega⟩
    have hsub_eq : 3 ^ r + r.choose 2 * 3 ^ (r - 2) * derangementWeightSum 2 2 +
        r.choose 4 * 3 ^ (r - 4) * derangementWeightSum 2 4 +
        ∑ K ∈ (Finset.range (r + 1)).filter (fun K => K ≠ 0 ∧ K ≠ 1 ∧ K ≠ 2 ∧ K ≠ 4),
          r.choose K * 3 ^ (r - K) * derangementWeightSum 2 K - 1 =
        (3 ^ r - 1) + (r.choose 2 * 3 ^ (r - 2) * derangementWeightSum 2 2 +
          r.choose 4 * 3 ^ (r - 4) * derangementWeightSum 2 4) +
        ∑ K ∈ (Finset.range (r + 1)).filter (fun K => K ≠ 0 ∧ K ≠ 1 ∧ K ≠ 2 ∧ K ≠ 4),
          r.choose K * 3 ^ (r - K) * derangementWeightSum 2 K := by omega
    rw [hsub_eq]
    exact dvd_add (dvd_add h3_dvd hK24) hdvd_tail
  have hM_dvd : ((2 ^ e : ℕ) : ℤ) ∣ (Fintype.card (Fix₀ (2 ^ e) (2 ^ (e - 1))) : ℤ) - 1 := by
    have hM_z : ((2 ^ e : ℕ) : ℤ) ∣ ((Fintype.card (Fix₀ (2 ^ e) (2 ^ (e - 1))) - 1 : ℕ) : ℤ) :=
      Int.natCast_dvd_natCast.mpr hM_nat.1
    rwa [Nat.cast_sub hM_nat.2, Nat.cast_one] at hM_z
  have hmod_z : ((2 ^ e : ℕ) : ℤ) ∣
      (b (n + 2 ^ e) : ℤ) - (b n : ℤ) * (Fintype.card (Fix₀ (2 ^ e) (2 ^ (e - 1))) : ℤ) := by
    have hmod' : (b (n + 2 ^ e) : ℤ) ≡
        ((b n * Fintype.card (Fix₀ (2 ^ e) (2 ^ (e - 1))) : ℕ) : ℤ) [ZMOD 2 ^ e] := by
      exact_mod_cast (b_add_prime_pow_modEq n 2 e (by omega))
    rw [Int.ModEq, Int.emod_eq_emod_iff_emod_sub_eq_zero, ← Int.dvd_iff_emod_eq_zero] at hmod'
    push_cast at hmod'
    exact hmod'
  have hsum_id : (b (n + 2 ^ e) : ℤ) - (b n : ℤ) =
      ((b (n + 2 ^ e) : ℤ) - (b n : ℤ) * (Fintype.card (Fix₀ (2 ^ e) (2 ^ (e - 1))) : ℤ)) +
      (b n : ℤ) * ((Fintype.card (Fix₀ (2 ^ e) (2 ^ (e - 1))) : ℤ) - 1) := by ring
  push_cast at hmod_z hM_dvd ⊢
  rw [hsum_id]
  exact dvd_add hmod_z (dvd_mul_of_dvd_right hM_dvd _)

end WeightCongruence

section CRTAssembly

private lemma b_add_mul_odd_prime_pow_dvd (m n p e : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (he : 1 ≤ e) :
    (p ^ e : ℤ) ∣ (b (n + m * p ^ e) : ℤ) - (-1 : ℤ) ^ m * (b n : ℤ) := by
  induction m generalizing n with
  | zero => simp
  | succ m ih =>
    have h1 := b_add_odd_prime_pow_dvd (n + m * p ^ e) p e hp hp2 he
    have h2 := ih n
    have hid : (b (n + (m + 1) * p ^ e) : ℤ) - (-1 : ℤ) ^ (m + 1) * (b n : ℤ) =
        ((b (n + m * p ^ e + p ^ e) : ℤ) + (b (n + m * p ^ e) : ℤ)) -
        ((b (n + m * p ^ e) : ℤ) - (-1 : ℤ) ^ m * (b n : ℤ)) := by
      rw [show n + (m + 1) * p ^ e = n + m * p ^ e + p ^ e from by ring, pow_succ]
      ring
    rw [hid]
    exact dvd_sub h1 h2

private lemma b_add_mul_two_dvd (m n : ℕ) : (2 : ℤ) ∣ (b (n + m * 2) : ℤ) - (b n : ℤ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 := b_add_two_dvd (n + m * 2)
    have hid : (b (n + (m + 1) * 2) : ℤ) - (b n : ℤ) =
        ((b (n + m * 2 + 2) : ℤ) - (b (n + m * 2) : ℤ)) + ((b (n + m * 2) : ℤ) - (b n : ℤ)) := by
      rw [show n + (m + 1) * 2 = n + m * 2 + 2 from by ring]
      ring
    rw [hid]
    exact dvd_add h1 ih

private lemma b_add_mul_two_pow_dvd (m n e : ℕ) (he : 3 ≤ e) :
    (2 ^ e : ℤ) ∣ (b (n + m * 2 ^ e) : ℤ) - (b n : ℤ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 := b_add_two_pow_dvd (n + m * 2 ^ e) e he
    have hid : (b (n + (m + 1) * 2 ^ e) : ℤ) - (b n : ℤ) =
        ((b (n + m * 2 ^ e + 2 ^ e) : ℤ) - (b (n + m * 2 ^ e) : ℤ)) +
        ((b (n + m * 2 ^ e) : ℤ) - (b n : ℤ)) := by
      rw [show n + (m + 1) * 2 ^ e = n + m * 2 ^ e + 2 ^ e from by ring]
      ring
    rw [hid]
    exact dvd_add h1 ih

private lemma int_dvd_of_prime_pow_dvd {k : ℕ} (hk : 1 ≤ k) {z : ℤ}
    (h : ∀ p ∈ k.primeFactors, (p ^ (k.factorization p) : ℤ) ∣ z) : (k : ℤ) ∣ z := by
  have hk_eq : (k : ℤ) = ∏ p ∈ k.primeFactors, (p ^ (k.factorization p) : ℤ) := by
    exact_mod_cast (Nat.prod_factorization_pow_eq_self (by omega : k ≠ 0)).symm
  rw [hk_eq]
  refine Finset.prod_dvd_of_coprime ?_ h
  intro p hp q hq hpq
  have hc : IsCoprime (((p ^ k.factorization p : ℕ) : ℤ)) (((q ^ k.factorization q : ℕ) : ℤ)) :=
    (((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
      (Nat.prime_of_mem_primeFactors hq)).mpr hpq).pow (k.factorization p)
      (k.factorization q)).isCoprime
  simpa using hc

private lemma odd_case_dvd {k n : ℕ} (hk : 1 ≤ k) (hodd : k % 2 = 1) :
    (k : ℤ) ∣ (b (n + k) : ℤ) + (b n : ℤ) := by
  refine int_dvd_of_prime_pow_dvd hk fun p hp => ?_
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hp_dvd : p ∣ k := Nat.dvd_of_mem_primeFactors hp
  have hp2 : p ≠ 2 := by
    intro h2; subst h2; omega
  have he : 1 ≤ k.factorization p :=
    Nat.Prime.factorization_pos_of_dvd hp_prime (by omega : k ≠ 0) hp_dvd
  have hpow_dvd : p ^ (k.factorization p) ∣ k := Nat.ordProj_dvd k p
  set m := k / p ^ (k.factorization p)
  have hm_eq : k = m * p ^ (k.factorization p) := (Nat.div_mul_cancel hpow_dvd).symm
  have hm_odd : m % 2 = 1 := by
    by_contra hm_even
    have h2m : 2 ∣ m := by omega
    have h2k : 2 ∣ k := dvd_trans h2m ⟨p ^ (k.factorization p), hm_eq⟩
    omega
  have hmul := b_add_mul_odd_prime_pow_dvd m n p (k.factorization p) hp_prime hp2 he
  have hm_neg : (-1 : ℤ) ^ m = -1 := Odd.neg_one_pow (Nat.odd_iff.mpr hm_odd)
  rw [← hm_eq, hm_neg] at hmul
  simpa [sub_neg_eq_add] using hmul

private lemma odd_factor_even_case_dvd {k n p : ℕ} (hk : 1 ≤ k) (heven : 2 ∣ k)
    (hp : p ∈ k.primeFactors) (hp2 : p ≠ 2) :
    (p ^ (k.factorization p) : ℤ) ∣ (b (n + k) : ℤ) - (b n : ℤ) := by
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hp_dvd : p ∣ k := Nat.dvd_of_mem_primeFactors hp
  have he : 1 ≤ k.factorization p :=
    Nat.Prime.factorization_pos_of_dvd hp_prime (by omega : k ≠ 0) hp_dvd
  have hpow_dvd : p ^ (k.factorization p) ∣ k := Nat.ordProj_dvd k p
  set m := k / p ^ (k.factorization p)
  have hm_eq : k = m * p ^ (k.factorization p) := (Nat.div_mul_cancel hpow_dvd).symm
  have h2m : 2 ∣ m := by
    have hcop : Nat.Coprime 2 (p ^ (k.factorization p)) :=
      ((Nat.coprime_primes Nat.prime_two hp_prime).mpr hp2.symm).pow_right _
    exact hcop.dvd_of_dvd_mul_right (hm_eq ▸ heven)
  have hmul := b_add_mul_odd_prime_pow_dvd m n p (k.factorization p) hp_prime hp2 he
  have hm_even : (-1 : ℤ) ^ m = 1 := (even_iff_two_dvd.mpr h2m).neg_one_pow
  rw [← hm_eq, hm_even, one_mul] at hmul
  exact hmul

private lemma even_case_dvd {k n : ℕ} (hk : 1 ≤ k) (hmod8 : k % 8 = 0 ∨ k % 8 = 2 ∨ k % 8 = 6) :
    (k : ℤ) ∣ (b (n + k) : ℤ) - (b n : ℤ) := by
  have heven : 2 ∣ k := by omega
  refine int_dvd_of_prime_pow_dvd hk fun p hp => ?_
  by_cases hp2 : p = 2
  · subst hp2
    rcases hmod8 with h0 | h2 | h6
    · have h8 : 2 ^ 3 ∣ k := ⟨k / 8, by omega⟩
      have h3le : 3 ≤ k.factorization 2 :=
        (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by omega : k ≠ 0)).mp h8
      have hpow_dvd : 2 ^ (k.factorization 2) ∣ k := Nat.ordProj_dvd k 2
      set m := k / 2 ^ (k.factorization 2)
      have hm_eq : k = m * 2 ^ (k.factorization 2) := (Nat.div_mul_cancel hpow_dvd).symm
      simpa [← hm_eq] using b_add_mul_two_pow_dvd m n (k.factorization 2) h3le
    · have h4ndvd : ¬ 2 ^ 2 ∣ k := by omega
      have hlt2 : k.factorization 2 < 2 := by
        by_contra hge
        exact h4ndvd
          ((Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by omega : k ≠ 0)).mpr (by omega))
      have he1 : k.factorization 2 = 1 := by
        have hpos := Nat.Prime.factorization_pos_of_dvd Nat.prime_two (by omega : k ≠ 0) heven
        omega
      rw [he1, pow_one]
      have hk2 : k = (k / 2) * 2 := by omega
      simpa [← hk2] using b_add_mul_two_dvd (k / 2) n
    · have h4ndvd : ¬ 2 ^ 2 ∣ k := by omega
      have hlt2 : k.factorization 2 < 2 := by
        by_contra hge
        exact h4ndvd
          ((Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by omega : k ≠ 0)).mpr (by omega))
      have he1 : k.factorization 2 = 1 := by
        have hpos := Nat.Prime.factorization_pos_of_dvd Nat.prime_two (by omega : k ≠ 0) heven
        omega
      rw [he1, pow_one]
      have hk2 : k = (k / 2) * 2 := by omega
      simpa [← hk2] using b_add_mul_two_dvd (k / 2) n
  · exact odd_factor_even_case_dvd hk heven hp hp2

private lemma mod4_case_dvd {k n : ℕ} (hmod8 : k % 8 = 4) :
    (k : ℤ) ∣ 2 * ((b (n + k) : ℤ) - (b n : ℤ)) := by
  have hk : 1 ≤ k := by omega
  have heven : 2 ∣ k := by omega
  refine int_dvd_of_prime_pow_dvd hk fun p hp => ?_
  by_cases hp2 : p = 2
  · subst hp2
    have h8ndvd : ¬ 2 ^ 3 ∣ k := by omega
    have hlt3 : k.factorization 2 < 3 := by
      by_contra hge
      exact h8ndvd
        ((Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by omega : k ≠ 0)).mpr (by omega))
    have h4dvd : 2 ^ 2 ∣ k := by omega
    have h2le : 2 ≤ k.factorization 2 :=
      (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by omega : k ≠ 0)).mp h4dvd
    have he2 : k.factorization 2 = 2 := by omega
    rw [he2]
    have hk2 : k = (k / 2) * 2 := by omega
    have hdvd2 := b_add_mul_two_dvd (k / 2) n
    rw [← hk2] at hdvd2
    rw [pow_two]
    exact mul_dvd_mul_left (2 : ℤ) hdvd2
  · exact dvd_mul_of_dvd_right (odd_factor_even_case_dvd hk heven hp hp2) 2

theorem solution_main :
    (∀ k : ℕ, 1 ≤ k → k % 2 = 1 → ∀ n : ℕ, ∃ z : ℤ,
      OMA.S_oeis_a028342.a (n + k) + OMA.S_oeis_a028342.a n = k * z) ∧
    (∀ k : ℕ, 1 ≤ k → (k % 8 = 0 ∨ k % 8 = 2 ∨ k % 8 = 6) →
      ∀ n : ℕ, ∃ z : ℤ, OMA.S_oeis_a028342.a (n + k) - OMA.S_oeis_a028342.a n = k * z) ∧
    (∀ k : ℕ, k % 8 = 4 → ∀ n : ℕ, ∃ z : ℤ,
      2 * (OMA.S_oeis_a028342.a (n + k) - OMA.S_oeis_a028342.a n) = k * z) := by
  refine ⟨?_, ?_, ?_⟩
  · intro k hk hodd n
    obtain ⟨z, hz⟩ := odd_case_dvd hk hodd (n := n)
    refine ⟨z, ?_⟩
    rw [a_eq_b, a_eq_b]
    exact_mod_cast hz
  · intro k hk hmod8 n
    obtain ⟨z, hz⟩ := even_case_dvd hk hmod8 (n := n)
    refine ⟨z, ?_⟩
    rw [a_eq_b, a_eq_b]
    exact_mod_cast hz
  · intro k hmod8 n
    obtain ⟨z, hz⟩ := mod4_case_dvd hmod8 (n := n)
    refine ⟨z, ?_⟩
    rw [a_eq_b, a_eq_b]
    exact_mod_cast hz

end CRTAssembly

end Gemini3OeisA028342

theorem OMA.solution : type_of% @OMA.S_oeis_a028342.main :=
  Gemini3OeisA028342.solution_main
