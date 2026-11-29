import OMAStatements.S_mo_478827

namespace MO478827
open Finset OMA.S_mo_478827

/-- Mass of `Bin(k-1, p)` at `j`. -/
noncomputable def a (k : ℕ) (p : ℝ) (j : ℕ) : ℝ :=
  ((k - 1).choose j : ℝ) * p ^ j * (1 - p) ^ (k - 1 - j)

/-- Indicator of `(1+g) x - l y < g k`. -/
noncomputable def h (k : ℕ) (g l : ℝ) (x y : ℕ) : ℝ :=
  if (1 + g) * x - l * y < g * k then 1 else 0

noncomputable def S (k : ℕ) (g l p : ℝ) : ℝ :=
  ∑ x ∈ range k, ∑ y ∈ range k, a k p x * a k p y *
    ((1 - p) * (2 * h k g l x y - h k g l (x + 1) y - h k g l x (y + 1)) +
      p * (h k g l (x + 1) y + h k g l x (y + 1) - 2 * h k g l (x + 1) (y + 1)))

/-- Explicit derivative of the `Bin(n+1,p)` mass at `j`. -/
noncomputable def B' (n : ℕ) (p : ℝ) (j : ℕ) : ℝ :=
  ((n + 1).choose j : ℝ) * (j * p ^ (j - 1) * (1 - p) ^ (n + 1 - j)
    - p ^ j * ((n + 1 - j : ℕ) * (1 - p) ^ (n + 1 - j - 1)))

theorem hasDerivAt_bin (n : ℕ) (p : ℝ) (j : ℕ) :
    HasDerivAt (fun p : ℝ => binPMF (n + 1) p j) (B' n p j) p := by
  unfold binPMF B'
  have h1 : HasDerivAt (fun p : ℝ => p ^ j) (j * p ^ (j - 1)) p := by
    simpa using hasDerivAt_pow j p
  have h0 : HasDerivAt (fun p : ℝ => 1 - p) (-1) p := by
    simpa using (hasDerivAt_id p).const_sub 1
  have h2 : HasDerivAt (fun p : ℝ => (1 - p) ^ (n + 1 - j))
      (((n + 1 - j : ℕ) : ℝ) * (1 - p) ^ (n + 1 - j - 1) * (-1)) p := h0.fun_pow (n + 1 - j)
  have h3 : HasDerivAt (fun p : ℝ => ((n + 1).choose j : ℝ) * (p ^ j * (1 - p) ^ (n + 1 - j)))
      (((n + 1).choose j : ℝ) * (j * p ^ (j - 1) * (1 - p) ^ (n + 1 - j) +
        p ^ j * (((n + 1 - j : ℕ) : ℝ) * (1 - p) ^ (n + 1 - j - 1) * (-1)))) p :=
    (h1.fun_mul h2).const_mul _
  have e : (fun p : ℝ => ((n + 1).choose j : ℝ) * p ^ j * (1 - p) ^ (n + 1 - j)) =
      fun p : ℝ => ((n + 1).choose j : ℝ) * (p ^ j * (1 - p) ^ (n + 1 - j)) := by
    funext q; ring
  rw [e]
  refine h3.congr_deriv ?_
  ring

/-- Summation core: `∑ c_j B'_j = (n+1) ∑ (c_{j+1} - c_j) a_j`. -/
theorem Dsum (n : ℕ) (p : ℝ) (c : ℕ → ℝ) :
    ∑ j ∈ range (n + 2), c j * B' n p j =
      (n + 1 : ℝ) * ∑ j ∈ range (n + 1), (c (j + 1) - c j) * a (n + 1) p j := by
  have e1 : ∑ j ∈ range (n + 2), c j * (((n + 1).choose j : ℝ) * (j * p ^ (j - 1) * (1 - p) ^ (n + 1 - j)))
      = (n + 1 : ℝ) * ∑ j ∈ range (n + 1), c (j + 1) * a (n + 1) p j := by
    rw [sum_range_succ', mul_sum]
    simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero]
    refine sum_congr rfl fun j hj => ?_
    have hc : ((n + 1).choose (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ) = (n + 1 : ℝ) * (n.choose j : ℝ) := by
      exact_mod_cast (Nat.add_one_mul_choose_eq n j).symm
    simp only [a, Nat.add_sub_cancel, Nat.reduceSubDiff]
    push_cast at hc ⊢
    linear_combination (c (j + 1) * p ^ j * (1 - p) ^ (n - j)) * hc
  have e2 : ∑ j ∈ range (n + 2), c j * (((n + 1).choose j : ℝ) * (p ^ j * ((n + 1 - j : ℕ) * (1 - p) ^ (n + 1 - j - 1))))
      = (n + 1 : ℝ) * ∑ j ∈ range (n + 1), c j * a (n + 1) p j := by
    rw [sum_range_succ, mul_sum]
    simp only [Nat.sub_self, Nat.cast_zero, zero_mul, mul_zero, add_zero]
    refine sum_congr rfl fun j hj => ?_
    have hj' : j ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hj)
    have hc : (n.choose j : ℝ) * (n + 1 : ℝ) = ((n + 1).choose j : ℝ) * ((n + 1 - j : ℕ) : ℝ) := by
      exact_mod_cast Nat.choose_mul_succ_eq n j
    have hs : n + 1 - j - 1 = n - j := by omega
    simp only [a, Nat.add_sub_cancel, hs]
    linear_combination (-(c j * p ^ j * (1 - p) ^ (n - j))) * hc
  calc ∑ j ∈ range (n + 2), c j * B' n p j
      = ∑ j ∈ range (n + 2), c j * (((n + 1).choose j : ℝ) * (j * p ^ (j - 1) * (1 - p) ^ (n + 1 - j)))
        - ∑ j ∈ range (n + 2), c j * (((n + 1).choose j : ℝ) * (p ^ j * ((n + 1 - j : ℕ) * (1 - p) ^ (n + 1 - j - 1)))) := by
        rw [← sum_sub_distrib]; refine sum_congr rfl fun j _ => ?_; unfold B'; ring
    _ = _ := by
        rw [e1, e2, ← mul_sub, ← sum_sub_distrib]
        congr 1; refine sum_congr rfl fun j _ => ?_; ring

/-- Pascal splitting: `∑ d_y B_y = ∑ ((1-p) d_y + p d_{y+1}) a_y`. -/
theorem Bsum (n : ℕ) (p : ℝ) (d : ℕ → ℝ) :
    ∑ y ∈ range (n + 2), d y * binPMF (n + 1) p y =
      ∑ y ∈ range (n + 1), ((1 - p) * d y + p * d (y + 1)) * a (n + 1) p y := by
  have e1 : ∑ y ∈ range (n + 1), p * d (y + 1) * a (n + 1) p y
      = ∑ y ∈ range (n + 2), d y * ((if y = 0 then 0 else ((n.choose (y - 1) : ℝ))) * p ^ y * (1 - p) ^ (n + 1 - y)) := by
    rw [sum_range_succ' _ (n + 1)]
    simp only [if_true, zero_mul, mul_zero, add_zero]
    refine sum_congr rfl fun y _ => ?_
    simp only [a, Nat.add_sub_cancel, Nat.succ_ne_zero, if_false, Nat.reduceSubDiff, pow_succ]
    ring
  have e2 : ∑ y ∈ range (n + 1), (1 - p) * d y * a (n + 1) p y
      = ∑ y ∈ range (n + 2), d y * ((n.choose y : ℝ) * p ^ y * (1 - p) ^ (n + 1 - y)) := by
    rw [sum_range_succ _ (n + 1)]
    simp only [Nat.choose_succ_self, Nat.cast_zero, zero_mul, mul_zero, add_zero]
    refine sum_congr rfl fun y hy => ?_
    have hy' : y ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hy)
    have hs : n + 1 - y = (n - y) + 1 := by omega
    simp only [a, Nat.add_sub_cancel, hs, pow_succ]
    ring
  simp only [add_mul, sum_add_distrib]
  rw [e1, e2, ← sum_add_distrib]
  refine sum_congr rfl fun y _ => ?_
  unfold binPMF
  rcases y with _ | y
  · simp
  · simp only [Nat.succ_ne_zero, if_false, Nat.add_sub_cancel, Nat.choose_succ_succ, Nat.cast_add]
    ring

theorem f_eq (k : ℕ) (g l p : ℝ) :
    f k g l p = ∑ x ∈ range (k + 1), ∑ y ∈ range (k + 1),
      h k g l x y * (binPMF k p x * binPMF k p y) := by
  unfold f
  rw [← sum_range_reflect]
  refine sum_congr rfl fun x hx => ?_
  have hx' : x ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hx)
  refine sum_congr rfl fun y _ => ?_
  have e1 : k + 1 - 1 - x = k - x := by omega
  have e2 : k - (k - x) = x := by omega
  have hb : binPMF k (1 - p) (k - x) = binPMF k p x := by
    unfold binPMF
    rw [Nat.choose_symm hx', e2]
    ring
  have hc : ((k - x : ℕ) : ℝ) = (k : ℝ) - x := by push_cast [Nat.cast_sub hx']; ring
  rw [e1, hb, hc]
  unfold h
  by_cases hh : (1 + g) * (x : ℝ) - l * y < g * k
  · have : (k : ℝ) < (1 + g) * ((k : ℝ) - x) + l * y := by linarith
    simp [hh, this]
  · have : ¬ (k : ℝ) < (1 + g) * ((k : ℝ) - x) + l * y := by intro h'; exact hh (by linarith)
    simp [hh, this]

theorem T1 (n : ℕ) (p : ℝ) (H : ℕ → ℕ → ℝ) :
    ∑ x ∈ range (n + 2), ∑ y ∈ range (n + 2), H x y * (B' n p x * binPMF (n + 1) p y) =
      (n + 1 : ℝ) * ∑ x ∈ range (n + 1), ∑ y ∈ range (n + 1), a (n + 1) p x * a (n + 1) p y *
        ((1 - p) * (H (x + 1) y - H x y) + p * (H (x + 1) (y + 1) - H x (y + 1))) := by
  calc ∑ x ∈ range (n + 2), ∑ y ∈ range (n + 2), H x y * (B' n p x * binPMF (n + 1) p y)
      = ∑ y ∈ range (n + 2), binPMF (n + 1) p y * ∑ x ∈ range (n + 2), H x y * B' n p x := by
        rw [sum_comm]; refine sum_congr rfl fun y _ => ?_
        rw [mul_sum]; refine sum_congr rfl fun x _ => by ring
    _ = ∑ y ∈ range (n + 2), binPMF (n + 1) p y *
          ((n + 1 : ℝ) * ∑ x ∈ range (n + 1), (H (x + 1) y - H x y) * a (n + 1) p x) := by
        refine sum_congr rfl fun y _ => ?_
        rw [Dsum n p (fun x => H x y)]
    _ = (n + 1 : ℝ) * ∑ x ∈ range (n + 1), a (n + 1) p x *
          ∑ y ∈ range (n + 2), (H (x + 1) y - H x y) * binPMF (n + 1) p y := by
        simp only [mul_sum]
        rw [sum_comm]; refine sum_congr rfl fun x _ => ?_
        refine sum_congr rfl fun y _ => by ring
    _ = _ := by
        congr 1; refine sum_congr rfl fun x _ => ?_
        rw [Bsum n p (fun y => H (x + 1) y - H x y), mul_sum]
        refine sum_congr rfl fun y _ => by ring

theorem hasDerivAt_f (n : ℕ) (g l p : ℝ) :
    HasDerivAt (f (n + 1) g l) (-((n : ℝ) + 1) * S (n + 1) g l p) p := by
  have hf : f (n + 1) g l = fun p : ℝ => ∑ x ∈ range (n + 2), ∑ y ∈ range (n + 2),
      h (n + 1) g l x y * (binPMF (n + 1) p x * binPMF (n + 1) p y) := funext (f_eq (n + 1) g l)
  rw [hf]
  have hd : HasDerivAt (fun p : ℝ => ∑ x ∈ range (n + 2), ∑ y ∈ range (n + 2),
      h (n + 1) g l x y * (binPMF (n + 1) p x * binPMF (n + 1) p y))
      (∑ x ∈ range (n + 2), ∑ y ∈ range (n + 2), h (n + 1) g l x y *
        (B' n p x * binPMF (n + 1) p y + binPMF (n + 1) p x * B' n p y)) p := by
    refine HasDerivAt.fun_sum fun x _ => HasDerivAt.fun_sum fun y _ => ?_
    exact ((hasDerivAt_bin n p x).fun_mul (hasDerivAt_bin n p y)).const_mul _
  refine hd.congr_deriv ?_
  have s1 := T1 n p (fun x y => h (n + 1) g l x y)
  have s2 := T1 n p (fun y x => h (n + 1) g l x y)
  have split : ∑ x ∈ range (n + 2), ∑ y ∈ range (n + 2), h (n + 1) g l x y *
        (B' n p x * binPMF (n + 1) p y + binPMF (n + 1) p x * B' n p y)
      = ∑ x ∈ range (n + 2), ∑ y ∈ range (n + 2), h (n + 1) g l x y * (B' n p x * binPMF (n + 1) p y)
        + ∑ y ∈ range (n + 2), ∑ x ∈ range (n + 2), h (n + 1) g l x y * (B' n p y * binPMF (n + 1) p x) := by
    rw [sum_comm (s := range (n + 2)) (t := range (n + 2))
      (f := fun y x => h (n + 1) g l x y * (B' n p y * binPMF (n + 1) p x)), ← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    rw [← sum_add_distrib]; refine sum_congr rfl fun y _ => by ring
  rw [split, s1, s2]
  unfold S
  rw [sum_comm (s := range (n + 1)) (t := range (n + 1))
    (f := fun y x => a (n + 1) p y * a (n + 1) p x *
      ((1 - p) * (h (n + 1) g l x (y + 1) - h (n + 1) g l x y) +
        p * (h (n + 1) g l (x + 1) (y + 1) - h (n + 1) g l (x + 1) y)))]
  rw [← mul_add, ← sum_add_distrib, neg_mul, ← mul_neg, ← sum_neg_distrib]
  congr 1; refine sum_congr rfl fun x _ => ?_
  rw [← sum_add_distrib, ← sum_neg_distrib]; refine sum_congr rfl fun y _ => by ring

/-- Glue: positivity of `S` on the open interval gives the statement. -/
theorem strictAnti_of_S_pos (k : ℕ) (hk : 1 ≤ k) (g l : ℝ)
    (hS : ∀ p : ℝ, 0 < p → p < 1 → 0 < S k g l p) :
    StrictAntiOn (f k g l) (Set.Icc 0 1) := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  refine strictAntiOn_of_deriv_neg (convex_Icc 0 1)
    (fun p _ => (hasDerivAt_f n g l p).continuousAt.continuousWithinAt) fun p hp => ?_
  rw [interior_Icc] at hp
  rw [(hasDerivAt_f n g l p).deriv]
  have := hS p hp.1 hp.2
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  nlinarith

end MO478827

namespace MO478827
open Finset

theorem h_mono {k : ℕ} {g l : ℝ} {x y x' y' : ℕ}
    (hh : (1 + g) * (x' : ℝ) - l * y' ≤ (1 + g) * x - l * y) : h k g l x y ≤ h k g l x' y' := by
  unfold h
  split_ifs with h1 h2
  · exact le_refl _
  · exfalso; linarith
  · exact zero_le_one
  · exact le_refl _

/-- Indicators of the three strips, written with `h`. -/
noncomputable def I1 (k : ℕ) (g l : ℝ) (x y : ℕ) : ℝ := h k g l (x + 1) (y + 1) - h k g l (x + 1) y
noncomputable def I2 (k : ℕ) (g l : ℝ) (x y : ℕ) : ℝ := h k g l x y - h k g l (x + 1) (y + 1)
noncomputable def I3 (k : ℕ) (g l : ℝ) (x y : ℕ) : ℝ := h k g l x (y + 1) - h k g l x y

theorem S_eq (k : ℕ) (g l p : ℝ) :
    S k g l p = ∑ x ∈ range k, ∑ y ∈ range k, a k p x * a k p y *
      (I2 k g l x y + (2 * p - 1) * (I3 k g l x y - I1 k g l x y)) := by
  unfold S I1 I2 I3
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring

theorem I1_nonneg {k : ℕ} {g l : ℝ} (hl : 0 < l) (x y : ℕ) : 0 ≤ I1 k g l x y :=
  sub_nonneg.mpr (h_mono (by push_cast; linarith))

theorem I2_nonneg {k : ℕ} {g l : ℝ} (hlg : l ≤ g) (x y : ℕ) : 0 ≤ I2 k g l x y :=
  sub_nonneg.mpr (h_mono (by push_cast; linarith))

theorem I3_nonneg {k : ℕ} {g l : ℝ} (hl : 0 < l) (x y : ℕ) : 0 ≤ I3 k g l x y :=
  sub_nonneg.mpr (h_mono (by push_cast; linarith))

theorem I1_le_I2 {k : ℕ} {g l : ℝ} (hlg : l ≤ g) (hg : g < 1) (x y : ℕ) :
    I1 k g l x (y + 1) ≤ I2 k g l x y := by
  unfold I1 I2
  have : h k g l (x + 1) (y + 1 + 1) ≤ h k g l x y := h_mono (by push_cast; linarith)
  linarith

theorem I1_cases {k : ℕ} {g l : ℝ} (hl : 0 < l) (x y : ℕ) :
    I1 k g l x y = 0 ∨
      (I1 k g l x y = 1 ∧ (1 + g) * ((x : ℝ) + 1) - l * ((y : ℝ) + 1) < g * k) := by
  unfold I1 h
  push_cast
  split_ifs with h1 h2
  · left; simp
  · right; exact ⟨by simp, h1⟩
  · exfalso; linarith
  · left; simp

theorem cond_imp {g l K X Y : ℝ} (hl : 0 < l) (hlg : l ≤ g) (hg : g < 1) (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hc : (1 + g) * (X + 1) - l * (Y + 1) < g * K) : 2 * (X + 1) < K + Y + 1 := by
  by_contra hneg
  rw [not_lt] at hneg
  have h1 : l * (Y + 1) ≤ g * (Y + 1) := mul_le_mul_of_nonneg_right hlg (by linarith)
  have h2 : g * (K + Y + 1 - (X + 1)) ≤ g * (X + 1) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have h3 : g * (X + 1) < 1 * (X + 1) := mul_lt_mul_of_pos_right hg (by linarith)
  nlinarith

theorem a_succ (n : ℕ) (p : ℝ) (j : ℕ) :
    a (n + 1) p j = (n.choose j : ℝ) * p ^ j * (1 - p) ^ (n - j) := by
  simp [a]

theorem a_pos {n : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {j : ℕ} (hj : j ≤ n) :
    0 < a (n + 1) p j := by
  rw [a_succ]
  have h1 : (0 : ℝ) < (n.choose j : ℝ) := by exact_mod_cast Nat.choose_pos hj
  have h2 : (0 : ℝ) < 1 - p := by linarith
  positivity

theorem a_nonneg {n : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (j : ℕ) : 0 ≤ a (n + 1) p j := by
  rw [a_succ]
  have h2 : (0 : ℝ) < 1 - p := by linarith
  positivity

theorem a_ratio (n : ℕ) (p : ℝ) {x : ℕ} (hx : x ≤ n) :
    a (n + 1) p (x + 1) * ((1 - p) * ((x : ℝ) + 1)) = a (n + 1) p x * (p * ((n : ℝ) - x)) := by
  rcases Nat.lt_or_ge x n with hlt | hge
  · rw [a_succ, a_succ]
    have hc : (n.choose (x + 1) : ℝ) * ((x : ℝ) + 1) = (n.choose x : ℝ) * ((n : ℝ) - x) := by
      have := Nat.choose_succ_right_eq n x
      have h2 : ((n - x : ℕ) : ℝ) = (n : ℝ) - x := Nat.cast_sub hx
      rw [← h2]
      exact_mod_cast this
    have he : n - x = (n - (x + 1)) + 1 := by omega
    rw [he, pow_succ, pow_succ]
    linear_combination (p ^ x * p * (1 - p) ^ (n - (x + 1)) * (1 - p)) * hc
  · have : x = n := le_antisymm hx hge
    subst this
    simp [a_succ]

theorem P_pos (p K u Y : ℝ) (hp : 1 / 2 < p) (hp1 : p < 1) (hY0 : 0 < Y) (hYK : Y < K)
    (hu : 0 ≤ u) (hU : 2 * u ≤ K + Y) :
    0 < (1 - p) ^ 2 * Y * u + (2 * p - 1) * p * (K - Y) * (p * K - u) := by
  have hc : 0 < 2 * p - 1 := by linarith
  have hK : 0 < K := by linarith
  have hq : 0 < 1 - p := by linarith
  by_cases hκ : 0 ≤ (1 - p) ^ 2 * Y - (2 * p - 1) * p * (K - Y)
  · have e : (1 - p) ^ 2 * Y * u + (2 * p - 1) * p * (K - Y) * (p * K - u)
        = u * ((1 - p) ^ 2 * Y - (2 * p - 1) * p * (K - Y)) + (2 * p - 1) * p ^ 2 * K * (K - Y) := by
      ring
    rw [e]
    have t1 : 0 ≤ u * ((1 - p) ^ 2 * Y - (2 * p - 1) * p * (K - Y)) := mul_nonneg hu hκ
    have t2 : 0 < (2 * p - 1) * p ^ 2 * K * (K - Y) := by
      have : 0 < K - Y := by linarith
      positivity
    linarith
  · rw [not_le] at hκ
    have h1 : 0 ≤ (u - (K + Y) / 2) * ((1 - p) ^ 2 * Y - (2 * p - 1) * p * (K - Y)) :=
      mul_nonneg_of_nonpos_of_nonpos (by linarith) hκ.le
    have key : 0 < (1 - p) ^ 2 * Y * (K + Y) + (2 * p - 1) * p * (K - Y) * ((2 * p - 1) * K - Y) := by
      by_cases hY : Y ≤ (2 * p - 1) * K
      · have t1 : 0 < (1 - p) ^ 2 * Y * (K + Y) := by positivity
        have t2 : 0 ≤ (2 * p - 1) * p * (K - Y) * ((2 * p - 1) * K - Y) := by
          have a1 : 0 ≤ K - Y := by linarith
          have a2 : 0 ≤ (2 * p - 1) * K - Y := by linarith
          have a3 : 0 ≤ (2 * p - 1) * p := by positivity
          exact mul_nonneg (mul_nonneg a3 a1) a2
        linarith
      · rw [not_le] at hY
        have q1 : (K - Y) * (Y - (2 * p - 1) * K) ≤ ((1 - p) * K) ^ 2 := by
          nlinarith [sq_nonneg ((K - Y) - (Y - (2 * p - 1) * K))]
        have q2 : (2 * p - 1) * K * (K + (2 * p - 1) * K) ≤ Y * (K + Y) := by
          have b1 : 0 ≤ (Y - (2 * p - 1) * K) * K := by nlinarith
          have b2 : 0 ≤ (Y - (2 * p - 1) * K) * (Y + (2 * p - 1) * K) := by
            have : 0 ≤ (2 * p - 1) * K := by positivity
            nlinarith
          nlinarith
        have t1 := mul_le_mul_of_nonneg_left q2 (sq_nonneg (1 - p))
        have t2 := mul_le_mul_of_nonneg_left q1 (show 0 ≤ (2 * p - 1) * p by positivity)
        have t3 : 0 < (1 - p) ^ 2 * (2 * p - 1) * K ^ 2 * p := by positivity
        nlinarith
    nlinarith

end MO478827

namespace MO478827
open Finset

theorem a_top (n : ℕ) (p : ℝ) : a (n + 1) p (n + 1) = 0 := by simp [a_succ]

theorem nat_cond {n x y : ℕ} {g l : ℝ} (hl : 0 < l) (hlg : l ≤ g) (hg : g < 1)
    (hc : (1 + g) * ((x : ℝ) + 1) - l * ((y : ℝ) + 1) < g * ((n + 1 : ℕ) : ℝ)) :
    2 * (x + 1) ≤ n + 1 + y := by
  have := cond_imp hl hlg hg (Nat.cast_nonneg x) (Nat.cast_nonneg y) hc
  have h2 : (2 * (x + 1) : ℕ) < n + 1 + y + 1 := by exact_mod_cast this
  omega

theorem exists_ordinary (n : ℕ) {g l : ℝ} (hl : 0 < l) (hlg : l ≤ g) (hg : g < 1) :
    ∃ x y, x ≤ n ∧ y ≤ n ∧ I2 (n + 1) g l x y = 1 := by
  have hg0 : 0 < g := lt_of_lt_of_le hl hlg
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hex : ∃ m : ℕ, ¬ ((1 + g) * (m : ℝ) < g * ((n : ℝ) + 1)) :=
    ⟨n + 1, by push_cast; nlinarith⟩
  classical
  have hm1 : ¬ ((1 + g) * ((Nat.find hex : ℕ) : ℝ) < g * ((n : ℝ) + 1)) := Nat.find_spec hex
  have hm0 : Nat.find hex ≠ 0 := by
    intro h0
    rw [h0] at hm1
    apply hm1
    simp only [Nat.cast_zero, mul_zero]
    positivity
  obtain ⟨x0, hx0⟩ : ∃ x0, Nat.find hex = x0 + 1 := Nat.exists_eq_succ_of_ne_zero hm0
  have hP : (1 + g) * (x0 : ℝ) < g * ((n : ℝ) + 1) := by
    have := Nat.find_min hex (m := x0) (by omega)
    exact not_not.mp this
  have hle : Nat.find hex ≤ n + 1 := Nat.find_min' hex (by push_cast; nlinarith)
  rw [hx0] at hm1
  push_cast at hm1
  rw [not_lt] at hm1
  by_cases hc : (1 + g) * ((x0 : ℝ) + 1) - l < g * ((n : ℝ) + 1)
  · have hx1 : x0 + 1 < n + 1 := by
      have h3 : (1 + g) * ((x0 : ℝ) + 1) < (1 + g) * ((n : ℝ) + 1) := by nlinarith
      have h4 : ((x0 : ℝ) + 1) < (n : ℝ) + 1 := lt_of_mul_lt_mul_left h3 (by linarith)
      exact_mod_cast h4
    refine ⟨x0 + 1, 1, by omega, by omega, ?_⟩
    unfold I2 h
    push_cast
    split_ifs with h1 h2
    · exfalso; linarith
    · norm_num
    · exfalso; linarith
    · exfalso; linarith
  · rw [not_lt] at hc
    refine ⟨x0, 0, by omega, by omega, ?_⟩
    unfold I2 h
    push_cast
    split_ifs with h1 h2
    · exfalso; linarith
    · norm_num
    · exfalso; linarith
    · exfalso; linarith

theorem br0_pos (n : ℕ) {p : ℝ} (hp : 1 / 2 < p) (hp1 : p < 1) {x : ℕ} (hx : x ≤ n)
    (h2 : 2 * (x + 1) ≤ n + 1) :
    0 < (2 * p - 1) * (a (n + 1) p (x + 1) * a (n + 1) p 0 - a (n + 1) p x * a (n + 1) p 0) := by
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < 1 - p := by linarith
  have r := a_ratio n p hx
  have A0 := a_pos hp0 hp1 (Nat.zero_le n)
  have Ax := a_pos hp0 hp1 hx
  have h2' : (2 : ℝ) * ((x : ℝ) + 1) ≤ (n : ℝ) + 1 := by exact_mod_cast h2
  have hlt : (1 - p) * ((x : ℝ) + 1) < p * ((n : ℝ) - x) := by
    have : 0 < (p - 1 / 2) * ((n : ℝ) + 1) := mul_pos (by linarith) (by positivity)
    nlinarith
  have hq : 0 < (1 - p) * ((x : ℝ) + 1) := by positivity
  have hgt : a (n + 1) p x < a (n + 1) p (x + 1) := by
    by_contra hh
    rw [not_lt] at hh
    nlinarith [mul_le_mul_of_nonneg_right hh hq.le, mul_lt_mul_of_pos_left hlt Ax]
  have : 0 < a (n + 1) p (x + 1) * a (n + 1) p 0 - a (n + 1) p x * a (n + 1) p 0 := by
    nlinarith [mul_pos (sub_pos.mpr hgt) A0]
  exact mul_pos (by linarith) this

theorem br1_pos (n : ℕ) {p : ℝ} (hp : 1 / 2 < p) (hp1 : p < 1) {x y : ℕ} (hx : x ≤ n) (hy : y < n)
    (h2 : 2 * (x + 1) ≤ n + 1 + (y + 1)) :
    0 < a (n + 1) p x * a (n + 1) p y + (2 * p - 1) * (a (n + 1) p (x + 1) * a (n + 1) p (y + 1))
      - (2 * p - 1) * (a (n + 1) p x * a (n + 1) p (y + 1)) := by
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < 1 - p := by linarith
  have r1 := a_ratio n p hx
  have r2 := a_ratio n p hy.le
  have hA := a_pos hp0 hp1 hx
  have hB := a_pos hp0 hp1 (show y + 1 ≤ n by omega)
  have hy' : (y : ℝ) < n := by exact_mod_cast hy
  have h2' : (2 : ℝ) * ((x : ℝ) + 1) ≤ (n : ℝ) + 1 + ((y : ℝ) + 1) := by exact_mod_cast h2
  have hP := P_pos p ((n : ℝ) + 1) ((x : ℝ) + 1) ((y : ℝ) + 1) hp hp1 (by positivity) (by linarith)
    (by positivity) (by linarith)
  have hny : (0 : ℝ) < (n : ℝ) - y := by linarith
  have hQ : 0 < p * ((n : ℝ) - y) * ((1 - p) * ((x : ℝ) + 1)) := by positivity
  have key : p * ((n : ℝ) - y) * ((1 - p) * ((x : ℝ) + 1)) *
      (a (n + 1) p x * a (n + 1) p y + (2 * p - 1) * (a (n + 1) p (x + 1) * a (n + 1) p (y + 1))
        - (2 * p - 1) * (a (n + 1) p x * a (n + 1) p (y + 1)))
      = a (n + 1) p x * a (n + 1) p (y + 1) *
        ((1 - p) ^ 2 * ((y : ℝ) + 1) * ((x : ℝ) + 1) +
          (2 * p - 1) * p * (((n : ℝ) + 1) - ((y : ℝ) + 1)) * (p * ((n : ℝ) + 1) - ((x : ℝ) + 1))) := by
    linear_combination ((2 * p - 1) * a (n + 1) p (y + 1) * p * ((n : ℝ) - y)) * r1
      - (a (n + 1) p x * (1 - p) * ((x : ℝ) + 1)) * r2
  have hpos : 0 < p * ((n : ℝ) - y) * ((1 - p) * ((x : ℝ) + 1)) *
      (a (n + 1) p x * a (n + 1) p y + (2 * p - 1) * (a (n + 1) p (x + 1) * a (n + 1) p (y + 1))
        - (2 * p - 1) * (a (n + 1) p x * a (n + 1) p (y + 1))) := by
    rw [key]; exact mul_pos (mul_pos hA hB) hP
  by_contra hh
  rw [not_lt] at hh
  nlinarith [mul_nonneg hQ.le (neg_nonneg.mpr hh)]

section sums
variable (n : ℕ) (g l p : ℝ)


/-- Per-column lower bound term. -/
noncomputable def U (x : ℕ) : ℝ :=
  I1 (n + 1) g l x 0 * ((2 * p - 1) * (a (n + 1) p (x + 1) * a (n + 1) p 0 - a (n + 1) p x * a (n + 1) p 0)) +
    ∑ y ∈ range n, I1 (n + 1) g l x (y + 1) * (a (n + 1) p x * a (n + 1) p y + (2 * p - 1) * (a (n + 1) p (x + 1) * a (n + 1) p (y + 1)) - (2 * p - 1) * (a (n + 1) p x * a (n + 1) p (y + 1)))

theorem S_ge (hl : 0 < l) (hlg : l ≤ g) (hg : g < 1) (hp0 : 0 < p) (hp1 : p < 1) (hc : 0 ≤ (2 * p - 1)) :
    ∑ x ∈ range (n + 1), U n g l p x ≤ S (n + 1) g l p := by
  have an : ∀ j, 0 ≤ a (n + 1) p j := fun j => a_nonneg hp0 hp1 j
  have E2 : ∀ x, ∑ y ∈ range n, a (n + 1) p x * a (n + 1) p y * I1 (n + 1) g l x (y + 1) ≤ ∑ y ∈ range (n + 1), a (n + 1) p x * a (n + 1) p y * I2 (n + 1) g l x y := by
    intro x
    rw [sum_range_succ]
    have last : 0 ≤ a (n + 1) p x * a (n + 1) p n * I2 (n + 1) g l x n := mul_nonneg (mul_nonneg (an x) (an n)) (I2_nonneg hlg x n)
    have : ∑ y ∈ range n, a (n + 1) p x * a (n + 1) p y * I1 (n + 1) g l x (y + 1) ≤ ∑ y ∈ range n, a (n + 1) p x * a (n + 1) p y * I2 (n + 1) g l x y :=
      sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (I1_le_I2 hlg hg x y) (mul_nonneg (an x) (an y))
    linarith
  have E1 : ∑ x ∈ range (n + 1), ∑ y ∈ range (n + 1), a (n + 1) p (x + 1) * a (n + 1) p y * ((2 * p - 1) * I1 (n + 1) g l x y)
      ≤ ∑ x ∈ range (n + 1), ∑ y ∈ range (n + 1), a (n + 1) p x * a (n + 1) p y * ((2 * p - 1) * I3 (n + 1) g l x y) := by
    have s1 : ∑ x ∈ range (n + 1), ∑ y ∈ range (n + 1), a (n + 1) p (x + 1) * a (n + 1) p y * ((2 * p - 1) * I1 (n + 1) g l x y)
        = ∑ x ∈ range n, ∑ y ∈ range (n + 1), a (n + 1) p (x + 1) * a (n + 1) p y * ((2 * p - 1) * I1 (n + 1) g l x y)
          + ∑ y ∈ range (n + 1), a (n + 1) p (n + 1) * a (n + 1) p y * ((2 * p - 1) * I1 (n + 1) g l n y) := sum_range_succ _ n
    have s2 : ∑ x ∈ range (n + 1), ∑ y ∈ range (n + 1), a (n + 1) p x * a (n + 1) p y * ((2 * p - 1) * I3 (n + 1) g l x y)
        = ∑ x ∈ range n, ∑ y ∈ range (n + 1), a (n + 1) p (x + 1) * a (n + 1) p y * ((2 * p - 1) * I3 (n + 1) g l (x + 1) y)
          + ∑ y ∈ range (n + 1), a (n + 1) p 0 * a (n + 1) p y * ((2 * p - 1) * I3 (n + 1) g l 0 y) := sum_range_succ' _ n
    have z : ∑ y ∈ range (n + 1), a (n + 1) p (n + 1) * a (n + 1) p y * ((2 * p - 1) * I1 (n + 1) g l n y) = 0 :=
      sum_eq_zero fun y _ => by rw [a_top]; ring
    have nn : 0 ≤ ∑ y ∈ range (n + 1), a (n + 1) p 0 * a (n + 1) p y * ((2 * p - 1) * I3 (n + 1) g l 0 y) :=
      sum_nonneg fun y _ => mul_nonneg (mul_nonneg (an 0) (an y)) (mul_nonneg hc (I3_nonneg hl 0 y))
    have eq : ∑ x ∈ range n, ∑ y ∈ range (n + 1), a (n + 1) p (x + 1) * a (n + 1) p y * ((2 * p - 1) * I1 (n + 1) g l x y)
        = ∑ x ∈ range n, ∑ y ∈ range (n + 1), a (n + 1) p (x + 1) * a (n + 1) p y * ((2 * p - 1) * I3 (n + 1) g l (x + 1) y) := rfl
    linarith
  have hT : ∀ x, U n g l p x = ∑ y ∈ range n, a (n + 1) p x * a (n + 1) p y * I1 (n + 1) g l x (y + 1)
      + ∑ y ∈ range (n + 1), a (n + 1) p (x + 1) * a (n + 1) p y * ((2 * p - 1) * I1 (n + 1) g l x y)
      - ∑ y ∈ range (n + 1), a (n + 1) p x * a (n + 1) p y * ((2 * p - 1) * I1 (n + 1) g l x y) := by
    intro x
    have s3 : ∑ y ∈ range (n + 1), a (n + 1) p (x + 1) * a (n + 1) p y * ((2 * p - 1) * I1 (n + 1) g l x y)
        = ∑ y ∈ range n, a (n + 1) p (x + 1) * a (n + 1) p (y + 1) * ((2 * p - 1) * I1 (n + 1) g l x (y + 1)) + a (n + 1) p (x + 1) * a (n + 1) p 0 * ((2 * p - 1) * I1 (n + 1) g l x 0) :=
      sum_range_succ' _ n
    have s4 : ∑ y ∈ range (n + 1), a (n + 1) p x * a (n + 1) p y * ((2 * p - 1) * I1 (n + 1) g l x y)
        = ∑ y ∈ range n, a (n + 1) p x * a (n + 1) p (y + 1) * ((2 * p - 1) * I1 (n + 1) g l x (y + 1)) + a (n + 1) p x * a (n + 1) p 0 * ((2 * p - 1) * I1 (n + 1) g l x 0) :=
      sum_range_succ' _ n
    have s5 : ∑ y ∈ range n, I1 (n + 1) g l x (y + 1) * (a (n + 1) p x * a (n + 1) p y + (2 * p - 1) * (a (n + 1) p (x + 1) * a (n + 1) p (y + 1)) - (2 * p - 1) * (a (n + 1) p x * a (n + 1) p (y + 1)))
        = ∑ y ∈ range n, a (n + 1) p x * a (n + 1) p y * I1 (n + 1) g l x (y + 1)
          + ∑ y ∈ range n, a (n + 1) p (x + 1) * a (n + 1) p (y + 1) * ((2 * p - 1) * I1 (n + 1) g l x (y + 1))
          - ∑ y ∈ range n, a (n + 1) p x * a (n + 1) p (y + 1) * ((2 * p - 1) * I1 (n + 1) g l x (y + 1)) := by
      rw [← sum_add_distrib, ← sum_sub_distrib]
      exact sum_congr rfl fun y _ => by ring
    unfold U
    rw [s3, s4, s5]
    ring
  have hS : S (n + 1) g l p = ∑ x ∈ range (n + 1), ∑ y ∈ range (n + 1), a (n + 1) p x * a (n + 1) p y * I2 (n + 1) g l x y
      + ∑ x ∈ range (n + 1), ∑ y ∈ range (n + 1), a (n + 1) p x * a (n + 1) p y * ((2 * p - 1) * I3 (n + 1) g l x y)
      - ∑ x ∈ range (n + 1), ∑ y ∈ range (n + 1), a (n + 1) p x * a (n + 1) p y * ((2 * p - 1) * I1 (n + 1) g l x y) := by
    rw [S_eq, ← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun x _ => ?_
    rw [← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun y _ => by ring
  have hTs : ∑ x ∈ range (n + 1), U n g l p x
      = ∑ x ∈ range (n + 1), ∑ y ∈ range n, a (n + 1) p x * a (n + 1) p y * I1 (n + 1) g l x (y + 1)
        + ∑ x ∈ range (n + 1), ∑ y ∈ range (n + 1), a (n + 1) p (x + 1) * a (n + 1) p y * ((2 * p - 1) * I1 (n + 1) g l x y)
        - ∑ x ∈ range (n + 1), ∑ y ∈ range (n + 1), a (n + 1) p x * a (n + 1) p y * ((2 * p - 1) * I1 (n + 1) g l x y) := by
    rw [← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun x _ => hT x
  have E2s : ∑ x ∈ range (n + 1), ∑ y ∈ range n, a (n + 1) p x * a (n + 1) p y * I1 (n + 1) g l x (y + 1)
      ≤ ∑ x ∈ range (n + 1), ∑ y ∈ range (n + 1), a (n + 1) p x * a (n + 1) p y * I2 (n + 1) g l x y :=
    sum_le_sum fun x _ => E2 x
  linarith

theorem A2_pos (hl : 0 < l) (hlg : l ≤ g) (hg : g < 1) (hp0 : 0 < p) (hp1 : p < 1) :
    0 < ∑ x ∈ range (n + 1), ∑ y ∈ range (n + 1), a (n + 1) p x * a (n + 1) p y * I2 (n + 1) g l x y := by
  have an : ∀ j, 0 ≤ a (n + 1) p j := fun j => a_nonneg hp0 hp1 j
  obtain ⟨x, y, hx, hy, hI⟩ := exists_ordinary n hl hlg hg
  have nn : ∀ x' y', 0 ≤ a (n + 1) p x' * a (n + 1) p y' * I2 (n + 1) g l x' y' := fun x' y' =>
    mul_nonneg (mul_nonneg (an x') (an y')) (I2_nonneg hlg x' y')
  refine sum_pos' (fun x' _ => sum_nonneg fun y' _ => nn x' y') ⟨x, mem_range.mpr (by omega), ?_⟩
  refine sum_pos' (fun y' _ => nn x y') ⟨y, mem_range.mpr (by omega), ?_⟩
  rw [hI, mul_one]
  exact mul_pos (a_pos hp0 hp1 hx) (a_pos hp0 hp1 hy)

theorem S_pos_upper (hl : 0 < l) (hlg : l ≤ g) (hg : g < 1) (hp : 1 / 2 ≤ p) (hp1 : p < 1) :
    0 < S (n + 1) g l p := by
  have hp0 : 0 < p := by linarith
  by_cases hE : 1 / 2 < p ∧ ∃ x y, x ≤ n ∧ y ≤ n ∧ I1 (n + 1) g l x y = 1
  · obtain ⟨hp', x0, y0, hx0, hy0, hI⟩ := hE
    refine lt_of_lt_of_le ?_ (S_ge n g l p hl hlg hg hp0 hp1 (by linarith))
    have t0 : ∀ x, x ≤ n → 0 ≤ I1 (n + 1) g l x 0 * ((2 * p - 1) * (a (n + 1) p (x + 1) * a (n + 1) p 0 - a (n + 1) p x * a (n + 1) p 0)) ∧
        (I1 (n + 1) g l x 0 = 1 → 0 < I1 (n + 1) g l x 0 * ((2 * p - 1) * (a (n + 1) p (x + 1) * a (n + 1) p 0 - a (n + 1) p x * a (n + 1) p 0))) := by
      intro x hx
      rcases I1_cases hl x 0 with h0 | ⟨h1, hcnd⟩
      · rw [h0]; exact ⟨by simp, fun h => by norm_num at h⟩
      · have h2 := nat_cond hl hlg hg hcnd
        have := br0_pos n hp' hp1 hx (by omega)
        rw [h1, one_mul]; exact ⟨this.le, fun _ => this⟩
    have t1 : ∀ x, x ≤ n → ∀ y, y < n →
        0 ≤ I1 (n + 1) g l x (y + 1) * (a (n + 1) p x * a (n + 1) p y + (2 * p - 1) * (a (n + 1) p (x + 1) * a (n + 1) p (y + 1)) - (2 * p - 1) * (a (n + 1) p x * a (n + 1) p (y + 1))) ∧
        (I1 (n + 1) g l x (y + 1) = 1 →
          0 < I1 (n + 1) g l x (y + 1) * (a (n + 1) p x * a (n + 1) p y + (2 * p - 1) * (a (n + 1) p (x + 1) * a (n + 1) p (y + 1)) - (2 * p - 1) * (a (n + 1) p x * a (n + 1) p (y + 1)))) := by
      intro x hx y hy
      rcases I1_cases hl x (y + 1) with h0 | ⟨h1, hcnd⟩
      · rw [h0]; exact ⟨by simp, fun h => by norm_num at h⟩
      · have h2 := nat_cond hl hlg hg hcnd
        have := br1_pos n hp' hp1 hx hy h2
        rw [h1, one_mul]; exact ⟨this.le, fun _ => this⟩
    have Tnn : ∀ x ∈ range (n + 1), 0 ≤ U n g l p x := fun x hx =>
      add_nonneg (t0 x (Nat.lt_succ_iff.mp (mem_range.mp hx))).1
        (sum_nonneg fun y hy => (t1 x (Nat.lt_succ_iff.mp (mem_range.mp hx)) y (mem_range.mp hy)).1)
    refine sum_pos' Tnn ⟨x0, mem_range.mpr (by omega), ?_⟩
    unfold U
    have rest : 0 ≤ ∑ y ∈ range n,
        I1 (n + 1) g l x0 (y + 1) * (a (n + 1) p x0 * a (n + 1) p y + (2 * p - 1) * (a (n + 1) p (x0 + 1) * a (n + 1) p (y + 1)) - (2 * p - 1) * (a (n + 1) p x0 * a (n + 1) p (y + 1))) :=
      sum_nonneg fun y hy => (t1 x0 hx0 y (mem_range.mp hy)).1
    rcases y0 with _ | y
    · have := (t0 x0 hx0).2 hI
      linarith
    · have hy : y < n := by omega
      have pos := (t1 x0 hx0 y hy).2 hI
      have : 0 < ∑ y ∈ range n,
          I1 (n + 1) g l x0 (y + 1) * (a (n + 1) p x0 * a (n + 1) p y + (2 * p - 1) * (a (n + 1) p (x0 + 1) * a (n + 1) p (y + 1)) - (2 * p - 1) * (a (n + 1) p x0 * a (n + 1) p (y + 1))) :=
        sum_pos' (fun y' hy' => (t1 x0 hx0 y' (mem_range.mp hy')).1) ⟨y, mem_range.mpr hy, pos⟩
      linarith [(t0 x0 hx0).1]
  · have an : ∀ j, 0 ≤ a (n + 1) p j := fun j => a_nonneg hp0 hp1 j
    have hz : ∀ x ∈ range (n + 1), ∀ y ∈ range (n + 1), (2 * p - 1) * I1 (n + 1) g l x y = 0 := by
      intro x hx y hy
      by_cases hp' : 1 / 2 < p
      · rcases I1_cases hl x y with h0 | ⟨h1, _⟩
        · rw [h0, mul_zero]
        · exact absurd ⟨hp', x, y, Nat.lt_succ_iff.mp (mem_range.mp hx),
            Nat.lt_succ_iff.mp (mem_range.mp hy), h1⟩ hE
      · have : p = 1 / 2 := by linarith
        rw [this]; norm_num
    rw [S_eq]
    refine lt_of_lt_of_le (A2_pos n g l p hl hlg hg hp0 hp1)
      (sum_le_sum fun x hx => sum_le_sum fun y hy => ?_)
    have e : a (n + 1) p x * a (n + 1) p y * (I2 (n + 1) g l x y + (2 * p - 1) * (I3 (n + 1) g l x y - I1 (n + 1) g l x y))
        = a (n + 1) p x * a (n + 1) p y * I2 (n + 1) g l x y + a (n + 1) p x * a (n + 1) p y * ((2 * p - 1) * I3 (n + 1) g l x y) - a (n + 1) p x * a (n + 1) p y * ((2 * p - 1) * I1 (n + 1) g l x y) := by ring
    rw [e, hz x hx y hy, mul_zero, sub_zero]
    have : 0 ≤ a (n + 1) p x * a (n + 1) p y * ((2 * p - 1) * I3 (n + 1) g l x y) :=
      mul_nonneg (mul_nonneg (an x) (an y)) (mul_nonneg (by linarith) (I3_nonneg hl x y))
    linarith

end sums
end MO478827

namespace MO478827
open Finset OMA.S_mo_478827

namespace Lower

/-! The boundary of the event is a staircase. A row without a jump contributes
positive mass. Each negative jump is covered by ordinary rows in its adjacent
runs, except for a first-column jump, which is controlled by binomial moments. -/

private noncomputable def cutoff (c : ℕ → ℝ) (y : ℕ) : ℕ := ⌈c y⌉₊ - 1

private theorem cutoff_bounds (c : ℕ → ℝ) (y : ℕ) (hc : 0 < c y) :
    (cutoff c y : ℝ) < c y ∧ c y ≤ (cutoff c y : ℝ) + 1 := by
  have hzero : 0 < ⌈c y⌉₊ := Nat.lt_ceil.mpr (by simpa using hc)
  have hs : cutoff c y + 1 = ⌈c y⌉₊ := by unfold cutoff; omega
  constructor
  · apply Nat.lt_ceil.mp
    omega
  · simpa only [← hs, Nat.cast_add, Nat.cast_one] using Nat.le_ceil (c y)

private theorem step (A L : ℝ) (hA : 0 < A) (hL : 0 < L) (hL' : L < 1)
    (y : ℕ) :
    let c := fun y : ℕ ↦ A + L * y
    cutoff c (y + 1) = cutoff c y ∨ cutoff c (y + 1) = cutoff c y + 1 := by
  let c := fun y : ℕ ↦ A + L * y
  change cutoff c (y + 1) = cutoff c y ∨ cutoff c (y + 1) = cutoff c y + 1
  have hb := cutoff_bounds c y (by dsimp [c]; positivity)
  have hb' := cutoff_bounds c (y + 1) (by dsimp [c]; positivity)
  change (cutoff c y : ℝ) < A + L * y ∧
    A + L * y ≤ (cutoff c y : ℝ) + 1 at hb
  change (cutoff c (y + 1) : ℝ) < A + L * (↑(y + 1) : ℝ) ∧
    A + L * (↑(y + 1) : ℝ) ≤ (cutoff c (y + 1) : ℝ) + 1 at hb'
  push_cast at hb'
  have hmono : cutoff c y ≤ cutoff c (y + 1) := by
    by_contra! hn
    have hn' : (cutoff c (y + 1) : ℝ) + 1 ≤ cutoff c y := by exact_mod_cast hn
    linarith [hb.1, hb'.2]
  have hsucc : cutoff c (y + 1) ≤ cutoff c y + 1 := by
    by_contra! hn
    have hnat : cutoff c y + 2 ≤ cutoff c (y + 1) := by omega
    have hn' : (cutoff c y : ℝ) + 2 ≤ cutoff c (y + 1) := by exact_mod_cast hnat
    linarith [hb.2, hb'.1]
  omega

private theorem cutoff_mono (A L : ℝ) (hL : 0 ≤ L) :
    Monotone (cutoff (fun y : ℕ ↦ A + L * y)) := by
  intro x y hxy
  have hc : A + L * (x : ℝ) ≤ A + L * (y : ℝ) :=
    add_le_add_right (mul_le_mul_of_nonneg_left (show (x : ℝ) ≤ y by exact_mod_cast hxy) hL) A
  exact Nat.sub_le_sub_right (Nat.ceil_mono hc) 1

private theorem jump_gap (A L : ℝ) (hA : 0 < A) (hL : 0 < L)
    (i j : ℕ) (hij : i < j)
    (hi : cutoff (fun y : ℕ ↦ A + L * y) (i + 1) = cutoff (fun y : ℕ ↦ A + L * y) i + 1)
    (hj : cutoff (fun y : ℕ ↦ A + L * y) (j + 1) = cutoff (fun y : ℕ ↦ A + L * y) j + 1) :
    ⌊1 / L⌋₊ ≤ j - i := by
  let c := fun y : ℕ ↦ A + L * y
  change cutoff c (i + 1) = cutoff c i + 1 at hi
  change cutoff c (j + 1) = cutoff c j + 1 at hj
  have hm := cutoff_mono A L hL.le (show i + 1 ≤ j by omega)
  change cutoff c (i + 1) ≤ cutoff c j at hm
  have hm' : (cutoff c (i + 1) : ℝ) ≤ cutoff c j := by exact_mod_cast hm
  have hb := (cutoff_bounds c i (by dsimp [c]; positivity)).2
  have hb' := (cutoff_bounds c (j + 1) (by dsimp [c]; positivity)).1
  rw [hj, Nat.cast_succ] at hb'
  rw [hi, Nat.cast_succ] at hm'
  have hspan : 1 < L * ((j - i : ℕ) + 1 : ℝ) := by
    push_cast [Nat.le_of_lt hij]
    dsimp [c] at hb hb'
    push_cast at hb'
    linarith
  have hdiv : 1 / L < ((j - i : ℕ) : ℝ) + 1 := by
    exact (div_lt_iff₀ hL).2 (by simpa [mul_comm] using hspan)
  have hnat : ⌊1 / L⌋₊ < (j - i) + 1 :=
    (Nat.floor_lt (by positivity)).2 (by exact_mod_cast hdiv)
  omega

private theorem mass_pos {k j : ℕ} (hj : j < k) {p : ℝ} (hp : 0 < p) (hp' : p < 1) :
    0 < a k p j := by
  unfold a
  have hc : 0 < (k - 1).choose j := Nat.choose_pos (by omega)
  have hc' : (0 : ℝ) < ((k - 1).choose j : ℝ) := by exact_mod_cast hc
  positivity

private theorem mass_succ {k j : ℕ} (hj : j + 1 < k) {p : ℝ} (hp' : p < 1) :
    a k p (j + 1) = (p / (1 - p) * ((k : ℝ) - (j + 1)) / (j + 1)) * a k p j := by
  have hn : k - 1 - j = (k - 1 - (j + 1)) + 1 := by omega
  have hsub : ((k - 1 - j : ℕ) : ℝ) = (k : ℝ) - (j + 1) := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    push_cast
    ring
  have hc := congrArg (fun n : ℕ ↦ (n : ℝ)) (Nat.choose_succ_right_eq (k - 1) j)
  push_cast at hc
  rw [hsub] at hc
  unfold a
  rw [hn, pow_succ p, pow_succ (1 - p)]
  have hj' : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  have hq : 1 - p ≠ 0 := sub_ne_zero.mpr (ne_of_gt hp')
  field_simp [hq]
  linear_combination (p ^ j * p) * hc

private theorem mass_ratio {k i : ℕ} (hi : 0 < i) (hik : i < k) {p : ℝ}
    (hp' : p < 1) :
    a k p i = (((k : ℝ) * p / i - p) / (1 - p)) * a k p (i - 1) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hi)
  rw [mass_succ hik hp', Nat.succ_sub_one, Nat.cast_succ]
  congr 1
  have hj' : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  field_simp

/-- Lower bound on the successive mass ratio in the forward direction. -/
private noncomputable def forward (α w i : ℝ) : ℝ :=
  (2 + 2 * w - (1 - α) * (α * w + i)) / (2 + 2 * w + α * w + i)

private theorem forward_one {α w : ℝ} (hα : 0 ≤ α) (hα' : α ≤ 1)
    (hw : 0 ≤ w) (hw' : w ≤ 1) :
    (1 + 2 * w) / (3 + 3 * w) ≤ forward α w 1 ∧
    α * w / (1 + (2 - α) * w) ≤ forward α w 1 := by
  have ha : 0 ≤ α * w := mul_nonneg hα hw
  have hb : 0 ≤ (2 - α) * w := mul_nonneg (by linarith) hw
  have hnum : 1 + 2 * w ≤ 2 + 2 * w - (1 - α) * (α * w + 1) := by
    nlinarith [mul_nonneg hα (sub_nonneg.mpr hw'),
      mul_nonneg (sq_nonneg α) hw]
  have hden : 2 + 2 * w + α * w + 1 ≤ 3 + 3 * w := by
    linarith [mul_nonneg (sub_nonneg.mpr hα') hw]
  have hfirst : (1 + 2 * w) / (3 + 3 * w) ≤ forward α w 1 := by
    unfold forward
    exact le_trans (div_le_div_of_nonneg_left (by positivity) (by linarith) hden)
      (div_le_div_of_nonneg_right hnum (by linarith))
  refine ⟨hfirst, le_trans ?_ hfirst⟩
  calc
    α * w / (1 + (2 - α) * w) ≤ w / (1 + w) := by
      have hn : α * w ≤ w := by nlinarith [mul_nonneg (sub_nonneg.mpr hα') hw]
      have hd : 1 + w ≤ 1 + (2 - α) * w := by linarith
      exact le_trans (div_le_div_of_nonneg_right hn (by linarith))
        (div_le_div_of_nonneg_left hw (by linarith) hd)
    _ ≤ (1 + 2 * w) / (3 + 3 * w) := by
      apply (div_le_div_iff₀ (by linarith) (by linarith)).2
      nlinarith [mul_nonneg (sub_nonneg.mpr hw') (show 0 ≤ 1 + w by linarith)]

private theorem forward_two {α w : ℝ} (hα : 0 ≤ α) (hα' : α ≤ 1) (hw : 0 ≤ w) :
    0 ≤ forward α w 2 ∧
    α * w / (1 + (2 - α) * w) ≤ forward α w 2 + (forward α w 2) ^ 2 := by
  let V := (2 + 2 * w) / (4 + 3 * w)
  have hV : 0 ≤ V := by dsimp [V]; positivity
  have ha : 0 ≤ α * w := mul_nonneg hα hw
  have hb : 0 ≤ (2 - α) * w := mul_nonneg (by linarith) hw
  have hVl : α * V ≤ forward α w 2 := by
    have hnum : α * (2 + 2 * w) ≤ 2 + 2 * w - (1 - α) * (α * w + 2) := by
      have hf : 0 ≤ (1 - α) * (2 - α) := mul_nonneg (by linarith) (by linarith)
      nlinarith [mul_nonneg hf hw]
    have hden : 2 + 2 * w + α * w + 2 ≤ 4 + 3 * w := by
      linarith [mul_nonneg (sub_nonneg.mpr hα') hw]
    dsimp only [V]
    rw [← mul_div_assoc, forward]
    exact le_trans (div_le_div_of_nonneg_left (mul_nonneg hα (by linarith))
      (by linarith) hden) (div_le_div_of_nonneg_right hnum (by linarith))
  have hnon : 0 ≤ forward α w 2 := (mul_nonneg hα hV).trans hVl
  refine ⟨hnon, ?_⟩
  have hV₀ : w / (1 + 2 * w) ≤ V := by
    unfold V
    apply (div_le_div_iff₀ (by linarith) (by linarith)).2
    nlinarith
  have hV₁ : w / (1 + w) ≤ V + V ^ 2 := by
    unfold V
    have h₁ : 0 < 1 + w := by linarith
    have h₂ : 0 < 4 + 3 * w := by linarith
    field_simp [h₁.ne', h₂.ne']
    nlinarith [mul_nonneg hw (sq_nonneg w)]
  have hchord : w / (1 + (2 - α) * w) ≤
      (1 - α) * (w / (1 + 2 * w)) + α * (w / (1 + w)) := by
    have h₀ : 0 < 1 + (2 - α) * w := by linarith
    have h₁ : 0 < 1 + 2 * w := by linarith
    have h₂ : 0 < 1 + w := by linarith
    apply (div_le_iff₀ h₀).2
    field_simp [h₁.ne', h₂.ne']
    have hnn := mul_nonneg (mul_nonneg (sub_nonneg.mpr hα') hα)
      (mul_nonneg hw (sq_nonneg w))
    nlinarith only [hnn]
  have hβ : w / (1 + (2 - α) * w) ≤ V + α * V ^ 2 := by
    calc
      _ ≤ (1 - α) * (w / (1 + 2 * w)) + α * (w / (1 + w)) := hchord
      _ ≤ (1 - α) * V + α * (V + V ^ 2) :=
        add_le_add (mul_le_mul_of_nonneg_left hV₀ (by linarith))
          (mul_le_mul_of_nonneg_left hV₁ hα)
      _ = _ := by ring
  calc
    α * w / (1 + (2 - α) * w) = α * (w / (1 + (2 - α) * w)) := by ring
    _ ≤ α * (V + α * V ^ 2) := mul_le_mul_of_nonneg_left hβ hα
    _ = α * V + (α * V) ^ 2 := by ring
    _ ≤ _ := add_le_add hVl (pow_le_pow_left₀ (mul_nonneg hα hV) hVl _)

private theorem forward_ratio_bound {u α w i x : ℝ}
    (hα : 0 ≤ α) (hα' : α < 1) (hw : 0 ≤ w) (hi : 0 < i)
    (hx : 0 < x) (hu : 2 + 2 * w ≤ u) (hspan : x < u + α * w + i) :
    forward α w i < (2 - α) * u / x - (1 - α) := by
  have haux : 0 < α * w + i := add_pos_of_nonneg_of_pos (mul_nonneg hα hw) hi
  have hbase : 0 < 2 + 2 * w := by linarith
  have hh : 0 < 2 - α := by linarith
  have hs : (2 + 2 * w) / (2 + 2 * w + α * w + i) ≤ u / (u + α * w + i) := by
    apply (div_le_div_iff₀ (by linarith) (by linarith)).2
    nlinarith [mul_nonneg (sub_nonneg.mpr hu) haux.le]
  have hs' : u / (u + α * w + i) < u / x :=
    div_lt_div_of_pos_left (by linarith) hx hspan
  calc
    forward α w i = (2 - α) * ((2 + 2 * w) / (2 + 2 * w + α * w + i)) -
        (1 - α) := by
      unfold forward
      have hden : 0 < 2 + 2 * w + α * w + i := by linarith
      field_simp [hden.ne']
      ring
    _ < _ := by
      rw [mul_div_assoc]
      exact sub_lt_sub_right (mul_lt_mul_of_pos_left (hs.trans_lt hs') hh) _

/-- Count how many jump intervals can use a row, comparing the endpoints of those intervals. -/
private theorem uses_bound {J : Finset ℕ} {W : ℕ → Finset ℕ} {B M F : ℕ}
    (gap : ∀ i ∈ J, ∀ j ∈ J, i < j → B ≤ j - i)
    (hM : M < B) (hF : F < B)
    (shape : ∀ e ∈ J, ∀ y ∈ W e, (y < e ∧ e ≤ y + M) ∨ (e < y ∧ y ≤ e + F))
    (y : ℕ) :
    (J.filter (fun e ↦ y ∈ W e)).card ≤ if M + F < B then 1 else 2 := by
  classical
  let back := J.filter (fun e ↦ y ∈ W e ∧ y < e)
  let fwd := J.filter (fun e ↦ y ∈ W e ∧ ¬y < e)
  have hb : back.card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    simp only [back, mem_filter] at hi hj
    have bi := shape i hi.1 y hi.2.1
    have bj := shape j hj.1 y hj.2.1
    rcases lt_trichotomy i j with hij | hij | hij
    · have := gap i hi.1 j hj.1 hij
      omega
    · exact hij
    · have := gap j hj.1 i hi.1 hij
      omega
  have hf : fwd.card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    simp only [fwd, mem_filter] at hi hj
    have bi := shape i hi.1 y hi.2.1
    have bj := shape j hj.1 y hj.2.1
    rcases lt_trichotomy i j with hij | hij | hij
    · have := gap i hi.1 j hj.1 hij
      omega
    · exact hij
    · have := gap j hj.1 i hi.1 hij
      omega
  by_cases h : M + F < B
  · rw [if_pos h]
    apply card_le_one.mpr
    intro i hi j hj
    simp only [mem_filter] at hi hj
    have bi := shape i hi.1 y hi.2
    have bj := shape j hj.1 y hj.2
    rcases lt_trichotomy i j with hij | hij | hij
    · have := gap i hi.1 j hj.1 hij
      omega
    · exact hij
    · have := gap j hj.1 i hi.1 hij
      omega
  · rw [if_neg h]
    calc
      _ = (back ∪ fwd).card := by
        congr 1
        ext e
        by_cases he : y < e
        · simp [back, fwd, he]
        · simp [back, fwd, he, Nat.le_of_not_gt he]
      _ ≤ back.card + fwd.card := card_union_le _ _
      _ ≤ 2 := by omega

private theorem pay_all {k : ℕ} {J : Finset ℕ} {W : ℕ → Finset ℕ} {C D : ℕ → ℝ}
    {v : ℝ} (hC : ∀ y ∈ range k, 0 ≤ C y)
    (hC' : 0 < ∑ y ∈ range k, C y)
    (hW : ∀ e ∈ J, W e ⊆ range k)
    (huses : ∀ y ∈ range k, (↑(J.filter (fun e ↦ y ∈ W e)).card : ℝ) * v ≤ 1)
    (hpay : ∀ e ∈ J, D e < v * ∑ y ∈ W e, C y) :
    0 < (∑ y ∈ range k, C y) - ∑ e ∈ J, D e := by
  classical
  by_cases hJ : J.Nonempty
  · apply sub_pos.mpr
    calc
      (∑ e ∈ J, D e) < ∑ e ∈ J, v * ∑ y ∈ W e, C y := by
        obtain ⟨e, he⟩ := hJ
        exact sum_lt_sum (fun i hi ↦ (hpay i hi).le) ⟨e, he, hpay e he⟩
      _ = ∑ e ∈ J, ∑ y ∈ range k, if y ∈ W e then v * C y else 0 := by
        refine sum_congr rfl fun e he ↦ ?_
        rw [mul_sum, ← sum_filter]
        congr 1
        ext y
        rw [mem_filter, and_iff_right_of_imp (fun hy ↦ hW e he hy)]
      _ = ∑ y ∈ range k, ∑ e ∈ J, if y ∈ W e then v * C y else 0 := sum_comm
      _ ≤ ∑ y ∈ range k, C y := by
        refine sum_le_sum fun y hy ↦ ?_
        rw [← sum_filter, sum_const, nsmul_eq_mul, ← mul_assoc]
        exact mul_le_of_le_one_left (hC y hy) (huses y hy)
  · rw [not_nonempty_iff_eq_empty.mp hJ, sum_empty, sub_zero]
    exact hC'

private theorem mass_back {k i j : ℕ} {p : ℝ} (hp : 0 < p) (hp' : p < 1)
    (hij : i ≤ j) (hjk : j < k) (hi : (k : ℝ) * p ≤ (i : ℝ) + 1) :
    a k p j ≤ a k p i := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j hj ih =>
    refine le_trans ?_ (ih (by omega))
    rw [mass_ratio (by omega : 0 < j + 1) hjk hp', Nat.add_sub_cancel]
    have hx : (0 : ℝ) < (↑(j + 1) : ℝ) := by positivity
    have hy : (i : ℝ) + 1 ≤ (↑(j + 1) : ℝ) := by exact_mod_cast (show i + 1 ≤ j + 1 by omega)
    have hr : (((k : ℝ) * p / (↑(j + 1) : ℝ) - p) / (1 - p)) ≤ 1 := by
      apply (div_le_iff₀ (by linarith)).2
      have := (div_le_iff₀ hx).2 (show (k : ℝ) * p ≤ 1 * (↑(j + 1) : ℝ) by linarith)
      linarith
    exact mul_le_of_le_one_left (mass_pos (show j < k by omega) hp hp').le hr

private theorem cutoff_stays {A L : ℝ} {i j : ℕ} (hij : i ≤ j)
    (h : ∀ r, i ≤ r → r < j →
      cutoff (fun y : ℕ ↦ A + L * y) (r + 1) = cutoff (fun y : ℕ ↦ A + L * y) r) :
    cutoff (fun y : ℕ ↦ A + L * y) j = cutoff (fun y : ℕ ↦ A + L * y) i := by
  induction j, hij using Nat.le_induction with
  | base => rfl
  | succ j hj ih =>
    rw [h j hj (by omega), ih (fun r hr hr' ↦ h r hr (by omega))]

private noncomputable def ordinary (k : ℕ) (p : ℝ) (c : ℕ → ℝ) (y : ℕ) : ℝ :=
  if cutoff c (y + 1) = cutoff c y then a k p y * a k p (cutoff c y) else 0

private noncomputable def debit (k : ℕ) (p : ℝ) (c : ℕ → ℝ) (e : ℕ) : ℝ :=
  (1 - 2 * p) * (a k p (cutoff c e + 1) - a k p (cutoff c e)) * a k p e

private theorem indicator {k : ℕ} {g l A L : ℝ} (hg : 0 < 1 + g)
    (hA : (1 + g) * A = g * k) (hL : (1 + g) * L = l)
    (hpos : 0 < A) (hL' : 0 ≤ L) (x y : ℕ) :
    h k g l x y = if x ≤ cutoff (fun y : ℕ ↦ A + L * y) y then 1 else 0 := by
  have hp : 0 < A + L * (y : ℝ) := by positivity
  have hc : x ≤ cutoff (fun y : ℕ ↦ A + L * y) y ↔ (x : ℝ) < A + L * y := by
    have hn : 0 < ⌈A + L * (y : ℝ)⌉₊ := Nat.lt_ceil.mpr (by simpa using hp)
    change x ≤ ⌈A + L * (y : ℝ)⌉₊ - 1 ↔ (x : ℝ) < _
    rw [← Nat.lt_ceil]
    omega
  have hh : (1 + g) * (x : ℝ) - l * y < g * k ↔ (x : ℝ) < A + L * y := by
    rw [sub_lt_iff_lt_add, ← hA, ← hL, mul_assoc, ← mul_add]
    exact mul_lt_mul_iff_right₀ hg
  simp only [h, hh, hc]

private theorem row_sum {k : ℕ} {g l p A L : ℝ} (hg : 0 < 1 + g)
    (hA : (1 + g) * A = g * k) (hL : (1 + g) * L = l)
    (hpos : 0 < A) (hL' : 0 < L) (hsmall : L < 1)
    (hbound : ∀ y ≤ k, cutoff (fun y : ℕ ↦ A + L * y) y < k) :
    let c := fun y : ℕ ↦ A + L * y
    S k g l p = ∑ y ∈ range k, (ordinary k p c y -
      if cutoff c (y + 1) = cutoff c y then 0 else debit k p c y) := by
  let c := fun y : ℕ ↦ A + L * y
  change S k g l p = ∑ y ∈ range k, (ordinary k p c y -
    if cutoff c (y + 1) = cutoff c y then 0 else debit k p c y)
  have H : ∀ x y, h k g l x y = if x ≤ cutoff c y then (1 : ℝ) else 0 :=
    indicator hg hA hL hpos hL'.le
  unfold S
  rw [sum_comm]
  refine sum_congr rfl fun y hy ↦ ?_
  have hy' := mem_range.mp hy
  have hcut : cutoff c y ∈ range k := mem_range.mpr (hbound y (by omega))
  have hcut' : cutoff c (y + 1) ∈ range k := mem_range.mpr (hbound (y + 1) (by omega))
  rcases step A L hpos hL' hsmall y with hs | hs
  · change cutoff c (y + 1) = cutoff c y at hs
    simp only [H, hs, ordinary, if_pos, sub_zero]
    calc
      _ = ∑ x ∈ range k, if x = cutoff c y then a k p y * a k p (cutoff c y) else 0 := by
        refine sum_congr rfl fun x hx ↦ ?_
        clear hx
        rcases lt_trichotomy x (cutoff c y) with hlt | heq | hgt
        · simp [hlt.le, show x + 1 ≤ cutoff c y by omega, hlt.ne]
          right; ring
        · subst x
          simp [show ¬cutoff c y + 1 ≤ cutoff c y by omega]
          ring
        · simp [show ¬x ≤ cutoff c y by omega, show ¬x + 1 ≤ cutoff c y by omega, hgt.ne']
      _ = _ := by simp [hcut]
  · change cutoff c (y + 1) = cutoff c y + 1 at hs
    have hsucc : cutoff c y + 1 ∈ range k := hs ▸ hcut'
    simp only [H, ordinary, hs, debit, Nat.succ_ne_self, if_false]
    calc
      _ = ∑ x ∈ range k,
        ((if x = cutoff c y then (1 - 2 * p) * a k p (cutoff c y) * a k p y else 0) +
        (if x = cutoff c y + 1 then -(1 - 2 * p) * a k p (cutoff c y + 1) * a k p y else 0)) := by
        refine sum_congr rfl fun x hx ↦ ?_
        clear hx
        rcases lt_trichotomy x (cutoff c y) with hlt | heq | hgt
        · simp [hlt.le, show x + 1 ≤ cutoff c y by omega,
            show x ≤ cutoff c y + 1 by omega, show x + 1 ≤ cutoff c y + 1 by omega,
            hlt.ne, show x ≠ cutoff c y + 1 by omega]
          right; ring
        · subst x
          simp [show ¬cutoff c y + 1 ≤ cutoff c y by omega]
          ring
        · by_cases hx : x = cutoff c y + 1
          · subst x
            simp [show ¬cutoff c y + 1 ≤ cutoff c y by omega,
              show ¬cutoff c y + 1 + 1 ≤ cutoff c y by omega,
              show ¬cutoff c y + 1 + 1 ≤ cutoff c y + 1 by omega]
            ring
          · simp [show ¬x ≤ cutoff c y by omega, show ¬x + 1 ≤ cutoff c y by omega,
              show ¬x ≤ cutoff c y + 1 by omega, show ¬x + 1 ≤ cutoff c y + 1 by omega,
              hgt.ne', hx]
      _ = _ := by rw [sum_add_distrib]; simp [hcut, hsucc]; ring

set_option maxHeartbeats 2500000 in
/-- A negative jump beyond the first column has enough neighbouring ordinary mass. -/
private theorem buy_rows {k e : ℕ} {A L p : ℝ}
    (hA : 0 < A) (hL : 0 < L) (hL' : L < 1 / 2) (hAk : L * k ≤ A)
    (hp : 0 < p) (hp' : p < 1 / 2) (he : e < k) :
    let c := fun y : ℕ ↦ A + L * y
    let B := ⌊1 / L⌋₊
    let M := if B < 4 then 1 else B - 3
    let F := if B < 4 then 1 else 2
    let v : ℝ := if B = 2 then 1/2 else 1
    let s := cutoff c e + 1
    cutoff c (e + 1) = s → 2 ≤ s → (s : ℝ) < k * p → s < k →
    ∃ W : Finset ℕ, W ⊆ range k ∧
      (∀ y ∈ W, (y < e ∧ e ≤ y + M) ∨ (e < y ∧ y ≤ e + F)) ∧
      debit k p c e < v * ∑ y ∈ W, ordinary k p c y := by
  dsimp only
  let c := fun y : ℕ ↦ A + L * y
  let B := ⌊1 / L⌋₊
  let M : ℕ := if B < 4 then 1 else B - 3
  let F : ℕ := if B < 4 then 1 else 2
  let v : ℝ := if B = 2 then 1/2 else 1
  let s := cutoff c e + 1
  intro hje hs hsu hsk
  change cutoff c (e + 1) = s at hje
  change 2 ≤ s at hs
  change (s : ℝ) < k * p at hsu
  change s < k at hsk
  change ∃ W : Finset ℕ, W ⊆ range k ∧
    (∀ y ∈ W, (y < e ∧ e ≤ y + M) ∨ (e < y ∧ y ≤ e + F)) ∧
    debit k p c e < v * ∑ y ∈ W, ordinary k p c y
  have hp₁ : p < 1 := by linarith
  have hq : 0 < 1 - p := by linarith
  let u : ℝ := k * p
  let α := 1 - p / (1 - p)
  let w := u / (s : ℝ) - 1
  let R := 1 + (2 - α) * w
  let r := α * w
  let m := ⌊r⌋₊ + 1
  let β := r / R
  have hs₂ : (2 : ℝ) ≤ s := by exact_mod_cast hs
  have hsr : (0 : ℝ) < s := by linarith
  have hk : 0 < k := by omega
  have hkr : (0 : ℝ) < k := by exact_mod_cast hk
  have hα : 0 < α := sub_pos.mpr ((div_lt_iff₀ hq).2 (by linarith))
  have hα' : α < 1 := sub_lt_self _ (div_pos hp hq)
  have hαq : α * (1 - p) = 1 - 2 * p := by
    dsimp [α]
    field_simp
    ring
  have htwo : (2 - α) * (1 - p) = 1 := by nlinarith [hαq]
  have ht : (1 - α) * (1 - p) = p := by nlinarith [hαq]
  have hw : 0 < w := by
    exact sub_pos.mpr ((lt_div_iff₀ hsr).2 (by simpa [u] using hsu))
  have hu : u = (s : ℝ) * (1 + w) := by
    have hu' := (div_eq_iff hsr.ne').mp (show u / s = 1 + w by dsimp [w]; ring)
    linarith
  have hur : 2 + 2 * w ≤ u := by
    rw [hu]
    nlinarith [mul_nonneg (sub_nonneg.mpr hs₂) hw.le]
  have hR : 0 < R := by
    dsimp [R]
    linarith only [mul_nonneg (show 0 ≤ 2 - α by linarith) hw.le]
  have hr : 0 < r := mul_pos hα hw
  have hm : r < (m : ℝ) := by simpa [m] using Nat.lt_floor_add_one r
  have hm' : (m : ℝ) ≤ r + 1 := by
    simpa [m] using add_le_add_right (Nat.floor_le hr.le) (1 : ℝ)
  have ha0 : 0 < a k p e := mass_pos he hp hp₁
  have ha1 : 0 < a k p (s - 1) := mass_pos (by omega) hp hp₁
  have ha2 : 0 < a k p s := mass_pos hsk hp hp₁
  have hratio (i : ℕ) (hi : 0 < i) (hi' : i < k) :
      a k p i = ((2 - α) * u / (i : ℝ) - (1 - α)) * a k p (i - 1) := by
    rw [mass_ratio hi hi' hp₁]
    congr 1
    apply (div_eq_iff hq.ne').2
    calc
      _ = ((u / (i : ℝ)) * ((2 - α) * (1 - p))) - ((1 - α) * (1 - p)) := by
        rw [htwo, ht, mul_one]
      _ = _ := by ring
  have has : a k p s = R * a k p (s - 1) := by
    rw [hratio s (by omega) hsk]
    congr 1
    change (2 - α) * u / (s : ℝ) - (1 - α) = 1 + (2 - α) * w
    rw [mul_div_assoc]
    dsimp [w]
    ring
  have hdebit : debit k p c e = r * (a k p e * a k p (s - 1)) := by
    have hsub : s - 1 = cutoff c e := by simp [s]
    have hfac : (1 - 2 * p) * (R - 1) = r := by
      dsimp [R, r]
      calc
        _ = (α * (1 - p)) * ((2 - α) * w) := by rw [hαq]; ring
        _ = _ := by linear_combination (α * w) * htwo
    unfold debit
    rw [← hsub]
    change (1 - 2 * p) * (a k p s - a k p (s - 1)) * a k p e = _
    rw [has, ← sub_one_mul, ← mul_assoc, hfac]
    ring
  have hdebit' : debit k p c e = β * (a k p e * a k p s) := by
    rw [hdebit, has]
    dsimp [β]
    field_simp [hR.ne']
  have hD : 0 < 1 / L := by positivity
  have hB : 2 ≤ B := by
    apply (Nat.le_floor_iff hD.le).2
    apply (le_div_iff₀ hL).2
    norm_num
    linarith
  have hD' : 1 / L < (B : ℝ) + 1 := Nat.lt_floor_add_one _
  have hLs : L * (k : ℝ) ≤ s := by
    have hb := (cutoff_bounds c e (by dsimp [c]; positivity)).2
    dsimp [c] at hb
    have hx : 0 ≤ L * (e : ℝ) := by positivity
    dsimp [s]
    push_cast
    linarith
  have hWL : u / (s : ℝ) ≤ p / L := by
    apply (div_le_div_iff₀ hsr hL).2
    dsimp [u]
    nlinarith [mul_nonneg (sub_nonneg.mpr hLs) hp.le]
  have har : α * p < 1 / 5 := by
    apply (lt_div_iff₀ (by norm_num : (0 : ℝ) < 5)).2
    have hineq : 5 * (1 - 2 * p) * p < 1 - p := by
      nlinarith [sq_nonneg (p - 3/10)]
    apply (lt_of_mul_lt_mul_right _ hq.le)
    calc
      (α * p * 5) * (1 - p) = 5 * (α * (1 - p)) * p := by ring
      _ < 1 * (1 - p) := by simpa only [hαq, one_mul] using hineq
  have hrD : r < (1 / L) / 5 := by
    calc
      r < α * (u / (s : ℝ)) := by exact mul_lt_mul_of_pos_left (sub_lt_self _ zero_lt_one) hα
      _ ≤ α * (p / L) := mul_le_mul_of_nonneg_left hWL hα.le
      _ = (α * p) / L := by ring
      _ < (1 / 5) / L := div_lt_div_of_pos_right har hL
      _ = _ := by ring
  have hurk : u + r < (k : ℝ) / 2 := by
    have hratio' : u / (s : ℝ) ≤ u / 2 :=
      div_le_div_of_nonneg_left (by dsimp [u]; positivity) (by norm_num) hs₂
    have hαu : α * u < (1 - 2 * p) * k := by
      have hx : α * p < α * (1 - p) :=
        mul_lt_mul_of_pos_left (by linarith) hα
      dsimp [u]
      rw [← hαq]
      nlinarith [mul_pos (sub_pos.mpr hx) hkr]
    have hstep : r < α * (u / 2) := by
      apply mul_lt_mul_of_pos_left _ hα
      dsimp [w]
      linarith
    dsimp [u] at hαu ⊢
    have hmul : α * (u / 2) = α * u / 2 := by ring
    dsimp [u] at hmul hstep
    linarith only [hstep, hαu, hmul]
  have hgap (j : ℕ) (hj : cutoff c (j + 1) = cutoff c j + 1) (hne : j ≠ e) :
      B ≤ j - e ∨ B ≤ e - j := by
    rcases lt_or_gt_of_ne hne with hj' | hj'
    · exact Or.inr (jump_gap A L hA hL j e hj' hj hje)
    · exact Or.inl (jump_gap A L hA hL e j hj' hje hj)
  have hM : m ≤ M := by
    by_cases hsmall : B < 4
    · have hBr : (B : ℝ) < 4 := by exact_mod_cast hsmall
      have hm1 : r < 1 := by linarith
      have hf : ⌊r⌋₊ < 1 := (Nat.floor_lt hr.le).2 (by simpa using hm1)
      simpa [M, hsmall, m] using (show ⌊r⌋₊ + 1 ≤ 1 by omega)
    · have hB4 : (4 : ℝ) ≤ B := by exact_mod_cast (show 4 ≤ B by omega)
      have hr' : r < (B : ℝ) - 3 := by linarith
      dsimp [M]
      rw [if_neg hsmall]
      have hf : ⌊r⌋₊ < B - 3 := by
        apply (Nat.floor_lt hr.le).2
        rw [Nat.cast_sub (by omega)]
        simpa using hr'
      dsimp [m]
      omega
  have hMB : M < B := by
    dsimp [M]; split <;> omega
  have hFB : F < B := by
    dsimp [F]; split <;> omega
  have hsmallW (hB4 : B < 4) : w < 1 := by
    have hB4' : (B : ℝ) < 4 := by exact_mod_cast hB4
    have hD4 : 1 / L < 4 := by
      have : (B : ℝ) + 1 ≤ 4 := by exact_mod_cast hB4
      linarith
    have hPL : p / L < 2 := by
      have hpL := div_lt_div_of_pos_right hp' hL
      linarith [show (1 / 2 : ℝ) / L = (1 / L) / 2 by ring]
    dsimp [w]
    linarith
  have htight (hB2 : B = 2) : r < 1 / 4 ∧ β ≤ 1 / 7 := by
    have hD3 : 1 / L < 3 := hD'.trans_le (by rw [hB2]; norm_num)
    have hPL : p / L < 3 / 2 := by
      have hpL := div_lt_div_of_pos_right hp' hL
      linarith [show (1 / 2 : ℝ) / L = (1 / L) / 2 by ring]
    have hw' : w < 1 / 2 := by dsimp [w]; linarith
    have hLu : L < p := by
      have hspan := hLs.trans_lt hsu
      rw [mul_comm (k : ℝ) p] at hspan
      exact lt_of_mul_lt_mul_right hspan hkr.le
    have hL3 : 1 / 3 < L := by
      have := (div_lt_iff₀ hL).mp hD3
      linarith
    have hα2 : α < 1 / 2 := by
      have hp3 : 1 / 3 < p := hL3.trans hLu
      dsimp [α]
      have : 1 / 2 < p / (1 - p) := (lt_div_iff₀ hq).2 (by linarith)
      linarith
    have hr' : r < 1/4 := by
      calc
        r < (1/2) * w := mul_lt_mul_of_pos_right hα2 hw
        _ < 1/4 := by linarith
    refine ⟨hr', (div_le_iff₀ hR).2 ?_⟩
    dsimp [r, R]
    nlinarith [mul_nonneg (sub_nonneg.mpr hα2.le) hw.le]
  have hv : 0 < v := by dsimp [v]; split <;> norm_num
  by_cases hback : u + (m : ℝ) ≤ (e : ℝ) + 1
  · have hme : m ≤ e := by
      have hu' : (2 : ℝ) < u := hs₂.trans_lt hsu
      have hmle : (m : ℝ) ≤ e := by linarith
      exact_mod_cast hmle
    let W := Ico (e - m) e
    have hW {y : ℕ} (hy : y ∈ W) : e - m ≤ y ∧ y < e := mem_Ico.mp hy
    refine ⟨W, fun y hy ↦ mem_range.mpr (lt_trans (hW hy).2 he),
      fun y hy ↦ Or.inl ⟨(hW hy).2, by have := (hW hy).1; omega⟩, ?_⟩
    have hstay (j : ℕ) (hj₁ : e - m ≤ j) (hj₂ : j < e) :
        cutoff c (j + 1) = cutoff c j := by
      rcases step A L hA hL (by linarith) j with hj | hj
      · exact hj
      · have := hgap j hj (by omega)
        omega
    have hcredit : ∀ y ∈ W, a k p e * a k p (s - 1) ≤ ordinary k p c y := by
      intro y hy
      obtain ⟨hy₁, hy₂⟩ := hW hy
      have hcut : cutoff c e = cutoff c y :=
        cutoff_stays hy₂.le (fun j h₁ h₂ ↦ hstay j (hy₁.trans h₁) h₂)
      have hyu : u ≤ (y : ℝ) + 1 := by
        have hz : e ≤ y + m := by omega
        have hz' : (e : ℝ) ≤ (y : ℝ) + m := by exact_mod_cast hz
        linarith
      have hcompare := mass_back hp hp₁ hy₂.le he hyu
      rw [ordinary, if_pos (hstay y hy₁ hy₂), ← hcut]
      exact mul_le_mul_of_nonneg_right hcompare ha1.le
    have hcard : W.card = m := by simp [W, Nat.card_Ico]; omega
    have hvm : r < v * (m : ℝ) := by
      by_cases hB2 : B = 2
      · have hr' := (htight hB2).1
        have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by dsimp [m]; omega)
        dsimp [v]
        rw [if_pos hB2]
        linarith
      · simpa [v, hB2] using hm
    calc
      debit k p c e = r * (a k p e * a k p (s - 1)) := hdebit
      _ < v * ((m : ℝ) * (a k p e * a k p (s - 1))) := by
        simpa only [mul_assoc] using mul_lt_mul_of_pos_right hvm (mul_pos ha0 ha1)
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ hv.le
        rw [← hcard, ← nsmul_eq_mul, ← sum_const]
        exact sum_le_sum hcredit
  · push Not at hback
    have hk4 : (4 : ℝ) ≤ k := by
      have hsmall : (k : ℝ) * p < (k : ℝ) / 2 := by
        nlinarith [mul_pos (sub_pos.mpr hp') hkr]
      have hk' : (4 : ℝ) < k := by linarith
      exact hk'.le
    have he₁ : e + 1 < k := by
      have he' : (e : ℝ) < u + r := by linarith
      have he₁' : ((e + 1 : ℕ) : ℝ) < k := by push_cast; linarith
      exact_mod_cast he₁'
    have hstay (j : ℕ) (hj₁ : e < j) (hj₂ : j ≤ e + F) :
        cutoff c (j + 1) = cutoff c j := by
      rcases step A L hA hL (by linarith) j with hj | hj
      · exact hj
      · have := hgap j hj (by omega)
        omega
    have hF1 : 1 ≤ F := by dsimp [F]; split <;> omega
    have hj₁ := hstay (e + 1) (by omega) (by omega)
    have hc₁ : ordinary k p c (e + 1) = a k p (e + 1) * a k p s := by
      rw [ordinary, if_pos hj₁, hje]
    have hforward {i : ℕ} (hi : 0 < i) (hi' : e + i < k) :
        forward α w i * a k p (e + i - 1) < a k p (e + i) := by
      rw [hratio (e + i) (by omega) hi']
      apply mul_lt_mul_of_pos_right _ (mass_pos (by omega) hp hp₁)
      have hiR : (0 : ℝ) < i := by exact_mod_cast hi
      have hx : (0 : ℝ) < (↑(e + i) : ℝ) := by positivity
      apply forward_ratio_bound hα.le hα' hw.le hiR hx hur
      push_cast
      linarith
    have hf₁ : forward α w 1 * a k p e < a k p (e + 1) := by
      simpa using hforward (by norm_num : 0 < (1 : ℕ)) he₁
    by_cases hw₁ : w ≤ 1
    · let W : Finset ℕ := {e + 1}
      have hpay : β ≤ v * forward α w 1 := by
        have h₁ := forward_one hα.le hα'.le hw.le hw₁
        by_cases hB2 : B = 2
        · have hnum : (1 / 3 : ℝ) ≤ (1 + 2 * w) / (3 + 3 * w) := by
            apply (le_div_iff₀ (by linarith)).2
            linarith
          have hb := (htight hB2).2
          dsimp [v]
          rw [if_pos hB2]
          linarith [hnum.trans h₁.1]
        · simpa [v, hB2, β, r, R] using h₁.2
      refine ⟨W, ?_, ?_, ?_⟩
      · intro y hy
        obtain rfl : y = e + 1 := mem_singleton.mp hy
        exact mem_range.mpr he₁
      · intro y hy
        obtain rfl : y = e + 1 := mem_singleton.mp hy
        exact Or.inr ⟨by omega, by omega⟩
      · simp only [W, sum_singleton, hc₁, hdebit']
        calc
          _ ≤ (v * forward α w 1) * (a k p e * a k p s) :=
            mul_le_mul_of_nonneg_right hpay (mul_nonneg ha0.le ha2.le)
          _ = v * ((forward α w 1 * a k p e) * a k p s) := by ring
          _ < _ := mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right hf₁ ha2) hv
    · have hw₂ : 1 < w := lt_of_not_ge hw₁
      have hB4 : 4 ≤ B := by by_contra! hB4; exact hw₁ ((hsmallW hB4).le)
      have hF₂ : F = 2 := if_neg (by omega)
      have hv₁ : v = 1 := if_neg (by omega)
      have hk8 : (8 : ℝ) < k := by
        have hsmall : (k : ℝ) * p < (k : ℝ) / 2 := by
          nlinarith [mul_pos (sub_pos.mpr hp') hkr]
        dsimp [u] at hur
        linarith
      have he₂ : e + 2 < k := by
        have he' : (e : ℝ) < u + r := by linarith
        have he₂' : ((e + 2 : ℕ) : ℝ) < k := by push_cast; linarith
        exact_mod_cast he₂'
      have hj₂ := hstay (e + 2) (by omega) (by omega)
      have hc₂ : ordinary k p c (e + 2) = a k p (e + 2) * a k p s := by
        rw [ordinary, if_pos hj₂]
        change a k p (e + 2) * a k p (cutoff c (e + 1 + 1)) = _
        rw [hj₁, hje]
      have h₂ := forward_two hα.le hα'.le hw.le
      let z := forward α w 2
      have hf₂ : z * a k p (e + 1) < a k p (e + 2) := by
        have H := hforward (by decide : 0 < (2 : ℕ)) he₂
        rwa [show e + 2 - 1 = e + 1 by omega] at H
      have hf₁' : z * a k p e < a k p (e + 1) := by
        rw [hratio _ (by omega) he₁, Nat.add_sub_cancel]
        apply mul_lt_mul_of_pos_right _ ha0
        have hspan : (↑(e + 1) : ℝ) < u + α * w + 2 := by push_cast; linarith
        exact forward_ratio_bound hα.le hα' hw.le (by norm_num) (by positivity) hur hspan
      have hsum : (z + z ^ 2) * a k p e < a k p (e + 1) + a k p (e + 2) := by
        have hh := mul_le_mul_of_nonneg_left hf₁'.le h₂.1
        have heq : z ^ 2 * a k p e = z * (z * a k p e) := by ring
        rw [← heq] at hh
        nlinarith
      let W : Finset ℕ := {e + 1, e + 2}
      refine ⟨W, ?_, ?_, ?_⟩
      · intro y hy
        simp only [W, mem_insert, mem_singleton] at hy
        rcases hy with rfl | rfl
        · exact mem_range.mpr he₁
        · exact mem_range.mpr he₂
      · intro y hy
        simp only [W, mem_insert, mem_singleton] at hy
        rcases hy with rfl | rfl
        · exact Or.inr ⟨by omega, by omega⟩
        · exact Or.inr ⟨by omega, by omega⟩
      · simp only [W, sum_insert (show e + 1 ∉ ({e + 2} : Finset ℕ) by
          simp only [mem_singleton]; omega), sum_singleton, hv₁, one_mul, hc₁, hc₂, hdebit']
        calc
          _ ≤ (z + z ^ 2) * (a k p e * a k p s) :=
            mul_le_mul_of_nonneg_right h₂.2 (mul_nonneg ha0.le ha2.le)
          _ = ((z + z ^ 2) * a k p e) * a k p s := by ring
          _ < _ := by rw [← add_mul]; exact mul_lt_mul_of_pos_right hsum ha2


private theorem sum_binPMF (n : ℕ) (p : ℝ) :
    ∑ j ∈ range (n + 1), binPMF n p j = 1 := by
  have H := add_pow p (1 - p) n
  have hp : p + (1 - p) = 1 := by ring
  rw [hp, one_pow] at H
  rw [H]
  refine sum_congr rfl fun j _ ↦ ?_
  unfold binPMF
  ring

private theorem sum_mass (n : ℕ) (p : ℝ) : ∑ j ∈ range (n + 1), a (n + 1) p j = 1 := by
  simpa only [binPMF, a, Nat.add_sub_cancel] using sum_binPMF n p

private theorem bin_shift {n j : ℕ} (hj : j ≤ n) (p : ℝ) :
    ((j : ℝ) + 1) * binPMF (n + 1) p (j + 1) = ((n : ℝ) + 1) * p * binPMF n p j := by
  have hnat := Nat.choose_mul (n := n + 1) (k := j + 1) (s := 1) (by omega)
  have H := congrArg (fun m : ℕ ↦ (m : ℝ)) hnat
  simp only [Nat.choose_one_right, Nat.add_sub_cancel, Nat.cast_mul, Nat.cast_add, Nat.cast_one] at H
  unfold binPMF
  rw [show n + 1 - (j + 1) = n - j by omega, pow_succ]
  linear_combination (p ^ j * p * (1 - p) ^ (n - j)) * H

private theorem weighted_moment (n : ℕ) (p : ℝ) (d : ℕ → ℝ) :
    ∑ j ∈ range (n + 2), d j * (j : ℝ) * binPMF (n + 1) p j =
      (((n : ℝ) + 1) * p) * ∑ j ∈ range (n + 1), d (j + 1) * binPMF n p j := by
  rw [sum_range_succ' _ (n + 1), mul_sum]
  simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero]
  refine sum_congr rfl fun j hj ↦ ?_
  rw [Nat.cast_add, Nat.cast_one, mul_assoc, bin_shift (by have := mem_range.mp hj; omega)]
  ring

private theorem first_moment (n : ℕ) (p : ℝ) :
    ∑ j ∈ range (n + 2), (j : ℝ) * binPMF (n + 1) p j = ((n : ℝ) + 1) * p := by
  simpa only [one_mul, sum_binPMF, mul_one] using weighted_moment n p (fun _ ↦ 1)

private theorem factorial_moment (n : ℕ) (p : ℝ) :
    ∑ j ∈ range (n + 2), ((j : ℝ) * ((j : ℝ) - 1)) * binPMF (n + 1) p j =
      (((n : ℝ) + 1) * p) * ((n : ℝ) * p) := by
  have heq : (∑ j ∈ range (n + 2), (j : ℝ) * ((j : ℝ) - 1) * binPMF (n + 1) p j) =
      ∑ j ∈ range (n + 2), ((j : ℝ) - 1) * (j : ℝ) * binPMF (n + 1) p j := by
    refine sum_congr rfl fun j _ ↦ ?_
    ring
  rw [heq, weighted_moment]
  simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
  cases n with
  | zero => simp
  | succ n => rw [first_moment, Nat.cast_succ]

private theorem centered_moment (n : ℕ) (p : ℝ) (u : ℝ)
    (hu : u = ((n : ℝ) + 1) * p) :
    ∑ j ∈ range (n + 2), ((j : ℝ) - u) ^ 2 * binPMF (n + 1) p j = u * (1 - p) := by
  have heq : (∑ j ∈ range (n + 2), ((j : ℝ) - u) ^ 2 * binPMF (n + 1) p j) =
      ∑ j ∈ range (n + 2),
        ((j : ℝ) * ((j : ℝ) - 1) * binPMF (n + 1) p j +
          (1 - 2 * u) * ((j : ℝ) * binPMF (n + 1) p j) + u ^ 2 * binPMF (n + 1) p j) := by
    refine sum_congr rfl fun j _ ↦ ?_
    ring
  rw [heq, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, first_moment,
    sum_binPMF, factorial_moment, hu]
  ring

private theorem small_majorant (u : ℝ) (hu : 1 < u) (hu' : u ≤ 4/3) (j : ℕ) :
    (j : ℝ) - 2 * u + 1 ≤ (j : ℝ) * ((j : ℝ) - 1) / (2 * u ^ 2) := by
  have HD : 0 < 2 * u ^ 2 := by positivity
  apply (le_div_iff₀ HD).2
  rcases Nat.lt_trichotomy j 2 with h | h | h
  · interval_cases j <;> norm_num <;> nlinarith [mul_nonneg (sub_nonneg.mpr hu.le) (sq_nonneg u),
      sq_nonneg u]
  · subst j
    norm_num
    have hnn := mul_nonneg (sq_nonneg (u - 1)) (show 0 ≤ 2 * u + 1 by linarith)
    nlinarith
  · have hj : (3 : ℝ) ≤ j := by exact_mod_cast (show 3 ≤ j by omega)
    have hfit : 6 * ((j : ℝ) - 2 * u + 1) ≤ (4 - 2 * u) * ((j : ℝ) * ((j : ℝ) - 1)) := by
      have hfac : 0 ≤ (4 - 2 * u) * (j : ℝ) + 2 - 4 * u := by
        have H := mul_nonneg (show 0 ≤ 4 - 2 * u by linarith)
          (show 0 ≤ (j : ℝ) - 3 by linarith)
        linarith
      nlinarith [mul_nonneg (show 0 ≤ (j : ℝ) - 3 by linarith) hfac]
    have hu4 : 2 * u ^ 2 * (4 - 2 * u) ≤ 6 := by
      have H := mul_nonneg (sq_nonneg (u - 4/3)) (show 0 ≤ u + 2/3 by linarith)
      nlinarith
    have hn : 0 ≤ (j : ℝ) * ((j : ℝ) - 1) := mul_nonneg (by positivity) (by linarith)
    nlinarith [mul_le_mul_of_nonneg_left hfit HD.le, mul_le_mul_of_nonneg_right hu4 hn]

private theorem tail_bound (n e : ℕ) (p : ℝ) (hp : 0 < p) (hp' : p < 1/2)
    (u : ℝ) (hu : u = ((n : ℝ) + 1) * p) (hu' : 1 < u) :
    (∑ j ∈ range (n + 2), (if e < j then (j : ℝ) - 2 * u + 1 else 0) *
      binPMF (n + 1) p j) < 1 - p := by
  have hp₁ : p < 1 := by linarith
  have hB (j : ℕ) : 0 ≤ binPMF (n + 1) p j := by unfold binPMF; positivity
  by_cases hsmall : u ≤ 4/3
  · have HD : 0 < 2 * u ^ 2 := by positivity
    have hsum : (∑ j ∈ range (n + 2), (j : ℝ) * ((j : ℝ) - 1) * binPMF (n + 1) p j) ≤ u ^ 2 := by
      rw [factorial_moment, ← hu]
      have hnp : (n : ℝ) * p ≤ u := by rw [hu]; linarith
      exact (mul_le_mul_of_nonneg_left hnp (by positivity : 0 ≤ u)).trans_eq (by ring)
    calc
      _ ≤ ∑ j ∈ range (n + 2), (((j : ℝ) * ((j : ℝ) - 1)) * binPMF (n + 1) p j) /
          (2 * u ^ 2) := by
        refine sum_le_sum fun j _ ↦ ?_
        rw [← div_mul_eq_mul_div]
        apply mul_le_mul_of_nonneg_right _ (hB j)
        split
        · exact small_majorant u hu' hsmall j
        · apply div_nonneg _ HD.le
          cases j with
          | zero => simp
          | succ j =>
            have hj : (1 : ℝ) ≤ (↑(j + 1) : ℝ) := by exact_mod_cast (show 1 ≤ j + 1 by omega)
            exact mul_nonneg (by positivity) (by linarith)
      _ ≤ 1 / 2 := by
        rw [← sum_div]
        apply (div_le_iff₀ HD).2
        linarith
      _ < _ := by linarith
  · have HD : 0 < 4 * (u - 1) := by linarith
    calc
      _ ≤ ∑ j ∈ range (n + 2), (((j : ℝ) - u) ^ 2 * binPMF (n + 1) p j) /
          (4 * (u - 1)) := by
        refine sum_le_sum fun j _ ↦ ?_
        rw [← div_mul_eq_mul_div]
        apply mul_le_mul_of_nonneg_right _ (hB j)
        split
        · apply (le_div_iff₀ HD).2
          nlinarith [sq_nonneg ((j : ℝ) - u - 2 * (u - 1))]
        · positivity
      _ = u * (1 - p) / (4 * (u - 1)) := by rw [← sum_div, centered_moment n p u hu]
      _ < _ := by
        apply (div_lt_iff₀ HD).2
        have h : u < 4 * (u - 1) := by linarith
        nlinarith [mul_lt_mul_of_pos_right h (show 0 < 1 - p by linarith)]


/-- A first-column jump is the sole jump. Its cost is bounded by a binomial tail moment. -/
private theorem column_one {n e : ℕ} {A L p : ℝ}
    (hA : 0 < A) (hL : 0 < L) (hAk : L * (↑(n + 1) : ℝ) ≤ A)
    (hp : 0 < p) (hp' : p < 1/2) (hu' : 1 < (↑(n + 1) : ℝ) * p) :
    let c := fun y : ℕ ↦ A + L * y
    cutoff c e = 0 → cutoff c (e + 1) = 1 →
    0 < ∑ y ∈ range (n + 1), (ordinary (n + 1) p c y -
      if cutoff c (y + 1) = cutoff c y then 0 else debit (n + 1) p c y) := by
  dsimp only
  let c := fun y : ℕ ↦ A + L * y
  intro he₀ he₁
  change cutoff c e = 0 at he₀
  change cutoff c (e + 1) = 1 at he₁
  let u := ((n : ℝ) + 1) * p
  let b := a (n + 1) p
  have hq : 0 < 1 - p := by linarith
  push_cast at hu'
  change 1 < u at hu'
  have ha₀ : 0 < b 0 := mass_pos (by omega : 0 < n + 1) hp (by linarith)
  have hn : 1 < n + 1 := by
    by_contra! h
    have hn' : n = 0 := by omega
    simp [u, hn'] at hu'
    linarith
  have hratio : (1 - p) * b 1 = (u - p) * b 0 := by
    dsimp only [b]
    rw [mass_ratio (by decide : 0 < (1 : ℕ)) hn (by linarith)]
    push_cast
    simp only [div_one]
    field_simp [hq.ne']
    ring
  have hsmall : A ≤ 1 := by
    have H := (cutoff_bounds c e (by dsimp [c]; positivity)).2
    rw [he₀, Nat.cast_zero, zero_add] at H
    dsimp [c] at H
    linarith [show 0 ≤ L * (e : ℝ) by positivity]
  have hcutle (y : ℕ) (hy : y ≤ n + 1) : cutoff c y ≤ 1 := by
    unfold cutoff
    have hc : c y ≤ 2 := by
      dsimp [c]
      have hyl : L * (y : ℝ) ≤ L * (↑(n + 1) : ℝ) :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast hy) hL.le
      linarith
    have := Nat.ceil_le.mpr (show c y ≤ ((2 : ℕ) : ℝ) by exact hc)
    omega
  have hcut₀ (y : ℕ) (hy : y ≤ e) : cutoff c y = 0 := by
    have H := cutoff_mono A L hL.le hy
    change cutoff c y ≤ cutoff c e at H
    omega
  have hcut₁ (y : ℕ) (hy : e < y) (hy' : y ≤ n + 1) : cutoff c y = 1 := by
    have H := cutoff_mono A L hL.le (show e + 1 ≤ y by omega)
    change cutoff c (e + 1) ≤ cutoff c y at H
    have := hcutle y hy'
    omega
  let d : ℕ → ℝ := fun j ↦ if e < j then 1 else 0
  let T : ℝ := ∑ j ∈ range (n + 2), (if e < j then (j : ℝ) - 2 * u + 1 else 0) *
    binPMF (n + 1) p j
  have hT : T < 1 - p := tail_bound n e p hp hp' u rfl hu'
  let G : ℕ → ℝ := fun y ↦ u * (d (y + 1) * b y) +
    (1 - 2 * u) * (((1 - p) * d y + p * d (y + 1)) * b y)
  have hTG : T = ∑ y ∈ range (n + 1), G y := by
    have hs : T = (∑ j ∈ range (n + 2), d j * (j : ℝ) * binPMF (n + 1) p j) +
        (1 - 2 * u) * ∑ j ∈ range (n + 2), d j * binPMF (n + 1) p j := by
      dsimp only [T]
      rw [mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun j _ ↦ ?_
      by_cases hj : e < j
      · simp [d, hj]
        ring
      · simp [d, hj]
    rw [hs, weighted_moment, Bsum, mul_sum, mul_sum, ← sum_add_distrib]
    rfl
  let E : ℕ → ℝ := fun y ↦ ordinary (n + 1) p c y -
    if cutoff c (y + 1) = cutoff c y then 0 else debit (n + 1) p c y
  have hrow (y : ℕ) (hy : y ∈ range (n + 1)) :
      (1 - p) * E y + b 0 * G y = ((1 - p) * b 0) * b y := by
    have hy' := mem_range.mp hy
    rcases lt_trichotomy y e with hj | hj | hj
    · have h₁ := hcut₀ y hj.le
      have h₂ := hcut₀ (y + 1) (by omega)
      simp [E, G, d, ordinary, h₁, h₂, b, show ¬e < y by omega, show ¬e ≤ y by omega]
      ring
    · subst y
      simp [E, G, d, ordinary, debit, he₀, he₁, b]
      dsimp only [b] at hratio
      linear_combination (- (1 - 2 * p) * a (n + 1) p e) * hratio
    · have h₁ := hcut₁ y hj (by omega)
      have h₂ := hcut₁ (y + 1) (by omega) (by omega)
      simp [E, G, d, ordinary, h₁, h₂, b, hj, hj.le]
      dsimp only [b] at hratio
      linear_combination (a (n + 1) p y) * hratio
  have hsum := sum_congr (s₁ := range (n + 1)) rfl (fun y hy ↦ hrow y hy)
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum, ← hTG] at hsum
  have hB : ∑ y ∈ range (n + 1), b y = 1 := sum_mass n p
  rw [hB, mul_one] at hsum
  change 0 < ∑ y ∈ range (n + 1), E y
  by_contra! hbad
  have hh := mul_nonpos_of_nonneg_of_nonpos hq.le hbad
  have hh' := mul_lt_mul_of_pos_left hT ha₀
  nlinarith only [hh, hh', hsum]

set_option maxHeartbeats 1000000 in
theorem S_lower (n : ℕ) (g l p : ℝ) (hl : 0 < l) (hlg : l ≤ g) (hg : g < 1)
    (hp0 : 0 < p) (hp : p < 1 / 2) : 0 < S (n + 1) g l p := by
  let k := n + 1
  let A := (g / (1 + g)) * (k : ℝ)
  let L := l / (1 + g)
  let c := fun y : ℕ ↦ A + L * y
  let B := ⌊1 / L⌋₊
  let M : ℕ := if B < 4 then 1 else B - 3
  let F : ℕ := if B < 4 then 1 else 2
  let v : ℝ := if B = 2 then 1/2 else 1
  have hg₀ : 0 < g := hl.trans_le hlg
  have hg₁ : 0 < 1 + g := by linarith
  have hk : 0 < k := Nat.succ_pos n
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hγ : g / (1 + g) < 1 / 2 := (div_lt_iff₀ hg₁).2 (by linarith)
  have hLγ : L ≤ g / (1 + g) := div_le_div_of_nonneg_right hlg hg₁.le
  have hL : 0 < L := div_pos hl hg₁
  have hL' : L < 1/2 := hLγ.trans_lt hγ
  have hA : 0 < A := mul_pos (div_pos hg₀ hg₁) hk'
  have hAk : L * (k : ℝ) ≤ A := mul_le_mul_of_nonneg_right hLγ hk'.le
  have hA' : (1 + g) * A = g * k := by dsimp only [A]; field_simp
  have hL'': (1 + g) * L = l := by dsimp only [L]; field_simp
  have hb (y : ℕ) (hy : y ≤ k) : cutoff c y < k := by
    have hy' : (y : ℝ) ≤ k := by exact_mod_cast hy
    have hly : L * (y : ℝ) ≤ L * (k : ℝ) := mul_le_mul_of_nonneg_left hy' hL.le
    have hac : A < (k : ℝ) / 2 := by
      dsimp only [A]
      simpa only [one_div, div_eq_mul_inv, mul_comm, one_mul] using mul_lt_mul_of_pos_right hγ hk'
    have hc : c y < k := by dsimp only [c]; linarith
    have hcb := (cutoff_bounds c y (by dsimp [c]; positivity)).1
    exact_mod_cast hcb.trans hc
  have hB : 2 ≤ B := by
    apply (Nat.le_floor_iff (by positivity)).2
    apply (le_div_iff₀ hL).2
    norm_num
    linarith
  have hM : M < B := by dsimp [M]; split <;> omega
  have hF : F < B := by dsimp [F]; split <;> omega
  have hsep : M + F < B ↔ B ≠ 2 := by
    dsimp [M, F]
    split <;> omega
  let C := ordinary k p c
  let D := debit k p c
  let J := (range k).filter (fun e ↦ cutoff c (e + 1) = cutoff c e + 1 ∧
    (↑(cutoff c e + 1) : ℝ) < (k : ℝ) * p)
  change 0 < S k g l p
  rw [row_sum hg₁ hA' hL'' hA hL (by linarith) hb]
  by_cases hfirst : ∃ e ∈ J, cutoff c e = 0
  · obtain ⟨e, he, he₀⟩ := hfirst
    have hh := mem_filter.mp he
    have hj : cutoff c (e + 1) = 1 := by simpa [he₀] using hh.2.1
    have hu : 1 < (k : ℝ) * p := by simpa [he₀] using hh.2.2
    exact column_one hA hL hAk hp0 hp hu he₀ hj
  · have hcredit (y : ℕ) (hy : y ∈ range k) : 0 ≤ C y := by
      have hy' := mem_range.mp hy
      unfold C ordinary
      split
      · exact mul_nonneg (mass_pos hy' hp0 (by linarith)).le
          (mass_pos (hb y hy'.le) hp0 (by linarith)).le
      · rfl
    have hsome : ∃ y < k, cutoff c (y + 1) = cutoff c y := by
      rcases step A L hA hL (by linarith) 0 with h₀ | h₀
      · exact ⟨0, hk, h₀⟩
      · change cutoff c 1 = cutoff c 0 + 1 at h₀
        have hone : 1 < k := by have := hb 1 (by omega); omega
        rcases step A L hA hL (by linarith) 1 with h₁ | h₁
        · exact ⟨1, hone, h₁⟩
        · have := jump_gap A L hA hL 0 1 (by decide) h₀ h₁
          change B ≤ 1 at this
          omega
    have htotal : 0 < ∑ y ∈ range k, C y := by
      obtain ⟨y, hy, hy'⟩ := hsome
      apply sum_pos' hcredit
      refine ⟨y, mem_range.mpr hy, ?_⟩
      dsimp only [C]
      rw [ordinary, if_pos hy']
      exact mul_pos (mass_pos hy hp0 (by linarith)) (mass_pos (hb y hy.le) hp0 (by linarith))
    have hbuy (e : ℕ) (he : e ∈ J) : ∃ W : Finset ℕ, W ⊆ range k ∧
        (∀ y ∈ W, (y < e ∧ e ≤ y + M) ∨ (e < y ∧ y ≤ e + F)) ∧
        D e < v * ∑ y ∈ W, C y := by
      have hm := mem_filter.mp he
      have he' := mem_range.mp hm.1
      have hs : 2 ≤ cutoff c e + 1 := by
        by_contra! h
        exact hfirst ⟨e, he, by omega⟩
      have hsk : cutoff c e + 1 < k := hm.2.1 ▸ hb (e + 1) (by omega)
      exact buy_rows hA hL hL' hAk hp0 hp he' hm.2.1 hs hm.2.2 hsk
    classical
    let W : ℕ → Finset ℕ := fun e ↦ if he : e ∈ J then (hbuy e he).choose else ∅
    have hW (e : ℕ) (he : e ∈ J) :
        W e ⊆ range k ∧ (∀ y ∈ W e, (y < e ∧ e ≤ y + M) ∨ (e < y ∧ y ≤ e + F)) ∧
        D e < v * ∑ y ∈ W e, C y := by
      simp only [W, dif_pos he]
      exact (hbuy e he).choose_spec
    have hgap (i : ℕ) (hi : i ∈ J) (j : ℕ) (hj : j ∈ J) (hij : i < j) : B ≤ j - i :=
      jump_gap A L hA hL i j hij (mem_filter.mp hi).2.1 (mem_filter.mp hj).2.1
    have huses (y : ℕ) (_hy : y ∈ range k) :
        (↑(J.filter (fun e ↦ y ∈ W e)).card : ℝ) * v ≤ 1 := by
      have hh := uses_bound hgap hM hF (fun e he ↦ (hW e he).2.1) y
      simp only [hsep] at hh
      by_cases hB2 : B = 2
      · have h : (↑(J.filter (fun e ↦ y ∈ W e)).card : ℝ) ≤ 2 :=
          by exact_mod_cast (show _ ≤ (2 : ℕ) by simpa [hB2] using hh)
        simp only [v, hB2, if_pos]
        linarith
      · have h : (↑(J.filter (fun e ↦ y ∈ W e)).card : ℝ) ≤ 1 :=
          by exact_mod_cast (show _ ≤ (1 : ℕ) by simpa [hB2] using hh)
        simpa [v, hB2] using h
    have hS := pay_all hcredit htotal (fun e he ↦ (hW e he).1) huses (fun e he ↦ (hW e he).2.2)
    apply hS.trans_le
    change (∑ y ∈ range k, C y) - (∑ e ∈ J, D e) ≤
      ∑ y ∈ range k, (C y - if cutoff c (y + 1) = cutoff c y then 0 else D y)
    rw [sum_sub_distrib]
    apply sub_le_sub_left
    dsimp only [J]
    rw [sum_filter]
    refine sum_le_sum fun y hy ↦ ?_
    have hy' := mem_range.mp hy
    rcases step A L hA hL (by linarith) y with hh | hh
    · change cutoff c (y + 1) = cutoff c y at hh
      simp [hh]
    · change cutoff c (y + 1) = cutoff c y + 1 at hh
      by_cases hneg : (↑(cutoff c y + 1) : ℝ) < (k : ℝ) * p
      · have hn : (↑(cutoff c y) : ℝ) + 1 < (k : ℝ) * p := by simpa using hneg
        simp [hh, hn]
      · simp only [hh, Nat.succ_ne_self, hneg, and_false, if_false]
        change D y ≤ 0
        have ht : cutoff c y + 1 < k := hh ▸ hb (y + 1) (by omega)
        have hratio := mass_ratio (Nat.succ_pos (cutoff c y)) ht (show p < 1 by linarith)
        rw [Nat.succ_sub_one] at hratio
        have hspos : (0 : ℝ) < (↑(cutoff c y + 1) : ℝ) := by positivity
        have hden : 0 < 1 - p := by linarith
        have hf : (((k : ℝ) * p / (↑(cutoff c y + 1) : ℝ) - p) / (1 - p)) ≤ 1 := by
          apply (div_le_iff₀ hden).2
          have hd : (k : ℝ) * p / (↑(cutoff c y + 1) : ℝ) ≤ 1 :=
            (div_le_iff₀ hspos).2 (by simpa using le_of_not_gt hneg)
          linarith
        have he : a k p (cutoff c y + 1) ≤ a k p (cutoff c y) := by
          rw [hratio]
          exact mul_le_of_le_one_left (mass_pos (hb y hy'.le) hp0 (by linarith)).le hf
        exact mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos (by linarith) (sub_nonpos.mpr he))
          (mass_pos hy' hp0 (by linarith)).le

end Lower

theorem S_pos_lower (n : ℕ) (g l p : ℝ) (hl : 0 < l) (hlg : l ≤ g) (hg : g < 1)
    (hp0 : 0 < p) (hp : p < 1 / 2) : 0 < S (n + 1) g l p :=
  Lower.S_lower n g l p hl hlg hg hp0 hp

end MO478827

theorem OMA.solution : type_of% @OMA.S_mo_478827.main := by
  intro k hk g l _ hg1 hl0 _ hlg
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  refine MO478827.strictAnti_of_S_pos (n + 1) hk g l fun p hp0 hp1 => ?_
  rcases lt_or_ge p (1 / 2) with h | h
  · exact MO478827.S_pos_lower n g l p hl0 hlg hg1 hp0 h
  · exact MO478827.S_pos_upper n g l p hl0 hlg hg1 h hp1
