import OMAStatements.S_mo_126666
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.Abs
import Mathlib.Tactic.NormNum.NatFactorial
import Mathlib.Tactic.Positivity

open Matrix Finset OMA.S_mo_126666

private noncomputable def witness (s : ℝ) : RealMatrix 2 :=
  !![91 / 100, s * (3 / 10); s * (3 / 10), 11 / 100]

private theorem witness_posDef (s : ℝ) (hs : s ^ 2 = 1) : (witness s).PosDef := by
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [witness, Matrix.conjTranspose_apply]
  · intro x hx
    have hnorm : 0 < (x 0)^2 + (x 1)^2 := by
      by_cases h0 : x 0 = 0
      · have h1 : x 1 ≠ 0 := by
          intro h1
          apply hx
          funext i
          fin_cases i
          · exact h0
          · exact h1
        rw [h0, zero_pow (by decide), zero_add]
        exact sq_pos_of_ne_zero h1
      · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h0) (sq_nonneg _)
    have hquad :
        star x ⬝ᵥ (witness s *ᵥ x) =
          (9 / 10) * (x 0 + s * x 1 / 3)^2 + (1 / 100) * ((x 0)^2 + (x 1)^2) := by
      simp [dotProduct, Matrix.mulVec, witness, Fin.sum_univ_two, Pi.star_apply]
      linear_combination -((x 1)^2 / 10) * hs
    rw [hquad]
    exact add_pos_of_nonneg_of_pos (mul_nonneg (by norm_num) (sq_nonneg _))
      (mul_pos (by norm_num) hnorm)

private theorem two_perms :
    (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide

private theorem swap_ne_one : Equiv.swap (0 : Fin 2) 1 ≠ 1 := by decide

private noncomputable def family : Fin 2 → RealMatrix 2 := ![witness 1, witness (-1)]

private theorem arithmetic_mean :
    (1 / (2 : ℝ)) • (∑ i : Fin 2, family i) =
      Matrix.diagonal ![91 / 100, 11 / 100] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Fin.sum_univ_two, family, witness, Matrix.diagonal_apply]

private theorem product_mean :
    (1 / ((2 : ℕ).factorial : ℝ)) •
        (∑ order : Equiv.Perm (Fin 2), (List.ofFn fun i => family (order i)).prod) =
      Matrix.diagonal ![7381 / 10000, -(779 / 10000)] := by
  rw [two_perms, Finset.sum_insert (by simpa using swap_ne_one.symm), Finset.sum_singleton]
  norm_num only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one,
    Equiv.Perm.one_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Fin.sum_univ_two, family, witness, Matrix.mul_apply, Matrix.diagonal_apply,
      Nat.factorial]

private theorem ordered_pair_from_range {f g : Fin 2 → ℝ} (hf : f 1 ≤ f 0)
    (hg : g 1 ≤ g 0) (hr : Set.range f = Set.range g) : f = g := by
  have bounds (u v : Fin 2 → ℝ) (hr : Set.range u ⊆ Set.range v) (hv : v 1 ≤ v 0) :
      u 0 ≤ v 0 ∧ v 1 ≤ u 1 := by
    have h0 : u 0 ∈ Set.range v := hr ⟨0, rfl⟩
    have h1 : u 1 ∈ Set.range v := hr ⟨1, rfl⟩
    obtain ⟨i, hi⟩ := h0
    obtain ⟨j, hj⟩ := h1
    rw [← hi, ← hj]
    exact ⟨by fin_cases i <;> first | exact le_rfl | exact hv,
      by fin_cases j <;> first | exact le_rfl | exact hv⟩
  have hfg := bounds f g hr.le hg
  have hgf := bounds g f hr.symm.le hf
  funext i
  fin_cases i
  · exact le_antisymm hfg.1 hgf.1
  · exact le_antisymm hgf.2 hfg.2

private theorem singular_diagonal_two (d : Fin 2 → ℝ) (hd : |d 1| ≤ |d 0|)
    (i : Fin 2) : singularValue (Matrix.diagonal d) i = |d i| := by
  let D := Matrix.diagonal d
  let H := Matrix.isHermitian_conjTranspose_mul_self D
  let e := finCongr (Fintype.card_fin 2).symm
  let f : Fin 2 → ℝ := H.eigenvalues₀ ∘ e
  let g : Fin 2 → ℝ := fun j => (d j)^2
  have hprod : Dᴴ * D = Matrix.diagonal g := by
    simp [D, g, Matrix.diagonal_mul_diagonal, pow_two]
  have hrange : Set.range f = Set.range g := calc
    Set.range f = Set.range H.eigenvalues₀ := e.surjective.range_comp _
    _ = Set.range H.eigenvalues := by
      exact ((Fintype.equivOfCardEq (Fintype.card_fin 2)).symm.surjective.range_comp _).symm
    _ = Set.range g := by
      rw [← H.spectrum_real_eq_range_eigenvalues, hprod, spectrum_diagonal]
  have hf : f 1 ≤ f 0 := H.eigenvalues₀_antitone (by decide)
  have hg : g 1 ≤ g 0 := by
    simpa only [g, sq_abs] using pow_le_pow_left₀ (abs_nonneg (d 1)) hd 2
  have heq := congrFun (ordered_pair_from_range hf hg hrange) i
  change Real.sqrt (f i) = |d i|
  rw [heq]
  exact Real.sqrt_sq_eq_abs _

theorem OMA.solution : type_of% @OMA.S_mo_126666.main := by
  refine ⟨2, 2, family, by decide, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact witness_posDef 1 (by norm_num)
    · exact witness_posDef (-1) (by norm_num)
  · dsimp only
    refine ⟨1, ?_⟩
    simp only [Nat.cast_ofNat]
    rw [arithmetic_mean, product_mean]
    have hiic : (Finset.Iic (1 : Fin 2)) = Finset.univ := by decide
    rw [hiic, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [singular_diagonal_two (d := ![91 / 100, 11 / 100]) (by norm_num),
      singular_diagonal_two (d := ![7381 / 10000, -(779 / 10000)]) (by norm_num)]
    norm_num only [Matrix.cons_val_zero, Matrix.cons_val_one, abs_of_nonneg, abs_neg]
    simp only [← Real.sqrt_eq_rpow]
    have hfirst : (85 / 100 : ℝ) < Real.sqrt (7381 / 10000) := by
      rw [← Real.sqrt_sq (show (0 : ℝ) ≤ 85 / 100 by norm_num)]
      exact Real.sqrt_lt_sqrt (by positivity) (by norm_num)
    have hsecond : (27 / 100 : ℝ) < Real.sqrt (779 / 10000) := by
      rw [← Real.sqrt_sq (show (0 : ℝ) ≤ 27 / 100 by norm_num)]
      exact Real.sqrt_lt_sqrt (by positivity) (by norm_num)
    linarith
