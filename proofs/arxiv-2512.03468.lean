import OMAStatements.S_arxiv_2512_03468
import Mathlib

open OMA.S_arxiv_2512_03468 Matrix

variable {R : Type*} [CommRing R]

def W (a b : R) : ℕ → R
  | 0 => 2
  | 1 => a
  | n+2 => a * W a b (n+1) - b * W a b n

theorem hW {S} [CommRing S] (f : R →+* S) (a b : R) (n) : f (W a b n) = W (f a) (f b) n := by
  induction n using Nat.twoStepInduction <;> simp_all [W, map_ofNat]

theorem hI {S} [CommRing S] (a b : ℤ) (n) : ((W a b n : ℤ) : S) = W (a : S) b n := by
  simpa using hW (Int.castRingHom S) a b n

theorem VW (P Q : ℤ) (n) : V P Q n = W P Q n := by
  induction n using Nat.twoStepInduction <;> simp_all [V, W]

theorem TV (N : Matrix (Fin 2) (Fin 2) R) (r) : (N ^ r).trace = W N.trace N.det r := by
  induction r using Nat.twoStepInduction with
  | zero => simp [W]
  | one => simp [W]
  | more n h1 h2 =>
    have : N * N = N.trace • N - N.det • 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [mul_apply, trace_fin_two, det_fin_two] <;> ring
    rw [pow_succ, pow_succ, mul_assoc, this, mul_sub, mul_smul_comm, mul_smul_comm, mul_one,
      ← pow_succ]
    simp [W, h1, h2]

theorem TW (a b : R) (r) : W a b r = (!![a, -b; 1, 0] ^ r).trace := by
  rw [TV]; simp [trace_fin_two]

theorem WM (a b : R) (m r : ℕ) : W a b (m * r) = W (W a b m) (b ^ m) r := by
  rw [TW, pow_mul, TV, ← TW, det_pow]; simp

theorem B (C E : Matrix (Fin 2) (Fin 2) R) (hE : ∀ Z, E * Z * E = 0) (m : ℕ) : ∀ r,
    ((C + E) ^ m * C ^ r).trace = (C ^ (m + r)).trace + (m : R) * (C ^ (m + r - 1) * E).trace := by
  have A : ∀ m, (C + E) ^ m * E = C ^ m * E := fun m => by
    induction m with
    | zero => simp
    | succ m ih => simp only [pow_succ', mul_assoc, ih, add_mul, hE, add_zero]
  induction m with
  | zero => simp
  | succ m ih =>
    intro r
    rw [pow_succ, mul_add, add_mul, trace_add, mul_assoc, ← pow_succ', ih, trace_mul_cycle,
      mul_assoc (C ^ r), A, ← mul_assoc, ← pow_add, show m + (r + 1) - 1 = r + m by omega,
      show m + 1 + r - 1 = r + m by omega, show m + (r + 1) = m + 1 + r by omega]
    push_cast; ring

theorem L (p j : ℕ) (x x' y y' : ℤ) (hj : 1 ≤ j) (h1 : x ≡ x' [ZMOD p ^ j]) (h2 : y ≡ y' [ZMOD p ^ j]) :
    W x y p ≡ W x' y' p [ZMOD p ^ (j + 1)] := by
  obtain ⟨u, hu⟩ := (Int.modEq_iff_dvd.1 h1)
  obtain ⟨v, hv⟩ := (Int.modEq_iff_dvd.1 h2)
  have := (ZMod.intCast_eq_intCast_iff (c := p ^ (j + 1)) (a := W x y p) (b := W x' y' p)).1
  push_cast at this
  apply this
  rw [hI, hI, TW, TW]
  have hc : ∀ i, j + 1 ≤ i → ((p : ZMod (p ^ (j + 1))) ^ i) = 0 := fun i hi => by
    rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff]; exact pow_dvd_pow p hi
  obtain rfl : x' = x + p ^ j * u := by linarith
  obtain rfl : y' = y + p ^ j * v := by linarith
  set E : Matrix (Fin 2) (Fin 2) (ZMod (p ^ (j + 1))) := ((p : ZMod (p ^ (j + 1))) ^ j) • !![(u : ZMod (p ^ (j + 1))), -(v : ZMod (p ^ (j + 1))); 0, 0]
  have h2j := hc (j + j) (by omega)
  have hE : ∀ Z, E * Z * E = 0 := fun Z => by
    simp only [E, smul_mul_assoc, mul_smul_comm, smul_smul, ← pow_add, h2j, zero_smul]
  have := B !![(x : ZMod (p ^ (j + 1))), -y; 1, 0] E hE p 0
  simp only [pow_zero, mul_one, add_zero] at this
  rw [show !![((x + p ^ j * u : ℤ) : ZMod (p ^ (j + 1))), -((y + p ^ j * v : ℤ) : ZMod _); 1, 0] =
    !![(x : ZMod (p ^ (j + 1))), -y; 1, 0] + E by ext i k; fin_cases i <;> fin_cases k <;> simp [E] <;> ring, this]
  simp only [E, mul_smul_comm, trace_smul, smul_eq_mul, ← mul_assoc, ← pow_succ', hc _ le_rfl, zero_mul, add_zero]

theorem OMA.solution : type_of% @OMA.S_arxiv_2512_03468.main := by
  intro P Q p k n hp hn
  have := Fact.mk hp
  rw [VW, VW, mul_comm, WM, mul_comm, WM]
  generalize W P Q n = A
  generalize Q ^ n = B
  induction k with
  | zero =>
    simp only [zero_add, pow_one, pow_zero]
    have := (ZMod.intCast_eq_intCast_iff (c := p) (a := W A B p) (b := W A B 1)).1
    apply this
    rw [hI, hI, TW, ZMod.trace_pow_card]
    simp [W, trace_fin_two, ZMod.pow_card]
  | succ k ih =>
    rw [pow_succ p (k + 1), WM]
    conv_rhs => rw [pow_succ, WM]
    refine L p (k + 1) _ _ _ _ (by omega) ih ?_
    have := dvd_sub_pow_of_dvd_sub (R := ℤ) (p := p) (a := B) (b := B ^ p) ?_ k
    · rw [← pow_mul, ← pow_succ'] at this
      exact Int.modEq_iff_dvd.2 this
    · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rw [ZMod.pow_card, sub_self]
