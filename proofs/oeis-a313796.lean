import OMAStatements.S_oeis_a313796

namespace OMA.S_oeis_a313796_Proof

open OMA.S_oeis_a313796
open PowerSeries

private def c_m4n : Fin 24 → ℤ := fun s => match s.val with | 0 => 6 | 1 => 3 | 2 => 0 | 3 => 0 | 4 => 5 | 5 => 2 | 6 => 3 | 7 => 0 | 8 => 1 | 9 => 2 | 10 => 3 | 11 => 5 | 12 => 4 | 13 => 2 | 14 => 4 | 15 => 1 | 16 => 2 | 17 => 5 | 18 => 4 | 19 => 3 | 20 => 1 | 21 => 2 | 22 => 3 | _ => 4
private def c_m4p : Fin 24 → ℤ := fun s => match s.val with | 0 => 2 | 1 => 4 | 2 => 1 | 3 => 2 | 4 => 1 | 5 => 3 | 6 => 3 | 7 => 0 | 8 => 2 | 9 => -1 | 10 => 0 | 11 => 2 | 12 => 0 | 13 => 2 | 14 => 3 | 15 => 1 | 16 => 0 | 17 => 3 | 18 => 1 | 19 => 2 | 20 => 0 | 21 => 1 | 22 => 1 | _ => 2
private def c_m2n : Fin 24 → ℤ := fun s => match s.val with | 0 => 5 | 1 => 0 | 2 => -1 | 3 => -2 | 4 => 4 | 5 => -1 | 6 => 1 | 7 => 0 | 8 => -1 | 9 => 2 | 10 => 3 | 11 => 3 | 12 => 4 | 13 => 0 | 14 => 2 | 15 => 0 | 16 => 2 | 17 => 3 | 18 => 3 | 19 => 1 | 20 => 1 | 21 => 1 | 22 => 2 | _ => 2
private def c_m2p : Fin 24 → ℤ := fun s => match s.val with | 0 => -2 | 1 => 3 | 2 => 1 | 3 => 2 | 4 => -2 | 5 => 3 | 6 => 2 | 7 => 0 | 8 => 2 | 9 => -3 | 10 => -3 | 11 => -1 | 12 => -3 | 13 => 2 | 14 => 1 | 15 => 1 | 16 => -2 | 17 => 0 | 18 => -2 | 19 => 1 | 20 => -1 | 21 => 0 | 22 => -1 | _ => 0
private def c_2n  : Fin 24 → ℤ := fun s => match s.val with | 0 => 2 | 1 => -3 | 2 => -1 | 3 => -2 | 4 => 2 | 5 => -3 | 6 => -2 | 7 => 0 | 8 => -2 | 9 => 3 | 10 => 3 | 11 => 1 | 12 => 3 | 13 => -2 | 14 => -1 | 15 => -1 | 16 => 2 | 17 => 0 | 18 => 2 | 19 => -1 | 20 => 1 | 21 => 0 | 22 => 1 | _ => 0
private def c_2p  : Fin 24 → ℤ := fun s => match s.val with | 0 => -5 | 1 => 0 | 2 => 1 | 3 => 2 | 4 => -4 | 5 => 1 | 6 => -1 | 7 => 0 | 8 => 1 | 9 => -2 | 10 => -3 | 11 => -3 | 12 => -4 | 13 => 0 | 14 => -2 | 15 => 0 | 16 => -2 | 17 => -3 | 18 => -3 | 19 => -1 | 20 => -1 | 21 => -1 | 22 => -2 | _ => -2
private def c_4n  : Fin 24 → ℤ := fun s => match s.val with | 0 => -2 | 1 => -4 | 2 => -1 | 3 => -2 | 4 => -1 | 5 => -3 | 6 => -3 | 7 => 0 | 8 => -2 | 9 => 1 | 10 => 0 | 11 => -2 | 12 => 0 | 13 => -2 | 14 => -3 | 15 => -1 | 16 => 0 | 17 => -3 | 18 => -1 | 19 => -2 | 20 => 0 | 21 => -1 | 22 => -1 | _ => -2
private def c_4p  : Fin 24 → ℤ := fun s => match s.val with | 0 => -6 | 1 => -3 | 2 => 0 | 3 => 0 | 4 => -5 | 5 => -2 | 6 => -3 | 7 => 0 | 8 => -1 | 9 => -2 | 10 => -3 | 11 => -5 | 12 => -4 | 13 => -2 | 14 => -4 | 15 => -1 | 16 => -2 | 17 => -5 | 18 => -4 | 19 => -3 | 20 => -1 | 21 => -2 | 22 => -3 | _ => -4

private def imax (a b : ℤ) : ℤ := if a ≤ b then b else a
private def imin (a b : ℤ) : ℤ := if a ≤ b then a else b
private lemma imax_le_iff {a b c : ℤ} : imax a b ≤ c ↔ a ≤ c ∧ b ≤ c := by unfold imax; split_ifs <;> omega
private lemma le_imin_iff {a b c : ℤ} : c ≤ imin a b ↔ c ≤ a ∧ c ≤ b := by unfold imin; split_ifs <;> omega

private def A4  (y : ℤ) (s : Fin 24) : ℤ := imax (3 * y + c_4p s) (-3 * y + c_4n s)
private def A2  (y : ℤ) (s : Fin 24) : ℤ := imax (6 * y + c_2p s) (-6 * y + c_2n s)
private def Am2 (y : ℤ) (s : Fin 24) : ℤ := imax (6 * y + c_m2p s) (-6 * y + c_m2n s)
private def Am4 (y : ℤ) (s : Fin 24) : ℤ := imax (3 * y + c_m4p s) (-3 * y + c_m4n s)

private def distF (v : ℤ × ℤ × Fin 24) : ℤ :=
  imax (imax (4 * v.1 + A4 v.2.1 v.2.2) (2 * v.1 + A2 v.2.1 v.2.2))
       (imax (-2 * v.1 + Am2 v.2.1 v.2.2) (-4 * v.1 + Am4 v.2.1 v.2.2))

private lemma distF_le_iff (x y : ℤ) (s : Fin 24) (M : ℤ) :
    distF (x, y, s) ≤ M ↔
      (-4 * x - 3 * y + c_m4n s ≤ M) ∧ (-4 * x + 3 * y + c_m4p s ≤ M) ∧
      (-2 * x - 6 * y + c_m2n s ≤ M) ∧ (-2 * x + 6 * y + c_m2p s ≤ M) ∧
      (2 * x - 6 * y + c_2n s ≤ M) ∧ (2 * x + 6 * y + c_2p s ≤ M) ∧
      (4 * x - 3 * y + c_4n s ≤ M) ∧ (4 * x + 3 * y + c_4p s ≤ M) := by
  unfold distF A4 A2 Am2 Am4
  dsimp only
  simp only [imax_le_iff]
  constructor
  · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
    unfold imax at h1 h2 h3 h4; split_ifs at h1 h2 h3 h4 <;> refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> (unfold imax; split_ifs <;> omega)

private lemma distF_v0 : distF v0 = 0 := by decide

private lemma c_eval_0 : c_m4n 0 = 6 ∧ c_m4p 0 = 2 ∧ c_m2n 0 = 5 ∧ c_m2p 0 = -2 ∧ c_2n 0 = 2 ∧ c_2p 0 = -5 ∧ c_4n 0 = -2 ∧ c_4p 0 = -6 := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
private lemma c_eval_1 : c_m4n 1 = 3 ∧ c_m4p 1 = 4 ∧ c_m2n 1 = 0 ∧ c_m2p 1 = 3 ∧ c_2n 1 = -3 ∧ c_2p 1 = 0 ∧ c_4n 1 = -4 ∧ c_4p 1 = -3 := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
private lemma c_eval_2 : c_m4n 2 = 0 ∧ c_m4p 2 = 1 ∧ c_m2n 2 = -1 ∧ c_m2p 2 = 1 ∧ c_2n 2 = -1 ∧ c_2p 2 = 1 ∧ c_4n 2 = -1 ∧ c_4p 2 = 0 := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
private lemma c_eval_3 : c_m4n 3 = 0 ∧ c_m4p 3 = 2 ∧ c_m2n 3 = -2 ∧ c_m2p 3 = 2 ∧ c_2n 3 = -2 ∧ c_2p 3 = 2 ∧ c_4n 3 = -2 ∧ c_4p 3 = 0 := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
private lemma c_eval_4 : c_m4n 4 = 5 ∧ c_m4p 4 = 1 ∧ c_m2n 4 = 4 ∧ c_m2p 4 = -2 ∧ c_2n 4 = 2 ∧ c_2p 4 = -4 ∧ c_4n 4 = -1 ∧ c_4p 4 = -5 := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
private lemma c_eval_5 : c_m4n 5 = 2 ∧ c_m4p 5 = 3 ∧ c_m2n 5 = -1 ∧ c_m2p 5 = 3 ∧ c_2n 5 = -3 ∧ c_2p 5 = 1 ∧ c_4n 5 = -3 ∧ c_4p 5 = -2 := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
private lemma c_eval_6 : c_m4n 6 = 3 ∧ c_m4p 6 = 3 ∧ c_m2n 6 = 1 ∧ c_m2p 6 = 2 ∧ c_2n 6 = -2 ∧ c_2p 6 = -1 ∧ c_4n 6 = -3 ∧ c_4p 6 = -3 := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
private lemma c_eval_7 : c_m4n 7 = 0 ∧ c_m4p 7 = 0 ∧ c_m2n 7 = 0 ∧ c_m2p 7 = 0 ∧ c_2n 7 = 0 ∧ c_2p 7 = 0 ∧ c_4n 7 = 0 ∧ c_4p 7 = 0 := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
private lemma c_eval_8 : c_m4n 8 = 1 ∧ c_m4p 8 = 2 ∧ c_m2n 8 = -1 ∧ c_m2p 8 = 2 ∧ c_2n 8 = -2 ∧ c_2p 8 = 1 ∧ c_4n 8 = -2 ∧ c_4p 8 = -1 := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
private lemma c_eval_9 : c_m4n 9 = 2 ∧ c_m4p 9 = -1 ∧ c_m2n 9 = 2 ∧ c_m2p 9 = -3 ∧ c_2n 9 = 3 ∧ c_2p 9 = -2 ∧ c_4n 9 = 1 ∧ c_4p 9 = -2 := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
private lemma c_eval_10 : c_m4n 10 = 3 ∧ c_m4p 10 = 0 ∧ c_m2n 10 = 3 ∧ c_m2p 10 = -3 ∧ c_2n 10 = 3 ∧ c_2p 10 = -3 ∧ c_4n 10 = 0 ∧ c_4p 10 = -3 := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
private lemma c_eval_11 : c_m4n 11 = 5 ∧ c_m4p 11 = 2 ∧ c_m2n 11 = 3 ∧ c_m2p 11 = -1 ∧ c_2n 11 = 1 ∧ c_2p 11 = -3 ∧ c_4n 11 = -2 ∧ c_4p 11 = -5 := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
private lemma c_eval_12 : c_m4n 12 = 4 ∧ c_m4p 12 = 0 ∧ c_m2n 12 = 4 ∧ c_m2p 12 = -3 ∧ c_2n 12 = 3 ∧ c_2p 12 = -4 ∧ c_4n 12 = 0 ∧ c_4p 12 = -4 := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
private lemma c_eval_13 : c_m4n 13 = 2 ∧ c_m4p 13 = 2 ∧ c_m2n 13 = 0 ∧ c_m2p 13 = 2 ∧ c_2n 13 = -2 ∧ c_2p 13 = 0 ∧ c_4n 13 = -2 ∧ c_4p 13 = -2 := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
private lemma c_eval_14 : c_m4n 14 = 4 ∧ c_m4p 14 = 3 ∧ c_m2n 14 = 2 ∧ c_m2p 14 = 1 ∧ c_2n 14 = -1 ∧ c_2p 14 = -2 ∧ c_4n 14 = -3 ∧ c_4p 14 = -4 := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
private lemma c_eval_15 : c_m4n 15 = 1 ∧ c_m4p 15 = 1 ∧ c_m2n 15 = 0 ∧ c_m2p 15 = 1 ∧ c_2n 15 = -1 ∧ c_2p 15 = 0 ∧ c_4n 15 = -1 ∧ c_4p 15 = -1 := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
private lemma c_eval_16 : c_m4n 16 = 2 ∧ c_m4p 16 = 0 ∧ c_m2n 16 = 2 ∧ c_m2p 16 = -2 ∧ c_2n 16 = 2 ∧ c_2p 16 = -2 ∧ c_4n 16 = 0 ∧ c_4p 16 = -2 := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
private lemma c_eval_17 : c_m4n 17 = 5 ∧ c_m4p 17 = 3 ∧ c_m2n 17 = 3 ∧ c_m2p 17 = 0 ∧ c_2n 17 = 0 ∧ c_2p 17 = -3 ∧ c_4n 17 = -3 ∧ c_4p 17 = -5 := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
private lemma c_eval_18 : c_m4n 18 = 4 ∧ c_m4p 18 = 1 ∧ c_m2n 18 = 3 ∧ c_m2p 18 = -2 ∧ c_2n 18 = 2 ∧ c_2p 18 = -3 ∧ c_4n 18 = -1 ∧ c_4p 18 = -4 := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
private lemma c_eval_19 : c_m4n 19 = 3 ∧ c_m4p 19 = 2 ∧ c_m2n 19 = 1 ∧ c_m2p 19 = 1 ∧ c_2n 19 = -1 ∧ c_2p 19 = -1 ∧ c_4n 19 = -2 ∧ c_4p 19 = -3 := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
private lemma c_eval_20 : c_m4n 20 = 1 ∧ c_m4p 20 = 0 ∧ c_m2n 20 = 1 ∧ c_m2p 20 = -1 ∧ c_2n 20 = 1 ∧ c_2p 20 = -1 ∧ c_4n 20 = 0 ∧ c_4p 20 = -1 := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
private lemma c_eval_21 : c_m4n 21 = 2 ∧ c_m4p 21 = 1 ∧ c_m2n 21 = 1 ∧ c_m2p 21 = 0 ∧ c_2n 21 = 0 ∧ c_2p 21 = -1 ∧ c_4n 21 = -1 ∧ c_4p 21 = -2 := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
private lemma c_eval_22 : c_m4n 22 = 3 ∧ c_m4p 22 = 1 ∧ c_m2n 22 = 2 ∧ c_m2p 22 = -1 ∧ c_2n 22 = 1 ∧ c_2p 22 = -2 ∧ c_4n 22 = -1 ∧ c_4p 22 = -3 := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
private lemma c_eval_23 : c_m4n 23 = 4 ∧ c_m4p 23 = 2 ∧ c_m2n 23 = 2 ∧ c_m2p 23 = 0 ∧ c_2n 23 = 0 ∧ c_2p 23 = -2 ∧ c_4n 23 = -2 ∧ c_4p 23 = -4 := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private lemma fin_cases_K (s : Fin 24) : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 ∨ s = 7 ∨ s = 8 ∨ s = 9 ∨ s = 10 ∨ s = 11 ∨ s = 12 ∨ s = 13 ∨ s = 14 ∨ s = 15 ∨ s = 16 ∨ s = 17 ∨ s = 18 ∨ s = 19 ∨ s = 20 ∨ s = 21 ∨ s = 22 ∨ s = 23 := by revert s; decide

private lemma distF_nonneg (v : ℤ × ℤ × Fin 24) : 0 ≤ distF v := by
  rcases v with ⟨x, y, s⟩
  have h := (distF_le_iff x y s (distF (x, y, s))).mp (le_refl _)
  rcases fin_cases_K s with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rcases c_eval_0 with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩; simp only [h1, h2, h3, h4, h5, h6, h7, h8] at h; omega
  · rcases c_eval_1 with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩; simp only [h1, h2, h3, h4, h5, h6, h7, h8] at h; omega
  · rcases c_eval_2 with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩; simp only [h1, h2, h3, h4, h5, h6, h7, h8] at h; omega
  · rcases c_eval_3 with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩; simp only [h1, h2, h3, h4, h5, h6, h7, h8] at h; omega
  · rcases c_eval_4 with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩; simp only [h1, h2, h3, h4, h5, h6, h7, h8] at h; omega
  · rcases c_eval_5 with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩; simp only [h1, h2, h3, h4, h5, h6, h7, h8] at h; omega
  · rcases c_eval_6 with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩; simp only [h1, h2, h3, h4, h5, h6, h7, h8] at h; omega
  · rcases c_eval_7 with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩; simp only [h1, h2, h3, h4, h5, h6, h7, h8] at h; omega
  · rcases c_eval_8 with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩; simp only [h1, h2, h3, h4, h5, h6, h7, h8] at h; omega
  · rcases c_eval_9 with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩; simp only [h1, h2, h3, h4, h5, h6, h7, h8] at h; omega
  · rcases c_eval_10 with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩; simp only [h1, h2, h3, h4, h5, h6, h7, h8] at h; omega
  · rcases c_eval_11 with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩; simp only [h1, h2, h3, h4, h5, h6, h7, h8] at h; omega
  · rcases c_eval_12 with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩; simp only [h1, h2, h3, h4, h5, h6, h7, h8] at h; omega
  · rcases c_eval_13 with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩; simp only [h1, h2, h3, h4, h5, h6, h7, h8] at h; omega
  · rcases c_eval_14 with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩; simp only [h1, h2, h3, h4, h5, h6, h7, h8] at h; omega
  · rcases c_eval_15 with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩; simp only [h1, h2, h3, h4, h5, h6, h7, h8] at h; omega
  · rcases c_eval_16 with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩; simp only [h1, h2, h3, h4, h5, h6, h7, h8] at h; omega
  · rcases c_eval_17 with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩; simp only [h1, h2, h3, h4, h5, h6, h7, h8] at h; omega
  · rcases c_eval_18 with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩; simp only [h1, h2, h3, h4, h5, h6, h7, h8] at h; omega
  · rcases c_eval_19 with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩; simp only [h1, h2, h3, h4, h5, h6, h7, h8] at h; omega
  · rcases c_eval_20 with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩; simp only [h1, h2, h3, h4, h5, h6, h7, h8] at h; omega
  · rcases c_eval_21 with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩; simp only [h1, h2, h3, h4, h5, h6, h7, h8] at h; omega
  · rcases c_eval_22 with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩; simp only [h1, h2, h3, h4, h5, h6, h7, h8] at h; omega
  · rcases c_eval_23 with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩; simp only [h1, h2, h3, h4, h5, h6, h7, h8] at h; omega

private lemma distF_eq_zero_iff (v : ℤ × ℤ × Fin 24) : distF v = 0 ↔ v = v0 := by
  constructor
  · rcases v with ⟨x, y, s⟩
    intro h0
    have h := (distF_le_iff x y s 0).mp (le_of_eq h0)
    rcases fin_cases_K s with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rcases c_eval_0 with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩; simp only [h1, h2, h3, h4, h5, h6, h7, h8] at h; omega
    · rcases c_eval_1 with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩; simp only [h1, h2, h3, h4, h5, h6, h7, h8] at h; omega
    · rcases c_eval_2 with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩; simp only [h1, h2, h3, h4, h5, h6, h7, h8] at h; omega
    · rcases c_eval_3 with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩; simp only [h1, h2, h3, h4, h5, h6, h7, h8] at h; omega
    · rcases c_eval_4 with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩; simp only [h1, h2, h3, h4, h5, h6, h7, h8] at h; omega
    · rcases c_eval_5 with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩; simp only [h1, h2, h3, h4, h5, h6, h7, h8] at h; omega
    · rcases c_eval_6 with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩; simp only [h1, h2, h3, h4, h5, h6, h7, h8] at h; omega
    · rcases c_eval_7 with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩; simp only [h1, h2, h3, h4, h5, h6, h7, h8] at h
      have hx : x = 0 := by omega
      have hy : y = 0 := by omega
      subst hx; subst hy; rfl
    · rcases c_eval_8 with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩; simp only [h1, h2, h3, h4, h5, h6, h7, h8] at h; omega
    · rcases c_eval_9 with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩; simp only [h1, h2, h3, h4, h5, h6, h7, h8] at h; omega
    · rcases c_eval_10 with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩; simp only [h1, h2, h3, h4, h5, h6, h7, h8] at h; omega
    · rcases c_eval_11 with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩; simp only [h1, h2, h3, h4, h5, h6, h7, h8] at h; omega
    · rcases c_eval_12 with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩; simp only [h1, h2, h3, h4, h5, h6, h7, h8] at h; omega
    · rcases c_eval_13 with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩; simp only [h1, h2, h3, h4, h5, h6, h7, h8] at h; omega
    · rcases c_eval_14 with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩; simp only [h1, h2, h3, h4, h5, h6, h7, h8] at h; omega
    · rcases c_eval_15 with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩; simp only [h1, h2, h3, h4, h5, h6, h7, h8] at h; omega
    · rcases c_eval_16 with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩; simp only [h1, h2, h3, h4, h5, h6, h7, h8] at h; omega
    · rcases c_eval_17 with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩; simp only [h1, h2, h3, h4, h5, h6, h7, h8] at h; omega
    · rcases c_eval_18 with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩; simp only [h1, h2, h3, h4, h5, h6, h7, h8] at h; omega
    · rcases c_eval_19 with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩; simp only [h1, h2, h3, h4, h5, h6, h7, h8] at h; omega
    · rcases c_eval_20 with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩; simp only [h1, h2, h3, h4, h5, h6, h7, h8] at h; omega
    · rcases c_eval_21 with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩; simp only [h1, h2, h3, h4, h5, h6, h7, h8] at h; omega
    · rcases c_eval_22 with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩; simp only [h1, h2, h3, h4, h5, h6, h7, h8] at h; omega
    · rcases c_eval_23 with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩; simp only [h1, h2, h3, h4, h5, h6, h7, h8] at h; omega
  · rintro rfl; exact distF_v0

private lemma lip_edges : E.all (fun e => decide (
    (-4 * e.2.2.1 - 3 * e.2.2.2 + c_m4n e.2.1 ≤ c_m4n e.1 + 1) ∧
    (-4 * e.2.2.1 + 3 * e.2.2.2 + c_m4p e.2.1 ≤ c_m4p e.1 + 1) ∧
    (-2 * e.2.2.1 - 6 * e.2.2.2 + c_m2n e.2.1 ≤ c_m2n e.1 + 1) ∧
    (-2 * e.2.2.1 + 6 * e.2.2.2 + c_m2p e.2.1 ≤ c_m2p e.1 + 1) ∧
    (2 * e.2.2.1 - 6 * e.2.2.2 + c_2n e.2.1 ≤ c_2n e.1 + 1) ∧
    (2 * e.2.2.1 + 6 * e.2.2.2 + c_2p e.2.1 ≤ c_2p e.1 + 1) ∧
    (4 * e.2.2.1 - 3 * e.2.2.2 + c_4n e.2.1 ≤ c_4n e.1 + 1) ∧
    (4 * e.2.2.1 + 3 * e.2.2.2 + c_4p e.2.1 ≤ c_4p e.1 + 1) ∧
    (4 * e.2.2.1 + 3 * e.2.2.2 + c_m4n e.1 ≤ c_m4n e.2.1 + 1) ∧
    (4 * e.2.2.1 - 3 * e.2.2.2 + c_m4p e.1 ≤ c_m4p e.2.1 + 1) ∧
    (2 * e.2.2.1 + 6 * e.2.2.2 + c_m2n e.1 ≤ c_m2n e.2.1 + 1) ∧
    (2 * e.2.2.1 - 6 * e.2.2.2 + c_m2p e.1 ≤ c_m2p e.2.1 + 1) ∧
    (-2 * e.2.2.1 + 6 * e.2.2.2 + c_2n e.1 ≤ c_2n e.2.1 + 1) ∧
    (-2 * e.2.2.1 - 6 * e.2.2.2 + c_2p e.1 ≤ c_2p e.2.1 + 1) ∧
    (-4 * e.2.2.1 + 3 * e.2.2.2 + c_4n e.1 ≤ c_4n e.2.1 + 1) ∧
    (-4 * e.2.2.1 - 3 * e.2.2.2 + c_4p e.1 ≤ c_4p e.2.1 + 1))) = true := by decide

private lemma distF_adj_le {u v : ℤ × ℤ × Fin 24} (h : G.Adj u v) : distF v ≤ distF u + 1 := by
  have hstep : ∀ (x y : ℤ) (s s' : Fin 24) (dx dy : ℤ),
      (-4 * dx - 3 * dy + c_m4n s' ≤ c_m4n s + 1) →
      (-4 * dx + 3 * dy + c_m4p s' ≤ c_m4p s + 1) →
      (-2 * dx - 6 * dy + c_m2n s' ≤ c_m2n s + 1) →
      (-2 * dx + 6 * dy + c_m2p s' ≤ c_m2p s + 1) →
      (2 * dx - 6 * dy + c_2n s' ≤ c_2n s + 1) →
      (2 * dx + 6 * dy + c_2p s' ≤ c_2p s + 1) →
      (4 * dx - 3 * dy + c_4n s' ≤ c_4n s + 1) →
      (4 * dx + 3 * dy + c_4p s' ≤ c_4p s + 1) →
      distF (x + dx, y + dy, s') ≤ distF (x, y, s) + 1 := by
    intro x y s s' dx dy h1 h2 h3 h4 h5 h6 h7 h8
    have hu := (distF_le_iff x y s (distF (x, y, s))).mp (le_refl _)
    exact (distF_le_iff (x + dx) (y + dy) s' (distF (x, y, s) + 1)).mpr
      ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
  rcases h with ⟨_, hR | hR⟩
  · rcases hR with ⟨e, he, hs1, hs2, hx, hy⟩
    have hl := of_decide_eq_true (List.all_eq_true.mp lip_edges e he)
    rcases u with ⟨ux, uy, us⟩; rcases v with ⟨vx, vy, vs⟩
    dsimp only at hs1 hs2 hx hy; subst hs1; subst hs2; subst hx; subst hy
    exact hstep ux uy e.1 e.2.1 e.2.2.1 e.2.2.2 hl.1 hl.2.1 hl.2.2.1 hl.2.2.2.1 hl.2.2.2.2.1 hl.2.2.2.2.2.1 hl.2.2.2.2.2.2.1 hl.2.2.2.2.2.2.2.1
  · rcases hR with ⟨e, he, hs1, hs2, hx, hy⟩
    have hl := of_decide_eq_true (List.all_eq_true.mp lip_edges e he)
    rcases u with ⟨ux, uy, us⟩; rcases v with ⟨vx, vy, vs⟩
    dsimp only at hs1 hs2 hx hy; subst hs1; subst hs2; subst hx; subst hy
    have h := hstep (vx + e.2.2.1) (vy + e.2.2.2) e.2.1 e.1 (-e.2.2.1) (-e.2.2.2)
      (by linarith [hl.2.2.2.2.2.2.2.2.1]) (by linarith [hl.2.2.2.2.2.2.2.2.2.1])
      (by linarith [hl.2.2.2.2.2.2.2.2.2.2.1]) (by linarith [hl.2.2.2.2.2.2.2.2.2.2.2.1])
      (by linarith [hl.2.2.2.2.2.2.2.2.2.2.2.2.1]) (by linarith [hl.2.2.2.2.2.2.2.2.2.2.2.2.2.1])
      (by linarith [hl.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]) (by linarith [hl.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2])
    simpa [add_neg_cancel_right] using h

private lemma distF_walk_le {u v : ℤ × ℤ × Fin 24} (p : G.Walk u v) :
    distF v ≤ distF u + (p.length : ℤ) := by
  induction p with
  | nil => simp
  | @cons a b c hab p ih =>
    have h1 := distF_adj_le hab
    simp only [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one]; omega

private lemma descent_close {u v : ℤ × ℤ × Fin 24} (hadj : G.Adj v u) (hle : distF u ≤ distF v - 1) :
    distF u + 1 = distF v := by
  have hge := distF_adj_le hadj.symm; omega

private lemma adj_of_mem_E {x y : ℤ} {s s' : Fin 24} {dx dy : ℤ}
    (hmem : (s, s', dx, dy) ∈ E) (hne : (s', dx, dy) ≠ (s, 0, 0)) :
    G.Adj (x, y, s) (x + dx, y + dy, s') := by
  refine ⟨?_, Or.inl ⟨(s, s', dx, dy), hmem, rfl, rfl, rfl, rfl⟩⟩
  intro heq; apply hne
  have h1 : x = x + dx := congrArg Prod.fst heq
  have h2 : y = y + dy := congrArg (fun p => p.2.1) heq
  have h3 : s = s' := congrArg (fun p => p.2.2) heq
  simp only [Prod.mk.injEq]; exact ⟨h3.symm, by omega, by omega⟩

private lemma imax4_eq {a b c d : ℤ} :
    imax (imax a b) (imax c d) = a ∨ imax (imax a b) (imax c d) = b ∨
    imax (imax a b) (imax c d) = c ∨ imax (imax a b) (imax c d) = d := by
  unfold imax; split_ifs <;> omega

private lemma A4_pos (s : Fin 24) {y : ℤ} (hy : 1 ≤ y) : A4 y s = 3 * y + c_4p s := by
  rcases fin_cases_K s with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · unfold A4 imax; change (if 3 * y + -6 ≤ -3 * y + -2 then -3 * y + -2 else 3 * y + -6) = 3 * y + -6; split_ifs <;> omega
  · unfold A4 imax; change (if 3 * y + -3 ≤ -3 * y + -4 then -3 * y + -4 else 3 * y + -3) = 3 * y + -3; split_ifs <;> omega
  · unfold A4 imax; change (if 3 * y + 0 ≤ -3 * y + -1 then -3 * y + -1 else 3 * y + 0) = 3 * y + 0; split_ifs <;> omega
  · unfold A4 imax; change (if 3 * y + 0 ≤ -3 * y + -2 then -3 * y + -2 else 3 * y + 0) = 3 * y + 0; split_ifs <;> omega
  · unfold A4 imax; change (if 3 * y + -5 ≤ -3 * y + -1 then -3 * y + -1 else 3 * y + -5) = 3 * y + -5; split_ifs <;> omega
  · unfold A4 imax; change (if 3 * y + -2 ≤ -3 * y + -3 then -3 * y + -3 else 3 * y + -2) = 3 * y + -2; split_ifs <;> omega
  · unfold A4 imax; change (if 3 * y + -3 ≤ -3 * y + -3 then -3 * y + -3 else 3 * y + -3) = 3 * y + -3; split_ifs <;> omega
  · unfold A4 imax; change (if 3 * y + 0 ≤ -3 * y + 0 then -3 * y + 0 else 3 * y + 0) = 3 * y + 0; split_ifs <;> omega
  · unfold A4 imax; change (if 3 * y + -1 ≤ -3 * y + -2 then -3 * y + -2 else 3 * y + -1) = 3 * y + -1; split_ifs <;> omega
  · unfold A4 imax; change (if 3 * y + -2 ≤ -3 * y + 1 then -3 * y + 1 else 3 * y + -2) = 3 * y + -2; split_ifs <;> omega
  · unfold A4 imax; change (if 3 * y + -3 ≤ -3 * y + 0 then -3 * y + 0 else 3 * y + -3) = 3 * y + -3; split_ifs <;> omega
  · unfold A4 imax; change (if 3 * y + -5 ≤ -3 * y + -2 then -3 * y + -2 else 3 * y + -5) = 3 * y + -5; split_ifs <;> omega
  · unfold A4 imax; change (if 3 * y + -4 ≤ -3 * y + 0 then -3 * y + 0 else 3 * y + -4) = 3 * y + -4; split_ifs <;> omega
  · unfold A4 imax; change (if 3 * y + -2 ≤ -3 * y + -2 then -3 * y + -2 else 3 * y + -2) = 3 * y + -2; split_ifs <;> omega
  · unfold A4 imax; change (if 3 * y + -4 ≤ -3 * y + -3 then -3 * y + -3 else 3 * y + -4) = 3 * y + -4; split_ifs <;> omega
  · unfold A4 imax; change (if 3 * y + -1 ≤ -3 * y + -1 then -3 * y + -1 else 3 * y + -1) = 3 * y + -1; split_ifs <;> omega
  · unfold A4 imax; change (if 3 * y + -2 ≤ -3 * y + 0 then -3 * y + 0 else 3 * y + -2) = 3 * y + -2; split_ifs <;> omega
  · unfold A4 imax; change (if 3 * y + -5 ≤ -3 * y + -3 then -3 * y + -3 else 3 * y + -5) = 3 * y + -5; split_ifs <;> omega
  · unfold A4 imax; change (if 3 * y + -4 ≤ -3 * y + -1 then -3 * y + -1 else 3 * y + -4) = 3 * y + -4; split_ifs <;> omega
  · unfold A4 imax; change (if 3 * y + -3 ≤ -3 * y + -2 then -3 * y + -2 else 3 * y + -3) = 3 * y + -3; split_ifs <;> omega
  · unfold A4 imax; change (if 3 * y + -1 ≤ -3 * y + 0 then -3 * y + 0 else 3 * y + -1) = 3 * y + -1; split_ifs <;> omega
  · unfold A4 imax; change (if 3 * y + -2 ≤ -3 * y + -1 then -3 * y + -1 else 3 * y + -2) = 3 * y + -2; split_ifs <;> omega
  · unfold A4 imax; change (if 3 * y + -3 ≤ -3 * y + -1 then -3 * y + -1 else 3 * y + -3) = 3 * y + -3; split_ifs <;> omega
  · unfold A4 imax; change (if 3 * y + -4 ≤ -3 * y + -2 then -3 * y + -2 else 3 * y + -4) = 3 * y + -4; split_ifs <;> omega

private lemma A4_neg (s : Fin 24) {y : ℤ} (hy : y ≤ -1) : A4 y s = -3 * y + c_4n s := by
  rcases fin_cases_K s with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · unfold A4 imax; change (if 3 * y + -6 ≤ -3 * y + -2 then -3 * y + -2 else 3 * y + -6) = -3 * y + -2; split_ifs <;> omega
  · unfold A4 imax; change (if 3 * y + -3 ≤ -3 * y + -4 then -3 * y + -4 else 3 * y + -3) = -3 * y + -4; split_ifs <;> omega
  · unfold A4 imax; change (if 3 * y + 0 ≤ -3 * y + -1 then -3 * y + -1 else 3 * y + 0) = -3 * y + -1; split_ifs <;> omega
  · unfold A4 imax; change (if 3 * y + 0 ≤ -3 * y + -2 then -3 * y + -2 else 3 * y + 0) = -3 * y + -2; split_ifs <;> omega
  · unfold A4 imax; change (if 3 * y + -5 ≤ -3 * y + -1 then -3 * y + -1 else 3 * y + -5) = -3 * y + -1; split_ifs <;> omega
  · unfold A4 imax; change (if 3 * y + -2 ≤ -3 * y + -3 then -3 * y + -3 else 3 * y + -2) = -3 * y + -3; split_ifs <;> omega
  · unfold A4 imax; change (if 3 * y + -3 ≤ -3 * y + -3 then -3 * y + -3 else 3 * y + -3) = -3 * y + -3; split_ifs <;> omega
  · unfold A4 imax; change (if 3 * y + 0 ≤ -3 * y + 0 then -3 * y + 0 else 3 * y + 0) = -3 * y + 0; split_ifs <;> omega
  · unfold A4 imax; change (if 3 * y + -1 ≤ -3 * y + -2 then -3 * y + -2 else 3 * y + -1) = -3 * y + -2; split_ifs <;> omega
  · unfold A4 imax; change (if 3 * y + -2 ≤ -3 * y + 1 then -3 * y + 1 else 3 * y + -2) = -3 * y + 1; split_ifs <;> omega
  · unfold A4 imax; change (if 3 * y + -3 ≤ -3 * y + 0 then -3 * y + 0 else 3 * y + -3) = -3 * y + 0; split_ifs <;> omega
  · unfold A4 imax; change (if 3 * y + -5 ≤ -3 * y + -2 then -3 * y + -2 else 3 * y + -5) = -3 * y + -2; split_ifs <;> omega
  · unfold A4 imax; change (if 3 * y + -4 ≤ -3 * y + 0 then -3 * y + 0 else 3 * y + -4) = -3 * y + 0; split_ifs <;> omega
  · unfold A4 imax; change (if 3 * y + -2 ≤ -3 * y + -2 then -3 * y + -2 else 3 * y + -2) = -3 * y + -2; split_ifs <;> omega
  · unfold A4 imax; change (if 3 * y + -4 ≤ -3 * y + -3 then -3 * y + -3 else 3 * y + -4) = -3 * y + -3; split_ifs <;> omega
  · unfold A4 imax; change (if 3 * y + -1 ≤ -3 * y + -1 then -3 * y + -1 else 3 * y + -1) = -3 * y + -1; split_ifs <;> omega
  · unfold A4 imax; change (if 3 * y + -2 ≤ -3 * y + 0 then -3 * y + 0 else 3 * y + -2) = -3 * y + 0; split_ifs <;> omega
  · unfold A4 imax; change (if 3 * y + -5 ≤ -3 * y + -3 then -3 * y + -3 else 3 * y + -5) = -3 * y + -3; split_ifs <;> omega
  · unfold A4 imax; change (if 3 * y + -4 ≤ -3 * y + -1 then -3 * y + -1 else 3 * y + -4) = -3 * y + -1; split_ifs <;> omega
  · unfold A4 imax; change (if 3 * y + -3 ≤ -3 * y + -2 then -3 * y + -2 else 3 * y + -3) = -3 * y + -2; split_ifs <;> omega
  · unfold A4 imax; change (if 3 * y + -1 ≤ -3 * y + 0 then -3 * y + 0 else 3 * y + -1) = -3 * y + 0; split_ifs <;> omega
  · unfold A4 imax; change (if 3 * y + -2 ≤ -3 * y + -1 then -3 * y + -1 else 3 * y + -2) = -3 * y + -1; split_ifs <;> omega
  · unfold A4 imax; change (if 3 * y + -3 ≤ -3 * y + -1 then -3 * y + -1 else 3 * y + -3) = -3 * y + -1; split_ifs <;> omega
  · unfold A4 imax; change (if 3 * y + -4 ≤ -3 * y + -2 then -3 * y + -2 else 3 * y + -4) = -3 * y + -2; split_ifs <;> omega

private lemma A2_pos (s : Fin 24) {y : ℤ} (hy : 1 ≤ y) : A2 y s = 6 * y + c_2p s := by
  rcases fin_cases_K s with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · unfold A2 imax; change (if 6 * y + -5 ≤ -6 * y + 2 then -6 * y + 2 else 6 * y + -5) = 6 * y + -5; split_ifs <;> omega
  · unfold A2 imax; change (if 6 * y + 0 ≤ -6 * y + -3 then -6 * y + -3 else 6 * y + 0) = 6 * y + 0; split_ifs <;> omega
  · unfold A2 imax; change (if 6 * y + 1 ≤ -6 * y + -1 then -6 * y + -1 else 6 * y + 1) = 6 * y + 1; split_ifs <;> omega
  · unfold A2 imax; change (if 6 * y + 2 ≤ -6 * y + -2 then -6 * y + -2 else 6 * y + 2) = 6 * y + 2; split_ifs <;> omega
  · unfold A2 imax; change (if 6 * y + -4 ≤ -6 * y + 2 then -6 * y + 2 else 6 * y + -4) = 6 * y + -4; split_ifs <;> omega
  · unfold A2 imax; change (if 6 * y + 1 ≤ -6 * y + -3 then -6 * y + -3 else 6 * y + 1) = 6 * y + 1; split_ifs <;> omega
  · unfold A2 imax; change (if 6 * y + -1 ≤ -6 * y + -2 then -6 * y + -2 else 6 * y + -1) = 6 * y + -1; split_ifs <;> omega
  · unfold A2 imax; change (if 6 * y + 0 ≤ -6 * y + 0 then -6 * y + 0 else 6 * y + 0) = 6 * y + 0; split_ifs <;> omega
  · unfold A2 imax; change (if 6 * y + 1 ≤ -6 * y + -2 then -6 * y + -2 else 6 * y + 1) = 6 * y + 1; split_ifs <;> omega
  · unfold A2 imax; change (if 6 * y + -2 ≤ -6 * y + 3 then -6 * y + 3 else 6 * y + -2) = 6 * y + -2; split_ifs <;> omega
  · unfold A2 imax; change (if 6 * y + -3 ≤ -6 * y + 3 then -6 * y + 3 else 6 * y + -3) = 6 * y + -3; split_ifs <;> omega
  · unfold A2 imax; change (if 6 * y + -3 ≤ -6 * y + 1 then -6 * y + 1 else 6 * y + -3) = 6 * y + -3; split_ifs <;> omega
  · unfold A2 imax; change (if 6 * y + -4 ≤ -6 * y + 3 then -6 * y + 3 else 6 * y + -4) = 6 * y + -4; split_ifs <;> omega
  · unfold A2 imax; change (if 6 * y + 0 ≤ -6 * y + -2 then -6 * y + -2 else 6 * y + 0) = 6 * y + 0; split_ifs <;> omega
  · unfold A2 imax; change (if 6 * y + -2 ≤ -6 * y + -1 then -6 * y + -1 else 6 * y + -2) = 6 * y + -2; split_ifs <;> omega
  · unfold A2 imax; change (if 6 * y + 0 ≤ -6 * y + -1 then -6 * y + -1 else 6 * y + 0) = 6 * y + 0; split_ifs <;> omega
  · unfold A2 imax; change (if 6 * y + -2 ≤ -6 * y + 2 then -6 * y + 2 else 6 * y + -2) = 6 * y + -2; split_ifs <;> omega
  · unfold A2 imax; change (if 6 * y + -3 ≤ -6 * y + 0 then -6 * y + 0 else 6 * y + -3) = 6 * y + -3; split_ifs <;> omega
  · unfold A2 imax; change (if 6 * y + -3 ≤ -6 * y + 2 then -6 * y + 2 else 6 * y + -3) = 6 * y + -3; split_ifs <;> omega
  · unfold A2 imax; change (if 6 * y + -1 ≤ -6 * y + -1 then -6 * y + -1 else 6 * y + -1) = 6 * y + -1; split_ifs <;> omega
  · unfold A2 imax; change (if 6 * y + -1 ≤ -6 * y + 1 then -6 * y + 1 else 6 * y + -1) = 6 * y + -1; split_ifs <;> omega
  · unfold A2 imax; change (if 6 * y + -1 ≤ -6 * y + 0 then -6 * y + 0 else 6 * y + -1) = 6 * y + -1; split_ifs <;> omega
  · unfold A2 imax; change (if 6 * y + -2 ≤ -6 * y + 1 then -6 * y + 1 else 6 * y + -2) = 6 * y + -2; split_ifs <;> omega
  · unfold A2 imax; change (if 6 * y + -2 ≤ -6 * y + 0 then -6 * y + 0 else 6 * y + -2) = 6 * y + -2; split_ifs <;> omega

private lemma A2_neg (s : Fin 24) {y : ℤ} (hy : y ≤ -1) : A2 y s = -6 * y + c_2n s := by
  rcases fin_cases_K s with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · unfold A2 imax; change (if 6 * y + -5 ≤ -6 * y + 2 then -6 * y + 2 else 6 * y + -5) = -6 * y + 2; split_ifs <;> omega
  · unfold A2 imax; change (if 6 * y + 0 ≤ -6 * y + -3 then -6 * y + -3 else 6 * y + 0) = -6 * y + -3; split_ifs <;> omega
  · unfold A2 imax; change (if 6 * y + 1 ≤ -6 * y + -1 then -6 * y + -1 else 6 * y + 1) = -6 * y + -1; split_ifs <;> omega
  · unfold A2 imax; change (if 6 * y + 2 ≤ -6 * y + -2 then -6 * y + -2 else 6 * y + 2) = -6 * y + -2; split_ifs <;> omega
  · unfold A2 imax; change (if 6 * y + -4 ≤ -6 * y + 2 then -6 * y + 2 else 6 * y + -4) = -6 * y + 2; split_ifs <;> omega
  · unfold A2 imax; change (if 6 * y + 1 ≤ -6 * y + -3 then -6 * y + -3 else 6 * y + 1) = -6 * y + -3; split_ifs <;> omega
  · unfold A2 imax; change (if 6 * y + -1 ≤ -6 * y + -2 then -6 * y + -2 else 6 * y + -1) = -6 * y + -2; split_ifs <;> omega
  · unfold A2 imax; change (if 6 * y + 0 ≤ -6 * y + 0 then -6 * y + 0 else 6 * y + 0) = -6 * y + 0; split_ifs <;> omega
  · unfold A2 imax; change (if 6 * y + 1 ≤ -6 * y + -2 then -6 * y + -2 else 6 * y + 1) = -6 * y + -2; split_ifs <;> omega
  · unfold A2 imax; change (if 6 * y + -2 ≤ -6 * y + 3 then -6 * y + 3 else 6 * y + -2) = -6 * y + 3; split_ifs <;> omega
  · unfold A2 imax; change (if 6 * y + -3 ≤ -6 * y + 3 then -6 * y + 3 else 6 * y + -3) = -6 * y + 3; split_ifs <;> omega
  · unfold A2 imax; change (if 6 * y + -3 ≤ -6 * y + 1 then -6 * y + 1 else 6 * y + -3) = -6 * y + 1; split_ifs <;> omega
  · unfold A2 imax; change (if 6 * y + -4 ≤ -6 * y + 3 then -6 * y + 3 else 6 * y + -4) = -6 * y + 3; split_ifs <;> omega
  · unfold A2 imax; change (if 6 * y + 0 ≤ -6 * y + -2 then -6 * y + -2 else 6 * y + 0) = -6 * y + -2; split_ifs <;> omega
  · unfold A2 imax; change (if 6 * y + -2 ≤ -6 * y + -1 then -6 * y + -1 else 6 * y + -2) = -6 * y + -1; split_ifs <;> omega
  · unfold A2 imax; change (if 6 * y + 0 ≤ -6 * y + -1 then -6 * y + -1 else 6 * y + 0) = -6 * y + -1; split_ifs <;> omega
  · unfold A2 imax; change (if 6 * y + -2 ≤ -6 * y + 2 then -6 * y + 2 else 6 * y + -2) = -6 * y + 2; split_ifs <;> omega
  · unfold A2 imax; change (if 6 * y + -3 ≤ -6 * y + 0 then -6 * y + 0 else 6 * y + -3) = -6 * y + 0; split_ifs <;> omega
  · unfold A2 imax; change (if 6 * y + -3 ≤ -6 * y + 2 then -6 * y + 2 else 6 * y + -3) = -6 * y + 2; split_ifs <;> omega
  · unfold A2 imax; change (if 6 * y + -1 ≤ -6 * y + -1 then -6 * y + -1 else 6 * y + -1) = -6 * y + -1; split_ifs <;> omega
  · unfold A2 imax; change (if 6 * y + -1 ≤ -6 * y + 1 then -6 * y + 1 else 6 * y + -1) = -6 * y + 1; split_ifs <;> omega
  · unfold A2 imax; change (if 6 * y + -1 ≤ -6 * y + 0 then -6 * y + 0 else 6 * y + -1) = -6 * y + 0; split_ifs <;> omega
  · unfold A2 imax; change (if 6 * y + -2 ≤ -6 * y + 1 then -6 * y + 1 else 6 * y + -2) = -6 * y + 1; split_ifs <;> omega
  · unfold A2 imax; change (if 6 * y + -2 ≤ -6 * y + 0 then -6 * y + 0 else 6 * y + -2) = -6 * y + 0; split_ifs <;> omega

private lemma Am2_pos (s : Fin 24) {y : ℤ} (hy : 1 ≤ y) : Am2 y s = 6 * y + c_m2p s := by
  rcases fin_cases_K s with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · unfold Am2 imax; change (if 6 * y + -2 ≤ -6 * y + 5 then -6 * y + 5 else 6 * y + -2) = 6 * y + -2; split_ifs <;> omega
  · unfold Am2 imax; change (if 6 * y + 3 ≤ -6 * y + 0 then -6 * y + 0 else 6 * y + 3) = 6 * y + 3; split_ifs <;> omega
  · unfold Am2 imax; change (if 6 * y + 1 ≤ -6 * y + -1 then -6 * y + -1 else 6 * y + 1) = 6 * y + 1; split_ifs <;> omega
  · unfold Am2 imax; change (if 6 * y + 2 ≤ -6 * y + -2 then -6 * y + -2 else 6 * y + 2) = 6 * y + 2; split_ifs <;> omega
  · unfold Am2 imax; change (if 6 * y + -2 ≤ -6 * y + 4 then -6 * y + 4 else 6 * y + -2) = 6 * y + -2; split_ifs <;> omega
  · unfold Am2 imax; change (if 6 * y + 3 ≤ -6 * y + -1 then -6 * y + -1 else 6 * y + 3) = 6 * y + 3; split_ifs <;> omega
  · unfold Am2 imax; change (if 6 * y + 2 ≤ -6 * y + 1 then -6 * y + 1 else 6 * y + 2) = 6 * y + 2; split_ifs <;> omega
  · unfold Am2 imax; change (if 6 * y + 0 ≤ -6 * y + 0 then -6 * y + 0 else 6 * y + 0) = 6 * y + 0; split_ifs <;> omega
  · unfold Am2 imax; change (if 6 * y + 2 ≤ -6 * y + -1 then -6 * y + -1 else 6 * y + 2) = 6 * y + 2; split_ifs <;> omega
  · unfold Am2 imax; change (if 6 * y + -3 ≤ -6 * y + 2 then -6 * y + 2 else 6 * y + -3) = 6 * y + -3; split_ifs <;> omega
  · unfold Am2 imax; change (if 6 * y + -3 ≤ -6 * y + 3 then -6 * y + 3 else 6 * y + -3) = 6 * y + -3; split_ifs <;> omega
  · unfold Am2 imax; change (if 6 * y + -1 ≤ -6 * y + 3 then -6 * y + 3 else 6 * y + -1) = 6 * y + -1; split_ifs <;> omega
  · unfold Am2 imax; change (if 6 * y + -3 ≤ -6 * y + 4 then -6 * y + 4 else 6 * y + -3) = 6 * y + -3; split_ifs <;> omega
  · unfold Am2 imax; change (if 6 * y + 2 ≤ -6 * y + 0 then -6 * y + 0 else 6 * y + 2) = 6 * y + 2; split_ifs <;> omega
  · unfold Am2 imax; change (if 6 * y + 1 ≤ -6 * y + 2 then -6 * y + 2 else 6 * y + 1) = 6 * y + 1; split_ifs <;> omega
  · unfold Am2 imax; change (if 6 * y + 1 ≤ -6 * y + 0 then -6 * y + 0 else 6 * y + 1) = 6 * y + 1; split_ifs <;> omega
  · unfold Am2 imax; change (if 6 * y + -2 ≤ -6 * y + 2 then -6 * y + 2 else 6 * y + -2) = 6 * y + -2; split_ifs <;> omega
  · unfold Am2 imax; change (if 6 * y + 0 ≤ -6 * y + 3 then -6 * y + 3 else 6 * y + 0) = 6 * y + 0; split_ifs <;> omega
  · unfold Am2 imax; change (if 6 * y + -2 ≤ -6 * y + 3 then -6 * y + 3 else 6 * y + -2) = 6 * y + -2; split_ifs <;> omega
  · unfold Am2 imax; change (if 6 * y + 1 ≤ -6 * y + 1 then -6 * y + 1 else 6 * y + 1) = 6 * y + 1; split_ifs <;> omega
  · unfold Am2 imax; change (if 6 * y + -1 ≤ -6 * y + 1 then -6 * y + 1 else 6 * y + -1) = 6 * y + -1; split_ifs <;> omega
  · unfold Am2 imax; change (if 6 * y + 0 ≤ -6 * y + 1 then -6 * y + 1 else 6 * y + 0) = 6 * y + 0; split_ifs <;> omega
  · unfold Am2 imax; change (if 6 * y + -1 ≤ -6 * y + 2 then -6 * y + 2 else 6 * y + -1) = 6 * y + -1; split_ifs <;> omega
  · unfold Am2 imax; change (if 6 * y + 0 ≤ -6 * y + 2 then -6 * y + 2 else 6 * y + 0) = 6 * y + 0; split_ifs <;> omega

private lemma Am2_neg (s : Fin 24) {y : ℤ} (hy : y ≤ -1) : Am2 y s = -6 * y + c_m2n s := by
  rcases fin_cases_K s with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · unfold Am2 imax; change (if 6 * y + -2 ≤ -6 * y + 5 then -6 * y + 5 else 6 * y + -2) = -6 * y + 5; split_ifs <;> omega
  · unfold Am2 imax; change (if 6 * y + 3 ≤ -6 * y + 0 then -6 * y + 0 else 6 * y + 3) = -6 * y + 0; split_ifs <;> omega
  · unfold Am2 imax; change (if 6 * y + 1 ≤ -6 * y + -1 then -6 * y + -1 else 6 * y + 1) = -6 * y + -1; split_ifs <;> omega
  · unfold Am2 imax; change (if 6 * y + 2 ≤ -6 * y + -2 then -6 * y + -2 else 6 * y + 2) = -6 * y + -2; split_ifs <;> omega
  · unfold Am2 imax; change (if 6 * y + -2 ≤ -6 * y + 4 then -6 * y + 4 else 6 * y + -2) = -6 * y + 4; split_ifs <;> omega
  · unfold Am2 imax; change (if 6 * y + 3 ≤ -6 * y + -1 then -6 * y + -1 else 6 * y + 3) = -6 * y + -1; split_ifs <;> omega
  · unfold Am2 imax; change (if 6 * y + 2 ≤ -6 * y + 1 then -6 * y + 1 else 6 * y + 2) = -6 * y + 1; split_ifs <;> omega
  · unfold Am2 imax; change (if 6 * y + 0 ≤ -6 * y + 0 then -6 * y + 0 else 6 * y + 0) = -6 * y + 0; split_ifs <;> omega
  · unfold Am2 imax; change (if 6 * y + 2 ≤ -6 * y + -1 then -6 * y + -1 else 6 * y + 2) = -6 * y + -1; split_ifs <;> omega
  · unfold Am2 imax; change (if 6 * y + -3 ≤ -6 * y + 2 then -6 * y + 2 else 6 * y + -3) = -6 * y + 2; split_ifs <;> omega
  · unfold Am2 imax; change (if 6 * y + -3 ≤ -6 * y + 3 then -6 * y + 3 else 6 * y + -3) = -6 * y + 3; split_ifs <;> omega
  · unfold Am2 imax; change (if 6 * y + -1 ≤ -6 * y + 3 then -6 * y + 3 else 6 * y + -1) = -6 * y + 3; split_ifs <;> omega
  · unfold Am2 imax; change (if 6 * y + -3 ≤ -6 * y + 4 then -6 * y + 4 else 6 * y + -3) = -6 * y + 4; split_ifs <;> omega
  · unfold Am2 imax; change (if 6 * y + 2 ≤ -6 * y + 0 then -6 * y + 0 else 6 * y + 2) = -6 * y + 0; split_ifs <;> omega
  · unfold Am2 imax; change (if 6 * y + 1 ≤ -6 * y + 2 then -6 * y + 2 else 6 * y + 1) = -6 * y + 2; split_ifs <;> omega
  · unfold Am2 imax; change (if 6 * y + 1 ≤ -6 * y + 0 then -6 * y + 0 else 6 * y + 1) = -6 * y + 0; split_ifs <;> omega
  · unfold Am2 imax; change (if 6 * y + -2 ≤ -6 * y + 2 then -6 * y + 2 else 6 * y + -2) = -6 * y + 2; split_ifs <;> omega
  · unfold Am2 imax; change (if 6 * y + 0 ≤ -6 * y + 3 then -6 * y + 3 else 6 * y + 0) = -6 * y + 3; split_ifs <;> omega
  · unfold Am2 imax; change (if 6 * y + -2 ≤ -6 * y + 3 then -6 * y + 3 else 6 * y + -2) = -6 * y + 3; split_ifs <;> omega
  · unfold Am2 imax; change (if 6 * y + 1 ≤ -6 * y + 1 then -6 * y + 1 else 6 * y + 1) = -6 * y + 1; split_ifs <;> omega
  · unfold Am2 imax; change (if 6 * y + -1 ≤ -6 * y + 1 then -6 * y + 1 else 6 * y + -1) = -6 * y + 1; split_ifs <;> omega
  · unfold Am2 imax; change (if 6 * y + 0 ≤ -6 * y + 1 then -6 * y + 1 else 6 * y + 0) = -6 * y + 1; split_ifs <;> omega
  · unfold Am2 imax; change (if 6 * y + -1 ≤ -6 * y + 2 then -6 * y + 2 else 6 * y + -1) = -6 * y + 2; split_ifs <;> omega
  · unfold Am2 imax; change (if 6 * y + 0 ≤ -6 * y + 2 then -6 * y + 2 else 6 * y + 0) = -6 * y + 2; split_ifs <;> omega

private lemma Am4_pos (s : Fin 24) {y : ℤ} (hy : 1 ≤ y) : Am4 y s = 3 * y + c_m4p s := by
  rcases fin_cases_K s with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · unfold Am4 imax; change (if 3 * y + 2 ≤ -3 * y + 6 then -3 * y + 6 else 3 * y + 2) = 3 * y + 2; split_ifs <;> omega
  · unfold Am4 imax; change (if 3 * y + 4 ≤ -3 * y + 3 then -3 * y + 3 else 3 * y + 4) = 3 * y + 4; split_ifs <;> omega
  · unfold Am4 imax; change (if 3 * y + 1 ≤ -3 * y + 0 then -3 * y + 0 else 3 * y + 1) = 3 * y + 1; split_ifs <;> omega
  · unfold Am4 imax; change (if 3 * y + 2 ≤ -3 * y + 0 then -3 * y + 0 else 3 * y + 2) = 3 * y + 2; split_ifs <;> omega
  · unfold Am4 imax; change (if 3 * y + 1 ≤ -3 * y + 5 then -3 * y + 5 else 3 * y + 1) = 3 * y + 1; split_ifs <;> omega
  · unfold Am4 imax; change (if 3 * y + 3 ≤ -3 * y + 2 then -3 * y + 2 else 3 * y + 3) = 3 * y + 3; split_ifs <;> omega
  · unfold Am4 imax; change (if 3 * y + 3 ≤ -3 * y + 3 then -3 * y + 3 else 3 * y + 3) = 3 * y + 3; split_ifs <;> omega
  · unfold Am4 imax; change (if 3 * y + 0 ≤ -3 * y + 0 then -3 * y + 0 else 3 * y + 0) = 3 * y + 0; split_ifs <;> omega
  · unfold Am4 imax; change (if 3 * y + 2 ≤ -3 * y + 1 then -3 * y + 1 else 3 * y + 2) = 3 * y + 2; split_ifs <;> omega
  · unfold Am4 imax; change (if 3 * y + -1 ≤ -3 * y + 2 then -3 * y + 2 else 3 * y + -1) = 3 * y + -1; split_ifs <;> omega
  · unfold Am4 imax; change (if 3 * y + 0 ≤ -3 * y + 3 then -3 * y + 3 else 3 * y + 0) = 3 * y + 0; split_ifs <;> omega
  · unfold Am4 imax; change (if 3 * y + 2 ≤ -3 * y + 5 then -3 * y + 5 else 3 * y + 2) = 3 * y + 2; split_ifs <;> omega
  · unfold Am4 imax; change (if 3 * y + 0 ≤ -3 * y + 4 then -3 * y + 4 else 3 * y + 0) = 3 * y + 0; split_ifs <;> omega
  · unfold Am4 imax; change (if 3 * y + 2 ≤ -3 * y + 2 then -3 * y + 2 else 3 * y + 2) = 3 * y + 2; split_ifs <;> omega
  · unfold Am4 imax; change (if 3 * y + 3 ≤ -3 * y + 4 then -3 * y + 4 else 3 * y + 3) = 3 * y + 3; split_ifs <;> omega
  · unfold Am4 imax; change (if 3 * y + 1 ≤ -3 * y + 1 then -3 * y + 1 else 3 * y + 1) = 3 * y + 1; split_ifs <;> omega
  · unfold Am4 imax; change (if 3 * y + 0 ≤ -3 * y + 2 then -3 * y + 2 else 3 * y + 0) = 3 * y + 0; split_ifs <;> omega
  · unfold Am4 imax; change (if 3 * y + 3 ≤ -3 * y + 5 then -3 * y + 5 else 3 * y + 3) = 3 * y + 3; split_ifs <;> omega
  · unfold Am4 imax; change (if 3 * y + 1 ≤ -3 * y + 4 then -3 * y + 4 else 3 * y + 1) = 3 * y + 1; split_ifs <;> omega
  · unfold Am4 imax; change (if 3 * y + 2 ≤ -3 * y + 3 then -3 * y + 3 else 3 * y + 2) = 3 * y + 2; split_ifs <;> omega
  · unfold Am4 imax; change (if 3 * y + 0 ≤ -3 * y + 1 then -3 * y + 1 else 3 * y + 0) = 3 * y + 0; split_ifs <;> omega
  · unfold Am4 imax; change (if 3 * y + 1 ≤ -3 * y + 2 then -3 * y + 2 else 3 * y + 1) = 3 * y + 1; split_ifs <;> omega
  · unfold Am4 imax; change (if 3 * y + 1 ≤ -3 * y + 3 then -3 * y + 3 else 3 * y + 1) = 3 * y + 1; split_ifs <;> omega
  · unfold Am4 imax; change (if 3 * y + 2 ≤ -3 * y + 4 then -3 * y + 4 else 3 * y + 2) = 3 * y + 2; split_ifs <;> omega

private lemma Am4_neg (s : Fin 24) {y : ℤ} (hy : y ≤ -1) : Am4 y s = -3 * y + c_m4n s := by
  rcases fin_cases_K s with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · unfold Am4 imax; change (if 3 * y + 2 ≤ -3 * y + 6 then -3 * y + 6 else 3 * y + 2) = -3 * y + 6; split_ifs <;> omega
  · unfold Am4 imax; change (if 3 * y + 4 ≤ -3 * y + 3 then -3 * y + 3 else 3 * y + 4) = -3 * y + 3; split_ifs <;> omega
  · unfold Am4 imax; change (if 3 * y + 1 ≤ -3 * y + 0 then -3 * y + 0 else 3 * y + 1) = -3 * y + 0; split_ifs <;> omega
  · unfold Am4 imax; change (if 3 * y + 2 ≤ -3 * y + 0 then -3 * y + 0 else 3 * y + 2) = -3 * y + 0; split_ifs <;> omega
  · unfold Am4 imax; change (if 3 * y + 1 ≤ -3 * y + 5 then -3 * y + 5 else 3 * y + 1) = -3 * y + 5; split_ifs <;> omega
  · unfold Am4 imax; change (if 3 * y + 3 ≤ -3 * y + 2 then -3 * y + 2 else 3 * y + 3) = -3 * y + 2; split_ifs <;> omega
  · unfold Am4 imax; change (if 3 * y + 3 ≤ -3 * y + 3 then -3 * y + 3 else 3 * y + 3) = -3 * y + 3; split_ifs <;> omega
  · unfold Am4 imax; change (if 3 * y + 0 ≤ -3 * y + 0 then -3 * y + 0 else 3 * y + 0) = -3 * y + 0; split_ifs <;> omega
  · unfold Am4 imax; change (if 3 * y + 2 ≤ -3 * y + 1 then -3 * y + 1 else 3 * y + 2) = -3 * y + 1; split_ifs <;> omega
  · unfold Am4 imax; change (if 3 * y + -1 ≤ -3 * y + 2 then -3 * y + 2 else 3 * y + -1) = -3 * y + 2; split_ifs <;> omega
  · unfold Am4 imax; change (if 3 * y + 0 ≤ -3 * y + 3 then -3 * y + 3 else 3 * y + 0) = -3 * y + 3; split_ifs <;> omega
  · unfold Am4 imax; change (if 3 * y + 2 ≤ -3 * y + 5 then -3 * y + 5 else 3 * y + 2) = -3 * y + 5; split_ifs <;> omega
  · unfold Am4 imax; change (if 3 * y + 0 ≤ -3 * y + 4 then -3 * y + 4 else 3 * y + 0) = -3 * y + 4; split_ifs <;> omega
  · unfold Am4 imax; change (if 3 * y + 2 ≤ -3 * y + 2 then -3 * y + 2 else 3 * y + 2) = -3 * y + 2; split_ifs <;> omega
  · unfold Am4 imax; change (if 3 * y + 3 ≤ -3 * y + 4 then -3 * y + 4 else 3 * y + 3) = -3 * y + 4; split_ifs <;> omega
  · unfold Am4 imax; change (if 3 * y + 1 ≤ -3 * y + 1 then -3 * y + 1 else 3 * y + 1) = -3 * y + 1; split_ifs <;> omega
  · unfold Am4 imax; change (if 3 * y + 0 ≤ -3 * y + 2 then -3 * y + 2 else 3 * y + 0) = -3 * y + 2; split_ifs <;> omega
  · unfold Am4 imax; change (if 3 * y + 3 ≤ -3 * y + 5 then -3 * y + 5 else 3 * y + 3) = -3 * y + 5; split_ifs <;> omega
  · unfold Am4 imax; change (if 3 * y + 1 ≤ -3 * y + 4 then -3 * y + 4 else 3 * y + 1) = -3 * y + 4; split_ifs <;> omega
  · unfold Am4 imax; change (if 3 * y + 2 ≤ -3 * y + 3 then -3 * y + 3 else 3 * y + 2) = -3 * y + 3; split_ifs <;> omega
  · unfold Am4 imax; change (if 3 * y + 0 ≤ -3 * y + 1 then -3 * y + 1 else 3 * y + 0) = -3 * y + 1; split_ifs <;> omega
  · unfold Am4 imax; change (if 3 * y + 1 ≤ -3 * y + 2 then -3 * y + 2 else 3 * y + 1) = -3 * y + 2; split_ifs <;> omega
  · unfold Am4 imax; change (if 3 * y + 1 ≤ -3 * y + 3 then -3 * y + 3 else 3 * y + 1) = -3 * y + 3; split_ifs <;> omega
  · unfold Am4 imax; change (if 3 * y + 2 ≤ -3 * y + 4 then -3 * y + 4 else 3 * y + 2) = -3 * y + 4; split_ifs <;> omega

private lemma descent_0 (x y : ℤ) (hpos : 0 < distF (x, y, 0)) :
    ∃ u : ℤ × ℤ × Fin 24, G.Adj (x, y, 0) u ∧ distF u + 1 = distF (x, y, 0) := by
  set d : ℤ := distF (x, y, 0)
  have hle8 := (distF_le_iff x y 0 d).mp (le_refl _)
  rcases c_eval_0 with ⟨hm4n, hm4p, hm2n, hm2p, h2n, h2p, h4n, h4p⟩
  simp only [hm4n, hm4p, hm2n, hm2p, h2n, h2p, h4n, h4p] at hle8
  by_cases hy_pos : 1 ≤ y
  · set F0 : ℤ := 4 * x + (3 * y + -6)
    set F1 : ℤ := 2 * x + (6 * y + -5)
    set F2 : ℤ := -2 * x + (6 * y + -2)
    set F3 : ℤ := -4 * x + (3 * y + 2)
    have hmax : d = F0 ∨ d = F1 ∨ d = F2 ∨ d = F3 := by
      have hd_eq : d = imax (imax F0 F1) (imax F2 F3) := by
        change distF (x, y, 0) = _; unfold distF
        rw [A4_pos 0 hy_pos, A2_pos 0 hy_pos, Am2_pos 0 hy_pos, Am4_pos 0 hy_pos, h4p, h2p, hm2p, hm4p]
      rw [hd_eq]; exact imax4_eq
    rcases hmax with hk | hk | hk | hk
    ·
      refine ⟨(x + -1, y + -1, 3), adj_of_mem_E (s := 0) (s' := 3) (dx := -1) (dy := -1) (by decide) (by decide), ?_⟩
      exact descent_close (adj_of_mem_E (s := 0) (s' := 3) (dx := -1) (dy := -1) (by decide) (by decide)) ((distF_le_iff (x + -1) (y + -1) 3 (d - 1)).mpr (by rcases c_eval_3 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
    ·
      refine ⟨(x + -1, y + -1, 3), adj_of_mem_E (s := 0) (s' := 3) (dx := -1) (dy := -1) (by decide) (by decide), ?_⟩
      exact descent_close (adj_of_mem_E (s := 0) (s' := 3) (dx := -1) (dy := -1) (by decide) (by decide)) ((distF_le_iff (x + -1) (y + -1) 3 (d - 1)).mpr (by rcases c_eval_3 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
    ·
      refine ⟨(x + 0, y + -1, 1), adj_of_mem_E (s := 0) (s' := 1) (dx := 0) (dy := -1) (by decide) (by decide), ?_⟩
      exact descent_close (adj_of_mem_E (s := 0) (s' := 1) (dx := 0) (dy := -1) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + -1) 1 (d - 1)).mpr (by rcases c_eval_1 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
    ·
      refine ⟨(x + 0, y + -1, 1), adj_of_mem_E (s := 0) (s' := 1) (dx := 0) (dy := -1) (by decide) (by decide), ?_⟩
      exact descent_close (adj_of_mem_E (s := 0) (s' := 1) (dx := 0) (dy := -1) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + -1) 1 (d - 1)).mpr (by rcases c_eval_1 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
  · by_cases hy_neg : y ≤ -1
    · set F0 : ℤ := 4 * x + (-3 * y + -2)
      set F1 : ℤ := 2 * x + (-6 * y + 2)
      set F2 : ℤ := -2 * x + (-6 * y + 5)
      set F3 : ℤ := -4 * x + (-3 * y + 6)
      have hmax : d = F0 ∨ d = F1 ∨ d = F2 ∨ d = F3 := by
        have hd_eq : d = imax (imax F0 F1) (imax F2 F3) := by
          change distF (x, y, 0) = _; unfold distF
          rw [A4_neg 0 hy_neg, A2_neg 0 hy_neg, Am2_neg 0 hy_neg, Am4_neg 0 hy_neg, h4n, h2n, hm2n, hm4n]
        rw [hd_eq]; exact imax4_eq
      rcases hmax with hk | hk | hk | hk
      ·
        refine ⟨(x + -1, y + 0, 9), adj_of_mem_E (s := 0) (s' := 9) (dx := -1) (dy := 0) (by decide) (by decide), ?_⟩
        exact descent_close (adj_of_mem_E (s := 0) (s' := 9) (dx := -1) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + -1) (y + 0) 9 (d - 1)).mpr (by rcases c_eval_9 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
      ·
        refine ⟨(x + -1, y + 0, 9), adj_of_mem_E (s := 0) (s' := 9) (dx := -1) (dy := 0) (by decide) (by decide), ?_⟩
        exact descent_close (adj_of_mem_E (s := 0) (s' := 9) (dx := -1) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + -1) (y + 0) 9 (d - 1)).mpr (by rcases c_eval_9 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
      ·
        refine ⟨(x + 0, y + 0, 4), adj_of_mem_E (s := 0) (s' := 4) (dx := 0) (dy := 0) (by decide) (by decide), ?_⟩
        exact descent_close (adj_of_mem_E (s := 0) (s' := 4) (dx := 0) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + 0) 4 (d - 1)).mpr (by rcases c_eval_4 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
      ·
        refine ⟨(x + 0, y + 0, 4), adj_of_mem_E (s := 0) (s' := 4) (dx := 0) (dy := 0) (by decide) (by decide), ?_⟩
        exact descent_close (adj_of_mem_E (s := 0) (s' := 4) (dx := 0) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + 0) 4 (d - 1)).mpr (by rcases c_eval_4 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
    · have hy0 : y = 0 := by omega
      set F0 : ℤ := 4 * x + -2
      set F1 : ℤ := 2 * x + 2
      set F2 : ℤ := -2 * x + 5
      set F3 : ℤ := -4 * x + 6
      have hmax : d = F0 ∨ d = F1 ∨ d = F2 ∨ d = F3 := by
        have ha4 : A4 0 0 = -2 := by decide
        have ha2 : A2 0 0 = 2 := by decide
        have ham2 : Am2 0 0 = 5 := by decide
        have ham4 : Am4 0 0 = 6 := by decide
        have hd_eq : d = imax (imax F0 F1) (imax F2 F3) := by
          change distF (x, y, 0) = _; rw [hy0]; unfold distF; dsimp only
          rw [ha4, ha2, ham2, ham4]
        rw [hd_eq]; exact imax4_eq
      rcases hmax with hk | hk | hk | hk
      ·
        refine ⟨(x + -1, y + 0, 9), adj_of_mem_E (s := 0) (s' := 9) (dx := -1) (dy := 0) (by decide) (by decide), ?_⟩
        exact descent_close (adj_of_mem_E (s := 0) (s' := 9) (dx := -1) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + -1) (y + 0) 9 (d - 1)).mpr (by rcases c_eval_9 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
      ·
        refine ⟨(x + -1, y + 0, 9), adj_of_mem_E (s := 0) (s' := 9) (dx := -1) (dy := 0) (by decide) (by decide), ?_⟩
        exact descent_close (adj_of_mem_E (s := 0) (s' := 9) (dx := -1) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + -1) (y + 0) 9 (d - 1)).mpr (by rcases c_eval_9 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
      · exfalso; omega
      ·
        refine ⟨(x + 0, y + 0, 4), adj_of_mem_E (s := 0) (s' := 4) (dx := 0) (dy := 0) (by decide) (by decide), ?_⟩
        exact descent_close (adj_of_mem_E (s := 0) (s' := 4) (dx := 0) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + 0) 4 (d - 1)).mpr (by rcases c_eval_4 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))

private lemma descent_1 (x y : ℤ) (hpos : 0 < distF (x, y, 1)) :
    ∃ u : ℤ × ℤ × Fin 24, G.Adj (x, y, 1) u ∧ distF u + 1 = distF (x, y, 1) := by
  set d : ℤ := distF (x, y, 1)
  have hle8 := (distF_le_iff x y 1 d).mp (le_refl _)
  rcases c_eval_1 with ⟨hm4n, hm4p, hm2n, hm2p, h2n, h2p, h4n, h4p⟩
  simp only [hm4n, hm4p, hm2n, hm2p, h2n, h2p, h4n, h4p] at hle8
  by_cases hy_pos : 1 ≤ y
  · set F0 : ℤ := 4 * x + (3 * y + -3)
    set F1 : ℤ := 2 * x + (6 * y + 0)
    set F2 : ℤ := -2 * x + (6 * y + 3)
    set F3 : ℤ := -4 * x + (3 * y + 4)
    have hmax : d = F0 ∨ d = F1 ∨ d = F2 ∨ d = F3 := by
      have hd_eq : d = imax (imax F0 F1) (imax F2 F3) := by
        change distF (x, y, 1) = _; unfold distF
        rw [A4_pos 1 hy_pos, A2_pos 1 hy_pos, Am2_pos 1 hy_pos, Am4_pos 1 hy_pos, h4p, h2p, hm2p, hm4p]
      rw [hd_eq]; exact imax4_eq
    rcases hmax with hk | hk | hk | hk
    ·
      refine ⟨(x + -1, y + 0, 2), adj_of_mem_E (s := 1) (s' := 2) (dx := -1) (dy := 0) (by decide) (by decide), ?_⟩
      exact descent_close (adj_of_mem_E (s := 1) (s' := 2) (dx := -1) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + -1) (y + 0) 2 (d - 1)).mpr (by rcases c_eval_2 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
    ·
      refine ⟨(x + -1, y + 0, 2), adj_of_mem_E (s := 1) (s' := 2) (dx := -1) (dy := 0) (by decide) (by decide), ?_⟩
      exact descent_close (adj_of_mem_E (s := 1) (s' := 2) (dx := -1) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + -1) (y + 0) 2 (d - 1)).mpr (by rcases c_eval_2 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
    ·
      refine ⟨(x + 0, y + 0, 6), adj_of_mem_E (s := 1) (s' := 6) (dx := 0) (dy := 0) (by decide) (by decide), ?_⟩
      exact descent_close (adj_of_mem_E (s := 1) (s' := 6) (dx := 0) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + 0) 6 (d - 1)).mpr (by rcases c_eval_6 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
    ·
      refine ⟨(x + 0, y + 0, 6), adj_of_mem_E (s := 1) (s' := 6) (dx := 0) (dy := 0) (by decide) (by decide), ?_⟩
      exact descent_close (adj_of_mem_E (s := 1) (s' := 6) (dx := 0) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + 0) 6 (d - 1)).mpr (by rcases c_eval_6 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
  · by_cases hy_neg : y ≤ -1
    · set F0 : ℤ := 4 * x + (-3 * y + -4)
      set F1 : ℤ := 2 * x + (-6 * y + -3)
      set F2 : ℤ := -2 * x + (-6 * y + 0)
      set F3 : ℤ := -4 * x + (-3 * y + 3)
      have hmax : d = F0 ∨ d = F1 ∨ d = F2 ∨ d = F3 := by
        have hd_eq : d = imax (imax F0 F1) (imax F2 F3) := by
          change distF (x, y, 1) = _; unfold distF
          rw [A4_neg 1 hy_neg, A2_neg 1 hy_neg, Am2_neg 1 hy_neg, Am4_neg 1 hy_neg, h4n, h2n, hm2n, hm4n]
        rw [hd_eq]; exact imax4_eq
      rcases hmax with hk | hk | hk | hk
      ·
        refine ⟨(x + 0, y + 1, 0), adj_of_mem_E (s := 1) (s' := 0) (dx := 0) (dy := 1) (by decide) (by decide), ?_⟩
        exact descent_close (adj_of_mem_E (s := 1) (s' := 0) (dx := 0) (dy := 1) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + 1) 0 (d - 1)).mpr (by rcases c_eval_0 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
      ·
        refine ⟨(x + 0, y + 1, 0), adj_of_mem_E (s := 1) (s' := 0) (dx := 0) (dy := 1) (by decide) (by decide), ?_⟩
        exact descent_close (adj_of_mem_E (s := 1) (s' := 0) (dx := 0) (dy := 1) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + 1) 0 (d - 1)).mpr (by rcases c_eval_0 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
      ·
        refine ⟨(x + 0, y + 0, 5), adj_of_mem_E (s := 1) (s' := 5) (dx := 0) (dy := 0) (by decide) (by decide), ?_⟩
        exact descent_close (adj_of_mem_E (s := 1) (s' := 5) (dx := 0) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + 0) 5 (d - 1)).mpr (by rcases c_eval_5 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
      ·
        refine ⟨(x + 0, y + 0, 5), adj_of_mem_E (s := 1) (s' := 5) (dx := 0) (dy := 0) (by decide) (by decide), ?_⟩
        exact descent_close (adj_of_mem_E (s := 1) (s' := 5) (dx := 0) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + 0) 5 (d - 1)).mpr (by rcases c_eval_5 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
    · have hy0 : y = 0 := by omega
      set F0 : ℤ := 4 * x + -3
      set F1 : ℤ := 2 * x + 0
      set F2 : ℤ := -2 * x + 3
      set F3 : ℤ := -4 * x + 4
      have hmax : d = F0 ∨ d = F1 ∨ d = F2 ∨ d = F3 := by
        have ha4 : A4 0 1 = -3 := by decide
        have ha2 : A2 0 1 = 0 := by decide
        have ham2 : Am2 0 1 = 3 := by decide
        have ham4 : Am4 0 1 = 4 := by decide
        have hd_eq : d = imax (imax F0 F1) (imax F2 F3) := by
          change distF (x, y, 1) = _; rw [hy0]; unfold distF; dsimp only
          rw [ha4, ha2, ham2, ham4]
        rw [hd_eq]; exact imax4_eq
      rcases hmax with hk | hk | hk | hk
      ·
        refine ⟨(x + -1, y + 0, 2), adj_of_mem_E (s := 1) (s' := 2) (dx := -1) (dy := 0) (by decide) (by decide), ?_⟩
        exact descent_close (adj_of_mem_E (s := 1) (s' := 2) (dx := -1) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + -1) (y + 0) 2 (d - 1)).mpr (by rcases c_eval_2 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
      ·
        refine ⟨(x + -1, y + 0, 2), adj_of_mem_E (s := 1) (s' := 2) (dx := -1) (dy := 0) (by decide) (by decide), ?_⟩
        exact descent_close (adj_of_mem_E (s := 1) (s' := 2) (dx := -1) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + -1) (y + 0) 2 (d - 1)).mpr (by rcases c_eval_2 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
      · exfalso; omega
      ·
        refine ⟨(x + 0, y + 0, 5), adj_of_mem_E (s := 1) (s' := 5) (dx := 0) (dy := 0) (by decide) (by decide), ?_⟩
        exact descent_close (adj_of_mem_E (s := 1) (s' := 5) (dx := 0) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + 0) 5 (d - 1)).mpr (by rcases c_eval_5 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))

private lemma descent_2 (x y : ℤ) (hpos : 0 < distF (x, y, 2)) :
    ∃ u : ℤ × ℤ × Fin 24, G.Adj (x, y, 2) u ∧ distF u + 1 = distF (x, y, 2) := by
  set d : ℤ := distF (x, y, 2)
  have hle8 := (distF_le_iff x y 2 d).mp (le_refl _)
  rcases c_eval_2 with ⟨hm4n, hm4p, hm2n, hm2p, h2n, h2p, h4n, h4p⟩
  simp only [hm4n, hm4p, hm2n, hm2p, h2n, h2p, h4n, h4p] at hle8
  by_cases hy_pos : 1 ≤ y
  · set F0 : ℤ := 4 * x + (3 * y + 0)
    set F1 : ℤ := 2 * x + (6 * y + 1)
    set F2 : ℤ := -2 * x + (6 * y + 1)
    set F3 : ℤ := -4 * x + (3 * y + 1)
    have hmax : d = F0 ∨ d = F1 ∨ d = F2 ∨ d = F3 := by
      have hd_eq : d = imax (imax F0 F1) (imax F2 F3) := by
        change distF (x, y, 2) = _; unfold distF
        rw [A4_pos 2 hy_pos, A2_pos 2 hy_pos, Am2_pos 2 hy_pos, Am4_pos 2 hy_pos, h4p, h2p, hm2p, hm4p]
      rw [hd_eq]; exact imax4_eq
    rcases hmax with hk | hk | hk | hk
    ·
      refine ⟨(x + 0, y + 0, 15), adj_of_mem_E (s := 2) (s' := 15) (dx := 0) (dy := 0) (by decide) (by decide), ?_⟩
      exact descent_close (adj_of_mem_E (s := 2) (s' := 15) (dx := 0) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + 0) 15 (d - 1)).mpr (by rcases c_eval_15 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
    ·
      by_cases ht_0 : F0 = d
      ·
        refine ⟨(x + 0, y + 0, 15), adj_of_mem_E (s := 2) (s' := 15) (dx := 0) (dy := 0) (by decide) (by decide), ?_⟩
        exact descent_close (adj_of_mem_E (s := 2) (s' := 15) (dx := 0) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + 0) 15 (d - 1)).mpr (by rcases c_eval_15 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
      ·
        refine ⟨(x + 0, y + 0, 7), adj_of_mem_E (s := 2) (s' := 7) (dx := 0) (dy := 0) (by decide) (by decide), ?_⟩
        exact descent_close (adj_of_mem_E (s := 2) (s' := 7) (dx := 0) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + 0) 7 (d - 1)).mpr (by rcases c_eval_7 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
    ·
      refine ⟨(x + 0, y + 0, 7), adj_of_mem_E (s := 2) (s' := 7) (dx := 0) (dy := 0) (by decide) (by decide), ?_⟩
      exact descent_close (adj_of_mem_E (s := 2) (s' := 7) (dx := 0) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + 0) 7 (d - 1)).mpr (by rcases c_eval_7 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
    ·
      refine ⟨(x + 0, y + 0, 7), adj_of_mem_E (s := 2) (s' := 7) (dx := 0) (dy := 0) (by decide) (by decide), ?_⟩
      exact descent_close (adj_of_mem_E (s := 2) (s' := 7) (dx := 0) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + 0) 7 (d - 1)).mpr (by rcases c_eval_7 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
  · by_cases hy_neg : y ≤ -1
    · set F0 : ℤ := 4 * x + (-3 * y + -1)
      set F1 : ℤ := 2 * x + (-6 * y + -1)
      set F2 : ℤ := -2 * x + (-6 * y + -1)
      set F3 : ℤ := -4 * x + (-3 * y + 0)
      have hmax : d = F0 ∨ d = F1 ∨ d = F2 ∨ d = F3 := by
        have hd_eq : d = imax (imax F0 F1) (imax F2 F3) := by
          change distF (x, y, 2) = _; unfold distF
          rw [A4_neg 2 hy_neg, A2_neg 2 hy_neg, Am2_neg 2 hy_neg, Am4_neg 2 hy_neg, h4n, h2n, hm2n, hm4n]
        rw [hd_eq]; exact imax4_eq
      rcases hmax with hk | hk | hk | hk
      ·
        refine ⟨(x + 0, y + 0, 3), adj_of_mem_E (s := 2) (s' := 3) (dx := 0) (dy := 0) (by decide) (by decide), ?_⟩
        exact descent_close (adj_of_mem_E (s := 2) (s' := 3) (dx := 0) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + 0) 3 (d - 1)).mpr (by rcases c_eval_3 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
      ·
        refine ⟨(x + 0, y + 0, 3), adj_of_mem_E (s := 2) (s' := 3) (dx := 0) (dy := 0) (by decide) (by decide), ?_⟩
        exact descent_close (adj_of_mem_E (s := 2) (s' := 3) (dx := 0) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + 0) 3 (d - 1)).mpr (by rcases c_eval_3 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
      ·
        by_cases ht_1 : F1 = d
        ·
          refine ⟨(x + 0, y + 0, 3), adj_of_mem_E (s := 2) (s' := 3) (dx := 0) (dy := 0) (by decide) (by decide), ?_⟩
          exact descent_close (adj_of_mem_E (s := 2) (s' := 3) (dx := 0) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + 0) 3 (d - 1)).mpr (by rcases c_eval_3 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
        ·
          refine ⟨(x + 1, y + 0, 1), adj_of_mem_E (s := 2) (s' := 1) (dx := 1) (dy := 0) (by decide) (by decide), ?_⟩
          exact descent_close (adj_of_mem_E (s := 2) (s' := 1) (dx := 1) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + 1) (y + 0) 1 (d - 1)).mpr (by rcases c_eval_1 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
      ·
        refine ⟨(x + 1, y + 0, 1), adj_of_mem_E (s := 2) (s' := 1) (dx := 1) (dy := 0) (by decide) (by decide), ?_⟩
        exact descent_close (adj_of_mem_E (s := 2) (s' := 1) (dx := 1) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + 1) (y + 0) 1 (d - 1)).mpr (by rcases c_eval_1 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
    · have hy0 : y = 0 := by omega
      set F0 : ℤ := 4 * x + 0
      set F1 : ℤ := 2 * x + 1
      set F2 : ℤ := -2 * x + 1
      set F3 : ℤ := -4 * x + 1
      have hmax : d = F0 ∨ d = F1 ∨ d = F2 ∨ d = F3 := by
        have ha4 : A4 0 2 = 0 := by decide
        have ha2 : A2 0 2 = 1 := by decide
        have ham2 : Am2 0 2 = 1 := by decide
        have ham4 : Am4 0 2 = 1 := by decide
        have hd_eq : d = imax (imax F0 F1) (imax F2 F3) := by
          change distF (x, y, 2) = _; rw [hy0]; unfold distF; dsimp only
          rw [ha4, ha2, ham2, ham4]
        rw [hd_eq]; exact imax4_eq
      rcases hmax with hk | hk | hk | hk
      ·
        refine ⟨(x + 0, y + 0, 8), adj_of_mem_E (s := 2) (s' := 8) (dx := 0) (dy := 0) (by decide) (by decide), ?_⟩
        exact descent_close (adj_of_mem_E (s := 2) (s' := 8) (dx := 0) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + 0) 8 (d - 1)).mpr (by rcases c_eval_8 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
      ·
        refine ⟨(x + 0, y + 0, 7), adj_of_mem_E (s := 2) (s' := 7) (dx := 0) (dy := 0) (by decide) (by decide), ?_⟩
        exact descent_close (adj_of_mem_E (s := 2) (s' := 7) (dx := 0) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + 0) 7 (d - 1)).mpr (by rcases c_eval_7 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
      ·
        refine ⟨(x + 0, y + 0, 7), adj_of_mem_E (s := 2) (s' := 7) (dx := 0) (dy := 0) (by decide) (by decide), ?_⟩
        exact descent_close (adj_of_mem_E (s := 2) (s' := 7) (dx := 0) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + 0) 7 (d - 1)).mpr (by rcases c_eval_7 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
      ·
        refine ⟨(x + 0, y + 0, 7), adj_of_mem_E (s := 2) (s' := 7) (dx := 0) (dy := 0) (by decide) (by decide), ?_⟩
        exact descent_close (adj_of_mem_E (s := 2) (s' := 7) (dx := 0) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + 0) 7 (d - 1)).mpr (by rcases c_eval_7 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))

private lemma descent_3 (x y : ℤ) (hpos : 0 < distF (x, y, 3)) :
    ∃ u : ℤ × ℤ × Fin 24, G.Adj (x, y, 3) u ∧ distF u + 1 = distF (x, y, 3) := by
  set d : ℤ := distF (x, y, 3)
  have hle8 := (distF_le_iff x y 3 d).mp (le_refl _)
  rcases c_eval_3 with ⟨hm4n, hm4p, hm2n, hm2p, h2n, h2p, h4n, h4p⟩
  simp only [hm4n, hm4p, hm2n, hm2p, h2n, h2p, h4n, h4p] at hle8
  by_cases hy_pos : 1 ≤ y
  · set F0 : ℤ := 4 * x + (3 * y + 0)
    set F1 : ℤ := 2 * x + (6 * y + 2)
    set F2 : ℤ := -2 * x + (6 * y + 2)
    set F3 : ℤ := -4 * x + (3 * y + 2)
    have hmax : d = F0 ∨ d = F1 ∨ d = F2 ∨ d = F3 := by
      have hd_eq : d = imax (imax F0 F1) (imax F2 F3) := by
        change distF (x, y, 3) = _; unfold distF
        rw [A4_pos 3 hy_pos, A2_pos 3 hy_pos, Am2_pos 3 hy_pos, Am4_pos 3 hy_pos, h4p, h2p, hm2p, hm4p]
      rw [hd_eq]; exact imax4_eq
    rcases hmax with hk | hk | hk | hk
    ·
      refine ⟨(x + 0, y + 0, 8), adj_of_mem_E (s := 3) (s' := 8) (dx := 0) (dy := 0) (by decide) (by decide), ?_⟩
      exact descent_close (adj_of_mem_E (s := 3) (s' := 8) (dx := 0) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + 0) 8 (d - 1)).mpr (by rcases c_eval_8 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
    ·
      by_cases ht_0 : F0 = d
      ·
        refine ⟨(x + 0, y + 0, 8), adj_of_mem_E (s := 3) (s' := 8) (dx := 0) (dy := 0) (by decide) (by decide), ?_⟩
        exact descent_close (adj_of_mem_E (s := 3) (s' := 8) (dx := 0) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + 0) 8 (d - 1)).mpr (by rcases c_eval_8 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
      ·
        refine ⟨(x + 0, y + 0, 2), adj_of_mem_E (s := 3) (s' := 2) (dx := 0) (dy := 0) (by decide) (by decide), ?_⟩
        exact descent_close (adj_of_mem_E (s := 3) (s' := 2) (dx := 0) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + 0) 2 (d - 1)).mpr (by rcases c_eval_2 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
    ·
      refine ⟨(x + 0, y + 0, 2), adj_of_mem_E (s := 3) (s' := 2) (dx := 0) (dy := 0) (by decide) (by decide), ?_⟩
      exact descent_close (adj_of_mem_E (s := 3) (s' := 2) (dx := 0) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + 0) 2 (d - 1)).mpr (by rcases c_eval_2 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
    ·
      refine ⟨(x + 0, y + 0, 2), adj_of_mem_E (s := 3) (s' := 2) (dx := 0) (dy := 0) (by decide) (by decide), ?_⟩
      exact descent_close (adj_of_mem_E (s := 3) (s' := 2) (dx := 0) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + 0) 2 (d - 1)).mpr (by rcases c_eval_2 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
  · by_cases hy_neg : y ≤ -1
    · set F0 : ℤ := 4 * x + (-3 * y + -2)
      set F1 : ℤ := 2 * x + (-6 * y + -2)
      set F2 : ℤ := -2 * x + (-6 * y + -2)
      set F3 : ℤ := -4 * x + (-3 * y + 0)
      have hmax : d = F0 ∨ d = F1 ∨ d = F2 ∨ d = F3 := by
        have hd_eq : d = imax (imax F0 F1) (imax F2 F3) := by
          change distF (x, y, 3) = _; unfold distF
          rw [A4_neg 3 hy_neg, A2_neg 3 hy_neg, Am2_neg 3 hy_neg, Am4_neg 3 hy_neg, h4n, h2n, hm2n, hm4n]
        rw [hd_eq]; exact imax4_eq
      rcases hmax with hk | hk | hk | hk
      ·
        refine ⟨(x + 0, y + 1, 10), adj_of_mem_E (s := 3) (s' := 10) (dx := 0) (dy := 1) (by decide) (by decide), ?_⟩
        exact descent_close (adj_of_mem_E (s := 3) (s' := 10) (dx := 0) (dy := 1) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + 1) 10 (d - 1)).mpr (by rcases c_eval_10 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
      ·
        refine ⟨(x + 0, y + 1, 10), adj_of_mem_E (s := 3) (s' := 10) (dx := 0) (dy := 1) (by decide) (by decide), ?_⟩
        exact descent_close (adj_of_mem_E (s := 3) (s' := 10) (dx := 0) (dy := 1) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + 1) 10 (d - 1)).mpr (by rcases c_eval_10 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
      ·
        by_cases ht_1 : F1 = d
        ·
          refine ⟨(x + 0, y + 1, 10), adj_of_mem_E (s := 3) (s' := 10) (dx := 0) (dy := 1) (by decide) (by decide), ?_⟩
          exact descent_close (adj_of_mem_E (s := 3) (s' := 10) (dx := 0) (dy := 1) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + 1) 10 (d - 1)).mpr (by rcases c_eval_10 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
        ·
          refine ⟨(x + 1, y + 1, 0), adj_of_mem_E (s := 3) (s' := 0) (dx := 1) (dy := 1) (by decide) (by decide), ?_⟩
          exact descent_close (adj_of_mem_E (s := 3) (s' := 0) (dx := 1) (dy := 1) (by decide) (by decide)) ((distF_le_iff (x + 1) (y + 1) 0 (d - 1)).mpr (by rcases c_eval_0 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
      ·
        refine ⟨(x + 1, y + 1, 0), adj_of_mem_E (s := 3) (s' := 0) (dx := 1) (dy := 1) (by decide) (by decide), ?_⟩
        exact descent_close (adj_of_mem_E (s := 3) (s' := 0) (dx := 1) (dy := 1) (by decide) (by decide)) ((distF_le_iff (x + 1) (y + 1) 0 (d - 1)).mpr (by rcases c_eval_0 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
    · have hy0 : y = 0 := by omega
      set F0 : ℤ := 4 * x + 0
      set F1 : ℤ := 2 * x + 2
      set F2 : ℤ := -2 * x + 2
      set F3 : ℤ := -4 * x + 2
      have hmax : d = F0 ∨ d = F1 ∨ d = F2 ∨ d = F3 := by
        have ha4 : A4 0 3 = 0 := by decide
        have ha2 : A2 0 3 = 2 := by decide
        have ham2 : Am2 0 3 = 2 := by decide
        have ham4 : Am4 0 3 = 2 := by decide
        have hd_eq : d = imax (imax F0 F1) (imax F2 F3) := by
          change distF (x, y, 3) = _; rw [hy0]; unfold distF; dsimp only
          rw [ha4, ha2, ham2, ham4]
        rw [hd_eq]; exact imax4_eq
      rcases hmax with hk | hk | hk | hk
      ·
        refine ⟨(x + 0, y + 0, 8), adj_of_mem_E (s := 3) (s' := 8) (dx := 0) (dy := 0) (by decide) (by decide), ?_⟩
        exact descent_close (adj_of_mem_E (s := 3) (s' := 8) (dx := 0) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + 0) 8 (d - 1)).mpr (by rcases c_eval_8 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
      ·
        by_cases ht_0 : F0 = d
        ·
          refine ⟨(x + 0, y + 0, 8), adj_of_mem_E (s := 3) (s' := 8) (dx := 0) (dy := 0) (by decide) (by decide), ?_⟩
          exact descent_close (adj_of_mem_E (s := 3) (s' := 8) (dx := 0) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + 0) 8 (d - 1)).mpr (by rcases c_eval_8 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
        ·
          refine ⟨(x + 0, y + 0, 2), adj_of_mem_E (s := 3) (s' := 2) (dx := 0) (dy := 0) (by decide) (by decide), ?_⟩
          exact descent_close (adj_of_mem_E (s := 3) (s' := 2) (dx := 0) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + 0) 2 (d - 1)).mpr (by rcases c_eval_2 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
      ·
        refine ⟨(x + 0, y + 0, 2), adj_of_mem_E (s := 3) (s' := 2) (dx := 0) (dy := 0) (by decide) (by decide), ?_⟩
        exact descent_close (adj_of_mem_E (s := 3) (s' := 2) (dx := 0) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + 0) 2 (d - 1)).mpr (by rcases c_eval_2 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
      ·
        refine ⟨(x + 0, y + 0, 2), adj_of_mem_E (s := 3) (s' := 2) (dx := 0) (dy := 0) (by decide) (by decide), ?_⟩
        exact descent_close (adj_of_mem_E (s := 3) (s' := 2) (dx := 0) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + 0) 2 (d - 1)).mpr (by rcases c_eval_2 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))

private lemma descent_4 (x y : ℤ) (hpos : 0 < distF (x, y, 4)) :
    ∃ u : ℤ × ℤ × Fin 24, G.Adj (x, y, 4) u ∧ distF u + 1 = distF (x, y, 4) := by
  set d : ℤ := distF (x, y, 4)
  have hle8 := (distF_le_iff x y 4 d).mp (le_refl _)
  rcases c_eval_4 with ⟨hm4n, hm4p, hm2n, hm2p, h2n, h2p, h4n, h4p⟩
  simp only [hm4n, hm4p, hm2n, hm2p, h2n, h2p, h4n, h4p] at hle8
  by_cases hy_pos : 1 ≤ y
  · set F0 : ℤ := 4 * x + (3 * y + -5)
    set F1 : ℤ := 2 * x + (6 * y + -4)
    set F2 : ℤ := -2 * x + (6 * y + -2)
    set F3 : ℤ := -4 * x + (3 * y + 1)
    have hmax : d = F0 ∨ d = F1 ∨ d = F2 ∨ d = F3 := by
      have hd_eq : d = imax (imax F0 F1) (imax F2 F3) := by
        change distF (x, y, 4) = _; unfold distF
        rw [A4_pos 4 hy_pos, A2_pos 4 hy_pos, Am2_pos 4 hy_pos, Am4_pos 4 hy_pos, h4p, h2p, hm2p, hm4p]
      rw [hd_eq]; exact imax4_eq
    rcases hmax with hk | hk | hk | hk
    ·
      refine ⟨(x + 0, y + 0, 0), adj_of_mem_E (s := 4) (s' := 0) (dx := 0) (dy := 0) (by decide) (by decide), ?_⟩
      exact descent_close (adj_of_mem_E (s := 4) (s' := 0) (dx := 0) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + 0) 0 (d - 1)).mpr (by rcases c_eval_0 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
    ·
      refine ⟨(x + 0, y + 0, 0), adj_of_mem_E (s := 4) (s' := 0) (dx := 0) (dy := 0) (by decide) (by decide), ?_⟩
      exact descent_close (adj_of_mem_E (s := 4) (s' := 0) (dx := 0) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + 0) 0 (d - 1)).mpr (by rcases c_eval_0 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
    ·
      refine ⟨(x + 0, y + -1, 5), adj_of_mem_E (s := 4) (s' := 5) (dx := 0) (dy := -1) (by decide) (by decide), ?_⟩
      exact descent_close (adj_of_mem_E (s := 4) (s' := 5) (dx := 0) (dy := -1) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + -1) 5 (d - 1)).mpr (by rcases c_eval_5 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
    ·
      refine ⟨(x + 0, y + -1, 5), adj_of_mem_E (s := 4) (s' := 5) (dx := 0) (dy := -1) (by decide) (by decide), ?_⟩
      exact descent_close (adj_of_mem_E (s := 4) (s' := 5) (dx := 0) (dy := -1) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + -1) 5 (d - 1)).mpr (by rcases c_eval_5 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
  · by_cases hy_neg : y ≤ -1
    · set F0 : ℤ := 4 * x + (-3 * y + -1)
      set F1 : ℤ := 2 * x + (-6 * y + 2)
      set F2 : ℤ := -2 * x + (-6 * y + 4)
      set F3 : ℤ := -4 * x + (-3 * y + 5)
      have hmax : d = F0 ∨ d = F1 ∨ d = F2 ∨ d = F3 := by
        have hd_eq : d = imax (imax F0 F1) (imax F2 F3) := by
          change distF (x, y, 4) = _; unfold distF
          rw [A4_neg 4 hy_neg, A2_neg 4 hy_neg, Am2_neg 4 hy_neg, Am4_neg 4 hy_neg, h4n, h2n, hm2n, hm4n]
        rw [hd_eq]; exact imax4_eq
      rcases hmax with hk | hk | hk | hk
      ·
        refine ⟨(x + 0, y + 0, 11), adj_of_mem_E (s := 4) (s' := 11) (dx := 0) (dy := 0) (by decide) (by decide), ?_⟩
        exact descent_close (adj_of_mem_E (s := 4) (s' := 11) (dx := 0) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + 0) 11 (d - 1)).mpr (by rcases c_eval_11 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
      ·
        refine ⟨(x + 0, y + 0, 11), adj_of_mem_E (s := 4) (s' := 11) (dx := 0) (dy := 0) (by decide) (by decide), ?_⟩
        exact descent_close (adj_of_mem_E (s := 4) (s' := 11) (dx := 0) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + 0) 11 (d - 1)).mpr (by rcases c_eval_11 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
      ·
        refine ⟨(x + 0, y + 0, 18), adj_of_mem_E (s := 4) (s' := 18) (dx := 0) (dy := 0) (by decide) (by decide), ?_⟩
        exact descent_close (adj_of_mem_E (s := 4) (s' := 18) (dx := 0) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + 0) 18 (d - 1)).mpr (by rcases c_eval_18 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
      ·
        refine ⟨(x + 0, y + 0, 18), adj_of_mem_E (s := 4) (s' := 18) (dx := 0) (dy := 0) (by decide) (by decide), ?_⟩
        exact descent_close (adj_of_mem_E (s := 4) (s' := 18) (dx := 0) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + 0) 18 (d - 1)).mpr (by rcases c_eval_18 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
    · have hy0 : y = 0 := by omega
      set F0 : ℤ := 4 * x + -1
      set F1 : ℤ := 2 * x + 2
      set F2 : ℤ := -2 * x + 4
      set F3 : ℤ := -4 * x + 5
      have hmax : d = F0 ∨ d = F1 ∨ d = F2 ∨ d = F3 := by
        have ha4 : A4 0 4 = -1 := by decide
        have ha2 : A2 0 4 = 2 := by decide
        have ham2 : Am2 0 4 = 4 := by decide
        have ham4 : Am4 0 4 = 5 := by decide
        have hd_eq : d = imax (imax F0 F1) (imax F2 F3) := by
          change distF (x, y, 4) = _; rw [hy0]; unfold distF; dsimp only
          rw [ha4, ha2, ham2, ham4]
        rw [hd_eq]; exact imax4_eq
      rcases hmax with hk | hk | hk | hk
      ·
        refine ⟨(x + 0, y + 0, 0), adj_of_mem_E (s := 4) (s' := 0) (dx := 0) (dy := 0) (by decide) (by decide), ?_⟩
        exact descent_close (adj_of_mem_E (s := 4) (s' := 0) (dx := 0) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + 0) 0 (d - 1)).mpr (by rcases c_eval_0 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
      ·
        refine ⟨(x + 0, y + 0, 11), adj_of_mem_E (s := 4) (s' := 11) (dx := 0) (dy := 0) (by decide) (by decide), ?_⟩
        exact descent_close (adj_of_mem_E (s := 4) (s' := 11) (dx := 0) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + 0) 11 (d - 1)).mpr (by rcases c_eval_11 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
      · exfalso; omega
      ·
        refine ⟨(x + 0, y + 0, 12), adj_of_mem_E (s := 4) (s' := 12) (dx := 0) (dy := 0) (by decide) (by decide), ?_⟩
        exact descent_close (adj_of_mem_E (s := 4) (s' := 12) (dx := 0) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + 0) 12 (d - 1)).mpr (by rcases c_eval_12 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))

private lemma descent_5 (x y : ℤ) (hpos : 0 < distF (x, y, 5)) :
    ∃ u : ℤ × ℤ × Fin 24, G.Adj (x, y, 5) u ∧ distF u + 1 = distF (x, y, 5) := by
  set d : ℤ := distF (x, y, 5)
  have hle8 := (distF_le_iff x y 5 d).mp (le_refl _)
  rcases c_eval_5 with ⟨hm4n, hm4p, hm2n, hm2p, h2n, h2p, h4n, h4p⟩
  simp only [hm4n, hm4p, hm2n, hm2p, h2n, h2p, h4n, h4p] at hle8
  by_cases hy_pos : 1 ≤ y
  · set F0 : ℤ := 4 * x + (3 * y + -2)
    set F1 : ℤ := 2 * x + (6 * y + 1)
    set F2 : ℤ := -2 * x + (6 * y + 3)
    set F3 : ℤ := -4 * x + (3 * y + 3)
    have hmax : d = F0 ∨ d = F1 ∨ d = F2 ∨ d = F3 := by
      have hd_eq : d = imax (imax F0 F1) (imax F2 F3) := by
        change distF (x, y, 5) = _; unfold distF
        rw [A4_pos 5 hy_pos, A2_pos 5 hy_pos, Am2_pos 5 hy_pos, Am4_pos 5 hy_pos, h4p, h2p, hm2p, hm4p]
      rw [hd_eq]; exact imax4_eq
    rcases hmax with hk | hk | hk | hk
    ·
      refine ⟨(x + 0, y + 0, 1), adj_of_mem_E (s := 5) (s' := 1) (dx := 0) (dy := 0) (by decide) (by decide), ?_⟩
      exact descent_close (adj_of_mem_E (s := 5) (s' := 1) (dx := 0) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + 0) 1 (d - 1)).mpr (by rcases c_eval_1 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
    ·
      refine ⟨(x + 0, y + 0, 1), adj_of_mem_E (s := 5) (s' := 1) (dx := 0) (dy := 0) (by decide) (by decide), ?_⟩
      exact descent_close (adj_of_mem_E (s := 5) (s' := 1) (dx := 0) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + 0) 1 (d - 1)).mpr (by rcases c_eval_1 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
    ·
      refine ⟨(x + 0, y + 0, 8), adj_of_mem_E (s := 5) (s' := 8) (dx := 0) (dy := 0) (by decide) (by decide), ?_⟩
      exact descent_close (adj_of_mem_E (s := 5) (s' := 8) (dx := 0) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + 0) 8 (d - 1)).mpr (by rcases c_eval_8 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
    ·
      refine ⟨(x + 0, y + 0, 8), adj_of_mem_E (s := 5) (s' := 8) (dx := 0) (dy := 0) (by decide) (by decide), ?_⟩
      exact descent_close (adj_of_mem_E (s := 5) (s' := 8) (dx := 0) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + 0) 8 (d - 1)).mpr (by rcases c_eval_8 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
  · by_cases hy_neg : y ≤ -1
    · set F0 : ℤ := 4 * x + (-3 * y + -3)
      set F1 : ℤ := 2 * x + (-6 * y + -3)
      set F2 : ℤ := -2 * x + (-6 * y + -1)
      set F3 : ℤ := -4 * x + (-3 * y + 2)
      have hmax : d = F0 ∨ d = F1 ∨ d = F2 ∨ d = F3 := by
        have hd_eq : d = imax (imax F0 F1) (imax F2 F3) := by
          change distF (x, y, 5) = _; unfold distF
          rw [A4_neg 5 hy_neg, A2_neg 5 hy_neg, Am2_neg 5 hy_neg, Am4_neg 5 hy_neg, h4n, h2n, hm2n, hm4n]
        rw [hd_eq]; exact imax4_eq
      rcases hmax with hk | hk | hk | hk
      ·
        refine ⟨(x + 0, y + 1, 4), adj_of_mem_E (s := 5) (s' := 4) (dx := 0) (dy := 1) (by decide) (by decide), ?_⟩
        exact descent_close (adj_of_mem_E (s := 5) (s' := 4) (dx := 0) (dy := 1) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + 1) 4 (d - 1)).mpr (by rcases c_eval_4 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
      ·
        refine ⟨(x + 0, y + 1, 4), adj_of_mem_E (s := 5) (s' := 4) (dx := 0) (dy := 1) (by decide) (by decide), ?_⟩
        exact descent_close (adj_of_mem_E (s := 5) (s' := 4) (dx := 0) (dy := 1) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + 1) 4 (d - 1)).mpr (by rcases c_eval_4 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
      ·
        refine ⟨(x + 0, y + 1, 12), adj_of_mem_E (s := 5) (s' := 12) (dx := 0) (dy := 1) (by decide) (by decide), ?_⟩
        exact descent_close (adj_of_mem_E (s := 5) (s' := 12) (dx := 0) (dy := 1) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + 1) 12 (d - 1)).mpr (by rcases c_eval_12 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
      ·
        refine ⟨(x + 0, y + 1, 12), adj_of_mem_E (s := 5) (s' := 12) (dx := 0) (dy := 1) (by decide) (by decide), ?_⟩
        exact descent_close (adj_of_mem_E (s := 5) (s' := 12) (dx := 0) (dy := 1) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + 1) 12 (d - 1)).mpr (by rcases c_eval_12 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
    · have hy0 : y = 0 := by omega
      set F0 : ℤ := 4 * x + -2
      set F1 : ℤ := 2 * x + 1
      set F2 : ℤ := -2 * x + 3
      set F3 : ℤ := -4 * x + 3
      have hmax : d = F0 ∨ d = F1 ∨ d = F2 ∨ d = F3 := by
        have ha4 : A4 0 5 = -2 := by decide
        have ha2 : A2 0 5 = 1 := by decide
        have ham2 : Am2 0 5 = 3 := by decide
        have ham4 : Am4 0 5 = 3 := by decide
        have hd_eq : d = imax (imax F0 F1) (imax F2 F3) := by
          change distF (x, y, 5) = _; rw [hy0]; unfold distF; dsimp only
          rw [ha4, ha2, ham2, ham4]
        rw [hd_eq]; exact imax4_eq
      rcases hmax with hk | hk | hk | hk
      ·
        refine ⟨(x + 0, y + 0, 1), adj_of_mem_E (s := 5) (s' := 1) (dx := 0) (dy := 0) (by decide) (by decide), ?_⟩
        exact descent_close (adj_of_mem_E (s := 5) (s' := 1) (dx := 0) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + 0) 1 (d - 1)).mpr (by rcases c_eval_1 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
      ·
        refine ⟨(x + 0, y + 0, 1), adj_of_mem_E (s := 5) (s' := 1) (dx := 0) (dy := 0) (by decide) (by decide), ?_⟩
        exact descent_close (adj_of_mem_E (s := 5) (s' := 1) (dx := 0) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + 0) 1 (d - 1)).mpr (by rcases c_eval_1 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
      ·
        refine ⟨(x + 0, y + 0, 8), adj_of_mem_E (s := 5) (s' := 8) (dx := 0) (dy := 0) (by decide) (by decide), ?_⟩
        exact descent_close (adj_of_mem_E (s := 5) (s' := 8) (dx := 0) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + 0) 8 (d - 1)).mpr (by rcases c_eval_8 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
      ·
        refine ⟨(x + 0, y + 0, 8), adj_of_mem_E (s := 5) (s' := 8) (dx := 0) (dy := 0) (by decide) (by decide), ?_⟩
        exact descent_close (adj_of_mem_E (s := 5) (s' := 8) (dx := 0) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + 0) 8 (d - 1)).mpr (by rcases c_eval_8 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))

private lemma descent_6 (x y : ℤ) (hpos : 0 < distF (x, y, 6)) :
    ∃ u : ℤ × ℤ × Fin 24, G.Adj (x, y, 6) u ∧ distF u + 1 = distF (x, y, 6) := by
  set d : ℤ := distF (x, y, 6)
  have hle8 := (distF_le_iff x y 6 d).mp (le_refl _)
  rcases c_eval_6 with ⟨hm4n, hm4p, hm2n, hm2p, h2n, h2p, h4n, h4p⟩
  simp only [hm4n, hm4p, hm2n, hm2p, h2n, h2p, h4n, h4p] at hle8
  by_cases hy_pos : 1 ≤ y
  · set F0 : ℤ := 4 * x + (3 * y + -3)
    set F1 : ℤ := 2 * x + (6 * y + -1)
    set F2 : ℤ := -2 * x + (6 * y + 2)
    set F3 : ℤ := -4 * x + (3 * y + 3)
    have hmax : d = F0 ∨ d = F1 ∨ d = F2 ∨ d = F3 := by
      have hd_eq : d = imax (imax F0 F1) (imax F2 F3) := by
        change distF (x, y, 6) = _; unfold distF
        rw [A4_pos 6 hy_pos, A2_pos 6 hy_pos, Am2_pos 6 hy_pos, Am4_pos 6 hy_pos, h4p, h2p, hm2p, hm4p]
      rw [hd_eq]; exact imax4_eq
    rcases hmax with hk | hk | hk | hk
    ·
      refine ⟨(x + -1, y + 0, 7), adj_of_mem_E (s := 6) (s' := 7) (dx := -1) (dy := 0) (by decide) (by decide), ?_⟩
      exact descent_close (adj_of_mem_E (s := 6) (s' := 7) (dx := -1) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + -1) (y + 0) 7 (d - 1)).mpr (by rcases c_eval_7 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
    ·
      refine ⟨(x + -1, y + 0, 7), adj_of_mem_E (s := 6) (s' := 7) (dx := -1) (dy := 0) (by decide) (by decide), ?_⟩
      exact descent_close (adj_of_mem_E (s := 6) (s' := 7) (dx := -1) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + -1) (y + 0) 7 (d - 1)).mpr (by rcases c_eval_7 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
    ·
      refine ⟨(x + 0, y + 0, 19), adj_of_mem_E (s := 6) (s' := 19) (dx := 0) (dy := 0) (by decide) (by decide), ?_⟩
      exact descent_close (adj_of_mem_E (s := 6) (s' := 19) (dx := 0) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + 0) 19 (d - 1)).mpr (by rcases c_eval_19 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
    ·
      refine ⟨(x + 0, y + 0, 19), adj_of_mem_E (s := 6) (s' := 19) (dx := 0) (dy := 0) (by decide) (by decide), ?_⟩
      exact descent_close (adj_of_mem_E (s := 6) (s' := 19) (dx := 0) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + 0) 19 (d - 1)).mpr (by rcases c_eval_19 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
  · by_cases hy_neg : y ≤ -1
    · set F0 : ℤ := 4 * x + (-3 * y + -3)
      set F1 : ℤ := 2 * x + (-6 * y + -2)
      set F2 : ℤ := -2 * x + (-6 * y + 1)
      set F3 : ℤ := -4 * x + (-3 * y + 3)
      have hmax : d = F0 ∨ d = F1 ∨ d = F2 ∨ d = F3 := by
        have hd_eq : d = imax (imax F0 F1) (imax F2 F3) := by
          change distF (x, y, 6) = _; unfold distF
          rw [A4_neg 6 hy_neg, A2_neg 6 hy_neg, Am2_neg 6 hy_neg, Am4_neg 6 hy_neg, h4n, h2n, hm2n, hm4n]
        rw [hd_eq]; exact imax4_eq
      rcases hmax with hk | hk | hk | hk
      ·
        refine ⟨(x + 0, y + 0, 1), adj_of_mem_E (s := 6) (s' := 1) (dx := 0) (dy := 0) (by decide) (by decide), ?_⟩
        exact descent_close (adj_of_mem_E (s := 6) (s' := 1) (dx := 0) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + 0) 1 (d - 1)).mpr (by rcases c_eval_1 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
      ·
        refine ⟨(x + 0, y + 0, 1), adj_of_mem_E (s := 6) (s' := 1) (dx := 0) (dy := 0) (by decide) (by decide), ?_⟩
        exact descent_close (adj_of_mem_E (s := 6) (s' := 1) (dx := 0) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + 0) 1 (d - 1)).mpr (by rcases c_eval_1 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
      ·
        refine ⟨(x + 0, y + 0, 13), adj_of_mem_E (s := 6) (s' := 13) (dx := 0) (dy := 0) (by decide) (by decide), ?_⟩
        exact descent_close (adj_of_mem_E (s := 6) (s' := 13) (dx := 0) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + 0) 13 (d - 1)).mpr (by rcases c_eval_13 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
      ·
        refine ⟨(x + 0, y + 0, 13), adj_of_mem_E (s := 6) (s' := 13) (dx := 0) (dy := 0) (by decide) (by decide), ?_⟩
        exact descent_close (adj_of_mem_E (s := 6) (s' := 13) (dx := 0) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + 0) 13 (d - 1)).mpr (by rcases c_eval_13 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
    · have hy0 : y = 0 := by omega
      set F0 : ℤ := 4 * x + -3
      set F1 : ℤ := 2 * x + -1
      set F2 : ℤ := -2 * x + 2
      set F3 : ℤ := -4 * x + 3
      have hmax : d = F0 ∨ d = F1 ∨ d = F2 ∨ d = F3 := by
        have ha4 : A4 0 6 = -3 := by decide
        have ha2 : A2 0 6 = -1 := by decide
        have ham2 : Am2 0 6 = 2 := by decide
        have ham4 : Am4 0 6 = 3 := by decide
        have hd_eq : d = imax (imax F0 F1) (imax F2 F3) := by
          change distF (x, y, 6) = _; rw [hy0]; unfold distF; dsimp only
          rw [ha4, ha2, ham2, ham4]
        rw [hd_eq]; exact imax4_eq
      rcases hmax with hk | hk | hk | hk
      ·
        refine ⟨(x + -1, y + 0, 7), adj_of_mem_E (s := 6) (s' := 7) (dx := -1) (dy := 0) (by decide) (by decide), ?_⟩
        exact descent_close (adj_of_mem_E (s := 6) (s' := 7) (dx := -1) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + -1) (y + 0) 7 (d - 1)).mpr (by rcases c_eval_7 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
      ·
        refine ⟨(x + -1, y + 0, 7), adj_of_mem_E (s := 6) (s' := 7) (dx := -1) (dy := 0) (by decide) (by decide), ?_⟩
        exact descent_close (adj_of_mem_E (s := 6) (s' := 7) (dx := -1) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + -1) (y + 0) 7 (d - 1)).mpr (by rcases c_eval_7 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
      · exfalso; omega
      ·
        refine ⟨(x + 0, y + 0, 13), adj_of_mem_E (s := 6) (s' := 13) (dx := 0) (dy := 0) (by decide) (by decide), ?_⟩
        exact descent_close (adj_of_mem_E (s := 6) (s' := 13) (dx := 0) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + 0) 13 (d - 1)).mpr (by rcases c_eval_13 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))

private lemma descent_7 (x y : ℤ) (hpos : 0 < distF (x, y, 7)) :
    ∃ u : ℤ × ℤ × Fin 24, G.Adj (x, y, 7) u ∧ distF u + 1 = distF (x, y, 7) := by
  set d : ℤ := distF (x, y, 7)
  have hle8 := (distF_le_iff x y 7 d).mp (le_refl _)
  rcases c_eval_7 with ⟨hm4n, hm4p, hm2n, hm2p, h2n, h2p, h4n, h4p⟩
  simp only [hm4n, hm4p, hm2n, hm2p, h2n, h2p, h4n, h4p] at hle8
  by_cases hy_pos : 1 ≤ y
  · set F0 : ℤ := 4 * x + (3 * y + 0)
    set F1 : ℤ := 2 * x + (6 * y + 0)
    set F2 : ℤ := -2 * x + (6 * y + 0)
    set F3 : ℤ := -4 * x + (3 * y + 0)
    have hmax : d = F0 ∨ d = F1 ∨ d = F2 ∨ d = F3 := by
      have hd_eq : d = imax (imax F0 F1) (imax F2 F3) := by
        change distF (x, y, 7) = _; unfold distF
        rw [A4_pos 7 hy_pos, A2_pos 7 hy_pos, Am2_pos 7 hy_pos, Am4_pos 7 hy_pos, h4p, h2p, hm2p, hm4p]
      rw [hd_eq]; exact imax4_eq
    rcases hmax with hk | hk | hk | hk
    ·
      refine ⟨(x + 0, y + 0, 20), adj_of_mem_E (s := 7) (s' := 20) (dx := 0) (dy := 0) (by decide) (by decide), ?_⟩
      exact descent_close (adj_of_mem_E (s := 7) (s' := 20) (dx := 0) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + 0) 20 (d - 1)).mpr (by rcases c_eval_20 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
    ·
      refine ⟨(x + 0, y + 0, 20), adj_of_mem_E (s := 7) (s' := 20) (dx := 0) (dy := 0) (by decide) (by decide), ?_⟩
      exact descent_close (adj_of_mem_E (s := 7) (s' := 20) (dx := 0) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + 0) 20 (d - 1)).mpr (by rcases c_eval_20 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
    ·
      by_cases ht_1 : F1 = d
      ·
        refine ⟨(x + 0, y + 0, 20), adj_of_mem_E (s := 7) (s' := 20) (dx := 0) (dy := 0) (by decide) (by decide), ?_⟩
        exact descent_close (adj_of_mem_E (s := 7) (s' := 20) (dx := 0) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + 0) 20 (d - 1)).mpr (by rcases c_eval_20 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
      ·
        refine ⟨(x + 1, y + 0, 14), adj_of_mem_E (s := 7) (s' := 14) (dx := 1) (dy := 0) (by decide) (by decide), ?_⟩
        exact descent_close (adj_of_mem_E (s := 7) (s' := 14) (dx := 1) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + 1) (y + 0) 14 (d - 1)).mpr (by rcases c_eval_14 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
    ·
      refine ⟨(x + 1, y + 0, 14), adj_of_mem_E (s := 7) (s' := 14) (dx := 1) (dy := 0) (by decide) (by decide), ?_⟩
      exact descent_close (adj_of_mem_E (s := 7) (s' := 14) (dx := 1) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + 1) (y + 0) 14 (d - 1)).mpr (by rcases c_eval_14 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
  · by_cases hy_neg : y ≤ -1
    · set F0 : ℤ := 4 * x + (-3 * y + 0)
      set F1 : ℤ := 2 * x + (-6 * y + 0)
      set F2 : ℤ := -2 * x + (-6 * y + 0)
      set F3 : ℤ := -4 * x + (-3 * y + 0)
      have hmax : d = F0 ∨ d = F1 ∨ d = F2 ∨ d = F3 := by
        have hd_eq : d = imax (imax F0 F1) (imax F2 F3) := by
          change distF (x, y, 7) = _; unfold distF
          rw [A4_neg 7 hy_neg, A2_neg 7 hy_neg, Am2_neg 7 hy_neg, Am4_neg 7 hy_neg, h4n, h2n, hm2n, hm4n]
        rw [hd_eq]; exact imax4_eq
      rcases hmax with hk | hk | hk | hk
      ·
        refine ⟨(x + 0, y + 0, 2), adj_of_mem_E (s := 7) (s' := 2) (dx := 0) (dy := 0) (by decide) (by decide), ?_⟩
        exact descent_close (adj_of_mem_E (s := 7) (s' := 2) (dx := 0) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + 0) 2 (d - 1)).mpr (by rcases c_eval_2 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
      ·
        refine ⟨(x + 0, y + 0, 2), adj_of_mem_E (s := 7) (s' := 2) (dx := 0) (dy := 0) (by decide) (by decide), ?_⟩
        exact descent_close (adj_of_mem_E (s := 7) (s' := 2) (dx := 0) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + 0) 2 (d - 1)).mpr (by rcases c_eval_2 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
      ·
        by_cases ht_1 : F1 = d
        ·
          refine ⟨(x + 0, y + 0, 2), adj_of_mem_E (s := 7) (s' := 2) (dx := 0) (dy := 0) (by decide) (by decide), ?_⟩
          exact descent_close (adj_of_mem_E (s := 7) (s' := 2) (dx := 0) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + 0) 2 (d - 1)).mpr (by rcases c_eval_2 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
        ·
          refine ⟨(x + 1, y + 0, 6), adj_of_mem_E (s := 7) (s' := 6) (dx := 1) (dy := 0) (by decide) (by decide), ?_⟩
          exact descent_close (adj_of_mem_E (s := 7) (s' := 6) (dx := 1) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + 1) (y + 0) 6 (d - 1)).mpr (by rcases c_eval_6 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
      ·
        refine ⟨(x + 1, y + 0, 6), adj_of_mem_E (s := 7) (s' := 6) (dx := 1) (dy := 0) (by decide) (by decide), ?_⟩
        exact descent_close (adj_of_mem_E (s := 7) (s' := 6) (dx := 1) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + 1) (y + 0) 6 (d - 1)).mpr (by rcases c_eval_6 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
    · have hy0 : y = 0 := by omega
      set F0 : ℤ := 4 * x + 0
      set F1 : ℤ := 2 * x + 0
      set F2 : ℤ := -2 * x + 0
      set F3 : ℤ := -4 * x + 0
      have hmax : d = F0 ∨ d = F1 ∨ d = F2 ∨ d = F3 := by
        have ha4 : A4 0 7 = 0 := by decide
        have ha2 : A2 0 7 = 0 := by decide
        have ham2 : Am2 0 7 = 0 := by decide
        have ham4 : Am4 0 7 = 0 := by decide
        have hd_eq : d = imax (imax F0 F1) (imax F2 F3) := by
          change distF (x, y, 7) = _; rw [hy0]; unfold distF; dsimp only
          rw [ha4, ha2, ham2, ham4]
        rw [hd_eq]; exact imax4_eq
      rcases hmax with hk | hk | hk | hk
      ·
        refine ⟨(x + 0, y + 0, 15), adj_of_mem_E (s := 7) (s' := 15) (dx := 0) (dy := 0) (by decide) (by decide), ?_⟩
        exact descent_close (adj_of_mem_E (s := 7) (s' := 15) (dx := 0) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + 0) 15 (d - 1)).mpr (by rcases c_eval_15 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
      · exfalso; omega
      · exfalso; omega
      ·
        refine ⟨(x + 1, y + 0, 6), adj_of_mem_E (s := 7) (s' := 6) (dx := 1) (dy := 0) (by decide) (by decide), ?_⟩
        exact descent_close (adj_of_mem_E (s := 7) (s' := 6) (dx := 1) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + 1) (y + 0) 6 (d - 1)).mpr (by rcases c_eval_6 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))

private lemma descent_8 (x y : ℤ) (hpos : 0 < distF (x, y, 8)) :
    ∃ u : ℤ × ℤ × Fin 24, G.Adj (x, y, 8) u ∧ distF u + 1 = distF (x, y, 8) := by
  set d : ℤ := distF (x, y, 8)
  have hle8 := (distF_le_iff x y 8 d).mp (le_refl _)
  rcases c_eval_8 with ⟨hm4n, hm4p, hm2n, hm2p, h2n, h2p, h4n, h4p⟩
  simp only [hm4n, hm4p, hm2n, hm2p, h2n, h2p, h4n, h4p] at hle8
  by_cases hy_pos : 1 ≤ y
  · set F0 : ℤ := 4 * x + (3 * y + -1)
    set F1 : ℤ := 2 * x + (6 * y + 1)
    set F2 : ℤ := -2 * x + (6 * y + 2)
    set F3 : ℤ := -4 * x + (3 * y + 2)
    have hmax : d = F0 ∨ d = F1 ∨ d = F2 ∨ d = F3 := by
      have hd_eq : d = imax (imax F0 F1) (imax F2 F3) := by
        change distF (x, y, 8) = _; unfold distF
        rw [A4_pos 8 hy_pos, A2_pos 8 hy_pos, Am2_pos 8 hy_pos, Am4_pos 8 hy_pos, h4p, h2p, hm2p, hm4p]
      rw [hd_eq]; exact imax4_eq
    rcases hmax with hk | hk | hk | hk
    ·
      refine ⟨(x + 0, y + 0, 13), adj_of_mem_E (s := 8) (s' := 13) (dx := 0) (dy := 0) (by decide) (by decide), ?_⟩
      exact descent_close (adj_of_mem_E (s := 8) (s' := 13) (dx := 0) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + 0) 13 (d - 1)).mpr (by rcases c_eval_13 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
    ·
      refine ⟨(x + 0, y + 0, 13), adj_of_mem_E (s := 8) (s' := 13) (dx := 0) (dy := 0) (by decide) (by decide), ?_⟩
      exact descent_close (adj_of_mem_E (s := 8) (s' := 13) (dx := 0) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + 0) 13 (d - 1)).mpr (by rcases c_eval_13 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
    ·
      refine ⟨(x + 0, y + 0, 2), adj_of_mem_E (s := 8) (s' := 2) (dx := 0) (dy := 0) (by decide) (by decide), ?_⟩
      exact descent_close (adj_of_mem_E (s := 8) (s' := 2) (dx := 0) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + 0) 2 (d - 1)).mpr (by rcases c_eval_2 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
    ·
      refine ⟨(x + 0, y + 0, 2), adj_of_mem_E (s := 8) (s' := 2) (dx := 0) (dy := 0) (by decide) (by decide), ?_⟩
      exact descent_close (adj_of_mem_E (s := 8) (s' := 2) (dx := 0) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + 0) 2 (d - 1)).mpr (by rcases c_eval_2 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
  · by_cases hy_neg : y ≤ -1
    · set F0 : ℤ := 4 * x + (-3 * y + -2)
      set F1 : ℤ := 2 * x + (-6 * y + -2)
      set F2 : ℤ := -2 * x + (-6 * y + -1)
      set F3 : ℤ := -4 * x + (-3 * y + 1)
      have hmax : d = F0 ∨ d = F1 ∨ d = F2 ∨ d = F3 := by
        have hd_eq : d = imax (imax F0 F1) (imax F2 F3) := by
          change distF (x, y, 8) = _; unfold distF
          rw [A4_neg 8 hy_neg, A2_neg 8 hy_neg, Am2_neg 8 hy_neg, Am4_neg 8 hy_neg, h4n, h2n, hm2n, hm4n]
        rw [hd_eq]; exact imax4_eq
      rcases hmax with hk | hk | hk | hk
      ·
        refine ⟨(x + 0, y + 0, 5), adj_of_mem_E (s := 8) (s' := 5) (dx := 0) (dy := 0) (by decide) (by decide), ?_⟩
        exact descent_close (adj_of_mem_E (s := 8) (s' := 5) (dx := 0) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + 0) 5 (d - 1)).mpr (by rcases c_eval_5 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
      ·
        refine ⟨(x + 0, y + 0, 5), adj_of_mem_E (s := 8) (s' := 5) (dx := 0) (dy := 0) (by decide) (by decide), ?_⟩
        exact descent_close (adj_of_mem_E (s := 8) (s' := 5) (dx := 0) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + 0) 5 (d - 1)).mpr (by rcases c_eval_5 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
      ·
        refine ⟨(x + 0, y + 0, 3), adj_of_mem_E (s := 8) (s' := 3) (dx := 0) (dy := 0) (by decide) (by decide), ?_⟩
        exact descent_close (adj_of_mem_E (s := 8) (s' := 3) (dx := 0) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + 0) 3 (d - 1)).mpr (by rcases c_eval_3 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
      ·
        refine ⟨(x + 0, y + 0, 3), adj_of_mem_E (s := 8) (s' := 3) (dx := 0) (dy := 0) (by decide) (by decide), ?_⟩
        exact descent_close (adj_of_mem_E (s := 8) (s' := 3) (dx := 0) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + 0) 3 (d - 1)).mpr (by rcases c_eval_3 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
    · have hy0 : y = 0 := by omega
      set F0 : ℤ := 4 * x + -1
      set F1 : ℤ := 2 * x + 1
      set F2 : ℤ := -2 * x + 2
      set F3 : ℤ := -4 * x + 2
      have hmax : d = F0 ∨ d = F1 ∨ d = F2 ∨ d = F3 := by
        have ha4 : A4 0 8 = -1 := by decide
        have ha2 : A2 0 8 = 1 := by decide
        have ham2 : Am2 0 8 = 2 := by decide
        have ham4 : Am4 0 8 = 2 := by decide
        have hd_eq : d = imax (imax F0 F1) (imax F2 F3) := by
          change distF (x, y, 8) = _; rw [hy0]; unfold distF; dsimp only
          rw [ha4, ha2, ham2, ham4]
        rw [hd_eq]; exact imax4_eq
      rcases hmax with hk | hk | hk | hk
      ·
        refine ⟨(x + 0, y + 0, 13), adj_of_mem_E (s := 8) (s' := 13) (dx := 0) (dy := 0) (by decide) (by decide), ?_⟩
        exact descent_close (adj_of_mem_E (s := 8) (s' := 13) (dx := 0) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + 0) 13 (d - 1)).mpr (by rcases c_eval_13 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
      ·
        refine ⟨(x + 0, y + 0, 13), adj_of_mem_E (s := 8) (s' := 13) (dx := 0) (dy := 0) (by decide) (by decide), ?_⟩
        exact descent_close (adj_of_mem_E (s := 8) (s' := 13) (dx := 0) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + 0) 13 (d - 1)).mpr (by rcases c_eval_13 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
      ·
        refine ⟨(x + 0, y + 0, 2), adj_of_mem_E (s := 8) (s' := 2) (dx := 0) (dy := 0) (by decide) (by decide), ?_⟩
        exact descent_close (adj_of_mem_E (s := 8) (s' := 2) (dx := 0) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + 0) 2 (d - 1)).mpr (by rcases c_eval_2 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
      ·
        refine ⟨(x + 0, y + 0, 2), adj_of_mem_E (s := 8) (s' := 2) (dx := 0) (dy := 0) (by decide) (by decide), ?_⟩
        exact descent_close (adj_of_mem_E (s := 8) (s' := 2) (dx := 0) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + 0) 2 (d - 1)).mpr (by rcases c_eval_2 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))

private lemma descent_9 (x y : ℤ) (hpos : 0 < distF (x, y, 9)) :
    ∃ u : ℤ × ℤ × Fin 24, G.Adj (x, y, 9) u ∧ distF u + 1 = distF (x, y, 9) := by
  set d : ℤ := distF (x, y, 9)
  have hle8 := (distF_le_iff x y 9 d).mp (le_refl _)
  rcases c_eval_9 with ⟨hm4n, hm4p, hm2n, hm2p, h2n, h2p, h4n, h4p⟩
  simp only [hm4n, hm4p, hm2n, hm2p, h2n, h2p, h4n, h4p] at hle8
  by_cases hy_pos : 1 ≤ y
  · set F0 : ℤ := 4 * x + (3 * y + -2)
    set F1 : ℤ := 2 * x + (6 * y + -2)
    set F2 : ℤ := -2 * x + (6 * y + -3)
    set F3 : ℤ := -4 * x + (3 * y + -1)
    have hmax : d = F0 ∨ d = F1 ∨ d = F2 ∨ d = F3 := by
      have hd_eq : d = imax (imax F0 F1) (imax F2 F3) := by
        change distF (x, y, 9) = _; unfold distF
        rw [A4_pos 9 hy_pos, A2_pos 9 hy_pos, Am2_pos 9 hy_pos, Am4_pos 9 hy_pos, h4p, h2p, hm2p, hm4p]
      rw [hd_eq]; exact imax4_eq
    rcases hmax with hk | hk | hk | hk
    ·
      refine ⟨(x + 0, y + 0, 10), adj_of_mem_E (s := 9) (s' := 10) (dx := 0) (dy := 0) (by decide) (by decide), ?_⟩
      exact descent_close (adj_of_mem_E (s := 9) (s' := 10) (dx := 0) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + 0) 10 (d - 1)).mpr (by rcases c_eval_10 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
    ·
      refine ⟨(x + 0, y + 0, 10), adj_of_mem_E (s := 9) (s' := 10) (dx := 0) (dy := 0) (by decide) (by decide), ?_⟩
      exact descent_close (adj_of_mem_E (s := 9) (s' := 10) (dx := 0) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + 0) 10 (d - 1)).mpr (by rcases c_eval_10 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
    ·
      refine ⟨(x + 1, y + 0, 0), adj_of_mem_E (s := 9) (s' := 0) (dx := 1) (dy := 0) (by decide) (by decide), ?_⟩
      exact descent_close (adj_of_mem_E (s := 9) (s' := 0) (dx := 1) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + 1) (y + 0) 0 (d - 1)).mpr (by rcases c_eval_0 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
    ·
      refine ⟨(x + 1, y + 0, 0), adj_of_mem_E (s := 9) (s' := 0) (dx := 1) (dy := 0) (by decide) (by decide), ?_⟩
      exact descent_close (adj_of_mem_E (s := 9) (s' := 0) (dx := 1) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + 1) (y + 0) 0 (d - 1)).mpr (by rcases c_eval_0 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
  · by_cases hy_neg : y ≤ -1
    · set F0 : ℤ := 4 * x + (-3 * y + 1)
      set F1 : ℤ := 2 * x + (-6 * y + 3)
      set F2 : ℤ := -2 * x + (-6 * y + 2)
      set F3 : ℤ := -4 * x + (-3 * y + 2)
      have hmax : d = F0 ∨ d = F1 ∨ d = F2 ∨ d = F3 := by
        have hd_eq : d = imax (imax F0 F1) (imax F2 F3) := by
          change distF (x, y, 9) = _; unfold distF
          rw [A4_neg 9 hy_neg, A2_neg 9 hy_neg, Am2_neg 9 hy_neg, Am4_neg 9 hy_neg, h4n, h2n, hm2n, hm4n]
        rw [hd_eq]; exact imax4_eq
      rcases hmax with hk | hk | hk | hk
      ·
        refine ⟨(x + 0, y + 0, 16), adj_of_mem_E (s := 9) (s' := 16) (dx := 0) (dy := 0) (by decide) (by decide), ?_⟩
        exact descent_close (adj_of_mem_E (s := 9) (s' := 16) (dx := 0) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + 0) 16 (d - 1)).mpr (by rcases c_eval_16 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
      ·
        refine ⟨(x + 0, y + 0, 16), adj_of_mem_E (s := 9) (s' := 16) (dx := 0) (dy := 0) (by decide) (by decide), ?_⟩
        exact descent_close (adj_of_mem_E (s := 9) (s' := 16) (dx := 0) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + 0) 16 (d - 1)).mpr (by rcases c_eval_16 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
      ·
        refine ⟨(x + 1, y + 0, 11), adj_of_mem_E (s := 9) (s' := 11) (dx := 1) (dy := 0) (by decide) (by decide), ?_⟩
        exact descent_close (adj_of_mem_E (s := 9) (s' := 11) (dx := 1) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + 1) (y + 0) 11 (d - 1)).mpr (by rcases c_eval_11 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
      ·
        refine ⟨(x + 1, y + 0, 11), adj_of_mem_E (s := 9) (s' := 11) (dx := 1) (dy := 0) (by decide) (by decide), ?_⟩
        exact descent_close (adj_of_mem_E (s := 9) (s' := 11) (dx := 1) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + 1) (y + 0) 11 (d - 1)).mpr (by rcases c_eval_11 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
    · have hy0 : y = 0 := by omega
      set F0 : ℤ := 4 * x + 1
      set F1 : ℤ := 2 * x + 3
      set F2 : ℤ := -2 * x + 2
      set F3 : ℤ := -4 * x + 2
      have hmax : d = F0 ∨ d = F1 ∨ d = F2 ∨ d = F3 := by
        have ha4 : A4 0 9 = 1 := by decide
        have ha2 : A2 0 9 = 3 := by decide
        have ham2 : Am2 0 9 = 2 := by decide
        have ham4 : Am4 0 9 = 2 := by decide
        have hd_eq : d = imax (imax F0 F1) (imax F2 F3) := by
          change distF (x, y, 9) = _; rw [hy0]; unfold distF; dsimp only
          rw [ha4, ha2, ham2, ham4]
        rw [hd_eq]; exact imax4_eq
      rcases hmax with hk | hk | hk | hk
      ·
        refine ⟨(x + 0, y + 0, 16), adj_of_mem_E (s := 9) (s' := 16) (dx := 0) (dy := 0) (by decide) (by decide), ?_⟩
        exact descent_close (adj_of_mem_E (s := 9) (s' := 16) (dx := 0) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + 0) 16 (d - 1)).mpr (by rcases c_eval_16 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
      ·
        refine ⟨(x + 0, y + 0, 16), adj_of_mem_E (s := 9) (s' := 16) (dx := 0) (dy := 0) (by decide) (by decide), ?_⟩
        exact descent_close (adj_of_mem_E (s := 9) (s' := 16) (dx := 0) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + 0) 16 (d - 1)).mpr (by rcases c_eval_16 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
      · exfalso; omega
      ·
        refine ⟨(x + 1, y + 0, 11), adj_of_mem_E (s := 9) (s' := 11) (dx := 1) (dy := 0) (by decide) (by decide), ?_⟩
        exact descent_close (adj_of_mem_E (s := 9) (s' := 11) (dx := 1) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + 1) (y + 0) 11 (d - 1)).mpr (by rcases c_eval_11 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))

private lemma descent_10 (x y : ℤ) (hpos : 0 < distF (x, y, 10)) :
    ∃ u : ℤ × ℤ × Fin 24, G.Adj (x, y, 10) u ∧ distF u + 1 = distF (x, y, 10) := by
  set d : ℤ := distF (x, y, 10)
  have hle8 := (distF_le_iff x y 10 d).mp (le_refl _)
  rcases c_eval_10 with ⟨hm4n, hm4p, hm2n, hm2p, h2n, h2p, h4n, h4p⟩
  simp only [hm4n, hm4p, hm2n, hm2p, h2n, h2p, h4n, h4p] at hle8
  by_cases hy_pos : 1 ≤ y
  · set F0 : ℤ := 4 * x + (3 * y + -3)
    set F1 : ℤ := 2 * x + (6 * y + -3)
    set F2 : ℤ := -2 * x + (6 * y + -3)
    set F3 : ℤ := -4 * x + (3 * y + 0)
    have hmax : d = F0 ∨ d = F1 ∨ d = F2 ∨ d = F3 := by
      have hd_eq : d = imax (imax F0 F1) (imax F2 F3) := by
        change distF (x, y, 10) = _; unfold distF
        rw [A4_pos 10 hy_pos, A2_pos 10 hy_pos, Am2_pos 10 hy_pos, Am4_pos 10 hy_pos, h4p, h2p, hm2p, hm4p]
      rw [hd_eq]; exact imax4_eq
    rcases hmax with hk | hk | hk | hk
    ·
      refine ⟨(x + 0, y + 0, 12), adj_of_mem_E (s := 10) (s' := 12) (dx := 0) (dy := 0) (by decide) (by decide), ?_⟩
      exact descent_close (adj_of_mem_E (s := 10) (s' := 12) (dx := 0) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + 0) 12 (d - 1)).mpr (by rcases c_eval_12 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
    ·
      by_cases ht_0 : F0 = d
      ·
        refine ⟨(x + 0, y + 0, 12), adj_of_mem_E (s := 10) (s' := 12) (dx := 0) (dy := 0) (by decide) (by decide), ?_⟩
        exact descent_close (adj_of_mem_E (s := 10) (s' := 12) (dx := 0) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + 0) 12 (d - 1)).mpr (by rcases c_eval_12 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
      ·
        refine ⟨(x + 0, y + -1, 3), adj_of_mem_E (s := 10) (s' := 3) (dx := 0) (dy := -1) (by decide) (by decide), ?_⟩
        exact descent_close (adj_of_mem_E (s := 10) (s' := 3) (dx := 0) (dy := -1) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + -1) 3 (d - 1)).mpr (by rcases c_eval_3 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
    ·
      refine ⟨(x + 0, y + -1, 3), adj_of_mem_E (s := 10) (s' := 3) (dx := 0) (dy := -1) (by decide) (by decide), ?_⟩
      exact descent_close (adj_of_mem_E (s := 10) (s' := 3) (dx := 0) (dy := -1) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + -1) 3 (d - 1)).mpr (by rcases c_eval_3 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
    ·
      refine ⟨(x + 0, y + -1, 3), adj_of_mem_E (s := 10) (s' := 3) (dx := 0) (dy := -1) (by decide) (by decide), ?_⟩
      exact descent_close (adj_of_mem_E (s := 10) (s' := 3) (dx := 0) (dy := -1) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + -1) 3 (d - 1)).mpr (by rcases c_eval_3 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
  · by_cases hy_neg : y ≤ -1
    · set F0 : ℤ := 4 * x + (-3 * y + 0)
      set F1 : ℤ := 2 * x + (-6 * y + 3)
      set F2 : ℤ := -2 * x + (-6 * y + 3)
      set F3 : ℤ := -4 * x + (-3 * y + 3)
      have hmax : d = F0 ∨ d = F1 ∨ d = F2 ∨ d = F3 := by
        have hd_eq : d = imax (imax F0 F1) (imax F2 F3) := by
          change distF (x, y, 10) = _; unfold distF
          rw [A4_neg 10 hy_neg, A2_neg 10 hy_neg, Am2_neg 10 hy_neg, Am4_neg 10 hy_neg, h4n, h2n, hm2n, hm4n]
        rw [hd_eq]; exact imax4_eq
      rcases hmax with hk | hk | hk | hk
      ·
        refine ⟨(x + 0, y + 0, 18), adj_of_mem_E (s := 10) (s' := 18) (dx := 0) (dy := 0) (by decide) (by decide), ?_⟩
        exact descent_close (adj_of_mem_E (s := 10) (s' := 18) (dx := 0) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + 0) 18 (d - 1)).mpr (by rcases c_eval_18 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
      ·
        by_cases ht_0 : F0 = d
        ·
          refine ⟨(x + 0, y + 0, 18), adj_of_mem_E (s := 10) (s' := 18) (dx := 0) (dy := 0) (by decide) (by decide), ?_⟩
          exact descent_close (adj_of_mem_E (s := 10) (s' := 18) (dx := 0) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + 0) 18 (d - 1)).mpr (by rcases c_eval_18 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
        ·
          refine ⟨(x + 0, y + 0, 16), adj_of_mem_E (s := 10) (s' := 16) (dx := 0) (dy := 0) (by decide) (by decide), ?_⟩
          exact descent_close (adj_of_mem_E (s := 10) (s' := 16) (dx := 0) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + 0) 16 (d - 1)).mpr (by rcases c_eval_16 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
      ·
        refine ⟨(x + 0, y + 0, 16), adj_of_mem_E (s := 10) (s' := 16) (dx := 0) (dy := 0) (by decide) (by decide), ?_⟩
        exact descent_close (adj_of_mem_E (s := 10) (s' := 16) (dx := 0) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + 0) 16 (d - 1)).mpr (by rcases c_eval_16 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
      ·
        refine ⟨(x + 0, y + 0, 9), adj_of_mem_E (s := 10) (s' := 9) (dx := 0) (dy := 0) (by decide) (by decide), ?_⟩
        exact descent_close (adj_of_mem_E (s := 10) (s' := 9) (dx := 0) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + 0) 9 (d - 1)).mpr (by rcases c_eval_9 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
    · have hy0 : y = 0 := by omega
      set F0 : ℤ := 4 * x + 0
      set F1 : ℤ := 2 * x + 3
      set F2 : ℤ := -2 * x + 3
      set F3 : ℤ := -4 * x + 3
      have hmax : d = F0 ∨ d = F1 ∨ d = F2 ∨ d = F3 := by
        have ha4 : A4 0 10 = 0 := by decide
        have ha2 : A2 0 10 = 3 := by decide
        have ham2 : Am2 0 10 = 3 := by decide
        have ham4 : Am4 0 10 = 3 := by decide
        have hd_eq : d = imax (imax F0 F1) (imax F2 F3) := by
          change distF (x, y, 10) = _; rw [hy0]; unfold distF; dsimp only
          rw [ha4, ha2, ham2, ham4]
        rw [hd_eq]; exact imax4_eq
      rcases hmax with hk | hk | hk | hk
      ·
        refine ⟨(x + 0, y + 0, 18), adj_of_mem_E (s := 10) (s' := 18) (dx := 0) (dy := 0) (by decide) (by decide), ?_⟩
        exact descent_close (adj_of_mem_E (s := 10) (s' := 18) (dx := 0) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + 0) 18 (d - 1)).mpr (by rcases c_eval_18 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
      ·
        refine ⟨(x + 0, y + 0, 16), adj_of_mem_E (s := 10) (s' := 16) (dx := 0) (dy := 0) (by decide) (by decide), ?_⟩
        exact descent_close (adj_of_mem_E (s := 10) (s' := 16) (dx := 0) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + 0) 16 (d - 1)).mpr (by rcases c_eval_16 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
      ·
        refine ⟨(x + 0, y + 0, 16), adj_of_mem_E (s := 10) (s' := 16) (dx := 0) (dy := 0) (by decide) (by decide), ?_⟩
        exact descent_close (adj_of_mem_E (s := 10) (s' := 16) (dx := 0) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + 0) 16 (d - 1)).mpr (by rcases c_eval_16 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
      ·
        refine ⟨(x + 0, y + 0, 16), adj_of_mem_E (s := 10) (s' := 16) (dx := 0) (dy := 0) (by decide) (by decide), ?_⟩
        exact descent_close (adj_of_mem_E (s := 10) (s' := 16) (dx := 0) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + 0) 16 (d - 1)).mpr (by rcases c_eval_16 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))

private lemma descent_11 (x y : ℤ) (hpos : 0 < distF (x, y, 11)) :
    ∃ u : ℤ × ℤ × Fin 24, G.Adj (x, y, 11) u ∧ distF u + 1 = distF (x, y, 11) := by
  set d : ℤ := distF (x, y, 11)
  have hle8 := (distF_le_iff x y 11 d).mp (le_refl _)
  rcases c_eval_11 with ⟨hm4n, hm4p, hm2n, hm2p, h2n, h2p, h4n, h4p⟩
  simp only [hm4n, hm4p, hm2n, hm2p, h2n, h2p, h4n, h4p] at hle8
  by_cases hy_pos : 1 ≤ y
  · set F0 : ℤ := 4 * x + (3 * y + -5)
    set F1 : ℤ := 2 * x + (6 * y + -3)
    set F2 : ℤ := -2 * x + (6 * y + -1)
    set F3 : ℤ := -4 * x + (3 * y + 2)
    have hmax : d = F0 ∨ d = F1 ∨ d = F2 ∨ d = F3 := by
      have hd_eq : d = imax (imax F0 F1) (imax F2 F3) := by
        change distF (x, y, 11) = _; unfold distF
        rw [A4_pos 11 hy_pos, A2_pos 11 hy_pos, Am2_pos 11 hy_pos, Am4_pos 11 hy_pos, h4p, h2p, hm2p, hm4p]
      rw [hd_eq]; exact imax4_eq
    rcases hmax with hk | hk | hk | hk
    ·
      refine ⟨(x + -1, y + 0, 9), adj_of_mem_E (s := 11) (s' := 9) (dx := -1) (dy := 0) (by decide) (by decide), ?_⟩
      exact descent_close (adj_of_mem_E (s := 11) (s' := 9) (dx := -1) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + -1) (y + 0) 9 (d - 1)).mpr (by rcases c_eval_9 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
    ·
      refine ⟨(x + -1, y + 0, 9), adj_of_mem_E (s := 11) (s' := 9) (dx := -1) (dy := 0) (by decide) (by decide), ?_⟩
      exact descent_close (adj_of_mem_E (s := 11) (s' := 9) (dx := -1) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + -1) (y + 0) 9 (d - 1)).mpr (by rcases c_eval_9 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
    ·
      refine ⟨(x + 0, y + 0, 4), adj_of_mem_E (s := 11) (s' := 4) (dx := 0) (dy := 0) (by decide) (by decide), ?_⟩
      exact descent_close (adj_of_mem_E (s := 11) (s' := 4) (dx := 0) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + 0) 4 (d - 1)).mpr (by rcases c_eval_4 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
    ·
      refine ⟨(x + 0, y + 0, 4), adj_of_mem_E (s := 11) (s' := 4) (dx := 0) (dy := 0) (by decide) (by decide), ?_⟩
      exact descent_close (adj_of_mem_E (s := 11) (s' := 4) (dx := 0) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + 0) 4 (d - 1)).mpr (by rcases c_eval_4 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
  · by_cases hy_neg : y ≤ -1
    · set F0 : ℤ := 4 * x + (-3 * y + -2)
      set F1 : ℤ := 2 * x + (-6 * y + 1)
      set F2 : ℤ := -2 * x + (-6 * y + 3)
      set F3 : ℤ := -4 * x + (-3 * y + 5)
      have hmax : d = F0 ∨ d = F1 ∨ d = F2 ∨ d = F3 := by
        have hd_eq : d = imax (imax F0 F1) (imax F2 F3) := by
          change distF (x, y, 11) = _; unfold distF
          rw [A4_neg 11 hy_neg, A2_neg 11 hy_neg, Am2_neg 11 hy_neg, Am4_neg 11 hy_neg, h4n, h2n, hm2n, hm4n]
        rw [hd_eq]; exact imax4_eq
      rcases hmax with hk | hk | hk | hk
      ·
        refine ⟨(x + 0, y + 0, 17), adj_of_mem_E (s := 11) (s' := 17) (dx := 0) (dy := 0) (by decide) (by decide), ?_⟩
        exact descent_close (adj_of_mem_E (s := 11) (s' := 17) (dx := 0) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + 0) 17 (d - 1)).mpr (by rcases c_eval_17 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
      ·
        refine ⟨(x + 0, y + 0, 17), adj_of_mem_E (s := 11) (s' := 17) (dx := 0) (dy := 0) (by decide) (by decide), ?_⟩
        exact descent_close (adj_of_mem_E (s := 11) (s' := 17) (dx := 0) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + 0) 17 (d - 1)).mpr (by rcases c_eval_17 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
      ·
        refine ⟨(x + 0, y + 0, 23), adj_of_mem_E (s := 11) (s' := 23) (dx := 0) (dy := 0) (by decide) (by decide), ?_⟩
        exact descent_close (adj_of_mem_E (s := 11) (s' := 23) (dx := 0) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + 0) 23 (d - 1)).mpr (by rcases c_eval_23 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
      ·
        refine ⟨(x + 0, y + 0, 23), adj_of_mem_E (s := 11) (s' := 23) (dx := 0) (dy := 0) (by decide) (by decide), ?_⟩
        exact descent_close (adj_of_mem_E (s := 11) (s' := 23) (dx := 0) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + 0) 23 (d - 1)).mpr (by rcases c_eval_23 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
    · have hy0 : y = 0 := by omega
      set F0 : ℤ := 4 * x + -2
      set F1 : ℤ := 2 * x + 1
      set F2 : ℤ := -2 * x + 3
      set F3 : ℤ := -4 * x + 5
      have hmax : d = F0 ∨ d = F1 ∨ d = F2 ∨ d = F3 := by
        have ha4 : A4 0 11 = -2 := by decide
        have ha2 : A2 0 11 = 1 := by decide
        have ham2 : Am2 0 11 = 3 := by decide
        have ham4 : Am4 0 11 = 5 := by decide
        have hd_eq : d = imax (imax F0 F1) (imax F2 F3) := by
          change distF (x, y, 11) = _; rw [hy0]; unfold distF; dsimp only
          rw [ha4, ha2, ham2, ham4]
        rw [hd_eq]; exact imax4_eq
      rcases hmax with hk | hk | hk | hk
      ·
        refine ⟨(x + -1, y + 0, 9), adj_of_mem_E (s := 11) (s' := 9) (dx := -1) (dy := 0) (by decide) (by decide), ?_⟩
        exact descent_close (adj_of_mem_E (s := 11) (s' := 9) (dx := -1) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + -1) (y + 0) 9 (d - 1)).mpr (by rcases c_eval_9 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
      ·
        refine ⟨(x + 0, y + 0, 17), adj_of_mem_E (s := 11) (s' := 17) (dx := 0) (dy := 0) (by decide) (by decide), ?_⟩
        exact descent_close (adj_of_mem_E (s := 11) (s' := 17) (dx := 0) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + 0) 17 (d - 1)).mpr (by rcases c_eval_17 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
      · exfalso; omega
      ·
        refine ⟨(x + 0, y + 0, 18), adj_of_mem_E (s := 11) (s' := 18) (dx := 0) (dy := 0) (by decide) (by decide), ?_⟩
        exact descent_close (adj_of_mem_E (s := 11) (s' := 18) (dx := 0) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + 0) 18 (d - 1)).mpr (by rcases c_eval_18 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))

private lemma descent_12 (x y : ℤ) (hpos : 0 < distF (x, y, 12)) :
    ∃ u : ℤ × ℤ × Fin 24, G.Adj (x, y, 12) u ∧ distF u + 1 = distF (x, y, 12) := by
  set d : ℤ := distF (x, y, 12)
  have hle8 := (distF_le_iff x y 12 d).mp (le_refl _)
  rcases c_eval_12 with ⟨hm4n, hm4p, hm2n, hm2p, h2n, h2p, h4n, h4p⟩
  simp only [hm4n, hm4p, hm2n, hm2p, h2n, h2p, h4n, h4p] at hle8
  by_cases hy_pos : 1 ≤ y
  · set F0 : ℤ := 4 * x + (3 * y + -4)
    set F1 : ℤ := 2 * x + (6 * y + -4)
    set F2 : ℤ := -2 * x + (6 * y + -3)
    set F3 : ℤ := -4 * x + (3 * y + 0)
    have hmax : d = F0 ∨ d = F1 ∨ d = F2 ∨ d = F3 := by
      have hd_eq : d = imax (imax F0 F1) (imax F2 F3) := by
        change distF (x, y, 12) = _; unfold distF
        rw [A4_pos 12 hy_pos, A2_pos 12 hy_pos, Am2_pos 12 hy_pos, Am4_pos 12 hy_pos, h4p, h2p, hm2p, hm4p]
      rw [hd_eq]; exact imax4_eq
    rcases hmax with hk | hk | hk | hk
    ·
      refine ⟨(x + 0, y + -1, 5), adj_of_mem_E (s := 12) (s' := 5) (dx := 0) (dy := -1) (by decide) (by decide), ?_⟩
      exact descent_close (adj_of_mem_E (s := 12) (s' := 5) (dx := 0) (dy := -1) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + -1) 5 (d - 1)).mpr (by rcases c_eval_5 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
    ·
      refine ⟨(x + 0, y + -1, 5), adj_of_mem_E (s := 12) (s' := 5) (dx := 0) (dy := -1) (by decide) (by decide), ?_⟩
      exact descent_close (adj_of_mem_E (s := 12) (s' := 5) (dx := 0) (dy := -1) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + -1) 5 (d - 1)).mpr (by rcases c_eval_5 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
    ·
      refine ⟨(x + 0, y + -1, 3), adj_of_mem_E (s := 12) (s' := 3) (dx := 0) (dy := -1) (by decide) (by decide), ?_⟩
      exact descent_close (adj_of_mem_E (s := 12) (s' := 3) (dx := 0) (dy := -1) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + -1) 3 (d - 1)).mpr (by rcases c_eval_3 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
    ·
      refine ⟨(x + 0, y + -1, 3), adj_of_mem_E (s := 12) (s' := 3) (dx := 0) (dy := -1) (by decide) (by decide), ?_⟩
      exact descent_close (adj_of_mem_E (s := 12) (s' := 3) (dx := 0) (dy := -1) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + -1) 3 (d - 1)).mpr (by rcases c_eval_3 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
  · by_cases hy_neg : y ≤ -1
    · set F0 : ℤ := 4 * x + (-3 * y + 0)
      set F1 : ℤ := 2 * x + (-6 * y + 3)
      set F2 : ℤ := -2 * x + (-6 * y + 4)
      set F3 : ℤ := -4 * x + (-3 * y + 4)
      have hmax : d = F0 ∨ d = F1 ∨ d = F2 ∨ d = F3 := by
        have hd_eq : d = imax (imax F0 F1) (imax F2 F3) := by
          change distF (x, y, 12) = _; unfold distF
          rw [A4_neg 12 hy_neg, A2_neg 12 hy_neg, Am2_neg 12 hy_neg, Am4_neg 12 hy_neg, h4n, h2n, hm2n, hm4n]
        rw [hd_eq]; exact imax4_eq
      rcases hmax with hk | hk | hk | hk
      ·
        refine ⟨(x + 0, y + 0, 4), adj_of_mem_E (s := 12) (s' := 4) (dx := 0) (dy := 0) (by decide) (by decide), ?_⟩
        exact descent_close (adj_of_mem_E (s := 12) (s' := 4) (dx := 0) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + 0) 4 (d - 1)).mpr (by rcases c_eval_4 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
      ·
        refine ⟨(x + 0, y + 0, 4), adj_of_mem_E (s := 12) (s' := 4) (dx := 0) (dy := 0) (by decide) (by decide), ?_⟩
        exact descent_close (adj_of_mem_E (s := 12) (s' := 4) (dx := 0) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + 0) 4 (d - 1)).mpr (by rcases c_eval_4 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
      ·
        refine ⟨(x + 0, y + 0, 10), adj_of_mem_E (s := 12) (s' := 10) (dx := 0) (dy := 0) (by decide) (by decide), ?_⟩
        exact descent_close (adj_of_mem_E (s := 12) (s' := 10) (dx := 0) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + 0) 10 (d - 1)).mpr (by rcases c_eval_10 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
      ·
        refine ⟨(x + 0, y + 0, 10), adj_of_mem_E (s := 12) (s' := 10) (dx := 0) (dy := 0) (by decide) (by decide), ?_⟩
        exact descent_close (adj_of_mem_E (s := 12) (s' := 10) (dx := 0) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + 0) 10 (d - 1)).mpr (by rcases c_eval_10 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
    · have hy0 : y = 0 := by omega
      set F0 : ℤ := 4 * x + 0
      set F1 : ℤ := 2 * x + 3
      set F2 : ℤ := -2 * x + 4
      set F3 : ℤ := -4 * x + 4
      have hmax : d = F0 ∨ d = F1 ∨ d = F2 ∨ d = F3 := by
        have ha4 : A4 0 12 = 0 := by decide
        have ha2 : A2 0 12 = 3 := by decide
        have ham2 : Am2 0 12 = 4 := by decide
        have ham4 : Am4 0 12 = 4 := by decide
        have hd_eq : d = imax (imax F0 F1) (imax F2 F3) := by
          change distF (x, y, 12) = _; rw [hy0]; unfold distF; dsimp only
          rw [ha4, ha2, ham2, ham4]
        rw [hd_eq]; exact imax4_eq
      rcases hmax with hk | hk | hk | hk
      ·
        refine ⟨(x + 0, y + 0, 4), adj_of_mem_E (s := 12) (s' := 4) (dx := 0) (dy := 0) (by decide) (by decide), ?_⟩
        exact descent_close (adj_of_mem_E (s := 12) (s' := 4) (dx := 0) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + 0) 4 (d - 1)).mpr (by rcases c_eval_4 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
      ·
        refine ⟨(x + 0, y + 0, 4), adj_of_mem_E (s := 12) (s' := 4) (dx := 0) (dy := 0) (by decide) (by decide), ?_⟩
        exact descent_close (adj_of_mem_E (s := 12) (s' := 4) (dx := 0) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + 0) 4 (d - 1)).mpr (by rcases c_eval_4 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
      ·
        refine ⟨(x + 0, y + 0, 10), adj_of_mem_E (s := 12) (s' := 10) (dx := 0) (dy := 0) (by decide) (by decide), ?_⟩
        exact descent_close (adj_of_mem_E (s := 12) (s' := 10) (dx := 0) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + 0) 10 (d - 1)).mpr (by rcases c_eval_10 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
      ·
        refine ⟨(x + 0, y + 0, 10), adj_of_mem_E (s := 12) (s' := 10) (dx := 0) (dy := 0) (by decide) (by decide), ?_⟩
        exact descent_close (adj_of_mem_E (s := 12) (s' := 10) (dx := 0) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + 0) 10 (d - 1)).mpr (by rcases c_eval_10 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))

private lemma descent_13 (x y : ℤ) (hpos : 0 < distF (x, y, 13)) :
    ∃ u : ℤ × ℤ × Fin 24, G.Adj (x, y, 13) u ∧ distF u + 1 = distF (x, y, 13) := by
  set d : ℤ := distF (x, y, 13)
  have hle8 := (distF_le_iff x y 13 d).mp (le_refl _)
  rcases c_eval_13 with ⟨hm4n, hm4p, hm2n, hm2p, h2n, h2p, h4n, h4p⟩
  simp only [hm4n, hm4p, hm2n, hm2p, h2n, h2p, h4n, h4p] at hle8
  by_cases hy_pos : 1 ≤ y
  · set F0 : ℤ := 4 * x + (3 * y + -2)
    set F1 : ℤ := 2 * x + (6 * y + 0)
    set F2 : ℤ := -2 * x + (6 * y + 2)
    set F3 : ℤ := -4 * x + (3 * y + 2)
    have hmax : d = F0 ∨ d = F1 ∨ d = F2 ∨ d = F3 := by
      have hd_eq : d = imax (imax F0 F1) (imax F2 F3) := by
        change distF (x, y, 13) = _; unfold distF
        rw [A4_pos 13 hy_pos, A2_pos 13 hy_pos, Am2_pos 13 hy_pos, Am4_pos 13 hy_pos, h4p, h2p, hm2p, hm4p]
      rw [hd_eq]; exact imax4_eq
    rcases hmax with hk | hk | hk | hk
    ·
      refine ⟨(x + 0, y + 0, 6), adj_of_mem_E (s := 13) (s' := 6) (dx := 0) (dy := 0) (by decide) (by decide), ?_⟩
      exact descent_close (adj_of_mem_E (s := 13) (s' := 6) (dx := 0) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + 0) 6 (d - 1)).mpr (by rcases c_eval_6 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
    ·
      refine ⟨(x + 0, y + 0, 6), adj_of_mem_E (s := 13) (s' := 6) (dx := 0) (dy := 0) (by decide) (by decide), ?_⟩
      exact descent_close (adj_of_mem_E (s := 13) (s' := 6) (dx := 0) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + 0) 6 (d - 1)).mpr (by rcases c_eval_6 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
    ·
      refine ⟨(x + 0, y + 0, 15), adj_of_mem_E (s := 13) (s' := 15) (dx := 0) (dy := 0) (by decide) (by decide), ?_⟩
      exact descent_close (adj_of_mem_E (s := 13) (s' := 15) (dx := 0) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + 0) 15 (d - 1)).mpr (by rcases c_eval_15 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
    ·
      refine ⟨(x + 0, y + 0, 15), adj_of_mem_E (s := 13) (s' := 15) (dx := 0) (dy := 0) (by decide) (by decide), ?_⟩
      exact descent_close (adj_of_mem_E (s := 13) (s' := 15) (dx := 0) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + 0) 15 (d - 1)).mpr (by rcases c_eval_15 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
  · by_cases hy_neg : y ≤ -1
    · set F0 : ℤ := 4 * x + (-3 * y + -2)
      set F1 : ℤ := 2 * x + (-6 * y + -2)
      set F2 : ℤ := -2 * x + (-6 * y + 0)
      set F3 : ℤ := -4 * x + (-3 * y + 2)
      have hmax : d = F0 ∨ d = F1 ∨ d = F2 ∨ d = F3 := by
        have hd_eq : d = imax (imax F0 F1) (imax F2 F3) := by
          change distF (x, y, 13) = _; unfold distF
          rw [A4_neg 13 hy_neg, A2_neg 13 hy_neg, Am2_neg 13 hy_neg, Am4_neg 13 hy_neg, h4n, h2n, hm2n, hm4n]
        rw [hd_eq]; exact imax4_eq
      rcases hmax with hk | hk | hk | hk
      ·
        refine ⟨(x + 0, y + 0, 5), adj_of_mem_E (s := 13) (s' := 5) (dx := 0) (dy := 0) (by decide) (by decide), ?_⟩
        exact descent_close (adj_of_mem_E (s := 13) (s' := 5) (dx := 0) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + 0) 5 (d - 1)).mpr (by rcases c_eval_5 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
      ·
        refine ⟨(x + 0, y + 0, 5), adj_of_mem_E (s := 13) (s' := 5) (dx := 0) (dy := 0) (by decide) (by decide), ?_⟩
        exact descent_close (adj_of_mem_E (s := 13) (s' := 5) (dx := 0) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + 0) 5 (d - 1)).mpr (by rcases c_eval_5 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
      ·
        refine ⟨(x + 0, y + 0, 8), adj_of_mem_E (s := 13) (s' := 8) (dx := 0) (dy := 0) (by decide) (by decide), ?_⟩
        exact descent_close (adj_of_mem_E (s := 13) (s' := 8) (dx := 0) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + 0) 8 (d - 1)).mpr (by rcases c_eval_8 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
      ·
        refine ⟨(x + 0, y + 0, 8), adj_of_mem_E (s := 13) (s' := 8) (dx := 0) (dy := 0) (by decide) (by decide), ?_⟩
        exact descent_close (adj_of_mem_E (s := 13) (s' := 8) (dx := 0) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + 0) 8 (d - 1)).mpr (by rcases c_eval_8 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
    · have hy0 : y = 0 := by omega
      set F0 : ℤ := 4 * x + -2
      set F1 : ℤ := 2 * x + 0
      set F2 : ℤ := -2 * x + 2
      set F3 : ℤ := -4 * x + 2
      have hmax : d = F0 ∨ d = F1 ∨ d = F2 ∨ d = F3 := by
        have ha4 : A4 0 13 = -2 := by decide
        have ha2 : A2 0 13 = 0 := by decide
        have ham2 : Am2 0 13 = 2 := by decide
        have ham4 : Am4 0 13 = 2 := by decide
        have hd_eq : d = imax (imax F0 F1) (imax F2 F3) := by
          change distF (x, y, 13) = _; rw [hy0]; unfold distF; dsimp only
          rw [ha4, ha2, ham2, ham4]
        rw [hd_eq]; exact imax4_eq
      rcases hmax with hk | hk | hk | hk
      ·
        refine ⟨(x + 0, y + 0, 6), adj_of_mem_E (s := 13) (s' := 6) (dx := 0) (dy := 0) (by decide) (by decide), ?_⟩
        exact descent_close (adj_of_mem_E (s := 13) (s' := 6) (dx := 0) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + 0) 6 (d - 1)).mpr (by rcases c_eval_6 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
      ·
        refine ⟨(x + 0, y + 0, 6), adj_of_mem_E (s := 13) (s' := 6) (dx := 0) (dy := 0) (by decide) (by decide), ?_⟩
        exact descent_close (adj_of_mem_E (s := 13) (s' := 6) (dx := 0) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + 0) 6 (d - 1)).mpr (by rcases c_eval_6 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
      ·
        refine ⟨(x + 0, y + 0, 15), adj_of_mem_E (s := 13) (s' := 15) (dx := 0) (dy := 0) (by decide) (by decide), ?_⟩
        exact descent_close (adj_of_mem_E (s := 13) (s' := 15) (dx := 0) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + 0) 15 (d - 1)).mpr (by rcases c_eval_15 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
      ·
        refine ⟨(x + 0, y + 0, 15), adj_of_mem_E (s := 13) (s' := 15) (dx := 0) (dy := 0) (by decide) (by decide), ?_⟩
        exact descent_close (adj_of_mem_E (s := 13) (s' := 15) (dx := 0) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + 0) 15 (d - 1)).mpr (by rcases c_eval_15 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))

private lemma descent_14 (x y : ℤ) (hpos : 0 < distF (x, y, 14)) :
    ∃ u : ℤ × ℤ × Fin 24, G.Adj (x, y, 14) u ∧ distF u + 1 = distF (x, y, 14) := by
  set d : ℤ := distF (x, y, 14)
  have hle8 := (distF_le_iff x y 14 d).mp (le_refl _)
  rcases c_eval_14 with ⟨hm4n, hm4p, hm2n, hm2p, h2n, h2p, h4n, h4p⟩
  simp only [hm4n, hm4p, hm2n, hm2p, h2n, h2p, h4n, h4p] at hle8
  by_cases hy_pos : 1 ≤ y
  · set F0 : ℤ := 4 * x + (3 * y + -4)
    set F1 : ℤ := 2 * x + (6 * y + -2)
    set F2 : ℤ := -2 * x + (6 * y + 1)
    set F3 : ℤ := -4 * x + (3 * y + 3)
    have hmax : d = F0 ∨ d = F1 ∨ d = F2 ∨ d = F3 := by
      have hd_eq : d = imax (imax F0 F1) (imax F2 F3) := by
        change distF (x, y, 14) = _; unfold distF
        rw [A4_pos 14 hy_pos, A2_pos 14 hy_pos, Am2_pos 14 hy_pos, Am4_pos 14 hy_pos, h4p, h2p, hm2p, hm4p]
      rw [hd_eq]; exact imax4_eq
    rcases hmax with hk | hk | hk | hk
    ·
      refine ⟨(x + 0, y + 0, 17), adj_of_mem_E (s := 14) (s' := 17) (dx := 0) (dy := 0) (by decide) (by decide), ?_⟩
      exact descent_close (adj_of_mem_E (s := 14) (s' := 17) (dx := 0) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + 0) 17 (d - 1)).mpr (by rcases c_eval_17 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
    ·
      refine ⟨(x + 0, y + 0, 17), adj_of_mem_E (s := 14) (s' := 17) (dx := 0) (dy := 0) (by decide) (by decide), ?_⟩
      exact descent_close (adj_of_mem_E (s := 14) (s' := 17) (dx := 0) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + 0) 17 (d - 1)).mpr (by rcases c_eval_17 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
    ·
      refine ⟨(x + 0, y + 0, 23), adj_of_mem_E (s := 14) (s' := 23) (dx := 0) (dy := 0) (by decide) (by decide), ?_⟩
      exact descent_close (adj_of_mem_E (s := 14) (s' := 23) (dx := 0) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + 0) 23 (d - 1)).mpr (by rcases c_eval_23 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
    ·
      refine ⟨(x + 0, y + 0, 23), adj_of_mem_E (s := 14) (s' := 23) (dx := 0) (dy := 0) (by decide) (by decide), ?_⟩
      exact descent_close (adj_of_mem_E (s := 14) (s' := 23) (dx := 0) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + 0) 23 (d - 1)).mpr (by rcases c_eval_23 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
  · by_cases hy_neg : y ≤ -1
    · set F0 : ℤ := 4 * x + (-3 * y + -3)
      set F1 : ℤ := 2 * x + (-6 * y + -1)
      set F2 : ℤ := -2 * x + (-6 * y + 2)
      set F3 : ℤ := -4 * x + (-3 * y + 4)
      have hmax : d = F0 ∨ d = F1 ∨ d = F2 ∨ d = F3 := by
        have hd_eq : d = imax (imax F0 F1) (imax F2 F3) := by
          change distF (x, y, 14) = _; unfold distF
          rw [A4_neg 14 hy_neg, A2_neg 14 hy_neg, Am2_neg 14 hy_neg, Am4_neg 14 hy_neg, h4n, h2n, hm2n, hm4n]
        rw [hd_eq]; exact imax4_eq
      rcases hmax with hk | hk | hk | hk
      ·
        refine ⟨(x + -1, y + 0, 7), adj_of_mem_E (s := 14) (s' := 7) (dx := -1) (dy := 0) (by decide) (by decide), ?_⟩
        exact descent_close (adj_of_mem_E (s := 14) (s' := 7) (dx := -1) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + -1) (y + 0) 7 (d - 1)).mpr (by rcases c_eval_7 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
      ·
        refine ⟨(x + -1, y + 0, 7), adj_of_mem_E (s := 14) (s' := 7) (dx := -1) (dy := 0) (by decide) (by decide), ?_⟩
        exact descent_close (adj_of_mem_E (s := 14) (s' := 7) (dx := -1) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + -1) (y + 0) 7 (d - 1)).mpr (by rcases c_eval_7 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
      ·
        refine ⟨(x + 0, y + 0, 6), adj_of_mem_E (s := 14) (s' := 6) (dx := 0) (dy := 0) (by decide) (by decide), ?_⟩
        exact descent_close (adj_of_mem_E (s := 14) (s' := 6) (dx := 0) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + 0) 6 (d - 1)).mpr (by rcases c_eval_6 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
      ·
        refine ⟨(x + 0, y + 0, 6), adj_of_mem_E (s := 14) (s' := 6) (dx := 0) (dy := 0) (by decide) (by decide), ?_⟩
        exact descent_close (adj_of_mem_E (s := 14) (s' := 6) (dx := 0) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + 0) 6 (d - 1)).mpr (by rcases c_eval_6 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
    · have hy0 : y = 0 := by omega
      set F0 : ℤ := 4 * x + -3
      set F1 : ℤ := 2 * x + -1
      set F2 : ℤ := -2 * x + 2
      set F3 : ℤ := -4 * x + 4
      have hmax : d = F0 ∨ d = F1 ∨ d = F2 ∨ d = F3 := by
        have ha4 : A4 0 14 = -3 := by decide
        have ha2 : A2 0 14 = -1 := by decide
        have ham2 : Am2 0 14 = 2 := by decide
        have ham4 : Am4 0 14 = 4 := by decide
        have hd_eq : d = imax (imax F0 F1) (imax F2 F3) := by
          change distF (x, y, 14) = _; rw [hy0]; unfold distF; dsimp only
          rw [ha4, ha2, ham2, ham4]
        rw [hd_eq]; exact imax4_eq
      rcases hmax with hk | hk | hk | hk
      ·
        refine ⟨(x + -1, y + 0, 7), adj_of_mem_E (s := 14) (s' := 7) (dx := -1) (dy := 0) (by decide) (by decide), ?_⟩
        exact descent_close (adj_of_mem_E (s := 14) (s' := 7) (dx := -1) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + -1) (y + 0) 7 (d - 1)).mpr (by rcases c_eval_7 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
      ·
        refine ⟨(x + -1, y + 0, 7), adj_of_mem_E (s := 14) (s' := 7) (dx := -1) (dy := 0) (by decide) (by decide), ?_⟩
        exact descent_close (adj_of_mem_E (s := 14) (s' := 7) (dx := -1) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + -1) (y + 0) 7 (d - 1)).mpr (by rcases c_eval_7 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
      · exfalso; omega
      ·
        refine ⟨(x + 0, y + 0, 6), adj_of_mem_E (s := 14) (s' := 6) (dx := 0) (dy := 0) (by decide) (by decide), ?_⟩
        exact descent_close (adj_of_mem_E (s := 14) (s' := 6) (dx := 0) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + 0) 6 (d - 1)).mpr (by rcases c_eval_6 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))

private lemma descent_15 (x y : ℤ) (hpos : 0 < distF (x, y, 15)) :
    ∃ u : ℤ × ℤ × Fin 24, G.Adj (x, y, 15) u ∧ distF u + 1 = distF (x, y, 15) := by
  set d : ℤ := distF (x, y, 15)
  have hle8 := (distF_le_iff x y 15 d).mp (le_refl _)
  rcases c_eval_15 with ⟨hm4n, hm4p, hm2n, hm2p, h2n, h2p, h4n, h4p⟩
  simp only [hm4n, hm4p, hm2n, hm2p, h2n, h2p, h4n, h4p] at hle8
  by_cases hy_pos : 1 ≤ y
  · set F0 : ℤ := 4 * x + (3 * y + -1)
    set F1 : ℤ := 2 * x + (6 * y + 0)
    set F2 : ℤ := -2 * x + (6 * y + 1)
    set F3 : ℤ := -4 * x + (3 * y + 1)
    have hmax : d = F0 ∨ d = F1 ∨ d = F2 ∨ d = F3 := by
      have hd_eq : d = imax (imax F0 F1) (imax F2 F3) := by
        change distF (x, y, 15) = _; unfold distF
        rw [A4_pos 15 hy_pos, A2_pos 15 hy_pos, Am2_pos 15 hy_pos, Am4_pos 15 hy_pos, h4p, h2p, hm2p, hm4p]
      rw [hd_eq]; exact imax4_eq
    rcases hmax with hk | hk | hk | hk
    ·
      refine ⟨(x + 0, y + 0, 21), adj_of_mem_E (s := 15) (s' := 21) (dx := 0) (dy := 0) (by decide) (by decide), ?_⟩
      exact descent_close (adj_of_mem_E (s := 15) (s' := 21) (dx := 0) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + 0) 21 (d - 1)).mpr (by rcases c_eval_21 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
    ·
      refine ⟨(x + 0, y + 0, 21), adj_of_mem_E (s := 15) (s' := 21) (dx := 0) (dy := 0) (by decide) (by decide), ?_⟩
      exact descent_close (adj_of_mem_E (s := 15) (s' := 21) (dx := 0) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + 0) 21 (d - 1)).mpr (by rcases c_eval_21 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
    ·
      refine ⟨(x + 0, y + 0, 7), adj_of_mem_E (s := 15) (s' := 7) (dx := 0) (dy := 0) (by decide) (by decide), ?_⟩
      exact descent_close (adj_of_mem_E (s := 15) (s' := 7) (dx := 0) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + 0) 7 (d - 1)).mpr (by rcases c_eval_7 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
    ·
      refine ⟨(x + 0, y + 0, 7), adj_of_mem_E (s := 15) (s' := 7) (dx := 0) (dy := 0) (by decide) (by decide), ?_⟩
      exact descent_close (adj_of_mem_E (s := 15) (s' := 7) (dx := 0) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + 0) 7 (d - 1)).mpr (by rcases c_eval_7 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
  · by_cases hy_neg : y ≤ -1
    · set F0 : ℤ := 4 * x + (-3 * y + -1)
      set F1 : ℤ := 2 * x + (-6 * y + -1)
      set F2 : ℤ := -2 * x + (-6 * y + 0)
      set F3 : ℤ := -4 * x + (-3 * y + 1)
      have hmax : d = F0 ∨ d = F1 ∨ d = F2 ∨ d = F3 := by
        have hd_eq : d = imax (imax F0 F1) (imax F2 F3) := by
          change distF (x, y, 15) = _; unfold distF
          rw [A4_neg 15 hy_neg, A2_neg 15 hy_neg, Am2_neg 15 hy_neg, Am4_neg 15 hy_neg, h4n, h2n, hm2n, hm4n]
        rw [hd_eq]; exact imax4_eq
      rcases hmax with hk | hk | hk | hk
      ·
        refine ⟨(x + 0, y + 0, 8), adj_of_mem_E (s := 15) (s' := 8) (dx := 0) (dy := 0) (by decide) (by decide), ?_⟩
        exact descent_close (adj_of_mem_E (s := 15) (s' := 8) (dx := 0) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + 0) 8 (d - 1)).mpr (by rcases c_eval_8 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
      ·
        refine ⟨(x + 0, y + 0, 8), adj_of_mem_E (s := 15) (s' := 8) (dx := 0) (dy := 0) (by decide) (by decide), ?_⟩
        exact descent_close (adj_of_mem_E (s := 15) (s' := 8) (dx := 0) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + 0) 8 (d - 1)).mpr (by rcases c_eval_8 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
      ·
        refine ⟨(x + 0, y + 0, 2), adj_of_mem_E (s := 15) (s' := 2) (dx := 0) (dy := 0) (by decide) (by decide), ?_⟩
        exact descent_close (adj_of_mem_E (s := 15) (s' := 2) (dx := 0) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + 0) 2 (d - 1)).mpr (by rcases c_eval_2 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
      ·
        refine ⟨(x + 0, y + 0, 2), adj_of_mem_E (s := 15) (s' := 2) (dx := 0) (dy := 0) (by decide) (by decide), ?_⟩
        exact descent_close (adj_of_mem_E (s := 15) (s' := 2) (dx := 0) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + 0) 2 (d - 1)).mpr (by rcases c_eval_2 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
    · have hy0 : y = 0 := by omega
      set F0 : ℤ := 4 * x + -1
      set F1 : ℤ := 2 * x + 0
      set F2 : ℤ := -2 * x + 1
      set F3 : ℤ := -4 * x + 1
      have hmax : d = F0 ∨ d = F1 ∨ d = F2 ∨ d = F3 := by
        have ha4 : A4 0 15 = -1 := by decide
        have ha2 : A2 0 15 = 0 := by decide
        have ham2 : Am2 0 15 = 1 := by decide
        have ham4 : Am4 0 15 = 1 := by decide
        have hd_eq : d = imax (imax F0 F1) (imax F2 F3) := by
          change distF (x, y, 15) = _; rw [hy0]; unfold distF; dsimp only
          rw [ha4, ha2, ham2, ham4]
        rw [hd_eq]; exact imax4_eq
      rcases hmax with hk | hk | hk | hk
      ·
        refine ⟨(x + 0, y + 0, 13), adj_of_mem_E (s := 15) (s' := 13) (dx := 0) (dy := 0) (by decide) (by decide), ?_⟩
        exact descent_close (adj_of_mem_E (s := 15) (s' := 13) (dx := 0) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + 0) 13 (d - 1)).mpr (by rcases c_eval_13 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
      · exfalso; omega
      ·
        refine ⟨(x + 0, y + 0, 7), adj_of_mem_E (s := 15) (s' := 7) (dx := 0) (dy := 0) (by decide) (by decide), ?_⟩
        exact descent_close (adj_of_mem_E (s := 15) (s' := 7) (dx := 0) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + 0) 7 (d - 1)).mpr (by rcases c_eval_7 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
      ·
        refine ⟨(x + 0, y + 0, 7), adj_of_mem_E (s := 15) (s' := 7) (dx := 0) (dy := 0) (by decide) (by decide), ?_⟩
        exact descent_close (adj_of_mem_E (s := 15) (s' := 7) (dx := 0) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + 0) 7 (d - 1)).mpr (by rcases c_eval_7 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))

private lemma descent_16 (x y : ℤ) (hpos : 0 < distF (x, y, 16)) :
    ∃ u : ℤ × ℤ × Fin 24, G.Adj (x, y, 16) u ∧ distF u + 1 = distF (x, y, 16) := by
  set d : ℤ := distF (x, y, 16)
  have hle8 := (distF_le_iff x y 16 d).mp (le_refl _)
  rcases c_eval_16 with ⟨hm4n, hm4p, hm2n, hm2p, h2n, h2p, h4n, h4p⟩
  simp only [hm4n, hm4p, hm2n, hm2p, h2n, h2p, h4n, h4p] at hle8
  by_cases hy_pos : 1 ≤ y
  · set F0 : ℤ := 4 * x + (3 * y + -2)
    set F1 : ℤ := 2 * x + (6 * y + -2)
    set F2 : ℤ := -2 * x + (6 * y + -2)
    set F3 : ℤ := -4 * x + (3 * y + 0)
    have hmax : d = F0 ∨ d = F1 ∨ d = F2 ∨ d = F3 := by
      have hd_eq : d = imax (imax F0 F1) (imax F2 F3) := by
        change distF (x, y, 16) = _; unfold distF
        rw [A4_pos 16 hy_pos, A2_pos 16 hy_pos, Am2_pos 16 hy_pos, Am4_pos 16 hy_pos, h4p, h2p, hm2p, hm4p]
      rw [hd_eq]; exact imax4_eq
    rcases hmax with hk | hk | hk | hk
    ·
      refine ⟨(x + 0, y + 0, 10), adj_of_mem_E (s := 16) (s' := 10) (dx := 0) (dy := 0) (by decide) (by decide), ?_⟩
      exact descent_close (adj_of_mem_E (s := 16) (s' := 10) (dx := 0) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + 0) 10 (d - 1)).mpr (by rcases c_eval_10 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
    ·
      refine ⟨(x + 0, y + 0, 10), adj_of_mem_E (s := 16) (s' := 10) (dx := 0) (dy := 0) (by decide) (by decide), ?_⟩
      exact descent_close (adj_of_mem_E (s := 16) (s' := 10) (dx := 0) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + 0) 10 (d - 1)).mpr (by rcases c_eval_10 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
    ·
      by_cases ht_1 : F1 = d
      ·
        refine ⟨(x + 0, y + 0, 10), adj_of_mem_E (s := 16) (s' := 10) (dx := 0) (dy := 0) (by decide) (by decide), ?_⟩
        exact descent_close (adj_of_mem_E (s := 16) (s' := 10) (dx := 0) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + 0) 10 (d - 1)).mpr (by rcases c_eval_10 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
      ·
        refine ⟨(x + 0, y + 0, 9), adj_of_mem_E (s := 16) (s' := 9) (dx := 0) (dy := 0) (by decide) (by decide), ?_⟩
        exact descent_close (adj_of_mem_E (s := 16) (s' := 9) (dx := 0) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + 0) 9 (d - 1)).mpr (by rcases c_eval_9 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
    ·
      refine ⟨(x + 0, y + 0, 9), adj_of_mem_E (s := 16) (s' := 9) (dx := 0) (dy := 0) (by decide) (by decide), ?_⟩
      exact descent_close (adj_of_mem_E (s := 16) (s' := 9) (dx := 0) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + 0) 9 (d - 1)).mpr (by rcases c_eval_9 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
  · by_cases hy_neg : y ≤ -1
    · set F0 : ℤ := 4 * x + (-3 * y + 0)
      set F1 : ℤ := 2 * x + (-6 * y + 2)
      set F2 : ℤ := -2 * x + (-6 * y + 2)
      set F3 : ℤ := -4 * x + (-3 * y + 2)
      have hmax : d = F0 ∨ d = F1 ∨ d = F2 ∨ d = F3 := by
        have hd_eq : d = imax (imax F0 F1) (imax F2 F3) := by
          change distF (x, y, 16) = _; unfold distF
          rw [A4_neg 16 hy_neg, A2_neg 16 hy_neg, Am2_neg 16 hy_neg, Am4_neg 16 hy_neg, h4n, h2n, hm2n, hm4n]
        rw [hd_eq]; exact imax4_eq
      rcases hmax with hk | hk | hk | hk
      ·
        refine ⟨(x + 0, y + 0, 22), adj_of_mem_E (s := 16) (s' := 22) (dx := 0) (dy := 0) (by decide) (by decide), ?_⟩
        exact descent_close (adj_of_mem_E (s := 16) (s' := 22) (dx := 0) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + 0) 22 (d - 1)).mpr (by rcases c_eval_22 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
      ·
        by_cases ht_0 : F0 = d
        ·
          refine ⟨(x + 0, y + 0, 22), adj_of_mem_E (s := 16) (s' := 22) (dx := 0) (dy := 0) (by decide) (by decide), ?_⟩
          exact descent_close (adj_of_mem_E (s := 16) (s' := 22) (dx := 0) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + 0) 22 (d - 1)).mpr (by rcases c_eval_22 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
        ·
          refine ⟨(x + 0, y + 0, 20), adj_of_mem_E (s := 16) (s' := 20) (dx := 0) (dy := 0) (by decide) (by decide), ?_⟩
          exact descent_close (adj_of_mem_E (s := 16) (s' := 20) (dx := 0) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + 0) 20 (d - 1)).mpr (by rcases c_eval_20 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
      ·
        refine ⟨(x + 0, y + 0, 20), adj_of_mem_E (s := 16) (s' := 20) (dx := 0) (dy := 0) (by decide) (by decide), ?_⟩
        exact descent_close (adj_of_mem_E (s := 16) (s' := 20) (dx := 0) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + 0) 20 (d - 1)).mpr (by rcases c_eval_20 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
      ·
        refine ⟨(x + 1, y + 0, 17), adj_of_mem_E (s := 16) (s' := 17) (dx := 1) (dy := 0) (by decide) (by decide), ?_⟩
        exact descent_close (adj_of_mem_E (s := 16) (s' := 17) (dx := 1) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + 1) (y + 0) 17 (d - 1)).mpr (by rcases c_eval_17 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
    · have hy0 : y = 0 := by omega
      set F0 : ℤ := 4 * x + 0
      set F1 : ℤ := 2 * x + 2
      set F2 : ℤ := -2 * x + 2
      set F3 : ℤ := -4 * x + 2
      have hmax : d = F0 ∨ d = F1 ∨ d = F2 ∨ d = F3 := by
        have ha4 : A4 0 16 = 0 := by decide
        have ha2 : A2 0 16 = 2 := by decide
        have ham2 : Am2 0 16 = 2 := by decide
        have ham4 : Am4 0 16 = 2 := by decide
        have hd_eq : d = imax (imax F0 F1) (imax F2 F3) := by
          change distF (x, y, 16) = _; rw [hy0]; unfold distF; dsimp only
          rw [ha4, ha2, ham2, ham4]
        rw [hd_eq]; exact imax4_eq
      rcases hmax with hk | hk | hk | hk
      ·
        refine ⟨(x + 0, y + 0, 22), adj_of_mem_E (s := 16) (s' := 22) (dx := 0) (dy := 0) (by decide) (by decide), ?_⟩
        exact descent_close (adj_of_mem_E (s := 16) (s' := 22) (dx := 0) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + 0) 22 (d - 1)).mpr (by rcases c_eval_22 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
      ·
        by_cases ht_0 : F0 = d
        ·
          refine ⟨(x + 0, y + 0, 22), adj_of_mem_E (s := 16) (s' := 22) (dx := 0) (dy := 0) (by decide) (by decide), ?_⟩
          exact descent_close (adj_of_mem_E (s := 16) (s' := 22) (dx := 0) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + 0) 22 (d - 1)).mpr (by rcases c_eval_22 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
        ·
          refine ⟨(x + 0, y + 0, 20), adj_of_mem_E (s := 16) (s' := 20) (dx := 0) (dy := 0) (by decide) (by decide), ?_⟩
          exact descent_close (adj_of_mem_E (s := 16) (s' := 20) (dx := 0) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + 0) 20 (d - 1)).mpr (by rcases c_eval_20 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
      ·
        refine ⟨(x + 0, y + 0, 20), adj_of_mem_E (s := 16) (s' := 20) (dx := 0) (dy := 0) (by decide) (by decide), ?_⟩
        exact descent_close (adj_of_mem_E (s := 16) (s' := 20) (dx := 0) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + 0) 20 (d - 1)).mpr (by rcases c_eval_20 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
      ·
        refine ⟨(x + 0, y + 0, 20), adj_of_mem_E (s := 16) (s' := 20) (dx := 0) (dy := 0) (by decide) (by decide), ?_⟩
        exact descent_close (adj_of_mem_E (s := 16) (s' := 20) (dx := 0) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + 0) 20 (d - 1)).mpr (by rcases c_eval_20 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))

private lemma descent_17 (x y : ℤ) (hpos : 0 < distF (x, y, 17)) :
    ∃ u : ℤ × ℤ × Fin 24, G.Adj (x, y, 17) u ∧ distF u + 1 = distF (x, y, 17) := by
  set d : ℤ := distF (x, y, 17)
  have hle8 := (distF_le_iff x y 17 d).mp (le_refl _)
  rcases c_eval_17 with ⟨hm4n, hm4p, hm2n, hm2p, h2n, h2p, h4n, h4p⟩
  simp only [hm4n, hm4p, hm2n, hm2p, h2n, h2p, h4n, h4p] at hle8
  by_cases hy_pos : 1 ≤ y
  · set F0 : ℤ := 4 * x + (3 * y + -5)
    set F1 : ℤ := 2 * x + (6 * y + -3)
    set F2 : ℤ := -2 * x + (6 * y + 0)
    set F3 : ℤ := -4 * x + (3 * y + 3)
    have hmax : d = F0 ∨ d = F1 ∨ d = F2 ∨ d = F3 := by
      have hd_eq : d = imax (imax F0 F1) (imax F2 F3) := by
        change distF (x, y, 17) = _; unfold distF
        rw [A4_pos 17 hy_pos, A2_pos 17 hy_pos, Am2_pos 17 hy_pos, Am4_pos 17 hy_pos, h4p, h2p, hm2p, hm4p]
      rw [hd_eq]; exact imax4_eq
    rcases hmax with hk | hk | hk | hk
    ·
      refine ⟨(x + -1, y + 0, 9), adj_of_mem_E (s := 17) (s' := 9) (dx := -1) (dy := 0) (by decide) (by decide), ?_⟩
      exact descent_close (adj_of_mem_E (s := 17) (s' := 9) (dx := -1) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + -1) (y + 0) 9 (d - 1)).mpr (by rcases c_eval_9 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
    ·
      refine ⟨(x + -1, y + 0, 9), adj_of_mem_E (s := 17) (s' := 9) (dx := -1) (dy := 0) (by decide) (by decide), ?_⟩
      exact descent_close (adj_of_mem_E (s := 17) (s' := 9) (dx := -1) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + -1) (y + 0) 9 (d - 1)).mpr (by rcases c_eval_9 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
    ·
      refine ⟨(x + 0, y + 0, 11), adj_of_mem_E (s := 17) (s' := 11) (dx := 0) (dy := 0) (by decide) (by decide), ?_⟩
      exact descent_close (adj_of_mem_E (s := 17) (s' := 11) (dx := 0) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + 0) 11 (d - 1)).mpr (by rcases c_eval_11 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
    ·
      refine ⟨(x + 0, y + 0, 11), adj_of_mem_E (s := 17) (s' := 11) (dx := 0) (dy := 0) (by decide) (by decide), ?_⟩
      exact descent_close (adj_of_mem_E (s := 17) (s' := 11) (dx := 0) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + 0) 11 (d - 1)).mpr (by rcases c_eval_11 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
  · by_cases hy_neg : y ≤ -1
    · set F0 : ℤ := 4 * x + (-3 * y + -3)
      set F1 : ℤ := 2 * x + (-6 * y + 0)
      set F2 : ℤ := -2 * x + (-6 * y + 3)
      set F3 : ℤ := -4 * x + (-3 * y + 5)
      have hmax : d = F0 ∨ d = F1 ∨ d = F2 ∨ d = F3 := by
        have hd_eq : d = imax (imax F0 F1) (imax F2 F3) := by
          change distF (x, y, 17) = _; unfold distF
          rw [A4_neg 17 hy_neg, A2_neg 17 hy_neg, Am2_neg 17 hy_neg, Am4_neg 17 hy_neg, h4n, h2n, hm2n, hm4n]
        rw [hd_eq]; exact imax4_eq
      rcases hmax with hk | hk | hk | hk
      ·
        refine ⟨(x + -1, y + 0, 20), adj_of_mem_E (s := 17) (s' := 20) (dx := -1) (dy := 0) (by decide) (by decide), ?_⟩
        exact descent_close (adj_of_mem_E (s := 17) (s' := 20) (dx := -1) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + -1) (y + 0) 20 (d - 1)).mpr (by rcases c_eval_20 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
      ·
        refine ⟨(x + -1, y + 0, 20), adj_of_mem_E (s := 17) (s' := 20) (dx := -1) (dy := 0) (by decide) (by decide), ?_⟩
        exact descent_close (adj_of_mem_E (s := 17) (s' := 20) (dx := -1) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + -1) (y + 0) 20 (d - 1)).mpr (by rcases c_eval_20 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
      ·
        refine ⟨(x + 0, y + 0, 14), adj_of_mem_E (s := 17) (s' := 14) (dx := 0) (dy := 0) (by decide) (by decide), ?_⟩
        exact descent_close (adj_of_mem_E (s := 17) (s' := 14) (dx := 0) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + 0) 14 (d - 1)).mpr (by rcases c_eval_14 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
      ·
        refine ⟨(x + 0, y + 0, 14), adj_of_mem_E (s := 17) (s' := 14) (dx := 0) (dy := 0) (by decide) (by decide), ?_⟩
        exact descent_close (adj_of_mem_E (s := 17) (s' := 14) (dx := 0) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + 0) 14 (d - 1)).mpr (by rcases c_eval_14 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
    · have hy0 : y = 0 := by omega
      set F0 : ℤ := 4 * x + -3
      set F1 : ℤ := 2 * x + 0
      set F2 : ℤ := -2 * x + 3
      set F3 : ℤ := -4 * x + 5
      have hmax : d = F0 ∨ d = F1 ∨ d = F2 ∨ d = F3 := by
        have ha4 : A4 0 17 = -3 := by decide
        have ha2 : A2 0 17 = 0 := by decide
        have ham2 : Am2 0 17 = 3 := by decide
        have ham4 : Am4 0 17 = 5 := by decide
        have hd_eq : d = imax (imax F0 F1) (imax F2 F3) := by
          change distF (x, y, 17) = _; rw [hy0]; unfold distF; dsimp only
          rw [ha4, ha2, ham2, ham4]
        rw [hd_eq]; exact imax4_eq
      rcases hmax with hk | hk | hk | hk
      ·
        refine ⟨(x + -1, y + 0, 16), adj_of_mem_E (s := 17) (s' := 16) (dx := -1) (dy := 0) (by decide) (by decide), ?_⟩
        exact descent_close (adj_of_mem_E (s := 17) (s' := 16) (dx := -1) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + -1) (y + 0) 16 (d - 1)).mpr (by rcases c_eval_16 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
      ·
        refine ⟨(x + 0, y + 0, 14), adj_of_mem_E (s := 17) (s' := 14) (dx := 0) (dy := 0) (by decide) (by decide), ?_⟩
        exact descent_close (adj_of_mem_E (s := 17) (s' := 14) (dx := 0) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + 0) 14 (d - 1)).mpr (by rcases c_eval_14 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
      · exfalso; omega
      ·
        refine ⟨(x + 0, y + 0, 14), adj_of_mem_E (s := 17) (s' := 14) (dx := 0) (dy := 0) (by decide) (by decide), ?_⟩
        exact descent_close (adj_of_mem_E (s := 17) (s' := 14) (dx := 0) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + 0) 14 (d - 1)).mpr (by rcases c_eval_14 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))

private lemma descent_18 (x y : ℤ) (hpos : 0 < distF (x, y, 18)) :
    ∃ u : ℤ × ℤ × Fin 24, G.Adj (x, y, 18) u ∧ distF u + 1 = distF (x, y, 18) := by
  set d : ℤ := distF (x, y, 18)
  have hle8 := (distF_le_iff x y 18 d).mp (le_refl _)
  rcases c_eval_18 with ⟨hm4n, hm4p, hm2n, hm2p, h2n, h2p, h4n, h4p⟩
  simp only [hm4n, hm4p, hm2n, hm2p, h2n, h2p, h4n, h4p] at hle8
  by_cases hy_pos : 1 ≤ y
  · set F0 : ℤ := 4 * x + (3 * y + -4)
    set F1 : ℤ := 2 * x + (6 * y + -3)
    set F2 : ℤ := -2 * x + (6 * y + -2)
    set F3 : ℤ := -4 * x + (3 * y + 1)
    have hmax : d = F0 ∨ d = F1 ∨ d = F2 ∨ d = F3 := by
      have hd_eq : d = imax (imax F0 F1) (imax F2 F3) := by
        change distF (x, y, 18) = _; unfold distF
        rw [A4_pos 18 hy_pos, A2_pos 18 hy_pos, Am2_pos 18 hy_pos, Am4_pos 18 hy_pos, h4p, h2p, hm2p, hm4p]
      rw [hd_eq]; exact imax4_eq
    rcases hmax with hk | hk | hk | hk
    ·
      refine ⟨(x + 0, y + 0, 4), adj_of_mem_E (s := 18) (s' := 4) (dx := 0) (dy := 0) (by decide) (by decide), ?_⟩
      exact descent_close (adj_of_mem_E (s := 18) (s' := 4) (dx := 0) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + 0) 4 (d - 1)).mpr (by rcases c_eval_4 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
    ·
      refine ⟨(x + 0, y + 0, 4), adj_of_mem_E (s := 18) (s' := 4) (dx := 0) (dy := 0) (by decide) (by decide), ?_⟩
      exact descent_close (adj_of_mem_E (s := 18) (s' := 4) (dx := 0) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + 0) 4 (d - 1)).mpr (by rcases c_eval_4 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
    ·
      refine ⟨(x + 0, y + 0, 10), adj_of_mem_E (s := 18) (s' := 10) (dx := 0) (dy := 0) (by decide) (by decide), ?_⟩
      exact descent_close (adj_of_mem_E (s := 18) (s' := 10) (dx := 0) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + 0) 10 (d - 1)).mpr (by rcases c_eval_10 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
    ·
      refine ⟨(x + 0, y + 0, 10), adj_of_mem_E (s := 18) (s' := 10) (dx := 0) (dy := 0) (by decide) (by decide), ?_⟩
      exact descent_close (adj_of_mem_E (s := 18) (s' := 10) (dx := 0) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + 0) 10 (d - 1)).mpr (by rcases c_eval_10 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
  · by_cases hy_neg : y ≤ -1
    · set F0 : ℤ := 4 * x + (-3 * y + -1)
      set F1 : ℤ := 2 * x + (-6 * y + 2)
      set F2 : ℤ := -2 * x + (-6 * y + 3)
      set F3 : ℤ := -4 * x + (-3 * y + 4)
      have hmax : d = F0 ∨ d = F1 ∨ d = F2 ∨ d = F3 := by
        have hd_eq : d = imax (imax F0 F1) (imax F2 F3) := by
          change distF (x, y, 18) = _; unfold distF
          rw [A4_neg 18 hy_neg, A2_neg 18 hy_neg, Am2_neg 18 hy_neg, Am4_neg 18 hy_neg, h4n, h2n, hm2n, hm4n]
        rw [hd_eq]; exact imax4_eq
      rcases hmax with hk | hk | hk | hk
      ·
        refine ⟨(x + 0, y + 0, 11), adj_of_mem_E (s := 18) (s' := 11) (dx := 0) (dy := 0) (by decide) (by decide), ?_⟩
        exact descent_close (adj_of_mem_E (s := 18) (s' := 11) (dx := 0) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + 0) 11 (d - 1)).mpr (by rcases c_eval_11 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
      ·
        refine ⟨(x + 0, y + 0, 11), adj_of_mem_E (s := 18) (s' := 11) (dx := 0) (dy := 0) (by decide) (by decide), ?_⟩
        exact descent_close (adj_of_mem_E (s := 18) (s' := 11) (dx := 0) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + 0) 11 (d - 1)).mpr (by rcases c_eval_11 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
      ·
        refine ⟨(x + 0, y + 0, 22), adj_of_mem_E (s := 18) (s' := 22) (dx := 0) (dy := 0) (by decide) (by decide), ?_⟩
        exact descent_close (adj_of_mem_E (s := 18) (s' := 22) (dx := 0) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + 0) 22 (d - 1)).mpr (by rcases c_eval_22 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
      ·
        refine ⟨(x + 0, y + 0, 22), adj_of_mem_E (s := 18) (s' := 22) (dx := 0) (dy := 0) (by decide) (by decide), ?_⟩
        exact descent_close (adj_of_mem_E (s := 18) (s' := 22) (dx := 0) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + 0) 22 (d - 1)).mpr (by rcases c_eval_22 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
    · have hy0 : y = 0 := by omega
      set F0 : ℤ := 4 * x + -1
      set F1 : ℤ := 2 * x + 2
      set F2 : ℤ := -2 * x + 3
      set F3 : ℤ := -4 * x + 4
      have hmax : d = F0 ∨ d = F1 ∨ d = F2 ∨ d = F3 := by
        have ha4 : A4 0 18 = -1 := by decide
        have ha2 : A2 0 18 = 2 := by decide
        have ham2 : Am2 0 18 = 3 := by decide
        have ham4 : Am4 0 18 = 4 := by decide
        have hd_eq : d = imax (imax F0 F1) (imax F2 F3) := by
          change distF (x, y, 18) = _; rw [hy0]; unfold distF; dsimp only
          rw [ha4, ha2, ham2, ham4]
        rw [hd_eq]; exact imax4_eq
      rcases hmax with hk | hk | hk | hk
      ·
        refine ⟨(x + 0, y + 0, 11), adj_of_mem_E (s := 18) (s' := 11) (dx := 0) (dy := 0) (by decide) (by decide), ?_⟩
        exact descent_close (adj_of_mem_E (s := 18) (s' := 11) (dx := 0) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + 0) 11 (d - 1)).mpr (by rcases c_eval_11 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
      ·
        refine ⟨(x + 0, y + 0, 11), adj_of_mem_E (s := 18) (s' := 11) (dx := 0) (dy := 0) (by decide) (by decide), ?_⟩
        exact descent_close (adj_of_mem_E (s := 18) (s' := 11) (dx := 0) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + 0) 11 (d - 1)).mpr (by rcases c_eval_11 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
      · exfalso; omega
      ·
        refine ⟨(x + 0, y + 0, 10), adj_of_mem_E (s := 18) (s' := 10) (dx := 0) (dy := 0) (by decide) (by decide), ?_⟩
        exact descent_close (adj_of_mem_E (s := 18) (s' := 10) (dx := 0) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + 0) 10 (d - 1)).mpr (by rcases c_eval_10 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))

private lemma descent_19 (x y : ℤ) (hpos : 0 < distF (x, y, 19)) :
    ∃ u : ℤ × ℤ × Fin 24, G.Adj (x, y, 19) u ∧ distF u + 1 = distF (x, y, 19) := by
  set d : ℤ := distF (x, y, 19)
  have hle8 := (distF_le_iff x y 19 d).mp (le_refl _)
  rcases c_eval_19 with ⟨hm4n, hm4p, hm2n, hm2p, h2n, h2p, h4n, h4p⟩
  simp only [hm4n, hm4p, hm2n, hm2p, h2n, h2p, h4n, h4p] at hle8
  by_cases hy_pos : 1 ≤ y
  · set F0 : ℤ := 4 * x + (3 * y + -3)
    set F1 : ℤ := 2 * x + (6 * y + -1)
    set F2 : ℤ := -2 * x + (6 * y + 1)
    set F3 : ℤ := -4 * x + (3 * y + 2)
    have hmax : d = F0 ∨ d = F1 ∨ d = F2 ∨ d = F3 := by
      have hd_eq : d = imax (imax F0 F1) (imax F2 F3) := by
        change distF (x, y, 19) = _; unfold distF
        rw [A4_pos 19 hy_pos, A2_pos 19 hy_pos, Am2_pos 19 hy_pos, Am4_pos 19 hy_pos, h4p, h2p, hm2p, hm4p]
      rw [hd_eq]; exact imax4_eq
    rcases hmax with hk | hk | hk | hk
    ·
      refine ⟨(x + 0, y + 0, 14), adj_of_mem_E (s := 19) (s' := 14) (dx := 0) (dy := 0) (by decide) (by decide), ?_⟩
      exact descent_close (adj_of_mem_E (s := 19) (s' := 14) (dx := 0) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + 0) 14 (d - 1)).mpr (by rcases c_eval_14 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
    ·
      refine ⟨(x + 0, y + 0, 14), adj_of_mem_E (s := 19) (s' := 14) (dx := 0) (dy := 0) (by decide) (by decide), ?_⟩
      exact descent_close (adj_of_mem_E (s := 19) (s' := 14) (dx := 0) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + 0) 14 (d - 1)).mpr (by rcases c_eval_14 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
    ·
      refine ⟨(x + 0, y + 0, 21), adj_of_mem_E (s := 19) (s' := 21) (dx := 0) (dy := 0) (by decide) (by decide), ?_⟩
      exact descent_close (adj_of_mem_E (s := 19) (s' := 21) (dx := 0) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + 0) 21 (d - 1)).mpr (by rcases c_eval_21 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
    ·
      refine ⟨(x + 0, y + 0, 21), adj_of_mem_E (s := 19) (s' := 21) (dx := 0) (dy := 0) (by decide) (by decide), ?_⟩
      exact descent_close (adj_of_mem_E (s := 19) (s' := 21) (dx := 0) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + 0) 21 (d - 1)).mpr (by rcases c_eval_21 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
  · by_cases hy_neg : y ≤ -1
    · set F0 : ℤ := 4 * x + (-3 * y + -2)
      set F1 : ℤ := 2 * x + (-6 * y + -1)
      set F2 : ℤ := -2 * x + (-6 * y + 1)
      set F3 : ℤ := -4 * x + (-3 * y + 3)
      have hmax : d = F0 ∨ d = F1 ∨ d = F2 ∨ d = F3 := by
        have hd_eq : d = imax (imax F0 F1) (imax F2 F3) := by
          change distF (x, y, 19) = _; unfold distF
          rw [A4_neg 19 hy_neg, A2_neg 19 hy_neg, Am2_neg 19 hy_neg, Am4_neg 19 hy_neg, h4n, h2n, hm2n, hm4n]
        rw [hd_eq]; exact imax4_eq
      rcases hmax with hk | hk | hk | hk
      ·
        refine ⟨(x + 0, y + 0, 6), adj_of_mem_E (s := 19) (s' := 6) (dx := 0) (dy := 0) (by decide) (by decide), ?_⟩
        exact descent_close (adj_of_mem_E (s := 19) (s' := 6) (dx := 0) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + 0) 6 (d - 1)).mpr (by rcases c_eval_6 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
      ·
        refine ⟨(x + 0, y + 0, 6), adj_of_mem_E (s := 19) (s' := 6) (dx := 0) (dy := 0) (by decide) (by decide), ?_⟩
        exact descent_close (adj_of_mem_E (s := 19) (s' := 6) (dx := 0) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + 0) 6 (d - 1)).mpr (by rcases c_eval_6 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
      ·
        refine ⟨(x + 0, y + 0, 13), adj_of_mem_E (s := 19) (s' := 13) (dx := 0) (dy := 0) (by decide) (by decide), ?_⟩
        exact descent_close (adj_of_mem_E (s := 19) (s' := 13) (dx := 0) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + 0) 13 (d - 1)).mpr (by rcases c_eval_13 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
      ·
        refine ⟨(x + 0, y + 0, 13), adj_of_mem_E (s := 19) (s' := 13) (dx := 0) (dy := 0) (by decide) (by decide), ?_⟩
        exact descent_close (adj_of_mem_E (s := 19) (s' := 13) (dx := 0) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + 0) 13 (d - 1)).mpr (by rcases c_eval_13 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
    · have hy0 : y = 0 := by omega
      set F0 : ℤ := 4 * x + -2
      set F1 : ℤ := 2 * x + -1
      set F2 : ℤ := -2 * x + 1
      set F3 : ℤ := -4 * x + 3
      have hmax : d = F0 ∨ d = F1 ∨ d = F2 ∨ d = F3 := by
        have ha4 : A4 0 19 = -2 := by decide
        have ha2 : A2 0 19 = -1 := by decide
        have ham2 : Am2 0 19 = 1 := by decide
        have ham4 : Am4 0 19 = 3 := by decide
        have hd_eq : d = imax (imax F0 F1) (imax F2 F3) := by
          change distF (x, y, 19) = _; rw [hy0]; unfold distF; dsimp only
          rw [ha4, ha2, ham2, ham4]
        rw [hd_eq]; exact imax4_eq
      rcases hmax with hk | hk | hk | hk
      ·
        refine ⟨(x + 0, y + 0, 6), adj_of_mem_E (s := 19) (s' := 6) (dx := 0) (dy := 0) (by decide) (by decide), ?_⟩
        exact descent_close (adj_of_mem_E (s := 19) (s' := 6) (dx := 0) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + 0) 6 (d - 1)).mpr (by rcases c_eval_6 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
      · exfalso; omega
      · exfalso; omega
      ·
        refine ⟨(x + 0, y + 0, 13), adj_of_mem_E (s := 19) (s' := 13) (dx := 0) (dy := 0) (by decide) (by decide), ?_⟩
        exact descent_close (adj_of_mem_E (s := 19) (s' := 13) (dx := 0) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + 0) 13 (d - 1)).mpr (by rcases c_eval_13 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))

private lemma descent_20 (x y : ℤ) (hpos : 0 < distF (x, y, 20)) :
    ∃ u : ℤ × ℤ × Fin 24, G.Adj (x, y, 20) u ∧ distF u + 1 = distF (x, y, 20) := by
  set d : ℤ := distF (x, y, 20)
  have hle8 := (distF_le_iff x y 20 d).mp (le_refl _)
  rcases c_eval_20 with ⟨hm4n, hm4p, hm2n, hm2p, h2n, h2p, h4n, h4p⟩
  simp only [hm4n, hm4p, hm2n, hm2p, h2n, h2p, h4n, h4p] at hle8
  by_cases hy_pos : 1 ≤ y
  · set F0 : ℤ := 4 * x + (3 * y + -1)
    set F1 : ℤ := 2 * x + (6 * y + -1)
    set F2 : ℤ := -2 * x + (6 * y + -1)
    set F3 : ℤ := -4 * x + (3 * y + 0)
    have hmax : d = F0 ∨ d = F1 ∨ d = F2 ∨ d = F3 := by
      have hd_eq : d = imax (imax F0 F1) (imax F2 F3) := by
        change distF (x, y, 20) = _; unfold distF
        rw [A4_pos 20 hy_pos, A2_pos 20 hy_pos, Am2_pos 20 hy_pos, Am4_pos 20 hy_pos, h4p, h2p, hm2p, hm4p]
      rw [hd_eq]; exact imax4_eq
    rcases hmax with hk | hk | hk | hk
    ·
      refine ⟨(x + 0, y + 0, 16), adj_of_mem_E (s := 20) (s' := 16) (dx := 0) (dy := 0) (by decide) (by decide), ?_⟩
      exact descent_close (adj_of_mem_E (s := 20) (s' := 16) (dx := 0) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + 0) 16 (d - 1)).mpr (by rcases c_eval_16 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
    ·
      refine ⟨(x + 0, y + 0, 16), adj_of_mem_E (s := 20) (s' := 16) (dx := 0) (dy := 0) (by decide) (by decide), ?_⟩
      exact descent_close (adj_of_mem_E (s := 20) (s' := 16) (dx := 0) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + 0) 16 (d - 1)).mpr (by rcases c_eval_16 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
    ·
      by_cases ht_1 : F1 = d
      ·
        refine ⟨(x + 0, y + 0, 16), adj_of_mem_E (s := 20) (s' := 16) (dx := 0) (dy := 0) (by decide) (by decide), ?_⟩
        exact descent_close (adj_of_mem_E (s := 20) (s' := 16) (dx := 0) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + 0) 16 (d - 1)).mpr (by rcases c_eval_16 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
      ·
        refine ⟨(x + 1, y + 0, 17), adj_of_mem_E (s := 20) (s' := 17) (dx := 1) (dy := 0) (by decide) (by decide), ?_⟩
        exact descent_close (adj_of_mem_E (s := 20) (s' := 17) (dx := 1) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + 1) (y + 0) 17 (d - 1)).mpr (by rcases c_eval_17 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
    ·
      refine ⟨(x + 1, y + 0, 17), adj_of_mem_E (s := 20) (s' := 17) (dx := 1) (dy := 0) (by decide) (by decide), ?_⟩
      exact descent_close (adj_of_mem_E (s := 20) (s' := 17) (dx := 1) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + 1) (y + 0) 17 (d - 1)).mpr (by rcases c_eval_17 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
  · by_cases hy_neg : y ≤ -1
    · set F0 : ℤ := 4 * x + (-3 * y + 0)
      set F1 : ℤ := 2 * x + (-6 * y + 1)
      set F2 : ℤ := -2 * x + (-6 * y + 1)
      set F3 : ℤ := -4 * x + (-3 * y + 1)
      have hmax : d = F0 ∨ d = F1 ∨ d = F2 ∨ d = F3 := by
        have hd_eq : d = imax (imax F0 F1) (imax F2 F3) := by
          change distF (x, y, 20) = _; unfold distF
          rw [A4_neg 20 hy_neg, A2_neg 20 hy_neg, Am2_neg 20 hy_neg, Am4_neg 20 hy_neg, h4n, h2n, hm2n, hm4n]
        rw [hd_eq]; exact imax4_eq
      rcases hmax with hk | hk | hk | hk
      ·
        refine ⟨(x + 0, y + 0, 21), adj_of_mem_E (s := 20) (s' := 21) (dx := 0) (dy := 0) (by decide) (by decide), ?_⟩
        exact descent_close (adj_of_mem_E (s := 20) (s' := 21) (dx := 0) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + 0) 21 (d - 1)).mpr (by rcases c_eval_21 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
      ·
        by_cases ht_0 : F0 = d
        ·
          refine ⟨(x + 0, y + 0, 21), adj_of_mem_E (s := 20) (s' := 21) (dx := 0) (dy := 0) (by decide) (by decide), ?_⟩
          exact descent_close (adj_of_mem_E (s := 20) (s' := 21) (dx := 0) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + 0) 21 (d - 1)).mpr (by rcases c_eval_21 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
        ·
          refine ⟨(x + 0, y + 0, 7), adj_of_mem_E (s := 20) (s' := 7) (dx := 0) (dy := 0) (by decide) (by decide), ?_⟩
          exact descent_close (adj_of_mem_E (s := 20) (s' := 7) (dx := 0) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + 0) 7 (d - 1)).mpr (by rcases c_eval_7 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
      ·
        refine ⟨(x + 0, y + 0, 7), adj_of_mem_E (s := 20) (s' := 7) (dx := 0) (dy := 0) (by decide) (by decide), ?_⟩
        exact descent_close (adj_of_mem_E (s := 20) (s' := 7) (dx := 0) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + 0) 7 (d - 1)).mpr (by rcases c_eval_7 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
      ·
        refine ⟨(x + 0, y + 0, 7), adj_of_mem_E (s := 20) (s' := 7) (dx := 0) (dy := 0) (by decide) (by decide), ?_⟩
        exact descent_close (adj_of_mem_E (s := 20) (s' := 7) (dx := 0) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + 0) 7 (d - 1)).mpr (by rcases c_eval_7 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
    · have hy0 : y = 0 := by omega
      set F0 : ℤ := 4 * x + 0
      set F1 : ℤ := 2 * x + 1
      set F2 : ℤ := -2 * x + 1
      set F3 : ℤ := -4 * x + 1
      have hmax : d = F0 ∨ d = F1 ∨ d = F2 ∨ d = F3 := by
        have ha4 : A4 0 20 = 0 := by decide
        have ha2 : A2 0 20 = 1 := by decide
        have ham2 : Am2 0 20 = 1 := by decide
        have ham4 : Am4 0 20 = 1 := by decide
        have hd_eq : d = imax (imax F0 F1) (imax F2 F3) := by
          change distF (x, y, 20) = _; rw [hy0]; unfold distF; dsimp only
          rw [ha4, ha2, ham2, ham4]
        rw [hd_eq]; exact imax4_eq
      rcases hmax with hk | hk | hk | hk
      ·
        refine ⟨(x + 0, y + 0, 21), adj_of_mem_E (s := 20) (s' := 21) (dx := 0) (dy := 0) (by decide) (by decide), ?_⟩
        exact descent_close (adj_of_mem_E (s := 20) (s' := 21) (dx := 0) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + 0) 21 (d - 1)).mpr (by rcases c_eval_21 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
      ·
        refine ⟨(x + 0, y + 0, 7), adj_of_mem_E (s := 20) (s' := 7) (dx := 0) (dy := 0) (by decide) (by decide), ?_⟩
        exact descent_close (adj_of_mem_E (s := 20) (s' := 7) (dx := 0) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + 0) 7 (d - 1)).mpr (by rcases c_eval_7 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
      ·
        refine ⟨(x + 0, y + 0, 7), adj_of_mem_E (s := 20) (s' := 7) (dx := 0) (dy := 0) (by decide) (by decide), ?_⟩
        exact descent_close (adj_of_mem_E (s := 20) (s' := 7) (dx := 0) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + 0) 7 (d - 1)).mpr (by rcases c_eval_7 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
      ·
        refine ⟨(x + 0, y + 0, 7), adj_of_mem_E (s := 20) (s' := 7) (dx := 0) (dy := 0) (by decide) (by decide), ?_⟩
        exact descent_close (adj_of_mem_E (s := 20) (s' := 7) (dx := 0) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + 0) 7 (d - 1)).mpr (by rcases c_eval_7 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))

private lemma descent_21 (x y : ℤ) (hpos : 0 < distF (x, y, 21)) :
    ∃ u : ℤ × ℤ × Fin 24, G.Adj (x, y, 21) u ∧ distF u + 1 = distF (x, y, 21) := by
  set d : ℤ := distF (x, y, 21)
  have hle8 := (distF_le_iff x y 21 d).mp (le_refl _)
  rcases c_eval_21 with ⟨hm4n, hm4p, hm2n, hm2p, h2n, h2p, h4n, h4p⟩
  simp only [hm4n, hm4p, hm2n, hm2p, h2n, h2p, h4n, h4p] at hle8
  by_cases hy_pos : 1 ≤ y
  · set F0 : ℤ := 4 * x + (3 * y + -2)
    set F1 : ℤ := 2 * x + (6 * y + -1)
    set F2 : ℤ := -2 * x + (6 * y + 0)
    set F3 : ℤ := -4 * x + (3 * y + 1)
    have hmax : d = F0 ∨ d = F1 ∨ d = F2 ∨ d = F3 := by
      have hd_eq : d = imax (imax F0 F1) (imax F2 F3) := by
        change distF (x, y, 21) = _; unfold distF
        rw [A4_pos 21 hy_pos, A2_pos 21 hy_pos, Am2_pos 21 hy_pos, Am4_pos 21 hy_pos, h4p, h2p, hm2p, hm4p]
      rw [hd_eq]; exact imax4_eq
    rcases hmax with hk | hk | hk | hk
    ·
      refine ⟨(x + 0, y + 0, 22), adj_of_mem_E (s := 21) (s' := 22) (dx := 0) (dy := 0) (by decide) (by decide), ?_⟩
      exact descent_close (adj_of_mem_E (s := 21) (s' := 22) (dx := 0) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + 0) 22 (d - 1)).mpr (by rcases c_eval_22 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
    ·
      refine ⟨(x + 0, y + 0, 22), adj_of_mem_E (s := 21) (s' := 22) (dx := 0) (dy := 0) (by decide) (by decide), ?_⟩
      exact descent_close (adj_of_mem_E (s := 21) (s' := 22) (dx := 0) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + 0) 22 (d - 1)).mpr (by rcases c_eval_22 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
    ·
      refine ⟨(x + 0, y + 0, 20), adj_of_mem_E (s := 21) (s' := 20) (dx := 0) (dy := 0) (by decide) (by decide), ?_⟩
      exact descent_close (adj_of_mem_E (s := 21) (s' := 20) (dx := 0) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + 0) 20 (d - 1)).mpr (by rcases c_eval_20 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
    ·
      refine ⟨(x + 0, y + 0, 20), adj_of_mem_E (s := 21) (s' := 20) (dx := 0) (dy := 0) (by decide) (by decide), ?_⟩
      exact descent_close (adj_of_mem_E (s := 21) (s' := 20) (dx := 0) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + 0) 20 (d - 1)).mpr (by rcases c_eval_20 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
  · by_cases hy_neg : y ≤ -1
    · set F0 : ℤ := 4 * x + (-3 * y + -1)
      set F1 : ℤ := 2 * x + (-6 * y + 0)
      set F2 : ℤ := -2 * x + (-6 * y + 1)
      set F3 : ℤ := -4 * x + (-3 * y + 2)
      have hmax : d = F0 ∨ d = F1 ∨ d = F2 ∨ d = F3 := by
        have hd_eq : d = imax (imax F0 F1) (imax F2 F3) := by
          change distF (x, y, 21) = _; unfold distF
          rw [A4_neg 21 hy_neg, A2_neg 21 hy_neg, Am2_neg 21 hy_neg, Am4_neg 21 hy_neg, h4n, h2n, hm2n, hm4n]
        rw [hd_eq]; exact imax4_eq
      rcases hmax with hk | hk | hk | hk
      ·
        refine ⟨(x + 0, y + 0, 19), adj_of_mem_E (s := 21) (s' := 19) (dx := 0) (dy := 0) (by decide) (by decide), ?_⟩
        exact descent_close (adj_of_mem_E (s := 21) (s' := 19) (dx := 0) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + 0) 19 (d - 1)).mpr (by rcases c_eval_19 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
      ·
        refine ⟨(x + 0, y + 0, 19), adj_of_mem_E (s := 21) (s' := 19) (dx := 0) (dy := 0) (by decide) (by decide), ?_⟩
        exact descent_close (adj_of_mem_E (s := 21) (s' := 19) (dx := 0) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + 0) 19 (d - 1)).mpr (by rcases c_eval_19 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
      ·
        refine ⟨(x + 0, y + 0, 15), adj_of_mem_E (s := 21) (s' := 15) (dx := 0) (dy := 0) (by decide) (by decide), ?_⟩
        exact descent_close (adj_of_mem_E (s := 21) (s' := 15) (dx := 0) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + 0) 15 (d - 1)).mpr (by rcases c_eval_15 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
      ·
        refine ⟨(x + 0, y + 0, 15), adj_of_mem_E (s := 21) (s' := 15) (dx := 0) (dy := 0) (by decide) (by decide), ?_⟩
        exact descent_close (adj_of_mem_E (s := 21) (s' := 15) (dx := 0) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + 0) 15 (d - 1)).mpr (by rcases c_eval_15 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
    · have hy0 : y = 0 := by omega
      set F0 : ℤ := 4 * x + -1
      set F1 : ℤ := 2 * x + 0
      set F2 : ℤ := -2 * x + 1
      set F3 : ℤ := -4 * x + 2
      have hmax : d = F0 ∨ d = F1 ∨ d = F2 ∨ d = F3 := by
        have ha4 : A4 0 21 = -1 := by decide
        have ha2 : A2 0 21 = 0 := by decide
        have ham2 : Am2 0 21 = 1 := by decide
        have ham4 : Am4 0 21 = 2 := by decide
        have hd_eq : d = imax (imax F0 F1) (imax F2 F3) := by
          change distF (x, y, 21) = _; rw [hy0]; unfold distF; dsimp only
          rw [ha4, ha2, ham2, ham4]
        rw [hd_eq]; exact imax4_eq
      rcases hmax with hk | hk | hk | hk
      ·
        refine ⟨(x + 0, y + 0, 19), adj_of_mem_E (s := 21) (s' := 19) (dx := 0) (dy := 0) (by decide) (by decide), ?_⟩
        exact descent_close (adj_of_mem_E (s := 21) (s' := 19) (dx := 0) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + 0) 19 (d - 1)).mpr (by rcases c_eval_19 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
      · exfalso; omega
      · exfalso; omega
      ·
        refine ⟨(x + 0, y + 0, 15), adj_of_mem_E (s := 21) (s' := 15) (dx := 0) (dy := 0) (by decide) (by decide), ?_⟩
        exact descent_close (adj_of_mem_E (s := 21) (s' := 15) (dx := 0) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + 0) 15 (d - 1)).mpr (by rcases c_eval_15 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))

private lemma descent_22 (x y : ℤ) (hpos : 0 < distF (x, y, 22)) :
    ∃ u : ℤ × ℤ × Fin 24, G.Adj (x, y, 22) u ∧ distF u + 1 = distF (x, y, 22) := by
  set d : ℤ := distF (x, y, 22)
  have hle8 := (distF_le_iff x y 22 d).mp (le_refl _)
  rcases c_eval_22 with ⟨hm4n, hm4p, hm2n, hm2p, h2n, h2p, h4n, h4p⟩
  simp only [hm4n, hm4p, hm2n, hm2p, h2n, h2p, h4n, h4p] at hle8
  by_cases hy_pos : 1 ≤ y
  · set F0 : ℤ := 4 * x + (3 * y + -3)
    set F1 : ℤ := 2 * x + (6 * y + -2)
    set F2 : ℤ := -2 * x + (6 * y + -1)
    set F3 : ℤ := -4 * x + (3 * y + 1)
    have hmax : d = F0 ∨ d = F1 ∨ d = F2 ∨ d = F3 := by
      have hd_eq : d = imax (imax F0 F1) (imax F2 F3) := by
        change distF (x, y, 22) = _; unfold distF
        rw [A4_pos 22 hy_pos, A2_pos 22 hy_pos, Am2_pos 22 hy_pos, Am4_pos 22 hy_pos, h4p, h2p, hm2p, hm4p]
      rw [hd_eq]; exact imax4_eq
    rcases hmax with hk | hk | hk | hk
    ·
      refine ⟨(x + 0, y + 0, 18), adj_of_mem_E (s := 22) (s' := 18) (dx := 0) (dy := 0) (by decide) (by decide), ?_⟩
      exact descent_close (adj_of_mem_E (s := 22) (s' := 18) (dx := 0) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + 0) 18 (d - 1)).mpr (by rcases c_eval_18 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
    ·
      refine ⟨(x + 0, y + 0, 18), adj_of_mem_E (s := 22) (s' := 18) (dx := 0) (dy := 0) (by decide) (by decide), ?_⟩
      exact descent_close (adj_of_mem_E (s := 22) (s' := 18) (dx := 0) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + 0) 18 (d - 1)).mpr (by rcases c_eval_18 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
    ·
      refine ⟨(x + 0, y + 0, 16), adj_of_mem_E (s := 22) (s' := 16) (dx := 0) (dy := 0) (by decide) (by decide), ?_⟩
      exact descent_close (adj_of_mem_E (s := 22) (s' := 16) (dx := 0) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + 0) 16 (d - 1)).mpr (by rcases c_eval_16 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
    ·
      refine ⟨(x + 0, y + 0, 16), adj_of_mem_E (s := 22) (s' := 16) (dx := 0) (dy := 0) (by decide) (by decide), ?_⟩
      exact descent_close (adj_of_mem_E (s := 22) (s' := 16) (dx := 0) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + 0) 16 (d - 1)).mpr (by rcases c_eval_16 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
  · by_cases hy_neg : y ≤ -1
    · set F0 : ℤ := 4 * x + (-3 * y + -1)
      set F1 : ℤ := 2 * x + (-6 * y + 1)
      set F2 : ℤ := -2 * x + (-6 * y + 2)
      set F3 : ℤ := -4 * x + (-3 * y + 3)
      have hmax : d = F0 ∨ d = F1 ∨ d = F2 ∨ d = F3 := by
        have hd_eq : d = imax (imax F0 F1) (imax F2 F3) := by
          change distF (x, y, 22) = _; unfold distF
          rw [A4_neg 22 hy_neg, A2_neg 22 hy_neg, Am2_neg 22 hy_neg, Am4_neg 22 hy_neg, h4n, h2n, hm2n, hm4n]
        rw [hd_eq]; exact imax4_eq
      rcases hmax with hk | hk | hk | hk
      ·
        refine ⟨(x + 0, y + 0, 23), adj_of_mem_E (s := 22) (s' := 23) (dx := 0) (dy := 0) (by decide) (by decide), ?_⟩
        exact descent_close (adj_of_mem_E (s := 22) (s' := 23) (dx := 0) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + 0) 23 (d - 1)).mpr (by rcases c_eval_23 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
      ·
        refine ⟨(x + 0, y + 0, 23), adj_of_mem_E (s := 22) (s' := 23) (dx := 0) (dy := 0) (by decide) (by decide), ?_⟩
        exact descent_close (adj_of_mem_E (s := 22) (s' := 23) (dx := 0) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + 0) 23 (d - 1)).mpr (by rcases c_eval_23 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
      ·
        refine ⟨(x + 0, y + 0, 21), adj_of_mem_E (s := 22) (s' := 21) (dx := 0) (dy := 0) (by decide) (by decide), ?_⟩
        exact descent_close (adj_of_mem_E (s := 22) (s' := 21) (dx := 0) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + 0) 21 (d - 1)).mpr (by rcases c_eval_21 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
      ·
        refine ⟨(x + 0, y + 0, 21), adj_of_mem_E (s := 22) (s' := 21) (dx := 0) (dy := 0) (by decide) (by decide), ?_⟩
        exact descent_close (adj_of_mem_E (s := 22) (s' := 21) (dx := 0) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + 0) 21 (d - 1)).mpr (by rcases c_eval_21 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
    · have hy0 : y = 0 := by omega
      set F0 : ℤ := 4 * x + -1
      set F1 : ℤ := 2 * x + 1
      set F2 : ℤ := -2 * x + 2
      set F3 : ℤ := -4 * x + 3
      have hmax : d = F0 ∨ d = F1 ∨ d = F2 ∨ d = F3 := by
        have ha4 : A4 0 22 = -1 := by decide
        have ha2 : A2 0 22 = 1 := by decide
        have ham2 : Am2 0 22 = 2 := by decide
        have ham4 : Am4 0 22 = 3 := by decide
        have hd_eq : d = imax (imax F0 F1) (imax F2 F3) := by
          change distF (x, y, 22) = _; rw [hy0]; unfold distF; dsimp only
          rw [ha4, ha2, ham2, ham4]
        rw [hd_eq]; exact imax4_eq
      rcases hmax with hk | hk | hk | hk
      ·
        refine ⟨(x + 0, y + 0, 23), adj_of_mem_E (s := 22) (s' := 23) (dx := 0) (dy := 0) (by decide) (by decide), ?_⟩
        exact descent_close (adj_of_mem_E (s := 22) (s' := 23) (dx := 0) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + 0) 23 (d - 1)).mpr (by rcases c_eval_23 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
      ·
        refine ⟨(x + 0, y + 0, 23), adj_of_mem_E (s := 22) (s' := 23) (dx := 0) (dy := 0) (by decide) (by decide), ?_⟩
        exact descent_close (adj_of_mem_E (s := 22) (s' := 23) (dx := 0) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + 0) 23 (d - 1)).mpr (by rcases c_eval_23 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
      · exfalso; omega
      ·
        refine ⟨(x + 0, y + 0, 16), adj_of_mem_E (s := 22) (s' := 16) (dx := 0) (dy := 0) (by decide) (by decide), ?_⟩
        exact descent_close (adj_of_mem_E (s := 22) (s' := 16) (dx := 0) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + 0) 16 (d - 1)).mpr (by rcases c_eval_16 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))

private lemma descent_23 (x y : ℤ) (hpos : 0 < distF (x, y, 23)) :
    ∃ u : ℤ × ℤ × Fin 24, G.Adj (x, y, 23) u ∧ distF u + 1 = distF (x, y, 23) := by
  set d : ℤ := distF (x, y, 23)
  have hle8 := (distF_le_iff x y 23 d).mp (le_refl _)
  rcases c_eval_23 with ⟨hm4n, hm4p, hm2n, hm2p, h2n, h2p, h4n, h4p⟩
  simp only [hm4n, hm4p, hm2n, hm2p, h2n, h2p, h4n, h4p] at hle8
  by_cases hy_pos : 1 ≤ y
  · set F0 : ℤ := 4 * x + (3 * y + -4)
    set F1 : ℤ := 2 * x + (6 * y + -2)
    set F2 : ℤ := -2 * x + (6 * y + 0)
    set F3 : ℤ := -4 * x + (3 * y + 2)
    have hmax : d = F0 ∨ d = F1 ∨ d = F2 ∨ d = F3 := by
      have hd_eq : d = imax (imax F0 F1) (imax F2 F3) := by
        change distF (x, y, 23) = _; unfold distF
        rw [A4_pos 23 hy_pos, A2_pos 23 hy_pos, Am2_pos 23 hy_pos, Am4_pos 23 hy_pos, h4p, h2p, hm2p, hm4p]
      rw [hd_eq]; exact imax4_eq
    rcases hmax with hk | hk | hk | hk
    ·
      refine ⟨(x + 0, y + 0, 11), adj_of_mem_E (s := 23) (s' := 11) (dx := 0) (dy := 0) (by decide) (by decide), ?_⟩
      exact descent_close (adj_of_mem_E (s := 23) (s' := 11) (dx := 0) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + 0) 11 (d - 1)).mpr (by rcases c_eval_11 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
    ·
      refine ⟨(x + 0, y + 0, 11), adj_of_mem_E (s := 23) (s' := 11) (dx := 0) (dy := 0) (by decide) (by decide), ?_⟩
      exact descent_close (adj_of_mem_E (s := 23) (s' := 11) (dx := 0) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + 0) 11 (d - 1)).mpr (by rcases c_eval_11 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
    ·
      refine ⟨(x + 0, y + 0, 22), adj_of_mem_E (s := 23) (s' := 22) (dx := 0) (dy := 0) (by decide) (by decide), ?_⟩
      exact descent_close (adj_of_mem_E (s := 23) (s' := 22) (dx := 0) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + 0) 22 (d - 1)).mpr (by rcases c_eval_22 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
    ·
      refine ⟨(x + 0, y + 0, 22), adj_of_mem_E (s := 23) (s' := 22) (dx := 0) (dy := 0) (by decide) (by decide), ?_⟩
      exact descent_close (adj_of_mem_E (s := 23) (s' := 22) (dx := 0) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + 0) 22 (d - 1)).mpr (by rcases c_eval_22 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
  · by_cases hy_neg : y ≤ -1
    · set F0 : ℤ := 4 * x + (-3 * y + -2)
      set F1 : ℤ := 2 * x + (-6 * y + 0)
      set F2 : ℤ := -2 * x + (-6 * y + 2)
      set F3 : ℤ := -4 * x + (-3 * y + 4)
      have hmax : d = F0 ∨ d = F1 ∨ d = F2 ∨ d = F3 := by
        have hd_eq : d = imax (imax F0 F1) (imax F2 F3) := by
          change distF (x, y, 23) = _; unfold distF
          rw [A4_neg 23 hy_neg, A2_neg 23 hy_neg, Am2_neg 23 hy_neg, Am4_neg 23 hy_neg, h4n, h2n, hm2n, hm4n]
        rw [hd_eq]; exact imax4_eq
      rcases hmax with hk | hk | hk | hk
      ·
        refine ⟨(x + 0, y + 0, 14), adj_of_mem_E (s := 23) (s' := 14) (dx := 0) (dy := 0) (by decide) (by decide), ?_⟩
        exact descent_close (adj_of_mem_E (s := 23) (s' := 14) (dx := 0) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + 0) 14 (d - 1)).mpr (by rcases c_eval_14 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
      ·
        refine ⟨(x + 0, y + 0, 14), adj_of_mem_E (s := 23) (s' := 14) (dx := 0) (dy := 0) (by decide) (by decide), ?_⟩
        exact descent_close (adj_of_mem_E (s := 23) (s' := 14) (dx := 0) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + 0) 14 (d - 1)).mpr (by rcases c_eval_14 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
      ·
        refine ⟨(x + 0, y + 0, 19), adj_of_mem_E (s := 23) (s' := 19) (dx := 0) (dy := 0) (by decide) (by decide), ?_⟩
        exact descent_close (adj_of_mem_E (s := 23) (s' := 19) (dx := 0) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + 0) 19 (d - 1)).mpr (by rcases c_eval_19 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
      ·
        refine ⟨(x + 0, y + 0, 19), adj_of_mem_E (s := 23) (s' := 19) (dx := 0) (dy := 0) (by decide) (by decide), ?_⟩
        exact descent_close (adj_of_mem_E (s := 23) (s' := 19) (dx := 0) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + 0) 19 (d - 1)).mpr (by rcases c_eval_19 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
    · have hy0 : y = 0 := by omega
      set F0 : ℤ := 4 * x + -2
      set F1 : ℤ := 2 * x + 0
      set F2 : ℤ := -2 * x + 2
      set F3 : ℤ := -4 * x + 4
      have hmax : d = F0 ∨ d = F1 ∨ d = F2 ∨ d = F3 := by
        have ha4 : A4 0 23 = -2 := by decide
        have ha2 : A2 0 23 = 0 := by decide
        have ham2 : Am2 0 23 = 2 := by decide
        have ham4 : Am4 0 23 = 4 := by decide
        have hd_eq : d = imax (imax F0 F1) (imax F2 F3) := by
          change distF (x, y, 23) = _; rw [hy0]; unfold distF; dsimp only
          rw [ha4, ha2, ham2, ham4]
        rw [hd_eq]; exact imax4_eq
      rcases hmax with hk | hk | hk | hk
      ·
        refine ⟨(x + 0, y + 0, 14), adj_of_mem_E (s := 23) (s' := 14) (dx := 0) (dy := 0) (by decide) (by decide), ?_⟩
        exact descent_close (adj_of_mem_E (s := 23) (s' := 14) (dx := 0) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + 0) 14 (d - 1)).mpr (by rcases c_eval_14 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
      ·
        refine ⟨(x + 0, y + 0, 14), adj_of_mem_E (s := 23) (s' := 14) (dx := 0) (dy := 0) (by decide) (by decide), ?_⟩
        exact descent_close (adj_of_mem_E (s := 23) (s' := 14) (dx := 0) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + 0) 14 (d - 1)).mpr (by rcases c_eval_14 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))
      · exfalso; omega
      ·
        refine ⟨(x + 0, y + 0, 19), adj_of_mem_E (s := 23) (s' := 19) (dx := 0) (dy := 0) (by decide) (by decide), ?_⟩
        exact descent_close (adj_of_mem_E (s := 23) (s' := 19) (dx := 0) (dy := 0) (by decide) (by decide)) ((distF_le_iff (x + 0) (y + 0) 19 (d - 1)).mpr (by rcases c_eval_19 with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩; simp only [h1,h2,h3,h4,h5,h6,h7,h8]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))

private lemma exists_descent (v : ℤ × ℤ × Fin 24) (hpos : 0 < distF v) :
    ∃ u : ℤ × ℤ × Fin 24, G.Adj v u ∧ distF u + 1 = distF v := by
  rcases v with ⟨x, y, s⟩
  rcases fin_cases_K s with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact descent_0 x y hpos
  · exact descent_1 x y hpos
  · exact descent_2 x y hpos
  · exact descent_3 x y hpos
  · exact descent_4 x y hpos
  · exact descent_5 x y hpos
  · exact descent_6 x y hpos
  · exact descent_7 x y hpos
  · exact descent_8 x y hpos
  · exact descent_9 x y hpos
  · exact descent_10 x y hpos
  · exact descent_11 x y hpos
  · exact descent_12 x y hpos
  · exact descent_13 x y hpos
  · exact descent_14 x y hpos
  · exact descent_15 x y hpos
  · exact descent_16 x y hpos
  · exact descent_17 x y hpos
  · exact descent_18 x y hpos
  · exact descent_19 x y hpos
  · exact descent_20 x y hpos
  · exact descent_21 x y hpos
  · exact descent_22 x y hpos
  · exact descent_23 x y hpos

private lemma exists_walk_of_distF (n : ℕ) :
    ∀ v : ℤ × ℤ × Fin 24, distF v = (n : ℤ) → ∃ p : G.Walk v0 v, p.length = n := by
  induction n with
  | zero =>
    intro v hv
    have hv0 : v = v0 := (distF_eq_zero_iff v).mp (by simpa using hv)
    subst hv0; exact ⟨.nil, rfl⟩
  | succ n ih =>
    intro v hv
    have hpos : 0 < distF v := by omega
    rcases exists_descent v hpos with ⟨u, hadj, hu⟩
    rcases ih u (by omega) with ⟨p, hp⟩
    exact ⟨p.append (.cons hadj.symm .nil), by simp only [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil, hp]⟩

private lemma dist_eq_distF (v : ℤ × ℤ × Fin 24) : (G.dist v0 v : ℤ) = distF v := by
  have hnn := distF_nonneg v
  set n := (distF v).toNat
  have hn : distF v = (n : ℤ) := by omega
  rcases exists_walk_of_distF n v hn with ⟨p, hp⟩
  have hle : G.dist v0 v ≤ n := hp ▸ G.dist_le p
  have hreach : G.Reachable v0 v := ⟨p⟩
  rcases hreach.exists_walk_length_eq_dist with ⟨q, hq⟩
  have hge := distF_walk_le q
  rw [distF_v0, hq] at hge; omega

private def U (n : ℕ) (s : Fin 24) (y : ℤ) : ℤ :=
  imin (((n : ℤ) - A4 y s) / 4) (((n : ℤ) - A2 y s) / 2)

private def L (n : ℕ) (s : Fin 24) (y : ℤ) : ℤ :=
  imax (-(((n : ℤ) - Am4 y s) / 4)) (-(((n : ℤ) - Am2 y s) / 2))

private def rowCount (n : ℕ) (s : Fin 24) (y : ℤ) : ℕ := (U n s y + 1 - L n s y).toNat
private def diffRow (n : ℕ) (s : Fin 24) (y : ℤ) : ℕ := rowCount n s y - rowCount (n - 1) s y

private lemma distF_bound_y (n : ℕ) (s : Fin 24) (x y : ℤ) (h : distF (x, y, s) ≤ (n : ℤ)) :
    -((n / 6 : ℕ) : ℤ) - 2 ≤ y ∧ y ≤ ((n / 6 : ℕ) : ℤ) + 2 := by
  have h8 := (distF_le_iff x y s n).mp h
  rcases fin_cases_K s with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rcases c_eval_0 with ⟨h1, h2, h3, h4, h5, h6, h7, h8'⟩; simp only [h1, h2, h3, h4, h5, h6, h7, h8'] at h8; omega
  · rcases c_eval_1 with ⟨h1, h2, h3, h4, h5, h6, h7, h8'⟩; simp only [h1, h2, h3, h4, h5, h6, h7, h8'] at h8; omega
  · rcases c_eval_2 with ⟨h1, h2, h3, h4, h5, h6, h7, h8'⟩; simp only [h1, h2, h3, h4, h5, h6, h7, h8'] at h8; omega
  · rcases c_eval_3 with ⟨h1, h2, h3, h4, h5, h6, h7, h8'⟩; simp only [h1, h2, h3, h4, h5, h6, h7, h8'] at h8; omega
  · rcases c_eval_4 with ⟨h1, h2, h3, h4, h5, h6, h7, h8'⟩; simp only [h1, h2, h3, h4, h5, h6, h7, h8'] at h8; omega
  · rcases c_eval_5 with ⟨h1, h2, h3, h4, h5, h6, h7, h8'⟩; simp only [h1, h2, h3, h4, h5, h6, h7, h8'] at h8; omega
  · rcases c_eval_6 with ⟨h1, h2, h3, h4, h5, h6, h7, h8'⟩; simp only [h1, h2, h3, h4, h5, h6, h7, h8'] at h8; omega
  · rcases c_eval_7 with ⟨h1, h2, h3, h4, h5, h6, h7, h8'⟩; simp only [h1, h2, h3, h4, h5, h6, h7, h8'] at h8; omega
  · rcases c_eval_8 with ⟨h1, h2, h3, h4, h5, h6, h7, h8'⟩; simp only [h1, h2, h3, h4, h5, h6, h7, h8'] at h8; omega
  · rcases c_eval_9 with ⟨h1, h2, h3, h4, h5, h6, h7, h8'⟩; simp only [h1, h2, h3, h4, h5, h6, h7, h8'] at h8; omega
  · rcases c_eval_10 with ⟨h1, h2, h3, h4, h5, h6, h7, h8'⟩; simp only [h1, h2, h3, h4, h5, h6, h7, h8'] at h8; omega
  · rcases c_eval_11 with ⟨h1, h2, h3, h4, h5, h6, h7, h8'⟩; simp only [h1, h2, h3, h4, h5, h6, h7, h8'] at h8; omega
  · rcases c_eval_12 with ⟨h1, h2, h3, h4, h5, h6, h7, h8'⟩; simp only [h1, h2, h3, h4, h5, h6, h7, h8'] at h8; omega
  · rcases c_eval_13 with ⟨h1, h2, h3, h4, h5, h6, h7, h8'⟩; simp only [h1, h2, h3, h4, h5, h6, h7, h8'] at h8; omega
  · rcases c_eval_14 with ⟨h1, h2, h3, h4, h5, h6, h7, h8'⟩; simp only [h1, h2, h3, h4, h5, h6, h7, h8'] at h8; omega
  · rcases c_eval_15 with ⟨h1, h2, h3, h4, h5, h6, h7, h8'⟩; simp only [h1, h2, h3, h4, h5, h6, h7, h8'] at h8; omega
  · rcases c_eval_16 with ⟨h1, h2, h3, h4, h5, h6, h7, h8'⟩; simp only [h1, h2, h3, h4, h5, h6, h7, h8'] at h8; omega
  · rcases c_eval_17 with ⟨h1, h2, h3, h4, h5, h6, h7, h8'⟩; simp only [h1, h2, h3, h4, h5, h6, h7, h8'] at h8; omega
  · rcases c_eval_18 with ⟨h1, h2, h3, h4, h5, h6, h7, h8'⟩; simp only [h1, h2, h3, h4, h5, h6, h7, h8'] at h8; omega
  · rcases c_eval_19 with ⟨h1, h2, h3, h4, h5, h6, h7, h8'⟩; simp only [h1, h2, h3, h4, h5, h6, h7, h8'] at h8; omega
  · rcases c_eval_20 with ⟨h1, h2, h3, h4, h5, h6, h7, h8'⟩; simp only [h1, h2, h3, h4, h5, h6, h7, h8'] at h8; omega
  · rcases c_eval_21 with ⟨h1, h2, h3, h4, h5, h6, h7, h8'⟩; simp only [h1, h2, h3, h4, h5, h6, h7, h8'] at h8; omega
  · rcases c_eval_22 with ⟨h1, h2, h3, h4, h5, h6, h7, h8'⟩; simp only [h1, h2, h3, h4, h5, h6, h7, h8'] at h8; omega
  · rcases c_eval_23 with ⟨h1, h2, h3, h4, h5, h6, h7, h8'⟩; simp only [h1, h2, h3, h4, h5, h6, h7, h8'] at h8; omega

private lemma UL_bound_y (n : ℕ) (s : Fin 24) (y : ℤ) (h : L n s y ≤ U n s y) :
    -((n / 6 : ℕ) : ℤ) - 2 ≤ y ∧ y ≤ ((n / 6 : ℕ) : ℤ) + 2 := by
  have hdist : distF (L n s y, y, s) ≤ (n : ℤ) := by
    have hL : L n s y ≤ L n s y := le_refl _
    have h1 : -(((n : ℤ) - Am4 y s) / 4) ≤ L n s y ∧ -(((n : ℤ) - Am2 y s) / 2) ≤ L n s y := imax_le_iff.mp hL
    have h2 : L n s y ≤ ((n : ℤ) - A4 y s) / 4 ∧ L n s y ≤ ((n : ℤ) - A2 y s) / 2 := le_imin_iff.mp h
    unfold distF; simp only [imax_le_iff]; refine ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
  exact distF_bound_y n s (L n s y) y hdist

private lemma distF_le_iff_UL (n : ℕ) (s : Fin 24) (x y : ℤ) :
    distF (x, y, s) ≤ (n : ℤ) ↔ L n s y ≤ x ∧ x ≤ U n s y := by
  unfold distF L U; simp only [imax_le_iff, le_imin_iff]
  constructor
  · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩; refine ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
  · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩; refine ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩

private noncomputable def ballFinset (n : ℕ) : Finset (ℤ × ℤ × Fin 24) :=
  ((Finset.univ : Finset (Fin 24)).sigma fun s =>
    (Finset.Icc (-((n / 6 : ℕ) : ℤ) - 2) (((n / 6 : ℕ) : ℤ) + 2)).sigma fun y =>
      Finset.Icc (L n s y) (U n s y)).image (fun t => (t.2.2, t.2.1, t.1))

private lemma mem_ballFinset (n : ℕ) (v : ℤ × ℤ × Fin 24) :
    v ∈ ballFinset n ↔ distF v ≤ (n : ℤ) := by
  rcases v with ⟨x, y, s⟩
  simp only [ballFinset, Finset.mem_image, Finset.mem_sigma, Finset.mem_univ, true_and,
    Finset.mem_Icc, Prod.mk.injEq, Sigma.exists]
  constructor
  · rintro ⟨s', y', x', ⟨_, hx⟩, rfl, rfl, rfl⟩
    exact (distF_le_iff_UL n s' x' y').mpr hx
  · intro h
    have hy := distF_bound_y n s x y h
    exact ⟨s, y, x, ⟨hy, (distF_le_iff_UL n s x y).mp h⟩, rfl, rfl, rfl⟩

private noncomputable def S (n : ℕ) : ℕ :=
  ∑ s : Fin 24, ∑ y ∈ Finset.Icc (-((n / 6 : ℕ) : ℤ) - 2) (((n / 6 : ℕ) : ℤ) + 2), rowCount n s y

private lemma ballFinset_card (n : ℕ) : (ballFinset n).card = S n := by
  unfold ballFinset S
  rw [Finset.card_image_of_injective]
  · rw [Finset.card_sigma]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.card_sigma]
    refine Finset.sum_congr rfl fun y _ => ?_
    unfold rowCount; rw [Int.card_Icc]
  · rintro ⟨s1, y1, x1⟩ ⟨s2, y2, x2⟩ h
    simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩; rfl

private lemma a_zero : a 0 = 1 := by
  have hset : {v : ℤ × ℤ × Fin 24 | G.dist v0 v = 0} = ({v0} : Finset (ℤ × ℤ × Fin 24)) := by
    ext v; simp only [Set.mem_ofPred_eq, Finset.coe_singleton, Set.mem_singleton_iff]
    rw [← distF_eq_zero_iff, ← dist_eq_distF]; exact Int.natCast_eq_zero.symm
  unfold a; rw [hset, Set.ncard_coe_finset]; simp

private lemma S_add_a (n : ℕ) (hn : 1 ≤ n) : S (n - 1) + a n = S n := by
  let sph := (ballFinset n).filter (fun v => distF v = (n : ℤ))
  have hset : {v : ℤ × ℤ × Fin 24 | G.dist v0 v = n} = (sph : Set (ℤ × ℤ × Fin 24)) := by
    ext v; simp only [Set.mem_ofPred_eq, Finset.mem_coe, sph, Finset.mem_filter, mem_ballFinset]
    constructor
    · intro h; have hd := dist_eq_distF v; rw [h] at hd; exact ⟨by omega, hd.symm⟩
    · intro h; have hd := dist_eq_distF v; omega
  have ha : a n = sph.card := by unfold a; rw [hset, Set.ncard_coe_finset]
  have hunion : ballFinset (n - 1) ∪ sph = ballFinset n := by
    ext v; simp only [Finset.mem_union, sph, Finset.mem_filter, mem_ballFinset]; omega
  have hdisj : Disjoint (ballFinset (n - 1)) sph := by
    rw [Finset.disjoint_left]; intro v hv1 hv2
    simp only [sph, Finset.mem_filter, mem_ballFinset] at hv1 hv2; omega
  rw [← ballFinset_card (n - 1), ← ballFinset_card n, ha, ← Finset.card_union_of_disjoint hdisj, hunion]

private lemma rowCount_mono (n : ℕ) (hn : 1 ≤ n) (s : Fin 24) (y : ℤ) :
    rowCount (n - 1) s y ≤ rowCount n s y := by
  unfold rowCount U L imin imax; split_ifs <;> omega

private lemma rowCount_zero_of_abs_gt (n : ℕ) (s : Fin 24) (y : ℤ) (hy : ((n / 6 : ℕ) : ℤ) + 2 < |y|) :
    rowCount n s y = 0 := by
  unfold rowCount
  have hlt : U n s y < L n s y := by
    by_contra hle; have hle' : L n s y ≤ U n s y := not_lt.mp hle
    have hb := UL_bound_y n s y hle'; cases abs_cases y <;> omega
  omega

private lemma diffRow_zero_outside (m : ℕ) (hm : 1 ≤ m) (s : Fin 24) (y : ℤ) (hy : ((m / 6 : ℕ) : ℤ) + 2 < |y|) :
    diffRow m s y = 0 := by
  unfold diffRow
  rw [rowCount_zero_of_abs_gt m s y hy, rowCount_zero_of_abs_gt (m - 1) s y (by omega)]

private noncomputable def aEval (n : ℕ) : ℕ :=
  if n = 0 then 1 else ∑ s : Fin 24, ∑ y ∈ Finset.Icc (-((n / 6 : ℕ) : ℤ) - 2) (((n / 6 : ℕ) : ℤ) + 2), diffRow n s y

private lemma a_eq_aEval (n : ℕ) : a n = aEval n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [aEval, a_zero]
  · have hne : n ≠ 0 := by omega
    simp only [aEval, hne, ↓reduceIte]
    have hSa := S_add_a n hn
    have hSprev : S (n - 1) = ∑ s : Fin 24, ∑ y ∈ Finset.Icc (-((n / 6 : ℕ) : ℤ) - 2) (((n / 6 : ℕ) : ℤ) + 2), rowCount (n - 1) s y := by
      unfold S
      refine Finset.sum_congr rfl fun s _ => ?_
      refine Finset.sum_subset (fun y hy => by simp only [Finset.mem_Icc] at hy ⊢; omega) ?_
      intro y hy hnot; simp only [Finset.mem_Icc] at hy hnot
      apply rowCount_zero_of_abs_gt; cases abs_cases y <;> omega
    have hsum_add : S (n - 1) + ∑ s : Fin 24, ∑ y ∈ Finset.Icc (-((n / 6 : ℕ) : ℤ) - 2) (((n / 6 : ℕ) : ℤ) + 2), diffRow n s y = S n := by
      rw [hSprev]; unfold S; rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun y _ => ?_
      unfold diffRow; have := rowCount_mono n hn s y; omega
    omega

private lemma c_bounds (s : Fin 24) :
    (c_4p s + c_m4p s ≤ 2) ∧ (c_2p s + c_m2p s ≤ 4) ∧
    (c_4p s + 2 * c_m2p s ≤ 4) ∧ (c_m4p s + 2 * c_2p s ≤ 6) ∧
    (c_4n s + c_m4n s ≤ 4) ∧ (c_2n s + c_m2n s ≤ 7) ∧
    (c_4n s + 2 * c_m2n s ≤ 8) ∧ (c_m4n s + 2 * c_2n s ≤ 10) ∧
    (-4 ≤ 2 * c_2p s - c_4p s ∧ 2 * c_2p s - c_4p s ≤ 4) ∧
    (-6 ≤ 2 * c_m2p s - c_m4p s ∧ 2 * c_m2p s - c_m4p s ≤ 3) ∧
    (-3 ≤ 2 * c_2n s - c_4n s ∧ 2 * c_2n s - c_4n s ≤ 6) ∧
    (-4 ≤ 2 * c_m2n s - c_m4n s ∧ 2 * c_m2n s - c_m4n s ≤ 4) ∧
    (2 * A2 0 s - A4 0 s ≤ 6) ∧ (2 * Am2 0 s - Am4 0 s ≤ 4) ∧
    (A4 0 s + Am4 0 s ≤ 4) := by
  revert s; decide

private lemma U_shift2_pos (n : ℕ) (s : Fin 24) (y : ℤ) (hy : 1 ≤ y) :
    U (n + 18) s (y + 2) = U n s y + 3 := by
  unfold U; rw [A4_pos s (by omega), A2_pos s (by omega), A4_pos s hy, A2_pos s hy]
  unfold imin; split_ifs <;> omega

private lemma L_shift2_pos (n : ℕ) (s : Fin 24) (y : ℤ) (hy : 1 ≤ y) :
    L (n + 18) s (y + 2) = L n s y - 3 := by
  unfold L; rw [Am4_pos s (by omega), Am2_pos s (by omega), Am4_pos s hy, Am2_pos s hy]
  unfold imax; split_ifs <;> omega

private lemma U_shift2_neg (n : ℕ) (s : Fin 24) (y : ℤ) (hy : y ≤ -1) :
    U (n + 18) s (y - 2) = U n s y + 3 := by
  unfold U; rw [A4_neg s (by omega), A2_neg s (by omega), A4_neg s hy, A2_neg s hy]
  unfold imin; split_ifs <;> omega

private lemma L_shift2_neg (n : ℕ) (s : Fin 24) (y : ℤ) (hy : y ≤ -1) :
    L (n + 18) s (y - 2) = L n s y - 3 := by
  unfold L; rw [Am4_neg s (by omega), Am2_neg s (by omega), Am4_neg s hy, Am2_neg s hy]
  unfold imax; split_ifs <;> omega

private lemma LU_reg1_pos (n : ℕ) (hn : 29 ≤ n) (s : Fin 24) (y : ℤ) (hy1 : 1 ≤ y) (hy2 : y ≤ ((n + 1 : ℕ) : ℤ) / 9 + 1) :
    L n s y ≤ U n s y + 1 := by
  have hb := c_bounds s
  unfold L U; rw [A4_pos s hy1, A2_pos s hy1, Am4_pos s hy1, Am2_pos s hy1]
  rw [imax_le_iff]; constructor <;> (unfold imin; split_ifs <;> omega)

private lemma LU_reg1_neg (n : ℕ) (hn : 29 ≤ n) (s : Fin 24) (y : ℤ) (hy1 : -(((n + 1 : ℕ) : ℤ) / 9 + 1) ≤ y) (hy2 : y ≤ -1) :
    L n s y ≤ U n s y + 1 := by
  have hb := c_bounds s
  unfold L U; rw [A4_neg s hy2, A2_neg s hy2, Am4_neg s hy2, Am2_neg s hy2]
  rw [imax_le_iff]; constructor <;> (unfold imin; split_ifs <;> omega)

private lemma diffRow_reg1_pos (m : ℕ) (hm : 30 ≤ m) (s : Fin 24) (y : ℤ) (hy1 : 1 ≤ y) (hy2 : y ≤ (m : ℤ) / 9 + 1) :
    diffRow (m + 18) s (y + 2) = diffRow m s y := by
  unfold diffRow rowCount
  have hm1 : m + 18 - 1 = (m - 1) + 18 := by omega
  rw [hm1, U_shift2_pos m s y hy1, L_shift2_pos m s y hy1, U_shift2_pos (m - 1) s y hy1, L_shift2_pos (m - 1) s y hy1]
  have h1 := LU_reg1_pos m (by omega) s y hy1 (by omega)
  have h2 := LU_reg1_pos (m - 1) (by omega) s y hy1 (by omega)
  omega

private lemma diffRow_reg1_neg (m : ℕ) (hm : 30 ≤ m) (s : Fin 24) (y : ℤ) (hy1 : -((m : ℤ) / 9 + 1) ≤ y) (hy2 : y ≤ -1) :
    diffRow (m + 18) s (y - 2) = diffRow m s y := by
  unfold diffRow rowCount
  have hm1 : m + 18 - 1 = (m - 1) + 18 := by omega
  rw [hm1, U_shift2_neg m s y hy2, L_shift2_neg m s y hy2, U_shift2_neg (m - 1) s y hy2, L_shift2_neg (m - 1) s y hy2]
  have h1 := LU_reg1_neg m (by omega) s y (by omega) hy2
  have h2 := LU_reg1_neg (m - 1) (by omega) s y (by omega) hy2
  omega

private lemma U_reg2_pos (n : ℕ) (s : Fin 24) (y : ℤ) (hy1 : 1 ≤ y) (hy2 : (n : ℤ) + 10 ≤ 9 * y) :
    U n s y = ((n : ℤ) - (6 * y + c_2p s)) / 2 := by
  have hb := c_bounds s; unfold U; rw [A4_pos s hy1, A2_pos s hy1]; unfold imin; split_ifs <;> omega

private lemma L_reg2_pos (n : ℕ) (s : Fin 24) (y : ℤ) (hy1 : 1 ≤ y) (hy2 : (n : ℤ) + 10 ≤ 9 * y) :
    L n s y = -(((n : ℤ) - (6 * y + c_m2p s)) / 2) := by
  have hb := c_bounds s; unfold L; rw [Am4_pos s hy1, Am2_pos s hy1]; unfold imax; split_ifs <;> omega

private lemma U_reg2_neg (n : ℕ) (s : Fin 24) (y : ℤ) (hy1 : y ≤ -1) (hy2 : (n : ℤ) + 10 ≤ -9 * y) :
    U n s y = ((n : ℤ) - (-6 * y + c_2n s)) / 2 := by
  have hb := c_bounds s; unfold U; rw [A4_neg s hy1, A2_neg s hy1]; unfold imin; split_ifs <;> omega

private lemma L_reg2_neg (n : ℕ) (s : Fin 24) (y : ℤ) (hy1 : y ≤ -1) (hy2 : (n : ℤ) + 10 ≤ -9 * y) :
    L n s y = -(((n : ℤ) - (-6 * y + c_m2n s)) / 2) := by
  have hb := c_bounds s; unfold L; rw [Am4_neg s hy1, Am2_neg s hy1]; unfold imax; split_ifs <;> omega

private lemma diffRow_reg2_pos (m : ℕ) (hm : 30 ≤ m) (s : Fin 24) (y : ℤ) (hy : (m : ℤ) / 9 + 2 ≤ y) :
    diffRow (m + 18) s (y + 3) = diffRow m s y := by
  unfold diffRow rowCount
  have hm1 : m + 18 - 1 = (m - 1) + 18 := by omega
  rw [hm1, U_reg2_pos (m + 18) s (y + 3) (by omega) (by omega), L_reg2_pos (m + 18) s (y + 3) (by omega) (by omega),
      U_reg2_pos ((m - 1) + 18) s (y + 3) (by omega) (by omega), L_reg2_pos ((m - 1) + 18) s (y + 3) (by omega) (by omega),
      U_reg2_pos m s y (by omega) (by omega), L_reg2_pos m s y (by omega) (by omega),
      U_reg2_pos (m - 1) s y (by omega) (by omega), L_reg2_pos (m - 1) s y (by omega) (by omega)]
  have h1 : (((m + 18 : ℕ) : ℤ) - (6 * (y + 3) + c_2p s)) = (m : ℤ) - (6 * y + c_2p s) := by push_cast; ring
  have h2 : (((m + 18 : ℕ) : ℤ) - (6 * (y + 3) + c_m2p s)) = (m : ℤ) - (6 * y + c_m2p s) := by push_cast; ring
  have h3 : (((m - 1 + 18 : ℕ) : ℤ) - (6 * (y + 3) + c_2p s)) = ((m - 1 : ℕ) : ℤ) - (6 * y + c_2p s) := by push_cast; ring
  have h4 : (((m - 1 + 18 : ℕ) : ℤ) - (6 * (y + 3) + c_m2p s)) = ((m - 1 : ℕ) : ℤ) - (6 * y + c_m2p s) := by push_cast; ring
  rw [h1, h2, h3, h4]

private lemma diffRow_reg2_neg (m : ℕ) (hm : 30 ≤ m) (s : Fin 24) (y : ℤ) (hy : y ≤ -((m : ℤ) / 9 + 2)) :
    diffRow (m + 18) s (y - 3) = diffRow m s y := by
  unfold diffRow rowCount
  have hm1 : m + 18 - 1 = (m - 1) + 18 := by omega
  rw [hm1, U_reg2_neg (m + 18) s (y - 3) (by omega) (by omega), L_reg2_neg (m + 18) s (y - 3) (by omega) (by omega),
      U_reg2_neg ((m - 1) + 18) s (y - 3) (by omega) (by omega), L_reg2_neg ((m - 1) + 18) s (y - 3) (by omega) (by omega),
      U_reg2_neg m s y (by omega) (by omega), L_reg2_neg m s y (by omega) (by omega),
      U_reg2_neg (m - 1) s y (by omega) (by omega), L_reg2_neg (m - 1) s y (by omega) (by omega)]
  have h1 : (((m + 18 : ℕ) : ℤ) - (-6 * (y - 3) + c_2n s)) = (m : ℤ) - (-6 * y + c_2n s) := by push_cast; ring
  have h2 : (((m + 18 : ℕ) : ℤ) - (-6 * (y - 3) + c_m2n s)) = (m : ℤ) - (-6 * y + c_m2n s) := by push_cast; ring
  have h3 : (((m - 1 + 18 : ℕ) : ℤ) - (-6 * (y - 3) + c_2n s)) = ((m - 1 : ℕ) : ℤ) - (-6 * y + c_2n s) := by push_cast; ring
  have h4 : (((m - 1 + 18 : ℕ) : ℤ) - (-6 * (y - 3) + c_m2n s)) = ((m - 1 : ℕ) : ℤ) - (-6 * y + c_m2n s) := by push_cast; ring
  rw [h1, h2, h3, h4]

private def bndTerm (m : ℕ) (s : Fin 24) : ℤ :=
  ((diffRow (m + 18) s 0 : ℤ) - (diffRow m s 0 : ℤ)) +
  (diffRow (m + 18) s 1 : ℤ) + (diffRow (m + 18) s 2 : ℤ) +
  (diffRow (m + 18) s ((m : ℤ) / 9 + 4) : ℤ) +
  (diffRow (m + 18) s (-1) : ℤ) + (diffRow (m + 18) s (-2) : ℤ) +
  (diffRow (m + 18) s (-((m : ℤ) / 9 + 4)) : ℤ)

private lemma U_small_y (n : ℕ) (hn : 29 ≤ n) (s : Fin 24) (y : ℤ) (hy1 : -2 ≤ y) (hy2 : y ≤ 2) :
    U n s y = ((n : ℤ) - A4 y s) / 4 := by
  have hb := c_bounds s; unfold U
  interval_cases y
  · rw [A4_neg s (by omega), A2_neg s (by omega)]; unfold imin; split_ifs <;> omega
  · rw [A4_neg s (by omega), A2_neg s (by omega)]; unfold imin; split_ifs <;> omega
  · unfold imin; split_ifs <;> omega
  · rw [A4_pos s (by omega), A2_pos s (by omega)]; unfold imin; split_ifs <;> omega
  · rw [A4_pos s (by omega), A2_pos s (by omega)]; unfold imin; split_ifs <;> omega

private lemma L_small_y (n : ℕ) (hn : 29 ≤ n) (s : Fin 24) (y : ℤ) (hy1 : -2 ≤ y) (hy2 : y ≤ 2) :
    L n s y = -(((n : ℤ) - Am4 y s) / 4) := by
  have hb := c_bounds s; unfold L
  interval_cases y
  · rw [Am4_neg s (by omega), Am2_neg s (by omega)]; unfold imax; split_ifs <;> omega
  · rw [Am4_neg s (by omega), Am2_neg s (by omega)]; unfold imax; split_ifs <;> omega
  · unfold imax; split_ifs <;> omega
  · rw [Am4_pos s (by omega), Am2_pos s (by omega)]; unfold imax; split_ifs <;> omega
  · rw [Am4_pos s (by omega), Am2_pos s (by omega)]; unfold imax; split_ifs <;> omega

private lemma LU_small_y (n : ℕ) (hn : 29 ≤ n) (s : Fin 24) (y : ℤ) (hy1 : -2 ≤ y) (hy2 : y ≤ 2) :
    L n s y ≤ U n s y + 1 := by
  have hb := c_bounds s
  rw [U_small_y n hn s y hy1 hy2, L_small_y n hn s y hy1 hy2]
  interval_cases y
  · rw [A4_neg s (by omega), Am4_neg s (by omega)]; omega
  · rw [A4_neg s (by omega), Am4_neg s (by omega)]; omega
  · omega
  · rw [A4_pos s (by omega), Am4_pos s (by omega)]; omega
  · rw [A4_pos s (by omega), Am4_pos s (by omega)]; omega

private lemma diffRow_per36_small_y (n : ℕ) (hn : 30 ≤ n) (s : Fin 24) (y : ℤ) (hy1 : -2 ≤ y) (hy2 : y ≤ 2) :
    diffRow (n + 36) s y = diffRow n s y := by
  unfold diffRow rowCount
  have h1 := LU_small_y n (by omega) s y hy1 hy2
  have h2 := LU_small_y (n - 1) (by omega) s y hy1 hy2
  rw [U_small_y n (by omega) s y hy1 hy2, L_small_y n (by omega) s y hy1 hy2] at h1 ⊢
  rw [U_small_y (n - 1) (by omega) s y hy1 hy2, L_small_y (n - 1) (by omega) s y hy1 hy2] at h2 ⊢
  rw [U_small_y (n + 36) (by omega) s y hy1 hy2, L_small_y (n + 36) (by omega) s y hy1 hy2,
      U_small_y (n + 36 - 1) (by omega) s y hy1 hy2, L_small_y (n + 36 - 1) (by omega) s y hy1 hy2]
  omega

private lemma U_shift4_pos (n : ℕ) (s : Fin 24) (y : ℤ) (hy : 1 ≤ y) :
    U (n + 36) s (y + 4) = U n s y + 6 := by
  unfold U; rw [A4_pos s (by omega), A2_pos s (by omega), A4_pos s hy, A2_pos s hy]
  unfold imin; split_ifs <;> omega

private lemma L_shift4_pos (n : ℕ) (s : Fin 24) (y : ℤ) (hy : 1 ≤ y) :
    L (n + 36) s (y + 4) = L n s y - 6 := by
  unfold L; rw [Am4_pos s (by omega), Am2_pos s (by omega), Am4_pos s hy, Am2_pos s hy]
  unfold imax; split_ifs <;> omega

private lemma U_shift4_neg (n : ℕ) (s : Fin 24) (y : ℤ) (hy : y ≤ -1) :
    U (n + 36) s (y - 4) = U n s y + 6 := by
  unfold U; rw [A4_neg s (by omega), A2_neg s (by omega), A4_neg s hy, A2_neg s hy]
  unfold imin; split_ifs <;> omega

private lemma L_shift4_neg (n : ℕ) (s : Fin 24) (y : ℤ) (hy : y ≤ -1) :
    L (n + 36) s (y - 4) = L n s y - 6 := by
  unfold L; rw [Am4_neg s (by omega), Am2_neg s (by omega), Am4_neg s hy, Am2_neg s hy]
  unfold imax; split_ifs <;> omega

private lemma LU_cutp (m n : ℕ) (hm : 30 ≤ m) (hn : m + 17 ≤ n) (s : Fin 24) :
    L n s ((m : ℤ) / 9 + 4) ≤ U n s ((m : ℤ) / 9 + 4) + 1 := by
  have hb := c_bounds s; unfold L U
  rw [A4_pos s (by omega), A2_pos s (by omega), Am4_pos s (by omega), Am2_pos s (by omega)]
  rw [imax_le_iff]; constructor <;> (unfold imin; split_ifs <;> omega)

private lemma LU_cutn (m n : ℕ) (hm : 30 ≤ m) (hn : m + 17 ≤ n) (s : Fin 24) :
    L n s (-((m : ℤ) / 9 + 4)) ≤ U n s (-((m : ℤ) / 9 + 4)) + 1 := by
  have hb := c_bounds s; unfold L U
  rw [A4_neg s (by omega), A2_neg s (by omega), Am4_neg s (by omega), Am2_neg s (by omega)]
  rw [imax_le_iff]; constructor <;> (unfold imin; split_ifs <;> omega)

private lemma diffRow_per36_cutp (m : ℕ) (hm : 30 ≤ m) (s : Fin 24) :
    diffRow (m + 36 + 18) s (((m + 36 : ℕ) : ℤ) / 9 + 4) = diffRow (m + 18) s ((m : ℤ) / 9 + 4) := by
  have hy_eq : ((m + 36 : ℕ) : ℤ) / 9 + 4 = ((m : ℤ) / 9 + 4) + 4 := by omega
  have hm0 : m + 36 + 18 = (m + 18) + 36 := by omega
  have hm1 : m + 36 + 18 - 1 = (m + 18 - 1) + 36 := by omega
  unfold diffRow rowCount; rw [hy_eq, hm1, hm0]
  rw [U_shift4_pos (m + 18) s _ (by omega), L_shift4_pos (m + 18) s _ (by omega),
      U_shift4_pos (m + 18 - 1) s _ (by omega), L_shift4_pos (m + 18 - 1) s _ (by omega)]
  have h1 := LU_cutp m (m + 18) hm (by omega) s
  have h2 := LU_cutp m (m + 18 - 1) hm (by omega) s
  omega

private lemma diffRow_per36_cutn (m : ℕ) (hm : 30 ≤ m) (s : Fin 24) :
    diffRow (m + 36 + 18) s (-(((m + 36 : ℕ) : ℤ) / 9 + 4)) = diffRow (m + 18) s (-((m : ℤ) / 9 + 4)) := by
  have hy_eq : -(((m + 36 : ℕ) : ℤ) / 9 + 4) = (-((m : ℤ) / 9 + 4)) - 4 := by omega
  have hm0 : m + 36 + 18 = (m + 18) + 36 := by omega
  have hm1 : m + 36 + 18 - 1 = (m + 18 - 1) + 36 := by omega
  unfold diffRow rowCount; rw [hy_eq, hm1, hm0]
  rw [U_shift4_neg (m + 18) s _ (by omega), L_shift4_neg (m + 18) s _ (by omega),
      U_shift4_neg (m + 18 - 1) s _ (by omega), L_shift4_neg (m + 18 - 1) s _ (by omega)]
  have h1 := LU_cutn m (m + 18) hm (by omega) s
  have h2 := LU_cutn m (m + 18 - 1) hm (by omega) s
  omega

private lemma bndTerm_per36 (m : ℕ) (hm : 30 ≤ m) (s : Fin 24) : bndTerm (m + 36) s = bndTerm m s := by
  unfold bndTerm
  have h0m18 : m + 36 + 18 = (m + 18) + 36 := by omega
  rw [diffRow_per36_cutp m hm s, diffRow_per36_cutn m hm s, h0m18,
      diffRow_per36_small_y (m + 18) (by omega) s 0 (by omega) (by omega),
      diffRow_per36_small_y m hm s 0 (by omega) (by omega),
      diffRow_per36_small_y (m + 18) (by omega) s 1 (by omega) (by omega),
      diffRow_per36_small_y (m + 18) (by omega) s 2 (by omega) (by omega),
      diffRow_per36_small_y (m + 18) (by omega) s (-1) (by omega) (by omega),
      diffRow_per36_small_y (m + 18) (by omega) s (-2) (by omega) (by omega)]

private def bndSumList (m : ℕ) : ℤ := ((List.finRange 24).map (bndTerm m)).sum

private lemma sum_bndTerm_eq (m : ℕ) : (∑ s : Fin 24, bndTerm m s) = bndSumList m := by
  unfold bndSumList; rw [← Fin.sum_univ_def]

private lemma bndSumList_base : (List.range 36).all (fun r => decide (bndSumList (30 + r) = 96)) = true := by decide

private lemma sum_bndTerm_const (m : ℕ) (hm : 30 ≤ m) : (∑ s : Fin 24, bndTerm m s) = 96 := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hlt : m < 30 + 36
    · rw [sum_bndTerm_eq]
      have hmem : m - 30 ∈ List.range 36 := List.mem_range.mpr (by omega)
      have hok := of_decide_eq_true (List.all_eq_true.mp bndSumList_base (m - 30) hmem)
      rwa [show 30 + (m - 30) = m by omega] at hok
    · have heq : (∑ s : Fin 24, bndTerm m s) = ∑ s : Fin 24, bndTerm (m - 36) s := by
        refine Finset.sum_congr rfl fun s _ => ?_
        have h := bndTerm_per36 (m - 36) (by omega) s
        rwa [show m - 36 + 36 = m by omega] at h
      rw [heq]; exact ih (m - 36) (by omega) (by omega)

private lemma aEval_step_18 (m : ℕ) (hm : 30 ≤ m) : (aEval (m + 18) : ℤ) = (aEval m : ℤ) + 96 := by
  have hm1 : m ≠ 0 := by omega
  have hm2 : m + 18 ≠ 0 := by omega
  simp only [aEval, hm1, hm2, ↓reduceIte, Nat.cast_sum]
  rw [← sum_bndTerm_const m hm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  set M : ℤ := ((m / 6 : ℕ) : ℤ) + 2
  set M' : ℤ := (((m + 18) / 6 : ℕ) : ℤ) + 2
  set c : ℤ := (m : ℤ) / 9 + 1
  have hM' : M' = M + 3 := by omega
  have hc_lt : c + 1 ≤ M := by omega
  have hc_ge : 1 ≤ c := by omega
  have hsplit_m : ∀ f : ℤ → ℤ, (∑ y ∈ Finset.Icc (-M) M, f y) =
      (∑ y ∈ Finset.Icc (-M) (-(c + 1)), f y) + (∑ y ∈ Finset.Icc (-c) (-1), f y) + f 0 +
      (∑ y ∈ Finset.Icc 1 c, f y) + (∑ y ∈ Finset.Icc (c + 1) M, f y) := by
    intro f
    have h1 : Finset.Icc (-M) M = (Finset.Icc (-M) (-(c + 1)) ∪ Finset.Icc (-c) (-1)) ∪ (insert 0 (Finset.Icc 1 c ∪ Finset.Icc (c + 1) M)) := by
      ext y; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_insert]; omega
    rw [h1, Finset.sum_union (by rw [Finset.disjoint_left]; intro y h1 h2; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_insert] at h1 h2; omega),
        Finset.sum_union (by rw [Finset.disjoint_left]; intro y h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega),
        Finset.sum_insert (by simp only [Finset.mem_union, Finset.mem_Icc]; omega),
        Finset.sum_union (by rw [Finset.disjoint_left]; intro y h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega)]; ring
  have hsplit_m' : ∀ f : ℤ → ℤ, (∑ y ∈ Finset.Icc (-M') M', f y) =
      (∑ y ∈ Finset.Icc (-M') (-(c + 4)), f y) + f (-(c + 3)) + (∑ y ∈ Finset.Icc (-(c + 2)) (-3), f y) +
      f (-2) + f (-1) + f 0 + f 1 + f 2 + (∑ y ∈ Finset.Icc 3 (c + 2), f y) + f (c + 3) + (∑ y ∈ Finset.Icc (c + 4) M', f y) := by
    intro f
    have hU : Finset.Icc (-M') M' =
        (Finset.Icc (-M') (-(c + 4)) ∪ insert (-(c + 3)) (Finset.Icc (-(c + 2)) (-3))) ∪
        (insert (-2) (insert (-1) (insert 0 (insert 1 (insert 2 (Finset.Icc 3 (c + 2) ∪ insert (c + 3) (Finset.Icc (c + 4) M'))))))) := by
      ext y; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_insert]; omega
    rw [hU,
        Finset.sum_union (by rw [Finset.disjoint_left]; intro y h1 h2; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_insert] at h1 h2; omega),
        Finset.sum_union (by rw [Finset.disjoint_left]; intro y h1 h2; simp only [Finset.mem_Icc, Finset.mem_insert] at h1 h2; omega),
        Finset.sum_insert (by simp only [Finset.mem_Icc]; omega),
        Finset.sum_insert (by simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_insert]; omega),
        Finset.sum_insert (by simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_insert]; omega),
        Finset.sum_insert (by simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_insert]; omega),
        Finset.sum_insert (by simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_insert]; omega),
        Finset.sum_insert (by simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_insert]; omega),
        Finset.sum_union (by rw [Finset.disjoint_left]; intro y h1 h2; simp only [Finset.mem_Icc, Finset.mem_insert] at h1 h2; omega),
        Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]; ring
  have hI1p : (∑ y ∈ Finset.Icc 3 (c + 2), (diffRow (m + 18) s y : ℤ)) = ∑ y ∈ Finset.Icc 1 c, (diffRow m s y : ℤ) := by
    symm; refine Finset.sum_bij (fun y _ => y + 2) (fun y hy => by simp only [Finset.mem_Icc] at hy ⊢; omega)
      (fun _ _ _ _ h => by omega) (fun y hy => ⟨y - 2, by simp only [Finset.mem_Icc] at hy ⊢; omega, by ring⟩)
      (fun y hy => by simp only [Finset.mem_Icc] at hy; exact_mod_cast (diffRow_reg1_pos m hm s y hy.1 hy.2).symm)
  have hI2p : (∑ y ∈ Finset.Icc (c + 4) M', (diffRow (m + 18) s y : ℤ)) = ∑ y ∈ Finset.Icc (c + 1) M, (diffRow m s y : ℤ) := by
    symm; refine Finset.sum_bij (fun y _ => y + 3) (fun y hy => by simp only [Finset.mem_Icc] at hy ⊢; omega)
      (fun _ _ _ _ h => by omega) (fun y hy => ⟨y - 3, by simp only [Finset.mem_Icc] at hy ⊢; omega, by ring⟩)
      (fun y hy => by simp only [Finset.mem_Icc] at hy; exact_mod_cast (diffRow_reg2_pos m hm s y (by omega)).symm)
  have hI1n : (∑ y ∈ Finset.Icc (-(c + 2)) (-3), (diffRow (m + 18) s y : ℤ)) = ∑ y ∈ Finset.Icc (-c) (-1), (diffRow m s y : ℤ) := by
    symm; refine Finset.sum_bij (fun y _ => y - 2) (fun y hy => by simp only [Finset.mem_Icc] at hy ⊢; omega)
      (fun _ _ _ _ h => by omega) (fun y hy => ⟨y + 2, by simp only [Finset.mem_Icc] at hy ⊢; omega, by ring⟩)
      (fun y hy => by simp only [Finset.mem_Icc] at hy; exact_mod_cast (diffRow_reg1_neg m hm s y hy.1 hy.2).symm)
  have hI2n : (∑ y ∈ Finset.Icc (-M') (-(c + 4)), (diffRow (m + 18) s y : ℤ)) = ∑ y ∈ Finset.Icc (-M) (-(c + 1)), (diffRow m s y : ℤ) := by
    symm; refine Finset.sum_bij (fun y _ => y - 3) (fun y hy => by simp only [Finset.mem_Icc] at hy ⊢; omega)
      (fun _ _ _ _ h => by omega) (fun y hy => ⟨y + 3, by simp only [Finset.mem_Icc] at hy ⊢; omega, by ring⟩)
      (fun y hy => by simp only [Finset.mem_Icc] at hy; exact_mod_cast (diffRow_reg2_neg m hm s y (by omega)).symm)
  have hneg_m : -((m / 6 : ℕ) : ℤ) - 2 = -M := by omega
  have hneg_m' : -(((m + 18) / 6 : ℕ) : ℤ) - 2 = -M' := by omega
  rw [hneg_m, hneg_m', hsplit_m (fun y => (diffRow m s y : ℤ)), hsplit_m' (fun y => (diffRow (m + 18) s y : ℤ)),
      hI1p, hI2p, hI1n, hI2n]
  unfold bndTerm
  have hc3 : c + 3 = (m : ℤ) / 9 + 4 := by omega
  rw [hc3]; ring

private lemma a_step_const (m : ℕ) (hm : 30 ≤ m) : (a (m + 18) : ℤ) = (a m : ℤ) + 96 := by
  rw [a_eq_aEval, a_eq_aEval]; exact aEval_step_18 m hm

private def sumY (n : ℕ) (s : Fin 24) : ℕ → ℤ → ℕ
  | 0, _ => 0
  | k + 1, y => diffRow n s y + sumY n s k (y + 1)

private lemma sumY_eq_Icc (n : ℕ) (s : Fin 24) (k : ℕ) (y0 : ℤ) :
    sumY n s k y0 = ∑ y ∈ Finset.Icc y0 (y0 + (k : ℤ) - 1), diffRow n s y := by
  induction k generalizing y0 with
  | zero =>
    have hemp : Finset.Icc y0 (y0 + (0 : ℕ) - 1) = ∅ := by ext y; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
    rw [hemp]; simp [sumY]
  | succ k ih =>
    simp only [sumY]
    have hins : Finset.Icc y0 (y0 + ((k + 1 : ℕ) : ℤ) - 1) = insert y0 (Finset.Icc (y0 + 1) ((y0 + 1) + (k : ℤ) - 1)) := by
      ext y; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hins, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ih (y0 + 1)]

private def aComp (n : ℕ) : ℕ :=
  if n = 0 then 1 else ((List.finRange 24).map (fun s => sumY n s (2 * (n / 6) + 5) (-((n / 6 : ℕ) : ℤ) - 2))).sum

private lemma aEval_eq_aComp (n : ℕ) : aEval n = aComp n := by
  unfold aEval aComp
  split_ifs with h0
  · rfl
  · rw [← Fin.sum_univ_def]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [sumY_eq_Icc]
    congr 1; ext y; simp only [Finset.mem_Icc]; omega

private def smallVals : List ℕ := [1, 5, 10, 15, 21, 27, 32, 38, 43, 48, 53, 58, 64, 69, 75, 81, 86, 91, 96, 101, 106, 111, 117, 123, 128, 134, 139, 144, 149, 154, 160, 165, 171, 177, 182, 187, 192, 197, 202, 207, 213, 219, 224, 230, 235, 240, 245, 250, 256, 261, 267, 273, 278, 283, 288, 293, 298, 303, 309, 315, 320, 326]

private lemma aComp_chk_0 : (List.range 4).all (fun i => decide (aComp (0 + i) = smallVals.getD (0 + i) 0)) = true := by decide
private lemma aComp_chk_4 : (List.range 4).all (fun i => decide (aComp (4 + i) = smallVals.getD (4 + i) 0)) = true := by decide
private lemma aComp_chk_8 : (List.range 4).all (fun i => decide (aComp (8 + i) = smallVals.getD (8 + i) 0)) = true := by decide
private lemma aComp_chk_12 : (List.range 4).all (fun i => decide (aComp (12 + i) = smallVals.getD (12 + i) 0)) = true := by decide
private lemma aComp_chk_16 : (List.range 4).all (fun i => decide (aComp (16 + i) = smallVals.getD (16 + i) 0)) = true := by decide
private lemma aComp_chk_20 : (List.range 4).all (fun i => decide (aComp (20 + i) = smallVals.getD (20 + i) 0)) = true := by decide
private lemma aComp_chk_24 : (List.range 4).all (fun i => decide (aComp (24 + i) = smallVals.getD (24 + i) 0)) = true := by decide
private lemma aComp_chk_28 : (List.range 4).all (fun i => decide (aComp (28 + i) = smallVals.getD (28 + i) 0)) = true := by decide
private lemma aComp_chk_32 : (List.range 4).all (fun i => decide (aComp (32 + i) = smallVals.getD (32 + i) 0)) = true := by decide
private lemma aComp_chk_36 : (List.range 4).all (fun i => decide (aComp (36 + i) = smallVals.getD (36 + i) 0)) = true := by decide
private lemma aComp_chk_40 : (List.range 4).all (fun i => decide (aComp (40 + i) = smallVals.getD (40 + i) 0)) = true := by decide
private lemma aComp_chk_44 : (List.range 4).all (fun i => decide (aComp (44 + i) = smallVals.getD (44 + i) 0)) = true := by decide
private lemma aComp_chk_48 : (List.range 4).all (fun i => decide (aComp (48 + i) = smallVals.getD (48 + i) 0)) = true := by decide
private lemma aComp_chk_52 : (List.range 4).all (fun i => decide (aComp (52 + i) = smallVals.getD (52 + i) 0)) = true := by decide
private lemma aComp_chk_56 : (List.range 4).all (fun i => decide (aComp (56 + i) = smallVals.getD (56 + i) 0)) = true := by decide
private lemma aComp_chk_60 : (List.range 2).all (fun i => decide (aComp (60 + i) = smallVals.getD (60 + i) 0)) = true := by decide

private lemma a_small (n : ℕ) (hn : n < 62) : a n = smallVals.getD n 0 := by
  rw [a_eq_aEval, aEval_eq_aComp]
  by_cases hc_0 : n < 4
  · have h := of_decide_eq_true (List.all_eq_true.mp aComp_chk_0 (n - 0) (List.mem_range.mpr (by omega)))
    rwa [show 0 + (n - 0) = n by omega] at h
  by_cases hc_1 : n < 8
  · have h := of_decide_eq_true (List.all_eq_true.mp aComp_chk_4 (n - 4) (List.mem_range.mpr (by omega)))
    rwa [show 4 + (n - 4) = n by omega] at h
  by_cases hc_2 : n < 12
  · have h := of_decide_eq_true (List.all_eq_true.mp aComp_chk_8 (n - 8) (List.mem_range.mpr (by omega)))
    rwa [show 8 + (n - 8) = n by omega] at h
  by_cases hc_3 : n < 16
  · have h := of_decide_eq_true (List.all_eq_true.mp aComp_chk_12 (n - 12) (List.mem_range.mpr (by omega)))
    rwa [show 12 + (n - 12) = n by omega] at h
  by_cases hc_4 : n < 20
  · have h := of_decide_eq_true (List.all_eq_true.mp aComp_chk_16 (n - 16) (List.mem_range.mpr (by omega)))
    rwa [show 16 + (n - 16) = n by omega] at h
  by_cases hc_5 : n < 24
  · have h := of_decide_eq_true (List.all_eq_true.mp aComp_chk_20 (n - 20) (List.mem_range.mpr (by omega)))
    rwa [show 20 + (n - 20) = n by omega] at h
  by_cases hc_6 : n < 28
  · have h := of_decide_eq_true (List.all_eq_true.mp aComp_chk_24 (n - 24) (List.mem_range.mpr (by omega)))
    rwa [show 24 + (n - 24) = n by omega] at h
  by_cases hc_7 : n < 32
  · have h := of_decide_eq_true (List.all_eq_true.mp aComp_chk_28 (n - 28) (List.mem_range.mpr (by omega)))
    rwa [show 28 + (n - 28) = n by omega] at h
  by_cases hc_8 : n < 36
  · have h := of_decide_eq_true (List.all_eq_true.mp aComp_chk_32 (n - 32) (List.mem_range.mpr (by omega)))
    rwa [show 32 + (n - 32) = n by omega] at h
  by_cases hc_9 : n < 40
  · have h := of_decide_eq_true (List.all_eq_true.mp aComp_chk_36 (n - 36) (List.mem_range.mpr (by omega)))
    rwa [show 36 + (n - 36) = n by omega] at h
  by_cases hc_10 : n < 44
  · have h := of_decide_eq_true (List.all_eq_true.mp aComp_chk_40 (n - 40) (List.mem_range.mpr (by omega)))
    rwa [show 40 + (n - 40) = n by omega] at h
  by_cases hc_11 : n < 48
  · have h := of_decide_eq_true (List.all_eq_true.mp aComp_chk_44 (n - 44) (List.mem_range.mpr (by omega)))
    rwa [show 44 + (n - 44) = n by omega] at h
  by_cases hc_12 : n < 52
  · have h := of_decide_eq_true (List.all_eq_true.mp aComp_chk_48 (n - 48) (List.mem_range.mpr (by omega)))
    rwa [show 48 + (n - 48) = n by omega] at h
  by_cases hc_13 : n < 56
  · have h := of_decide_eq_true (List.all_eq_true.mp aComp_chk_52 (n - 52) (List.mem_range.mpr (by omega)))
    rwa [show 52 + (n - 52) = n by omega] at h
  by_cases hc_14 : n < 60
  · have h := of_decide_eq_true (List.all_eq_true.mp aComp_chk_56 (n - 56) (List.mem_range.mpr (by omega)))
    rwa [show 56 + (n - 56) = n by omega] at h
  have h := of_decide_eq_true (List.all_eq_true.mp aComp_chk_60 (n - 60) (List.mem_range.mpr (by omega)))
  rwa [show 60 + (n - 60) = n by omega] at h

private lemma smallVals_rec_check : (List.range (62 - 15)).all (fun i =>
    let n := 15 + i
    decide ((1 : ℤ) * (smallVals.getD (n - 0) 0 : ℤ) + (-2 : ℤ) * (smallVals.getD (n - 1) 0 : ℤ) + (1 : ℤ) * (smallVals.getD (n - 2) 0 : ℤ) + (1 : ℤ) * (smallVals.getD (n - 6) 0 : ℤ) + (-2 : ℤ) * (smallVals.getD (n - 7) 0 : ℤ) + (1 : ℤ) * (smallVals.getD (n - 8) 0 : ℤ) + (1 : ℤ) * (smallVals.getD (n - 12) 0 : ℤ) + (-2 : ℤ) * (smallVals.getD (n - 13) 0 : ℤ) + (1 : ℤ) * (smallVals.getD (n - 14) 0 : ℤ) = 0)) = true := by decide

private lemma a_den_zero (n : ℕ) (hn : 14 < n) :
    (1 : ℤ) * (a n : ℤ) + (-2 : ℤ) * (a (n - 1) : ℤ) + (1 : ℤ) * (a (n - 2) : ℤ) + (1 : ℤ) * (a (n - 6) : ℤ) + (-2 : ℤ) * (a (n - 7) : ℤ) + (1 : ℤ) * (a (n - 8) : ℤ) + (1 : ℤ) * (a (n - 12) : ℤ) + (-2 : ℤ) * (a (n - 13) : ℤ) + (1 : ℤ) * (a (n - 14) : ℤ) = 0 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hsm : n < 62
    · have hok := of_decide_eq_true (List.all_eq_true.mp smallVals_rec_check (n - 15) (List.mem_range.mpr (by omega)))
      rw [show 15 + (n - 15) = n by omega] at hok
      rw [a_small n (by omega)]
      rw [a_small (n - 1) (by omega)]
      rw [a_small (n - 2) (by omega)]
      rw [a_small (n - 6) (by omega)]
      rw [a_small (n - 7) (by omega)]
      rw [a_small (n - 8) (by omega)]
      rw [a_small (n - 12) (by omega)]
      rw [a_small (n - 13) (by omega)]
      rw [a_small (n - 14) (by omega)]
      simpa using hok
    · have hih := ih (n - 18) (by omega) (by omega)
      have hs_0 : (a n : ℤ) = (a (n - 18) : ℤ) + 96 := by
        have h := a_step_const (n - 18) (by omega); rwa [show n - 18 + 18 = n by omega] at h
      have hs_1 : (a (n - 1) : ℤ) = (a (n - 18 - 1) : ℤ) + 96 := by
        have h := a_step_const (n - 18 - 1) (by omega); rwa [show n - 18 - 1 + 18 = n - 1 by omega] at h
      have hs_2 : (a (n - 2) : ℤ) = (a (n - 18 - 2) : ℤ) + 96 := by
        have h := a_step_const (n - 18 - 2) (by omega); rwa [show n - 18 - 2 + 18 = n - 2 by omega] at h
      have hs_6 : (a (n - 6) : ℤ) = (a (n - 18 - 6) : ℤ) + 96 := by
        have h := a_step_const (n - 18 - 6) (by omega); rwa [show n - 18 - 6 + 18 = n - 6 by omega] at h
      have hs_7 : (a (n - 7) : ℤ) = (a (n - 18 - 7) : ℤ) + 96 := by
        have h := a_step_const (n - 18 - 7) (by omega); rwa [show n - 18 - 7 + 18 = n - 7 by omega] at h
      have hs_8 : (a (n - 8) : ℤ) = (a (n - 18 - 8) : ℤ) + 96 := by
        have h := a_step_const (n - 18 - 8) (by omega); rwa [show n - 18 - 8 + 18 = n - 8 by omega] at h
      have hs_12 : (a (n - 12) : ℤ) = (a (n - 18 - 12) : ℤ) + 96 := by
        have h := a_step_const (n - 18 - 12) (by omega); rwa [show n - 18 - 12 + 18 = n - 12 by omega] at h
      have hs_13 : (a (n - 13) : ℤ) = (a (n - 18 - 13) : ℤ) + 96 := by
        have h := a_step_const (n - 18 - 13) (by omega); rwa [show n - 18 - 13 + 18 = n - 13 by omega] at h
      have hs_14 : (a (n - 14) : ℤ) = (a (n - 18 - 14) : ℤ) + 96 := by
        have h := a_step_const (n - 18 - 14) (by omega); rwa [show n - 18 - 14 + 18 = n - 14 by omega] at h
      linarith

private lemma coeff_mul_X_pow_rat (f : PowerSeries ℚ) (k n : ℕ) :
    (PowerSeries.coeff n) (f * X ^ k) = if k ≤ n then (PowerSeries.coeff (n - k)) f else 0 := by
  rw [PowerSeries.coeff_mul]
  by_cases hkn : k ≤ n
  · simp only [hkn, ↓reduceIte]
    rw [Finset.sum_eq_single (n - k, k)]
    · simp only [PowerSeries.coeff_X_pow, ↓reduceIte, mul_one]
    · intro p hp hne
      have hsum : p.1 + p.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
      have hp2 : p.2 ≠ k := by intro h; apply hne; exact Prod.ext (by omega) h
      simp only [PowerSeries.coeff_X_pow, hp2, ↓reduceIte, mul_zero]
    · intro hnot; exfalso; apply hnot
      exact Finset.HasAntidiagonal.mem_antidiagonal.mpr (by omega)
  · simp only [hkn, ↓reduceIte]
    refine Finset.sum_eq_zero fun p hp => ?_
    have hsum : p.1 + p.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    have hp2 : p.2 ≠ k := by omega
    simp only [PowerSeries.coeff_X_pow, hp2, ↓reduceIte, mul_zero]

private lemma gf_proved :
    PowerSeries.mk (fun n => (a n : ℚ)) * ((X - 1) ^ 2 * (X ^ 6 - X ^ 3 + 1) * (X ^ 6 + X ^ 3 + 1)) =
      X ^ 14 + 3 * X ^ 13 + X ^ 12 + X ^ 10 + 4 * X ^ 7 + X ^ 4 + X ^ 2 + 3 * X + 1 := by
  have hden : ((X - 1) ^ 2 * (X ^ 6 - X ^ 3 + 1) * (X ^ 6 + X ^ 3 + 1) : PowerSeries ℚ) = X ^ 14 - 2 * X ^ 13 + X ^ 12 + X ^ 8 - 2 * X ^ 7 + X ^ 6 + X ^ 2 - 2 * X + 1 := by ring
  rw [hden]
  ext n
  set A : PowerSeries ℚ := PowerSeries.mk (fun n => (a n : ℚ))
  have hlhs_rw : A * (X ^ 14 - 2 * X ^ 13 + X ^ 12 + X ^ 8 - 2 * X ^ 7 + X ^ 6 + X ^ 2 - 2 * X + 1) = PowerSeries.C (1 : ℚ) * (A * X ^ 0) + PowerSeries.C (-2 : ℚ) * (A * X ^ 1) + PowerSeries.C (1 : ℚ) * (A * X ^ 2) + PowerSeries.C (1 : ℚ) * (A * X ^ 6) + PowerSeries.C (-2 : ℚ) * (A * X ^ 7) + PowerSeries.C (1 : ℚ) * (A * X ^ 8) + PowerSeries.C (1 : ℚ) * (A * X ^ 12) + PowerSeries.C (-2 : ℚ) * (A * X ^ 13) + PowerSeries.C (1 : ℚ) * (A * X ^ 14) := by
    simp only [map_neg, map_one, map_ofNat]; ring
  have hrhs_rw : (X ^ 14 + 3 * X ^ 13 + X ^ 12 + X ^ 10 + 4 * X ^ 7 + X ^ 4 + X ^ 2 + 3 * X + 1 : PowerSeries ℚ) = PowerSeries.C (1 : ℚ) * X ^ 0 + PowerSeries.C (3 : ℚ) * X ^ 1 + PowerSeries.C (1 : ℚ) * X ^ 2 + PowerSeries.C (1 : ℚ) * X ^ 4 + PowerSeries.C (4 : ℚ) * X ^ 7 + PowerSeries.C (1 : ℚ) * X ^ 10 + PowerSeries.C (1 : ℚ) * X ^ 12 + PowerSeries.C (3 : ℚ) * X ^ 13 + PowerSeries.C (1 : ℚ) * X ^ 14 := by
    simp only [map_one, map_ofNat]; ring
  rw [hlhs_rw, hrhs_rw]
  simp only [map_add, PowerSeries.coeff_C_mul, coeff_mul_X_pow_rat, PowerSeries.coeff_X_pow, A, PowerSeries.coeff_mk]
  by_cases hn : n ≤ 14
  · interval_cases n <;> (repeat rw [a_small _ (by decide)]) <;> norm_num [smallVals]
  · have hgt : 14 < n := by omega
    have hzero := a_den_zero n hgt
    have hzeroQ : ((1 : ℤ) * (a n : ℤ) + (-2 : ℤ) * (a (n - 1) : ℤ) + (1 : ℤ) * (a (n - 2) : ℤ) + (1 : ℤ) * (a (n - 6) : ℤ) + (-2 : ℤ) * (a (n - 7) : ℤ) + (1 : ℤ) * (a (n - 8) : ℤ) + (1 : ℤ) * (a (n - 12) : ℤ) + (-2 : ℤ) * (a (n - 13) : ℤ) + (1 : ℤ) * (a (n - 14) : ℤ) : ℚ) = 0 := by exact_mod_cast hzero
    push_cast at hzeroQ
    have hle_0 : 0 ≤ n := by omega
    have hle_1 : 1 ≤ n := by omega
    have hle_2 : 2 ≤ n := by omega
    have hle_6 : 6 ≤ n := by omega
    have hle_7 : 7 ≤ n := by omega
    have hle_8 : 8 ≤ n := by omega
    have hle_12 : 12 ≤ n := by omega
    have hle_13 : 13 ≤ n := by omega
    have hle_14 : 14 ≤ n := by omega
    have hne_0 : n ≠ 0 := by omega
    have hne_1 : n ≠ 1 := by omega
    have hne_2 : n ≠ 2 := by omega
    have hne_4 : n ≠ 4 := by omega
    have hne_7 : n ≠ 7 := by omega
    have hne_10 : n ≠ 10 := by omega
    have hne_12 : n ≠ 12 := by omega
    have hne_13 : n ≠ 13 := by omega
    have hne_14 : n ≠ 14 := by omega
    simp only [hle_0, hle_1, hle_2, hle_6, hle_7, hle_8, hle_12, hle_13, hle_14, hne_0, hne_1, hne_2, hne_4, hne_7, hne_10, hne_12, hne_13, hne_14, ↓reduceIte, mul_zero, add_zero, Nat.sub_zero]
    linarith

private lemma rec_proved :
    ∀ n : ℕ, 14 < n → (a n : ℤ) = 2 * a (n - 1) - a (n - 2) - a (n - 6) + 2 * a (n - 7) - a (n - 8) - a (n - 12) + 2 * a (n - 13) - a (n - 14) := by
  intro n hn
  have h := a_den_zero n hn
  linarith

private lemma main_proved : PowerSeries.mk (fun n => (a n : ℚ)) * ((X - 1) ^ 2 * (X ^ 6 - X ^ 3 + 1) * (X ^ 6 + X ^ 3 + 1)) =
      X ^ 14 + 3 * X ^ 13 + X ^ 12 + X ^ 10 + 4 * X ^ 7 + X ^ 4 + X ^ 2 + 3 * X + 1 ∧
    ∀ n : ℕ, 14 < n → (a n : ℤ) = 2 * a (n - 1) - a (n - 2) - a (n - 6) + 2 * a (n - 7) - a (n - 8) - a (n - 12) + 2 * a (n - 13) - a (n - 14) :=
  ⟨gf_proved, rec_proved⟩

end OMA.S_oeis_a313796_Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a313796.main :=
  OMA.S_oeis_a313796_Proof.main_proved
