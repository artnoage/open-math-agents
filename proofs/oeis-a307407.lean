import OMAStatements.S_oeis_a307407
import Mathlib

-- Problem: A307407 (Fischer's conjecture). 8 is never printed: every value ever produced is even and
-- is not 8 (the invariant is closed under the squeeze and divide steps).

namespace OMA.Sonnet_a307407
open OMA.S_oeis_a307407

lemma inv (k : ℕ) (s : Option ℕ) (h : ∀ y, s = some y → y % 2 = 0 ∧ y ≠ 8) :
    ∀ y, squeezed k s = some y → y % 2 = 0 ∧ y ≠ 8 := by
  induction k with
  | zero => exact h
  | succ k ih =>
    intro y hy
    cases hk : squeezed k s <;> simp_all [squeezed, divide]
    omega

lemma cand (r j : ℕ) : candidate r j ≠ some 8 := by
  intro hp
  simp only [candidate] at hp
  generalize hs : (if j % 2 = 0 then some (4 * seed r) else (divide (seed r)).map (4 * ·)) = st at hp
  have := inv (j / 4) st (by
    rintro y rfl
    split_ifs at hs <;> simp_all [seed, divide] <;> grind)
  split_ifs at hp
  · grind
  · cases hv : squeezed (j / 4) st <;> simp_all [divide]
    grind
end OMA.Sonnet_a307407

open OMA.S_oeis_a307407 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a307407.main) := by
  rintro ⟨-, h⟩
  obtain ⟨⟨r, j⟩, hp, -⟩ := h 8 (by norm_num)
  simp only [printed, wordPrefix] at hp
  split_ifs at hp
  exact OMA.Sonnet_a307407.cand r j hp
