import OMAStatements.S_arxiv_2108_03664
import Mathlib

namespace OMA.R_arxiv_2108_03664_R1

open OMA.S_arxiv_2108_03664

private noncomputable def cfLo (k a : ℕ) : ℝ := (a : ℝ) / ((k : ℝ) * a + 1)

private noncomputable def cfHi (k a : ℕ) : ℝ := ((a : ℝ) + 1) / ((k : ℝ) * ((a : ℝ) + 1) + 1)

private noncomputable def posLo (b k a l : ℕ) : ℝ := (k : ℝ) / b + (a : ℝ) / (b : ℝ) ^ (l + 1)

private noncomputable def posHi (b k a l : ℕ) : ℝ := (k : ℝ) / b + ((a : ℝ) + 1) / (b : ℝ) ^ (l + 1)

/-- The first two continued-fraction and positional cylinders for a Trott number. -/
def H1 : Prop :=
  ∀ (b : ℕ) (x : ℝ), IsTrott b x →
    let k := continuedDigit x 0
    let a := continuedDigit x 1
    let l := (Nat.digits b a).length
    0 < k ∧ 0 < a ∧ k ^ 2 < b ∧ b < (k + 1) ^ 2 ∧
      0 < l ∧ b ^ (l - 1) ≤ a ∧ a < b ^ l ∧
      cfLo k a ≤ x ∧ x < cfHi k a ∧ posLo b k a l ≤ x ∧ x < posHi b k a l

/-- Effective bounds for the smaller base and both second-digit lengths in a two-base overlap. -/
def H2 : Prop :=
  ∀ (b c : ℕ) (x : ℝ), b < c → IsTrott b x → IsTrott c x →
    b ≤ 1185 * 10 ^ 26 ∧ (Nat.digits b (continuedDigit x 1)).length ≤ 10 ^ 18 ∧
      (Nat.digits c (continuedDigit x 1)).length ≤ 10 ^ 18

/-- The two positional cylinders and the continued-fraction cylinder cannot meet in the
effective ranges. All six endpoints are explicit rational numbers. -/
def H3 : Prop :=
  ∀ (b c k a l m : ℕ), 2 ≤ b → b < c → b ≤ 1185 * 10 ^ 26 →
    0 < k → 0 < a → k ^ 2 < b → c < (k + 1) ^ 2 →
    0 < l → l ≤ 10 ^ 18 → 0 < m → m ≤ 10 ^ 18 →
    b ^ (l - 1) ≤ a → a < b ^ l → c ^ (m - 1) ≤ a → a < c ^ m →
      min (cfHi k a) (min (posHi b k a l) (posHi c k a m)) ≤
        max (cfLo k a) (max (posLo b k a l) (posLo c k a m))

/-- The equations for the first untreated base pair have a modular obstruction. -/
theorem power_gap_26_29 {l m : ℕ} (hl : 3 ≤ l) :
    (26 : ℤ)^l - 4 * (29 : ℤ)^m ≠ if Even m then 22 else 20 := by
  intro h
  by_cases hm : Even m
  · rw [if_pos hm] at h
    have hc := congrArg (fun z : ℤ ↦ (z : ZMod 8)) h
    push_cast at hc
    have h26 : (26 : ZMod 8)^l = 0 := by
      obtain ⟨r, hr⟩ : ∃ r : ℕ, l = 3 + r := ⟨l - 3, by omega⟩
      rw [hr, pow_add, show (26 : ZMod 8)^3 = 0 by decide, zero_mul]
    have h29 : (29 : ZMod 8)^m = 1 := by
      obtain ⟨q, rfl⟩ := hm
      rw [← two_mul, pow_mul, show (29 : ZMod 8)^2 = 1 by decide, one_pow]
    rw [h26, h29] at hc
    exact (show (0 : ZMod 8) - 4 * 1 ≠ 22 by decide) hc
  · rw [if_neg hm] at h
    have hc := congrArg (fun z : ℤ ↦ (z : ZMod 13)) h
    push_cast at hc
    have hl' : l ≠ 0 := by omega
    have h26 : (26 : ZMod 13)^l = 0 := by
      rw [show (26 : ZMod 13) = 0 by decide, zero_pow hl']
    rw [h26, show (29 : ZMod 13) = 3 by decide] at hc
    let r := m % 3
    have hr : r < 3 := Nat.mod_lt m (by decide)
    have h3 : (3 : ZMod 13)^m = 3^r := by
      conv_lhs => rw [← Nat.mod_add_div m 3]
      rw [pow_add, pow_mul, show (3 : ZMod 13)^3 = 1 by decide, one_pow, mul_one]
    rw [h3] at hc
    interval_cases r
    · exact (show (0 : ZMod 13) - 4 * 3^0 ≠ 20 by decide) hc
    · exact (show (0 : ZMod 13) - 4 * 3^1 ≠ 20 by decide) hc
    · exact (show (0 : ZMod 13) - 4 * 3^2 ≠ 20 by decide) hc

theorem main : H1 → H2 → H3 → type_of% @OMA.S_arxiv_2108_03664.main := by
  intro h1 h2 h3 b c x hne hb hc
  have ordered (b c : ℕ) (hlt : b < c) (hb : IsTrott b x) (hc : IsTrott c x) : False := by
    obtain ⟨hk, ha, hbk, _, hl, hbl, hbu, hcl, hcu, hpl, hpu⟩ := h1 b x hb
    obtain ⟨_, _, _, hck, hm, hml, hmu, _, _, hql, hqu⟩ := h1 c x hc
    obtain ⟨hbmax, hlmax, hmmax⟩ := h2 b c x hlt hb hc
    have hbad := h3 b c (continuedDigit x 0) (continuedDigit x 1) _ _
      hb.1 hlt hbmax hk ha hbk hck hl hlmax hm hmmax hbl hbu hml hmu
    exact (not_lt_of_ge hbad) ((max_le hcl (max_le hpl hql)).trans_lt
      (lt_min hcu (lt_min hpu hqu)))
  rcases hne.lt_or_gt with hlt | hlt
  · exact ordered b c hlt hb hc
  · exact ordered c b hlt hc hb

end OMA.R_arxiv_2108_03664_R1
