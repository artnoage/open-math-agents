import OMAStatements.S_arxiv_2004_06204

/-!
Reduction R1 for arXiv:2004.06204 (Sellers–Zanello, 2021):
Let `a(n)` count the partitions of `n` in which every part occurs with odd multiplicity.
Modulo 2, the generating function satisfies `∑ a(n) q^n ≡ f_3 / f_1^3 (mod 2)`, and
extracting the arithmetic progression `n = 8m + 7` yields the exact eta-quotient identity
`f_1^3 * ∑ a(8m + 7) q^m ≡ f_24 (mod 2)`, i.e.,
`(∑_{j ≥ 0} q^{j(j+1)/2}) * (∑_{m ≥ 0} a(8m + 7) q^m) ≡ ∑_{k ∈ ℤ} q^{12 k (3k - 1)} (mod 2)`.

We split `main` into:
- `H1`: the exact mod-2 triangular-pentagonal recurrence for `a(8m + 7)` (proved
  unconditionally via q-series dissections in `R1.H1`);
- `H2`: the natural density `1/2` of odd coefficients for the unique `ZMod 2` sequence
  satisfying the `f_24 / f_1^3` triangular-pentagonal recurrence (the pure eta-quotient
  parity-density conjecture).
-/

namespace OMA.R_arxiv_2004_06204_R1

open scoped Classical

def H1 : Prop :=
  ∀ m : ℕ,
    (∑ j ∈ (Finset.range (m + 1)).filter (fun j => j * (j + 1) / 2 ≤ m),
      (OMA.S_arxiv_2004_06204.a (8 * (m - j * (j + 1) / 2) + 7) : ZMod 2)) =
    if ∃ k : ℤ, (m : ℤ) = 12 * k * (3 * k - 1) then (1 : ZMod 2) else 0

def H2 : Prop :=
  ∀ b : ℕ → ZMod 2,
    (∀ m : ℕ,
      (∑ j ∈ (Finset.range (m + 1)).filter (fun j => j * (j + 1) / 2 ≤ m),
        b (m - j * (j + 1) / 2)) =
      if ∃ k : ℤ, (m : ℤ) = 12 * k * (3 * k - 1) then (1 : ZMod 2) else 0) →
    Filter.Tendsto
      (fun N : ℕ =>
        (((Finset.range N).filter (fun m => b m = 1)).card : ℝ) / (N : ℝ))
      Filter.atTop (nhds (1 / 2 : ℝ))

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2004_06204.main := by
  intro h1 h2
  have hden := h2 (fun m => (OMA.S_arxiv_2004_06204.a (8 * m + 7) : ZMod 2)) h1
  have hodd : ∀ n : ℕ, Odd n ↔ ((n : ZMod 2) = 1) := by
    intro n
    rw [Nat.odd_iff]
    constructor
    · intro h
      have hdiv : n = 2 * (n / 2) + 1 := by omega
      rw [hdiv]
      push_cast
      have h2z : (2 : ZMod 2) = 0 := by decide
      rw [h2z, zero_mul, zero_add]
    · intro h
      have h2z : (2 : ZMod 2) = 0 := by decide
      have hdiv : n = 2 * (n / 2) + n % 2 := (Nat.div_add_mod n 2).symm
      have hcast : (n : ZMod 2) = ((n % 2 : ℕ) : ZMod 2) := by
        conv_lhs => rw [hdiv]
        push_cast
        rw [h2z, zero_mul, zero_add]
      rw [hcast] at h
      have hlt : n % 2 < 2 := Nat.mod_lt n (by decide)
      interval_cases (n % 2)
      · exact absurd h (by decide)
      · rfl
  have hfun :
      (fun N : ℕ =>
        (((Finset.range N).filter (fun m => Odd (OMA.S_arxiv_2004_06204.a (8 * m + 7)))).card : ℝ) /
          (N : ℝ)) =
      (fun N : ℕ =>
        (((Finset.range N).filter
          (fun m => (OMA.S_arxiv_2004_06204.a (8 * m + 7) : ZMod 2) = 1)).card : ℝ) /
          (N : ℝ)) := by
    funext N
    have hcard :
        ((Finset.range N).filter (fun m => Odd (OMA.S_arxiv_2004_06204.a (8 * m + 7)))).card =
        ((Finset.range N).filter
          (fun m => (OMA.S_arxiv_2004_06204.a (8 * m + 7) : ZMod 2) = 1)).card := by
      congr 1
      ext m
      simp [hodd]
    rw [hcard]
  rw [hfun]
  exact hden

end OMA.R_arxiv_2004_06204_R1
