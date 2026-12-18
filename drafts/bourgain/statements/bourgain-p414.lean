import Mathlib

/-!
# k-th powers in arithmetic progressions, k ≥ 3 (Bourgain P414)

Source: J. Bourgain and C. Demeter, *On the number of kth powers inside arithmetic
progressions*, arXiv:1811.11919v2 (2018), equation (1), p. 1.

`Q_k(N; q, a)` is the number of kth powers in `a + q, a + 2q, ..., a + Nq`, and
`Q_k(N) = sup_{a,q ∈ ℕ, q ≠ 0} Q_k(N; q, a)`. Bourgain and Demeter conjecture
`Q_k(N) ≪ N^(1/k)` up to logarithmic losses `(log N)^(O(1))` for each fixed `k ≥ 2`.
The case `k = 2` (Rudin's conjecture) follows from Kravatskiy, arXiv:2611.37753
(abc ⇒ `Q_2(N) ≪ √N`), together with OpenAI's December 2026 abc preprint; this
statement therefore covers `k ≥ 3`.

Conventions: as in the `k ≥ 2` draft; `C, c, N₀` may depend on `k`.
-/

namespace OMA.S_bourgain_p414

noncomputable def progressionPowerCount (k N q a : ℕ) : ℕ :=
  ((Finset.Icc 1 N).filter fun j ↦ ∃ t : ℕ, t ^ k = a + j * q).card

def KthPowerProgressionConjecture : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∃ C c : ℝ, 0 < C ∧ 0 ≤ c ∧ ∃ N₀ : ℕ, 3 ≤ N₀ ∧
    ∀ N : ℕ, N₀ ≤ N → ∀ a q : ℕ, q ≠ 0 →
      (progressionPowerCount k N q a : ℝ) ≤
        C * (N : ℝ) ^ ((1 : ℝ) / (k : ℝ)) * (Real.log (N : ℝ)) ^ c

theorem main : KthPowerProgressionConjecture := by
  sorry

end OMA.S_bourgain_p414
