import OMAReductions.R_opg_odd_incongruent_covering_systems_R1_H2_R2
import Mathlib

/-!
# Proof of `opg-odd-incongruent-covering-systems.R1.H2.R2.H1` (`ω ≤ 12` odd squarefree)

On the reduced CRT box `box r ps` of exact size `∏_{p ∈ P} (p - 1)` (where all singleton prime
moduli miss completely), inducting on the largest prime `p_i` deletes at most `min(U.card, b)`
elements above `U = uncovBox r ps` for each nonempty subset `T` of earlier primes (with box hit
cap `b`). Using a direct depth-`12` tree fold `treeStats` with zero `ℕ` divisions, we prove that
for any `12` odd primes `p₁ < ... < p₁₂` (`≥ 3, 5, ..., 41`), the uncovered fraction of the
reduced CRT box is at least `911101756755 / 44144787456000 = 60740117117 / 2942985830400 > 0`.
-/

namespace Gemini1OpgOddCoveringR1H2R2H1

/-- Product of `p` over `ps` (right-associated to match `· * p`). -/
def lprod : List ℕ → ℕ
  | [] => 1
  | p :: ps => lprod ps * p

/-- Product of `p - 1` over `ps`. -/
def lprodMinus1 : List ℕ → ℕ
  | [] => 1
  | p :: ps => lprodMinus1 ps * (p - 1)

/-- `(d, b)` for all nonempty subsets `T ⊆ ps`, where `d = ∏_{q∈T} q` and `b = ∏_{q∈ps\T} (q - 1)`. -/
def ntPairs : List ℕ → List (ℕ × ℕ)
  | [] => []
  | p :: ps =>
      (ntPairs ps).map (fun db => (db.1, db.2 * (p - 1))) ++
      ((p, lprodMinus1 ps) :: (ntPairs ps).map (fun db => (db.1 * p, db.2)))

/-- `(d, b)` for all composite subsets `T ⊆ ps` (`|T| ≥ 2`). -/
def compPairs : List ℕ → List (ℕ × ℕ)
  | [] => []
  | p :: ps =>
      (compPairs ps).map (fun db => (db.1, db.2 * (p - 1))) ++
      (ntPairs ps).map (fun db => (db.1 * p, db.2))

/-- Reduced CRT box in `[0, lprod ps)` avoiding `r q (mod q)` for every `q ∈ ps`. -/
def box (r : ℕ → ℤ) : List ℕ → Finset ℕ
  | [] => {0}
  | p :: ps =>
      ((box r ps ×ˢ Finset.range p).image (fun xk : ℕ × ℕ => xk.1 + lprod ps * xk.2)).filter
        (fun y : ℕ => ¬ (p : ℤ) ∣ (y : ℤ) - r p)

/-- Elements of `box r ps` uncovered by all composite moduli `(d, b) ∈ compPairs ps`. -/
def uncovBox (r : ℕ → ℤ) (ps : List ℕ) : Finset ℕ :=
  (box r ps).filter (fun x : ℕ => ∀ db ∈ compPairs ps, ¬ (db.1 : ℤ) ∣ (x : ℤ) - r db.1)

lemma lprod_pos {ps : List ℕ} (h : ∀ q ∈ ps, 0 < q) : 0 < lprod ps := by
  induction ps with
  | nil => simp [lprod]
  | cons p ps ih =>
    exact Nat.mul_pos (ih fun q hq => h q (List.mem_cons_of_mem p hq)) (h p List.mem_cons_self)

lemma lprodMinus1_pos {ps : List ℕ} (h : ∀ q ∈ ps, 2 ≤ q) : 0 < lprodMinus1 ps := by
  induction ps with
  | nil => simp [lprodMinus1]
  | cons p ps ih =>
    have hp : 2 ≤ p := h p List.mem_cons_self
    exact Nat.mul_pos (ih fun q hq => h q (List.mem_cons_of_mem p hq)) (by omega)

lemma dvd_lprod_of_mem {ps : List ℕ} {q : ℕ} (hq : q ∈ ps) : q ∣ lprod ps := by
  induction ps with
  | nil => exact absurd hq List.not_mem_nil
  | cons p ps ih =>
    simp only [lprod]
    rcases List.mem_cons.mp hq with rfl | hqps
    · exact dvd_mul_left q (lprod ps)
    · exact dvd_mul_of_dvd_left (ih hqps) p

lemma fst_dvd_lprod_ntPairs {ps : List ℕ} : ∀ db ∈ ntPairs ps, db.1 ∣ lprod ps := by
  induction ps with
  | nil => simp [ntPairs]
  | cons p ps ih =>
    intro db hdb
    simp only [ntPairs, lprod, List.mem_append, List.mem_cons, List.mem_map] at hdb ⊢
    rcases hdb with ⟨db', hdb', rfl⟩ | rfl | ⟨db', hdb', rfl⟩
    · exact dvd_mul_of_dvd_left (ih db' hdb') p
    · exact dvd_mul_left p (lprod ps)
    · exact mul_dvd_mul_right (ih db' hdb') p

lemma compPairs_subset_ntPairs {ps : List ℕ} : ∀ db ∈ compPairs ps, db ∈ ntPairs ps := by
  induction ps with
  | nil => simp [compPairs]
  | cons p ps ih =>
    intro db hdb
    simp only [compPairs, ntPairs, List.mem_append, List.mem_cons, List.mem_map] at hdb ⊢
    rcases hdb with ⟨db', hdb', rfl⟩ | ⟨db', hdb', rfl⟩
    · exact Or.inl ⟨db', ih db' hdb', rfl⟩
    · exact Or.inr (Or.inr ⟨db', hdb', rfl⟩)

lemma coprime_lprod_of_prime {p : ℕ} {ps : List ℕ} (hp : p.Prime)
    (hneq : ∀ q ∈ ps, q.Prime ∧ q ≠ p) : Nat.Coprime (lprod ps) p := by
  induction ps with
  | nil => simp [lprod]
  | cons q ps ih =>
    simp only [lprod]
    have hq := hneq q List.mem_cons_self
    have hqp : Nat.Coprime q p := (Nat.coprime_primes hq.1 hp).mpr hq.2
    exact Nat.Coprime.mul_left (ih fun r hr => hneq r (List.mem_cons_of_mem q hr)) hqp

lemma box_lt_lprod (r : ℕ → ℤ) : ∀ {ps : List ℕ}, (∀ q ∈ ps, 0 < q) → ∀ x ∈ box r ps, x < lprod ps
  | [], _, x, hx => by simp [box, lprod] at hx ⊢; omega
  | p :: ps, hpos, y, hy => by
    simp only [box, Finset.mem_filter, Finset.mem_image, Finset.mem_product, Finset.mem_range] at hy
    obtain ⟨⟨⟨x, k⟩, ⟨hx, hkp⟩, rfl⟩, _⟩ := hy
    have hxl := box_lt_lprod r (fun q hq => hpos q (List.mem_cons_of_mem p hq)) x hx
    have hL : 0 < lprod ps := lprod_pos fun q hq => hpos q (List.mem_cons_of_mem p hq)
    simp only [lprod]
    nlinarith

/-- Bézout existence of a lift `x + L * k₀` (`k₀ < p`) hitting `c (mod p)`. -/
lemma exists_lift_mod {L p : ℕ} (hp : 0 < p) (hcop : Nat.Coprime L p) (x : ℕ) (c : ℤ) :
    ∃ k₀ < p, (p : ℤ) ∣ ((x + L * k₀ : ℕ) : ℤ) - c := by
  have hp_z : (0 : ℤ) < p := by exact_mod_cast hp
  let u : ℤ := c - (x : ℤ)
  let a : ℤ := Nat.gcdA L p
  let b : ℤ := Nat.gcdB L p
  let z : ℤ := (u * a) % (p : ℤ)
  let q : ℤ := (u * a) / (p : ℤ)
  have hz0 : 0 ≤ z := Int.emod_nonneg _ hp_z.ne'
  have hzlt : z < p := Int.emod_lt_of_pos _ hp_z
  refine ⟨z.toNat, by omega, ?_⟩
  have hkz : (z.toNat : ℤ) = z := Int.toNat_of_nonneg hz0
  have hbz : (1 : ℤ) = (L : ℤ) * a + (p : ℤ) * b := by
    have h := Nat.gcd_eq_gcd_ab L p
    rw [hcop.gcd_eq_one] at h
    simpa [a, b, mul_comm] using h
  have hdiv : z + (p : ℤ) * q = u * a := Int.emod_add_mul_ediv (u * a) (p : ℤ)
  refine ⟨-u * b - (L : ℤ) * q, ?_⟩
  push_cast
  rw [hkz]
  dsimp only [u] at hdiv ⊢
  linear_combination -(c - (x : ℤ)) * hbz + (L : ℤ) * hdiv

/-- Exact hit count (`= W.card`) and avoid count (`= W.card * (p - 1)`) for lifted fibers. -/
lemma lift_hit_and_avoid_card (W : Finset ℕ) (L p : ℕ) (hW : ∀ x ∈ W, x < L)
    (hp : 1 ≤ p) (hcop : Nat.Coprime L p) (c : ℤ) :
    (((W ×ˢ Finset.range p).image (fun xk : ℕ × ℕ => xk.1 + L * xk.2)).filter
        (fun y : ℕ => (p : ℤ) ∣ (y : ℤ) - c)).card = W.card ∧
    (((W ×ˢ Finset.range p).image (fun xk : ℕ × ℕ => xk.1 + L * xk.2)).filter
        (fun y : ℕ => ¬ (p : ℤ) ∣ (y : ℤ) - c)).card = W.card * (p - 1) := by
  by_cases hW0 : W = ∅
  · simp [hW0]
  obtain ⟨x₀, hx₀⟩ := Finset.nonempty_iff_ne_empty.mpr hW0
  have hL : 0 < L := Nat.lt_of_le_of_lt (Nat.zero_le x₀) (hW x₀ hx₀)
  let S₀ : Finset ℕ := (W ×ˢ Finset.range p).image (fun xk : ℕ × ℕ => xk.1 + L * xk.2)
  have hS₀_card : S₀.card = W.card * p := by
    rw [Finset.card_image_of_injOn, Finset.card_product, Finset.card_range]
    intro ⟨x₁, k₁⟩ h₁ ⟨x₂, k₂⟩ h₂ heq
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range] at h₁ h₂
    have hx₁ := hW x₁ h₁.1
    have hx₂ := hW x₂ h₂.1
    dsimp at heq
    rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
    · exfalso; nlinarith
    · simp only [Prod.mk.injEq, and_true]; omega
    · exfalso; nlinarith
  let hit : Finset ℕ := S₀.filter (fun y : ℕ => (p : ℤ) ∣ (y : ℤ) - c)
  have hhit_le : hit.card ≤ W.card := by
    apply Finset.card_le_card_of_injOn (fun y => y % L)
    · intro y hy
      simp only [hit, S₀, Finset.mem_coe, Finset.mem_filter, Finset.mem_image,
        Finset.mem_product, Finset.mem_range] at hy ⊢
      obtain ⟨⟨⟨x, k⟩, ⟨hxW, _⟩, rfl⟩, _⟩ := hy
      dsimp only at hxW ⊢
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hW x hxW)]
      exact hxW
    · intro y₁ hy₁ y₂ hy₂ hmod
      simp only [hit, S₀, Finset.mem_coe, Finset.mem_filter, Finset.mem_image,
        Finset.mem_product, Finset.mem_range] at hy₁ hy₂
      obtain ⟨⟨⟨x₁, k₁⟩, ⟨hx₁, hk₁⟩, rfl⟩, hdvd₁⟩ := hy₁
      obtain ⟨⟨⟨x₂, k₂⟩, ⟨hx₂, hk₂⟩, rfl⟩, hdvd₂⟩ := hy₂
      dsimp only at hx₁ hk₁ hdvd₁ hx₂ hk₂ hdvd₂ hmod ⊢
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hW x₁ hx₁),
          Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hW x₂ hx₂)] at hmod
      subst hmod
      wlog hle : k₁ ≤ k₂ generalizing k₁ k₂
      · exact (this k₂ hk₂ hdvd₂ k₁ hk₁ hdvd₁ (le_of_not_ge hle)).symm
      have hdiff : (p : ℤ) ∣ ((L * (k₂ - k₁) : ℕ) : ℤ) := by
        have hsub := dvd_sub hdvd₂ hdvd₁
        have heq : ((x₁ + L * k₂ : ℕ) : ℤ) - c - (((x₁ + L * k₁ : ℕ) : ℤ) - c) =
            ((L * (k₂ - k₁) : ℕ) : ℤ) := by
          push_cast [Nat.cast_sub hle]; ring
        rwa [heq] at hsub
      have hpk : p ∣ k₂ - k₁ := hcop.symm.dvd_of_dvd_mul_left (Int.natCast_dvd_natCast.mp hdiff)
      have hk0 : k₂ - k₁ = 0 := Nat.eq_zero_of_dvd_of_lt hpk (by omega)
      have hkeq : k₁ = k₂ := by omega
      rw [hkeq]
  have hW_le : W.card ≤ hit.card := by
    let pick : ℕ → ℕ := fun x => x + L * Classical.choose (exists_lift_mod (by omega) hcop x c)
    apply Finset.card_le_card_of_injOn pick
    · intro x hx
      have hspec := Classical.choose_spec (exists_lift_mod (by omega) hcop x c)
      simp only [hit, S₀, pick, Finset.mem_coe, Finset.mem_filter, Finset.mem_image,
        Finset.mem_product, Finset.mem_range] at hx ⊢
      exact ⟨⟨⟨x, _⟩, ⟨hx, hspec.1⟩, rfl⟩, hspec.2⟩
    · intro x₁ hx₁ x₂ hx₂ heq
      simp only [Finset.mem_coe] at hx₁ hx₂
      have hmod := congrArg (· % L) heq
      dsimp only [pick] at hmod
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hW x₁ hx₁),
          Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hW x₂ hx₂)] at hmod
      exact hmod
  have hhit_eq : hit.card = W.card := le_antisymm hhit_le hW_le
  have hpart : hit.card + (S₀.filter (fun y : ℕ => ¬ (p : ℤ) ∣ (y : ℤ) - c)).card = S₀.card :=
    Finset.card_filter_add_card_filter_not _
  have havoid_eq : (S₀.filter (fun y : ℕ => ¬ (p : ℤ) ∣ (y : ℤ) - c)).card = W.card * (p - 1) := by
    have hmul : W.card * p = W.card + W.card * (p - 1) := by
      cases p with
      | zero => omega
      | succ p' => simp [Nat.mul_succ, add_comm]
    omega
  exact ⟨hhit_eq, havoid_eq⟩

lemma box_card (r : ℕ → ℤ) {ps : List ℕ} (hp_prime : ∀ q ∈ ps, q.Prime)
    (hnodup : ps.Nodup) : (box r ps).card = lprodMinus1 ps := by
  induction ps with
  | nil => simp [box, lprodMinus1]
  | cons p ps ih =>
    rw [List.nodup_cons] at hnodup
    have hp : p.Prime := hp_prime p List.mem_cons_self
    have hps_p : ∀ q ∈ ps, q.Prime := fun q hq => hp_prime q (List.mem_cons_of_mem p hq)
    have hcop : Nat.Coprime (lprod ps) p :=
      coprime_lprod_of_prime hp fun q hq => ⟨hps_p q hq, fun hqp => hnodup.1 (hqp ▸ hq)⟩
    have hlt := box_lt_lprod r (fun q hq => (hps_p q hq).pos)
    have hstep := (lift_hit_and_avoid_card (box r ps) (lprod ps) p hlt hp.one_le hcop (r p)).2
    simp only [box, lprodMinus1]
    rw [hstep, ih hps_p hnodup.2]

lemma box_avoids_prime (r : ℕ → ℤ) {ps : List ℕ} {q : ℕ} (hq : q ∈ ps) :
    ∀ y ∈ box r ps, ¬ (q : ℤ) ∣ (y : ℤ) - r q := by
  induction ps with
  | nil => exact absurd hq List.not_mem_nil
  | cons p ps ih =>
    intro y hy
    simp only [box, Finset.mem_filter, Finset.mem_image, Finset.mem_product, Finset.mem_range] at hy
    rcases List.mem_cons.mp hq with rfl | hqps
    · exact hy.2
    · obtain ⟨⟨⟨x, k⟩, ⟨hx, _⟩, rfl⟩, _⟩ := hy
      intro hdvd
      have hqL : (q : ℤ) ∣ (lprod ps : ℤ) * (k : ℤ) :=
        dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr (dvd_lprod_of_mem hqps)) _
      have hqx : (q : ℤ) ∣ (x : ℤ) - r q := by
        have hsub := dvd_sub hdvd hqL
        have heq : ((x + lprod ps * k : ℕ) : ℤ) - r q - (lprod ps : ℤ) * (k : ℤ) = (x : ℤ) - r q := by
          push_cast; ring
        rwa [heq] at hsub
      exact ih hqps x hx hqx

lemma box_hit_le_ntPairs (r : ℕ → ℤ) {ps : List ℕ} (hp_prime : ∀ q ∈ ps, q.Prime)
    (hnodup : ps.Nodup) :
    ∀ db ∈ ntPairs ps, ∀ c : ℤ,
      ((box r ps).filter (fun y : ℕ => (db.1 : ℤ) ∣ (y : ℤ) - c)).card ≤ db.2 := by
  induction ps with
  | nil => simp [ntPairs]
  | cons p ps ih =>
    rw [List.nodup_cons] at hnodup
    have hp : p.Prime := hp_prime p List.mem_cons_self
    have hps_p : ∀ q ∈ ps, q.Prime := fun q hq => hp_prime q (List.mem_cons_of_mem p hq)
    have hcop : Nat.Coprime (lprod ps) p :=
      coprime_lprod_of_prime hp fun q hq => ⟨hps_p q hq, fun hqp => hnodup.1 (hqp ▸ hq)⟩
    have hlt := box_lt_lprod r (fun q hq => (hps_p q hq).pos)
    have ih' := ih hps_p hnodup.2
    intro db hdb c
    simp only [ntPairs, List.mem_append, List.mem_cons, List.mem_map] at hdb
    rcases hdb with ⟨⟨d, b⟩, hdb', rfl⟩ | rfl | ⟨⟨d, b⟩, hdb', rfl⟩
    · let W := (box r ps).filter (fun x : ℕ => (d : ℤ) ∣ (x : ℤ) - c)
      have hW_lt : ∀ x ∈ W, x < lprod ps := fun x hx => hlt x (Finset.mem_filter.mp hx).1
      have hdL : d ∣ lprod ps := fst_dvd_lprod_ntPairs (d, b) hdb'
      have hsub : (box r (p :: ps)).filter (fun y : ℕ => (d : ℤ) ∣ (y : ℤ) - c) ⊆
          ((W ×ˢ Finset.range p).image (fun xk : ℕ × ℕ => xk.1 + lprod ps * xk.2)).filter
            (fun y : ℕ => ¬ (p : ℤ) ∣ (y : ℤ) - r p) := by
        intro y hy
        simp only [box, W, Finset.mem_filter, Finset.mem_image, Finset.mem_product,
          Finset.mem_range] at hy ⊢
        obtain ⟨⟨⟨⟨x, k⟩, ⟨hx, hkp⟩, rfl⟩, hnotp⟩, hdy⟩ := hy
        have hdLk : (d : ℤ) ∣ (lprod ps : ℤ) * (k : ℤ) :=
          dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hdL) _
        have hdx : (d : ℤ) ∣ (x : ℤ) - c := by
          have hsub' := dvd_sub hdy hdLk
          have heq : ((x + lprod ps * k : ℕ) : ℤ) - c - (lprod ps : ℤ) * (k : ℤ) = (x : ℤ) - c := by
            push_cast; ring
          rwa [heq] at hsub'
        exact ⟨⟨⟨x, k⟩, ⟨⟨hx, hdx⟩, hkp⟩, rfl⟩, hnotp⟩
      calc ((box r (p :: ps)).filter (fun y : ℕ => (d : ℤ) ∣ (y : ℤ) - c)).card
          ≤ _ := Finset.card_le_card hsub
        _ = W.card * (p - 1) :=
          (lift_hit_and_avoid_card W (lprod ps) p hW_lt hp.one_le hcop (r p)).2
        _ ≤ b * (p - 1) := Nat.mul_le_mul_right (p - 1) (ih' (d, b) hdb' c)
    · have hsub : (box r (p :: ps)).filter (fun y : ℕ => (p : ℤ) ∣ (y : ℤ) - c) ⊆
          ((box r ps ×ˢ Finset.range p).image (fun xk : ℕ × ℕ => xk.1 + lprod ps * xk.2)).filter
            (fun y : ℕ => (p : ℤ) ∣ (y : ℤ) - c) := by
        intro y hy
        simp only [box, Finset.mem_filter] at hy ⊢
        exact ⟨hy.1.1, hy.2⟩
      calc ((box r (p :: ps)).filter (fun y : ℕ => (p : ℤ) ∣ (y : ℤ) - c)).card
          ≤ _ := Finset.card_le_card hsub
        _ = (box r ps).card :=
          (lift_hit_and_avoid_card (box r ps) (lprod ps) p hlt hp.one_le hcop c).1
        _ = lprodMinus1 ps := box_card r hps_p hnodup.2
    · let W := (box r ps).filter (fun x : ℕ => (d : ℤ) ∣ (x : ℤ) - c)
      have hW_lt : ∀ x ∈ W, x < lprod ps := fun x hx => hlt x (Finset.mem_filter.mp hx).1
      have hdL : d ∣ lprod ps := fst_dvd_lprod_ntPairs (d, b) hdb'
      have hsub : (box r (p :: ps)).filter (fun y : ℕ => ((d * p : ℕ) : ℤ) ∣ (y : ℤ) - c) ⊆
          ((W ×ˢ Finset.range p).image (fun xk : ℕ × ℕ => xk.1 + lprod ps * xk.2)).filter
            (fun y : ℕ => (p : ℤ) ∣ (y : ℤ) - c) := by
        intro y hy
        simp only [box, W, Finset.mem_filter, Finset.mem_image, Finset.mem_product,
          Finset.mem_range] at hy ⊢
        obtain ⟨⟨⟨⟨x, k⟩, ⟨hx, hkp⟩, rfl⟩, _⟩, hdpy⟩ := hy
        have hdy : (d : ℤ) ∣ ((x + lprod ps * k : ℕ) : ℤ) - c :=
          dvd_trans ⟨(p : ℤ), by push_cast; ring⟩ hdpy
        have hpy : (p : ℤ) ∣ ((x + lprod ps * k : ℕ) : ℤ) - c :=
          dvd_trans ⟨(d : ℤ), by push_cast; ring⟩ hdpy
        have hdLk : (d : ℤ) ∣ (lprod ps : ℤ) * (k : ℤ) :=
          dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hdL) _
        have hdx : (d : ℤ) ∣ (x : ℤ) - c := by
          have hsub' := dvd_sub hdy hdLk
          have heq : ((x + lprod ps * k : ℕ) : ℤ) - c - (lprod ps : ℤ) * (k : ℤ) = (x : ℤ) - c := by
            push_cast; ring
          rwa [heq] at hsub'
        exact ⟨⟨⟨x, k⟩, ⟨⟨hx, hdx⟩, hkp⟩, rfl⟩, hpy⟩
      calc ((box r (p :: ps)).filter (fun y : ℕ => ((d * p : ℕ) : ℤ) ∣ (y : ℤ) - c)).card
          ≤ _ := Finset.card_le_card hsub
        _ = W.card :=
          (lift_hit_and_avoid_card W (lprod ps) p hW_lt hp.one_le hcop c).1
        _ ≤ b := ih' (d, b) hdb' c

lemma prod_mem_primes_or_compPairs {ps : List ℕ} (hnodup : ps.Nodup) {S : Finset ℕ}
    (hS : S.Nonempty) (hsub : ∀ q ∈ S, q ∈ ps) :
    (∏ q ∈ S, q) ∈ ps ∨ ∃ b, (∏ q ∈ S, q, b) ∈ compPairs ps := by
  have helper : ∀ {ps : List ℕ}, ps.Nodup → ∀ {S : Finset ℕ}, S.Nonempty → (∀ q ∈ S, q ∈ ps) →
      (∃ b, (∏ q ∈ S, q, b) ∈ ntPairs ps) ∧
      ((∏ q ∈ S, q) ∈ ps ∨ ∃ b, (∏ q ∈ S, q, b) ∈ compPairs ps) := by
    intro ps hnd S hSne hSsub
    induction ps generalizing S with
    | nil =>
      obtain ⟨q, hq⟩ := hSne
      exact absurd (hSsub q hq) List.not_mem_nil
    | cons p ps ih =>
      rw [List.nodup_cons] at hnd
      by_cases hpS : p ∈ S
      · have hsub' : ∀ q ∈ S.erase p, q ∈ ps := by
          intro q hq
          rcases List.mem_cons.mp (hSsub q (Finset.mem_of_mem_erase hq)) with rfl | hqps
          · exact absurd rfl (Finset.ne_of_mem_erase hq)
          · exact hqps
        have hprod : ∏ q ∈ S, q = (∏ q ∈ S.erase p, q) * p := by
          rw [mul_comm, ← Finset.mul_prod_erase S (fun x => x) hpS]
        rcases (S.erase p).eq_empty_or_nonempty with hemp | hne
        · have hp1 : ∏ q ∈ S, q = p := by rw [hprod, hemp]; simp
          rw [hp1]
          refine ⟨⟨lprodMinus1 ps, ?_⟩, Or.inl List.mem_cons_self⟩
          simp [ntPairs]
        · obtain ⟨⟨b, hb_nt⟩, _⟩ := ih hnd.2 hne hsub'
          rw [hprod]
          refine ⟨⟨b, ?_⟩, Or.inr ⟨b, ?_⟩⟩
          · simp only [ntPairs, List.mem_append, List.mem_cons, List.mem_map]
            exact Or.inr (Or.inr ⟨(_, b), hb_nt, rfl⟩)
          · simp only [compPairs, List.mem_append, List.mem_map]
            exact Or.inr ⟨(_, b), hb_nt, rfl⟩
      · have hsub' : ∀ q ∈ S, q ∈ ps := by
          intro q hq
          rcases List.mem_cons.mp (hSsub q hq) with rfl | hqps
          · exact absurd hq hpS
          · exact hqps
        obtain ⟨⟨b, hb_nt⟩, hdisj⟩ := ih hnd.2 hSne hsub'
        refine ⟨⟨b * (p - 1), ?_⟩, ?_⟩
        · simp only [ntPairs, List.mem_append, List.mem_map]
          exact Or.inl ⟨(_, b), hb_nt, rfl⟩
        · rcases hdisj with hmem_ps | ⟨b', hb_comp⟩
          · exact Or.inl (List.mem_cons_of_mem p hmem_ps)
          · refine Or.inr ⟨b' * (p - 1), ?_⟩
            simp only [compPairs, List.mem_append, List.mem_map]
            exact Or.inl ⟨(_, b'), hb_comp, rfl⟩
  exact (helper hnodup hS hsub).2

lemma card_le_of_subset_union_list {α β : Type*} [DecidableEq α]
    (A B : Finset α) (ds : List β) (F : β → Finset α)
    (h : ∀ a ∈ A, a ∈ B ∨ ∃ d ∈ ds, a ∈ F d) :
    A.card ≤ B.card + (ds.map (fun d => (F d).card)).sum := by
  induction ds generalizing B with
  | nil =>
    simp only [List.not_mem_nil, false_and, exists_false, or_false] at h
    simpa using Finset.card_le_card h
  | cons d ds ih =>
    have h' : ∀ a ∈ A, a ∈ B ∪ F d ∨ ∃ d' ∈ ds, a ∈ F d' := by
      intro a ha
      rcases h a ha with haB | ⟨d', hd', haF⟩
      · exact Or.inl (Finset.mem_union_left _ haB)
      · rcases List.mem_cons.mp hd' with rfl | hd's
        · exact Or.inl (Finset.mem_union_right _ haF)
        · exact Or.inr ⟨d', hd's, haF⟩
    have step := ih (B ∪ F d) h'
    have hu := Finset.card_union_le B (F d)
    simp only [List.map_cons, List.sum_cons]
    omega

/-- Reduced-box fibre recurrence: `(uncovBox r ps).card * (p - 1)` vs `(uncovBox r (p :: ps)).card`. -/
lemma uncovBox_cons_bound (r : ℕ → ℤ) {p : ℕ} {ps : List ℕ}
    (hp_all : ∀ q ∈ p :: ps, q.Prime) (hnodup : (p :: ps).Nodup) :
    (uncovBox r ps).card * (p - 1) ≤ (uncovBox r (p :: ps)).card +
      ((ntPairs ps).map (fun db => min (uncovBox r ps).card db.2)).sum := by
  have hp : p.Prime := hp_all p List.mem_cons_self
  have hps_p : ∀ q ∈ ps, q.Prime := fun q hq => hp_all q (List.mem_cons_of_mem p hq)
  have hnd := List.nodup_cons.mp hnodup
  have hcop : Nat.Coprime (lprod ps) p :=
    coprime_lprod_of_prime hp fun q hq => ⟨hps_p q hq, fun hqp => hnd.1 (hqp ▸ hq)⟩
  set U := uncovBox r ps
  set U' := uncovBox r (p :: ps)
  have hU_sub : U ⊆ box r ps := Finset.filter_subset _ _
  have hU_lt : ∀ x ∈ U, x < lprod ps :=
    fun x hx => box_lt_lprod r (fun q hq => (hps_p q hq).pos) x (hU_sub hx)
  let S₀ : Finset ℕ := (U ×ˢ Finset.range p).image (fun xk : ℕ × ℕ => xk.1 + lprod ps * xk.2)
  let B₀ : Finset ℕ := S₀.filter (fun y : ℕ => ¬ (p : ℤ) ∣ (y : ℤ) - r p)
  have hB₀_card : B₀.card = U.card * (p - 1) :=
    (lift_hit_and_avoid_card U (lprod ps) p hU_lt hp.one_le hcop (r p)).2
  have hB₀_box : B₀ ⊆ box r (p :: ps) := by
    intro y hy
    simp only [B₀, S₀, box, Finset.mem_filter, Finset.mem_image, Finset.mem_product,
      Finset.mem_range] at hy ⊢
    obtain ⟨⟨⟨x, k⟩, ⟨hxU, hkp⟩, rfl⟩, hnotp⟩ := hy
    exact ⟨⟨⟨x, k⟩, ⟨hU_sub hxU, hkp⟩, rfl⟩, hnotp⟩
  let F : ℕ × ℕ → Finset ℕ := fun db =>
    B₀.filter (fun y : ℕ => ((db.1 * p : ℕ) : ℤ) ∣ (y : ℤ) - r (db.1 * p))
  have hcov : ∀ y ∈ B₀, y ∈ U' ∨ ∃ db ∈ ntPairs ps, y ∈ F db := by
    intro y hy
    by_cases hyU' : y ∈ U'
    · exact Or.inl hyU'
    · have hy_box : y ∈ box r (p :: ps) := hB₀_box hy
      have hnot : ¬ ∀ db ∈ compPairs (p :: ps), ¬ (db.1 : ℤ) ∣ (y : ℤ) - r db.1 :=
        fun hall => hyU' (Finset.mem_filter.mpr ⟨hy_box, hall⟩)
      push Not at hnot
      obtain ⟨db, hdb, hdvd⟩ := hnot
      simp only [compPairs, List.mem_append, List.mem_map] at hdb
      rcases hdb with ⟨⟨d, b⟩, hdb_c, rfl⟩ | ⟨⟨d, b⟩, hdb_nt, rfl⟩
      · exfalso
        simp only [B₀, S₀, Finset.mem_filter, Finset.mem_image, Finset.mem_product,
          Finset.mem_range] at hy
        obtain ⟨⟨⟨x, k⟩, ⟨hxU, _⟩, rfl⟩, _⟩ := hy
        have hdL : d ∣ lprod ps := fst_dvd_lprod_ntPairs (d, b) (compPairs_subset_ntPairs (d, b) hdb_c)
        have hdLk : (d : ℤ) ∣ (lprod ps : ℤ) * (k : ℤ) :=
          dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hdL) _
        have hdx : (d : ℤ) ∣ (x : ℤ) - r d := by
          have hsub := dvd_sub hdvd hdLk
          have heq : ((x + lprod ps * k : ℕ) : ℤ) - r d - (lprod ps : ℤ) * (k : ℤ) = (x : ℤ) - r d := by
            push_cast; ring
          rwa [heq] at hsub
        exact (Finset.mem_filter.mp hxU).2 (d, b) hdb_c hdx
      · exact Or.inr ⟨(d, b), hdb_nt, Finset.mem_filter.mpr ⟨hy, hdvd⟩⟩
  have hunion := card_le_of_subset_union_list B₀ U' (ntPairs ps) F hcov
  have hall : ∀ db ∈ ntPairs ps, (F db).card ≤ min U.card db.2 := by
    intro ⟨d, b⟩ hdb
    apply le_min
    · have hsub1 : F (d, b) ⊆ S₀.filter (fun y : ℕ => (p : ℤ) ∣ (y : ℤ) - r (d * p)) := by
        intro y hy
        simp only [F, B₀, Finset.mem_filter] at hy ⊢
        exact ⟨hy.1.1, dvd_trans ⟨(d : ℤ), by push_cast; ring⟩ hy.2⟩
      calc (F (d, b)).card ≤ _ := Finset.card_le_card hsub1
        _ = U.card := (lift_hit_and_avoid_card U (lprod ps) p hU_lt hp.one_le hcop (r (d * p))).1
    · have hsub2 : F (d, b) ⊆ (box r (p :: ps)).filter
          (fun y : ℕ => ((d * p : ℕ) : ℤ) ∣ (y : ℤ) - r (d * p)) := by
        intro y hy
        simp only [F, Finset.mem_filter] at hy ⊢
        exact ⟨hB₀_box hy.1, hy.2⟩
      have hmem_nt : (d * p, b) ∈ ntPairs (p :: ps) := by
        simp only [ntPairs, List.mem_append, List.mem_cons, List.mem_map]
        exact Or.inr (Or.inr ⟨(d, b), hdb, rfl⟩)
      exact le_trans (Finset.card_le_card hsub2)
        (box_hit_le_ntPairs r hp_all hnodup (d * p, b) hmem_nt (r (d * p)))
  have hF_le : ((ntPairs ps).map (fun db => (F db).card)).sum ≤
      ((ntPairs ps).map (fun db => min U.card db.2)).sum := by
    suffices ∀ l : List (ℕ × ℕ), (∀ db ∈ l, (F db).card ≤ min U.card db.2) →
        (l.map (fun db => (F db).card)).sum ≤ (l.map (fun db => min U.card db.2)).sum from
      this (ntPairs ps) hall
    intro l hl
    induction l with
    | nil => simp
    | cons db ds ih =>
      simp only [List.map_cons, List.sum_cons]
      have h1 := hl db List.mem_cons_self
      have h2 := ih fun x hx => hl x (List.mem_cons_of_mem db hx)
      omega
  rw [← hB₀_card]
  omega

/-- Pointwise dominance `2 ≤ w ≤ p` between baseline primes `ws` and actual primes `ps`. -/
def Dom : List ℕ → List ℕ → Prop
  | [], [] => True
  | w :: ws, p :: ps => 2 ≤ w ∧ w ≤ p ∧ Dom ws ps
  | _, _ => False

/-- Depth-`≤ 12` tree fold computing `(bigCount, smallSum)` without intermediate lists or division. -/
def treeStats (Uw m : ℕ) : List ℕ → ℕ × ℕ
  | [] => (0, 0)
  | w :: ws =>
      let l := treeStats Uw (m * (w - 1)) ws
      let r := treeStats Uw m ws
      let mid := lprodMinus1 ws * m
      if Uw < mid then (l.1 + 1 + r.1, l.2 + r.2)
      else (l.1 + r.1, l.2 + mid + r.2)

def minCapTerm (A Bp : ℚ) (mp : ℕ) (db : ℕ × ℕ) : ℚ :=
  min A (((db.2 * mp : ℕ) : ℚ) / Bp)

lemma map_minCapTerm_scale (A Bp : ℚ) (mp s : ℕ) (l : List (ℕ × ℕ)) :
    ((l.map (fun db => (db.1, db.2 * s))).map (minCapTerm A Bp mp)).sum =
      (l.map (minCapTerm A Bp (mp * s))).sum := by
  induction l with
  | nil => simp
  | cons db l ih =>
    simp only [List.map_cons, List.sum_cons, ih, minCapTerm, mul_assoc, mul_comm s mp]

lemma map_minCapTerm_fst (A Bp : ℚ) (mp p : ℕ) (l : List (ℕ × ℕ)) :
    ((l.map (fun db => (db.1 * p, db.2))).map (minCapTerm A Bp mp)).sum =
      (l.map (minCapTerm A Bp mp)).sum := by
  induction l with
  | nil => simp
  | cons db l ih => simp only [List.map_cons, List.sum_cons, ih, minCapTerm]

lemma treeStats_bound (A : ℚ) (Uw Bw Bp : ℕ) (hBw : 0 < Bw) (hBp : 0 < Bp) :
    ∀ {ws ps : List ℕ}, Dom ws ps → ∀ (mw mp : ℕ),
      (lprodMinus1 ps * mp) * Bw ≤ (lprodMinus1 ws * mw) * Bp →
      ((ntPairs ps).map (minCapTerm A (Bp : ℚ) mp)).sum ≤
        ((treeStats Uw mw ws).1 : ℚ) * A + ((treeStats Uw mw ws).2 : ℚ) / Bw
  | [], [], _, _, _, _ => by simp [ntPairs, treeStats]
  | [], _ :: _, h, _, _, _ => by simp [Dom] at h
  | _ :: _, [], h, _, _, _ => by simp [Dom] at h
  | w :: ws, p :: ps, ⟨hw2, hwp, hdom⟩, mw, mp, hinv => by
    have hBw_q : (0 : ℚ) < Bw := by exact_mod_cast hBw
    have hBp_q : (0 : ℚ) < Bp := by exact_mod_cast hBp
    have hinv_left : (lprodMinus1 ps * (mp * (p - 1))) * Bw ≤
        (lprodMinus1 ws * (mw * (w - 1))) * Bp := by
      calc (lprodMinus1 ps * (mp * (p - 1))) * Bw
          = (lprodMinus1 (p :: ps) * mp) * Bw := by simp only [lprodMinus1]; ring
        _ ≤ (lprodMinus1 (w :: ws) * mw) * Bp := hinv
        _ = (lprodMinus1 ws * (mw * (w - 1))) * Bp := by simp only [lprodMinus1]; ring
    have hinv_right : (lprodMinus1 ps * mp) * Bw ≤ (lprodMinus1 ws * mw) * Bp := by
      have hw1_pos : 0 < w - 1 := by omega
      have hmul : ((lprodMinus1 ps * mp) * Bw) * (w - 1) ≤
          ((lprodMinus1 ws * mw) * Bp) * (w - 1) := by
        calc ((lprodMinus1 ps * mp) * Bw) * (w - 1)
            ≤ ((lprodMinus1 ps * mp) * Bw) * (p - 1) :=
              Nat.mul_le_mul_left _ (by omega)
          _ = (lprodMinus1 (p :: ps) * mp) * Bw := by simp only [lprodMinus1]; ring
          _ ≤ (lprodMinus1 (w :: ws) * mw) * Bp := hinv
          _ = ((lprodMinus1 ws * mw) * Bp) * (w - 1) := by simp only [lprodMinus1]; ring
      exact Nat.le_of_mul_le_mul_right hmul hw1_pos
    have ihl := treeStats_bound A Uw Bw Bp hBw hBp hdom (mw * (w - 1)) (mp * (p - 1)) hinv_left
    have ihr := treeStats_bound A Uw Bw Bp hBw hBp hdom mw mp hinv_right
    have hmid_le : (((lprodMinus1 ps * mp : ℕ) : ℚ) / Bp) ≤
        (((lprodMinus1 ws * mw : ℕ) : ℚ) / Bw) := by
      rw [div_le_div_iff₀ hBp_q hBw_q]
      exact_mod_cast hinv_right
    simp only [ntPairs, List.map_append, List.sum_append, List.map_cons, List.sum_cons,
      map_minCapTerm_scale, map_minCapTerm_fst, treeStats]
    set l := treeStats Uw (mw * (w - 1)) ws
    set rt := treeStats Uw mw ws
    set mid := lprodMinus1 ws * mw
    by_cases hcmp : Uw < mid
    · simp only [if_pos hcmp, Nat.cast_add, Nat.cast_one, add_div]
      have hmid_A : minCapTerm A (Bp : ℚ) mp (p, lprodMinus1 ps) ≤ A := min_le_left _ _
      linarith
    · simp only [if_neg hcmp, Nat.cast_add, add_div]
      have hmid_cap : minCapTerm A (Bp : ℚ) mp (p, lprodMinus1 ps) ≤ (mid : ℚ) / Bw := by
        calc minCapTerm A (Bp : ℚ) mp (p, lprodMinus1 ps)
            ≤ ((lprodMinus1 ps * mp : ℕ) : ℚ) / Bp := min_le_right _ _
          _ ≤ (mid : ℚ) / Bw := hmid_le
      linarith

/-- One inductive density step on `uncovBox` from `(ws, ps)` to `(w :: ws, p :: ps)`. -/
lemma box_density_step (w p : ℕ) (ws ps : List ℕ)
    (Uw Bw U_next B_next : ℕ)
    (hp_all : ∀ q ∈ p :: ps, q.Prime) (hnodup : (p :: ps).Nodup)
    (hw2 : 2 ≤ w) (hwp : w ≤ p) (hdom : Dom ws ps)
    (hws2 : ∀ q ∈ ws, 2 ≤ q)
    (hBw : Bw = lprodMinus1 ws) (hB_next : B_next = Bw * (w - 1))
    (hbig : (treeStats Uw 1 ws).1 ≤ w - 1)
    (hstep_num : U_next + (treeStats Uw 1 ws).1 * Uw + (treeStats Uw 1 ws).2 ≤ (w - 1) * Uw)
    (r : ℕ → ℤ)
    (hprev : (Uw : ℚ) / Bw ≤ ((uncovBox r ps).card : ℚ) / lprodMinus1 ps) :
    (U_next : ℚ) / B_next ≤ ((uncovBox r (p :: ps)).card : ℚ) / lprodMinus1 (p :: ps) := by
  have hp : p.Prime := hp_all p List.mem_cons_self
  have hps_ge2 : ∀ q ∈ ps, 2 ≤ q := fun q hq => (hp_all q (List.mem_cons_of_mem p hq)).two_le
  have hBw_pos : 0 < Bw := hBw ▸ lprodMinus1_pos hws2
  have hBp_pos : 0 < lprodMinus1 ps := lprodMinus1_pos hps_ge2
  have hBw_q : (0 : ℚ) < Bw := by exact_mod_cast hBw_pos
  have hBp_q : (0 : ℚ) < lprodMinus1 ps := by exact_mod_cast hBp_pos
  have hw1_q : (0 : ℚ) < (w - 1 : ℕ) := by exact_mod_cast (show 0 < w - 1 by omega)
  have hp1_q : (0 : ℚ) < (p - 1 : ℕ) := by exact_mod_cast (show 0 < p - 1 by omega)
  have hwp1_q : ((w - 1 : ℕ) : ℚ) ≤ (p - 1 : ℕ) := by exact_mod_cast (show w - 1 ≤ p - 1 by omega)
  set A : ℚ := ((uncovBox r ps).card : ℚ) / lprodMinus1 ps
  set A' : ℚ := ((uncovBox r (p :: ps)).card : ℚ) / lprodMinus1 (p :: ps)
  have hcard := uncovBox_cons_bound r hp_all hnodup
  have hmin_sum : (((ntPairs ps).map (fun db => min (uncovBox r ps).card db.2)).sum : ℚ) /
      lprodMinus1 ps ≤ ((ntPairs ps).map (minCapTerm A (lprodMinus1 ps : ℚ) 1)).sum := by
    have hall : ∀ db ∈ ntPairs ps,
        ((min (uncovBox r ps).card db.2 : ℕ) : ℚ) / lprodMinus1 ps ≤
          minCapTerm A (lprodMinus1 ps : ℚ) 1 db := by
      intro db _
      simp only [minCapTerm, mul_one]
      apply le_min
      · exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.min_le_left _ _) hBp_q.le
      · exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.min_le_right _ _) hBp_q.le
    suffices ∀ l : List (ℕ × ℕ), (∀ db ∈ l,
        ((min (uncovBox r ps).card db.2 : ℕ) : ℚ) / lprodMinus1 ps ≤
          minCapTerm A (lprodMinus1 ps : ℚ) 1 db) →
        ((l.map (fun db => min (uncovBox r ps).card db.2)).sum : ℚ) / lprodMinus1 ps ≤
          (l.map (minCapTerm A (lprodMinus1 ps : ℚ) 1)).sum from this (ntPairs ps) hall
    intro l hl
    induction l with
    | nil => simp
    | cons db ds ih =>
      simp only [List.map_cons, List.sum_cons, Nat.cast_add, add_div]
      linarith [hl db List.mem_cons_self, ih fun x hx => hl x (List.mem_cons_of_mem db hx)]
  have hA'_ge : A - ((ntPairs ps).map (minCapTerm A (lprodMinus1 ps : ℚ) 1)).sum /
      ((p - 1 : ℕ) : ℚ) ≤ A' := by
    have hcard_q : ((uncovBox r ps).card : ℚ) * ((p - 1 : ℕ) : ℚ) ≤
        (uncovBox r (p :: ps)).card +
        (((ntPairs ps).map (fun db => min (uncovBox r ps).card db.2)).sum : ℚ) := by
      exact_mod_cast hcard
    have hprod_eq : (lprodMinus1 (p :: ps) : ℚ) = (lprodMinus1 ps : ℚ) * ((p - 1 : ℕ) : ℚ) := by
      simp [lprodMinus1]
    have hdiv := div_le_div_of_nonneg_right hcard_q
      (mul_pos hBp_q hp1_q).le
    have hs1 : ((uncovBox r ps).card : ℚ) * ((p - 1 : ℕ) : ℚ) /
        ((lprodMinus1 ps : ℚ) * ((p - 1 : ℕ) : ℚ)) = A := by
      simp only [A]; field_simp [hBp_q.ne', hp1_q.ne']
    have hs2 : ((uncovBox r (p :: ps)).card +
        (((ntPairs ps).map (fun db => min (uncovBox r ps).card db.2)).sum : ℚ)) /
        ((lprodMinus1 ps : ℚ) * ((p - 1 : ℕ) : ℚ)) =
        A' + ((((ntPairs ps).map (fun db => min (uncovBox r ps).card db.2)).sum : ℚ) /
          lprodMinus1 ps) / ((p - 1 : ℕ) : ℚ) := by
      simp only [A', hprod_eq]; field_simp [hBp_q.ne', hp1_q.ne']
    have hst1 : A ≤ A' + ((((ntPairs ps).map (fun db => min (uncovBox r ps).card db.2)).sum : ℚ) /
        lprodMinus1 ps) / ((p - 1 : ℕ) : ℚ) := by linarith
    have hst2 := div_le_div_of_nonneg_right hmin_sum hp1_q.le
    linarith
  have htree := treeStats_bound A Uw Bw (lprodMinus1 ps) hBw_pos hBp_pos hdom 1 1
    (by simp [hBw, mul_comm])
  set c := (treeStats Uw 1 ws).1
  set S := (treeStats Uw 1 ws).2
  have hc_le_w1 : (c : ℚ) ≤ ((w - 1 : ℕ) : ℚ) := by exact_mod_cast hbig
  have hc_le_p1 : (c : ℚ) ≤ ((p - 1 : ℕ) : ℚ) := le_trans hc_le_w1 hwp1_q
  have hstep_q : (U_next : ℚ) + (c : ℚ) * Uw + S ≤ ((w - 1 : ℕ) : ℚ) * Uw := by
    exact_mod_cast hstep_num
  have hA_nn : 0 ≤ (Uw : ℚ) / Bw := by positivity
  have hmono : (U_next : ℚ) / B_next ≤ A - ((c : ℚ) * A + (S : ℚ) / Bw) / ((p - 1 : ℕ) : ℚ) := by
    have h1 : A - ((c : ℚ) * A + (S : ℚ) / Bw) / ((p - 1 : ℕ) : ℚ) =
        A * (1 - (c : ℚ) / ((p - 1 : ℕ) : ℚ)) - ((S : ℚ) / Bw) / ((p - 1 : ℕ) : ℚ) := by
      field_simp [hp1_q.ne']; ring
    have h3 : (c : ℚ) / ((p - 1 : ℕ) : ℚ) ≤ (c : ℚ) / ((w - 1 : ℕ) : ℚ) :=
      div_le_div_of_nonneg_left (by positivity) hw1_q hwp1_q
    have h4 : ((S : ℚ) / Bw) / ((p - 1 : ℕ) : ℚ) ≤ ((S : ℚ) / Bw) / ((w - 1 : ℕ) : ℚ) :=
      div_le_div_of_nonneg_left (by positivity) hw1_q hwp1_q
    have h5 : ((Uw : ℚ) / Bw) * (1 - (c : ℚ) / ((w - 1 : ℕ) : ℚ)) ≤
        A * (1 - (c : ℚ) / ((p - 1 : ℕ) : ℚ)) :=
      mul_le_mul hprev (by linarith) (by rw [sub_nonneg, div_le_one hw1_q]; exact hc_le_w1)
        (le_trans hA_nn hprev)
    have h6 : (U_next : ℚ) / B_next ≤
        ((Uw : ℚ) / Bw) * (1 - (c : ℚ) / ((w - 1 : ℕ) : ℚ)) - ((S : ℚ) / Bw) / ((w - 1 : ℕ) : ℚ) := by
      rw [hB_next, Nat.cast_mul, div_le_iff₀ (mul_pos hBw_q hw1_q)]
      have hcalc : (((Uw : ℚ) / Bw) * (1 - (c : ℚ) / ((w - 1 : ℕ) : ℚ)) -
          ((S : ℚ) / Bw) / ((w - 1 : ℕ) : ℚ)) * (Bw * ((w - 1 : ℕ) : ℚ)) =
          ((w - 1 : ℕ) : ℚ) * Uw - (c : ℚ) * Uw - S := by
        field_simp [hBw_q.ne', hw1_q.ne']
      linarith
    linarith
  have htree_div := div_le_div_of_nonneg_right htree hp1_q.le
  linarith

/-- Extract strictly increasing elements from any `Finset ℕ` by iterated `min'`. -/
lemma finset_sorted_list (n : ℕ) :
    ∀ (S : Finset ℕ), S.card = n →
      ∃ l : List ℕ, l.length = n ∧ l.Pairwise (· < ·) ∧ ∀ x, x ∈ l ↔ x ∈ S := by
  induction n with
  | zero =>
    intro S hS
    refine ⟨[], rfl, List.Pairwise.nil, ?_⟩
    rw [Finset.card_eq_zero.mp hS]
    simp
  | succ n ih =>
    intro S hS
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    let a := S.min' hne
    have ha : a ∈ S := S.min'_mem hne
    have hcard' : (S.erase a).card = n := by
      rw [Finset.card_erase_of_mem ha, hS]; omega
    obtain ⟨l, hlen, hpw, hmem⟩ := ih (S.erase a) hcard'
    refine ⟨a :: l, by simp [hlen], List.pairwise_cons.mpr ⟨?_, hpw⟩, ?_⟩
    · intro b hb
      have hbS : b ∈ S.erase a := (hmem b).mp hb
      exact lt_of_le_of_ne (S.min'_le b (Finset.mem_of_mem_erase hbS))
        (Finset.ne_of_mem_erase hbS).symm
    · intro x
      simp only [List.mem_cons, hmem, Finset.mem_erase]
      by_cases hxa : x = a
      · subst hxa; simp [ha]
      · simp [hxa]

/-- Twelve strictly increasing odd primes leave `uncovBox` nonempty (`≥ 60740117117 / 2942985830400`). -/
lemma twelve_odd_primes_uncovBox_pos
    {p₁ p₂ p₃ p₄ p₅ p₆ p₇ p₈ p₉ p₁₀ p₁₁ p₁₂ : ℕ}
    (hp_all : ∀ p ∈ [p₁, p₂, p₃, p₄, p₅, p₆, p₇, p₈, p₉, p₁₀, p₁₁, p₁₂], p.Prime ∧ 3 ≤ p)
    (hpw : [p₁, p₂, p₃, p₄, p₅, p₆, p₇, p₈, p₉, p₁₀, p₁₁, p₁₂].Pairwise (· < ·))
    (r : ℕ → ℤ) :
    0 < (uncovBox r [p₁₂, p₁₁, p₁₀, p₉, p₈, p₇, p₆, p₅, p₄, p₃, p₂, p₁]).card := by
  have odd_m : ∀ p ∈ [p₁, p₂, p₃, p₄, p₅, p₆, p₇, p₈, p₉, p₁₀, p₁₁, p₁₂], p % 2 = 1 := by
    intro p hp; obtain ⟨hpp, hp3⟩ := hp_all p hp
    exact Nat.odd_iff.mp (hpp.odd_of_ne_two (by omega))
  have hlt := hpw
  simp only [List.pairwise_cons, List.mem_cons, forall_eq_or_imp, List.not_mem_nil,
    IsEmpty.forall_iff, implies_true, and_true, List.Pairwise.nil] at hlt
  have ho1 := odd_m p₁ (by simp); have ho2 := odd_m p₂ (by simp)
  have ho3 := odd_m p₃ (by simp); have ho4 := odd_m p₄ (by simp)
  have ho5 := odd_m p₅ (by simp); have ho6 := odd_m p₆ (by simp)
  have ho7 := odd_m p₇ (by simp); have ho8 := odd_m p₈ (by simp)
  have ho9 := odd_m p₉ (by simp); have ho10 := odd_m p₁₀ (by simp)
  have ho11 := odd_m p₁₁ (by simp); have ho12 := odd_m p₁₂ (by simp)
  have g1 : 3 ≤ p₁ := (hp_all p₁ (by simp)).2
  have g2 : 5 ≤ p₂ := by have := hlt.1.1; omega
  have g3 : 7 ≤ p₃ := by have := hlt.2.1.1; omega
  have n9 : p₄ ≠ 9 := by rintro rfl; exact absurd (hp_all 9 (by simp)).1 (by decide)
  have g4 : 11 ≤ p₄ := by have := hlt.2.2.1.1; omega
  have g5 : 13 ≤ p₅ := by have := hlt.2.2.2.1.1; omega
  have n15 : p₆ ≠ 15 := by rintro rfl; exact absurd (hp_all 15 (by simp)).1 (by decide)
  have g6 : 17 ≤ p₆ := by have := hlt.2.2.2.2.1.1; omega
  have g7 : 19 ≤ p₇ := by have := hlt.2.2.2.2.2.1.1; omega
  have n21 : p₈ ≠ 21 := by rintro rfl; exact absurd (hp_all 21 (by simp)).1 (by decide)
  have g8 : 23 ≤ p₈ := by have := hlt.2.2.2.2.2.2.1.1; omega
  have n25 : p₉ ≠ 25 := by rintro rfl; exact absurd (hp_all 25 (by simp)).1 (by decide)
  have n27 : p₉ ≠ 27 := by rintro rfl; exact absurd (hp_all 27 (by simp)).1 (by decide)
  have g9 : 29 ≤ p₉ := by have := hlt.2.2.2.2.2.2.2.1.1; omega
  have g10 : 31 ≤ p₁₀ := by have := hlt.2.2.2.2.2.2.2.2.1.1; omega
  have n33 : p₁₁ ≠ 33 := by rintro rfl; exact absurd (hp_all 33 (by simp)).1 (by decide)
  have n35 : p₁₁ ≠ 35 := by rintro rfl; exact absurd (hp_all 35 (by simp)).1 (by decide)
  have g11 : 37 ≤ p₁₁ := by have := hlt.2.2.2.2.2.2.2.2.2.1.1; omega
  have n39 : p₁₂ ≠ 39 := by rintro rfl; exact absurd (hp_all 39 (by simp)).1 (by decide)
  have g12 : 41 ≤ p₁₂ := by have := hlt.2.2.2.2.2.2.2.2.2.2; omega

  have pr : ∀ q ∈ [p₁₂, p₁₁, p₁₀, p₉, p₈, p₇, p₆, p₅, p₄, p₃, p₂, p₁], q.Prime := by
    intro q hq
    change q ∈ [p₁, p₂, p₃, p₄, p₅, p₆, p₇, p₈, p₉, p₁₀, p₁₁, p₁₂].reverse at hq
    exact (hp_all q (List.mem_reverse.mp hq)).1
  have nd12 : [p₁₂, p₁₁, p₁₀, p₉, p₈, p₇, p₆, p₅, p₄, p₃, p₂, p₁].Nodup := by
    change [p₁, p₂, p₃, p₄, p₅, p₆, p₇, p₈, p₉, p₁₀, p₁₁, p₁₂].reverse.Nodup
    exact List.nodup_reverse.mpr (hpw.imp ne_of_lt)
  have nd11 := (List.nodup_cons.mp nd12).2
  have nd10 := (List.nodup_cons.mp nd11).2
  have nd9 := (List.nodup_cons.mp nd10).2
  have nd8 := (List.nodup_cons.mp nd9).2
  have nd7 := (List.nodup_cons.mp nd8).2
  have nd6 := (List.nodup_cons.mp nd7).2
  have nd5 := (List.nodup_cons.mp nd6).2
  have nd4 := (List.nodup_cons.mp nd5).2
  have nd3 := (List.nodup_cons.mp nd4).2
  have nd2 := (List.nodup_cons.mp nd3).2
  have nd1 := (List.nodup_cons.mp nd2).2

  have pr_sub : ∀ {l : List ℕ},
      (∀ q ∈ l, q ∈ [p₁₂, p₁₁, p₁₀, p₉, p₈, p₇, p₆, p₅, p₄, p₃, p₂, p₁]) → ∀ q ∈ l, q.Prime :=
    fun hsub q hq => pr q (hsub q hq)

  have s0 : ((1 : ℕ) : ℚ) / 1 ≤ ((uncovBox r []).card : ℚ) / lprodMinus1 [] := by
    simp [uncovBox, box, compPairs, lprodMinus1]
  have s1 := box_density_step 3 p₁ [] [] 1 1 2 2
    (pr_sub (by simp)) nd1 (by decide) g1 trivial
    (fun _ h => absurd h List.not_mem_nil) (by decide) (by decide) (by decide) (by decide) r s0
  have s2 := box_density_step 5 p₂ [3] [p₁] 2 2 7 8
    (pr_sub (by simp)) nd2 (by decide) g2 ⟨by decide, g1, trivial⟩
    (by decide) (by decide) (by decide) (by decide) (by decide) r s1
  have s3 := box_density_step 7 p₃ [5, 3] [p₂, p₁] 7 8 35 48
    (pr_sub (by simp)) nd3 (by decide) g3 ⟨by decide, g2, by decide, g1, trivial⟩
    (by decide) (by decide) (by decide) (by decide) (by decide) r s2
  have s4 := box_density_step 11 p₄ [7, 5, 3] [p₃, p₂, p₁] 35 48 293 480
    (pr_sub (by simp)) nd4 (by decide) g4 ⟨by decide, g3, by decide, g2, by decide, g1, trivial⟩
    (by decide) (by decide) (by decide) (by decide) (by decide) r s3
  have s5 := box_density_step 13 p₅ [11, 7, 5, 3] [p₄, p₃, p₂, p₁] 293 480 2841 5760
    (pr_sub (by simp)) nd5 (by decide) g5
    ⟨by decide, g4, by decide, g3, by decide, g2, by decide, g1, trivial⟩
    (by decide) (by decide) (by decide) (by decide) (by decide) r s4
  have s6 := box_density_step 17 p₆ [13, 11, 7, 5, 3] [p₅, p₄, p₃, p₂, p₁] 2841 5760 36240 92160
    (pr_sub (by simp)) nd6 (by decide) g6
    ⟨by decide, g5, by decide, g4, by decide, g3, by decide, g2, by decide, g1, trivial⟩
    (by decide) (by decide) (by decide) (by decide) (by decide) r s5
  have s7 := box_density_step 19 p₇ [17, 13, 11, 7, 5, 3] [p₆, p₅, p₄, p₃, p₂, p₁]
    36240 92160 499065 1658880
    (pr_sub (by simp)) nd7 (by decide) g7
    ⟨by decide, g6, by decide, g5, by decide, g4, by decide, g3, by decide, g2, by decide, g1, trivial⟩
    (by decide) (by decide) (by decide) (by decide) (by decide) r s6
  have s8 := box_density_step 23 p₈ [19, 17, 13, 11, 7, 5, 3] [p₇, p₆, p₅, p₄, p₃, p₂, p₁]
    499065 1658880 8118840 36495360
    (pr_sub (by simp)) nd8 (by decide) g8
    ⟨by decide, g7, by decide, g6, by decide, g5, by decide, g4, by decide, g3, by decide, g2,
     by decide, g1, trivial⟩
    (by decide) (by decide) (by decide) (by decide) (by decide) r s7
  have s9 := box_density_step 29 p₉ [23, 19, 17, 13, 11, 7, 5, 3] [p₈, p₇, p₆, p₅, p₄, p₃, p₂, p₁]
    8118840 36495360 163410285 1021870080
    (pr_sub (by simp)) nd9 (by decide) g9
    ⟨by decide, g8, by decide, g7, by decide, g6, by decide, g5, by decide, g4, by decide, g3,
     by decide, g2, by decide, g1, trivial⟩
    (by decide) (by decide) (by decide) (by decide) (by decide) r s8
  have s10 := box_density_step 31 p₁₀ [29, 23, 19, 17, 13, 11, 7, 5, 3]
    [p₉, p₈, p₇, p₆, p₅, p₄, p₃, p₂, p₁]
    163410285 1021870080 3135815400 30656102400
    (pr_sub (by simp)) nd10 (by decide) g10
    ⟨by decide, g9, by decide, g8, by decide, g7, by decide, g6, by decide, g5, by decide, g4,
     by decide, g3, by decide, g2, by decide, g1, trivial⟩
    (by decide) (by decide) (by decide) (by decide) (by decide) r s9
  have s11 := box_density_step 37 p₁₁ [31, 29, 23, 19, 17, 13, 11, 7, 5, 3]
    [p₁₀, p₉, p₈, p₇, p₆, p₅, p₄, p₃, p₂, p₁]
    3135815400 30656102400 62655390135 1103619686400
    (pr_sub (by simp)) nd11 (by decide) g11
    ⟨by decide, g10, by decide, g9, by decide, g8, by decide, g7, by decide, g6, by decide, g5,
     by decide, g4, by decide, g3, by decide, g2, by decide, g1, trivial⟩
    (by decide) (by decide) (by decide) (by decide) (by decide) r s10
  have s12 := box_density_step 41 p₁₂ [37, 31, 29, 23, 19, 17, 13, 11, 7, 5, 3]
    [p₁₁, p₁₀, p₉, p₈, p₇, p₆, p₅, p₄, p₃, p₂, p₁]
    62655390135 1103619686400 911101756755 44144787456000
    (pr_sub (by simp)) nd12 (by decide) g12
    ⟨by decide, g11, by decide, g10, by decide, g9, by decide, g8, by decide, g7, by decide, g6,
     by decide, g5, by decide, g4, by decide, g3, by decide, g2, by decide, g1, trivial⟩
    (by decide) (by decide) (by decide) (by decide) (by decide) r s11
  have hpos_rat : (0 : ℚ) < ((uncovBox r [p₁₂, p₁₁, p₁₀, p₉, p₈, p₇, p₆, p₅, p₄, p₃, p₂, p₁]).card : ℚ) /
      lprodMinus1 [p₁₂, p₁₁, p₁₀, p₉, p₈, p₇, p₆, p₅, p₄, p₃, p₂, p₁] :=
    lt_of_lt_of_le (by norm_num) s12
  by_contra h0
  simp only [not_lt, Nat.le_zero] at h0
  rw [h0, Nat.cast_zero, zero_div] at hpos_rat
  exact lt_irrefl 0 hpos_rat

theorem no_odd_squarefree_tuple_twelve_primes :
    OMA.R_opg_odd_incongruent_covering_systems_R1_H2_R2.H1 := by
  classical
  rintro ⟨k, a, n, P, hPcard, hn_spec, hn_inj, hcov⟩
  let Q₀ : Finset ℕ := P.filter (fun p => p.Prime ∧ 3 ≤ p)
  have hQ₀_card : Q₀.card ≤ 12 := le_trans (Finset.card_filter_le _ _) hPcard
  let pool : Finset ℕ :=
    {3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41,
     43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97}
  have hpool_prime : ∀ p ∈ pool, p.Prime ∧ 3 ≤ p := by decide
  have hpool_card : pool.card = 24 := by decide
  have hsdiff_card : 12 - Q₀.card ≤ (pool \ Q₀).card := by
    have := Finset.card_sdiff_add_card_inter pool Q₀
    have hinter : (pool ∩ Q₀).card ≤ Q₀.card := Finset.card_le_card Finset.inter_subset_right
    omega
  obtain ⟨R, hRsub, hRcard⟩ := Finset.exists_subset_card_eq hsdiff_card
  let Q : Finset ℕ := Q₀ ∪ R
  have hdisj : Disjoint Q₀ R :=
    Finset.disjoint_left.mpr fun x hx₀ hxR => (Finset.mem_sdiff.mp (hRsub hxR)).2 hx₀
  have hQ_card : Q.card = 12 := by
    rw [Finset.card_union_of_disjoint hdisj, hRcard]; omega
  have hQ_prime : ∀ p ∈ Q, p.Prime ∧ 3 ≤ p := by
    intro p hp
    rcases Finset.mem_union.mp hp with hp₀ | hpR
    · exact (Finset.mem_filter.mp hp₀).2
    · exact hpool_prime p (Finset.mem_sdiff.mp (hRsub hpR)).1
  obtain ⟨sorted, hlen, hsorted, hmem_sorted⟩ := finset_sorted_list 12 Q hQ_card
  obtain ⟨p₁, p₂, p₃, p₄, p₅, p₆, p₇, p₈, p₉, p₁₀, p₁₁, p₁₂, hlist⟩ :
      ∃ p₁ p₂ p₃ p₄ p₅ p₆ p₇ p₈ p₉ p₁₀ p₁₁ p₁₂,
        sorted = [p₁, p₂, p₃, p₄, p₅, p₆, p₇, p₈, p₉, p₁₀, p₁₁, p₁₂] := by
    rcases sorted with _ | ⟨p₁, _ | ⟨p₂, _ | ⟨p₃, _ | ⟨p₄, _ | ⟨p₅, _ | ⟨p₆, _ |
      ⟨p₇, _ | ⟨p₈, _ | ⟨p₉, _ | ⟨p₁₀, _ | ⟨p₁₁, _ | ⟨p₁₂, tl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> simp at hlen
    exact ⟨p₁, p₂, p₃, p₄, p₅, p₆, p₇, p₈, p₉, p₁₀, p₁₁, p₁₂, by simp [hlen]⟩
  have hpw : [p₁, p₂, p₃, p₄, p₅, p₆, p₇, p₈, p₉, p₁₀, p₁₁, p₁₂].Pairwise (· < ·) := hlist ▸ hsorted
  have hp_mem : ∀ p ∈ [p₁, p₂, p₃, p₄, p₅, p₆, p₇, p₈, p₉, p₁₀, p₁₁, p₁₂], p.Prime ∧ 3 ≤ p :=
    fun p hp => hQ_prime p ((hmem_sorted p).mp (hlist ▸ hp))
  let ps := [p₁₂, p₁₁, p₁₀, p₉, p₈, p₇, p₆, p₅, p₄, p₃, p₂, p₁]
  have hps_rev : ps = [p₁, p₂, p₃, p₄, p₅, p₆, p₇, p₈, p₉, p₁₀, p₁₁, p₁₂].reverse := rfl
  have hps_nodup : ps.Nodup := by
    rw [hps_rev, List.nodup_reverse]; exact hpw.imp ne_of_lt
  let r : ℕ → ℤ := fun d => if h : ∃ i, n i = d then a (Classical.choose h) else 0
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (twelve_odd_primes_uncovBox_pos hp_mem hpw r)
  have hx_box := (Finset.mem_filter.mp hx).1
  have hx_uncov := (Finset.mem_filter.mp hx).2
  obtain ⟨i, hmod⟩ := hcov (x : ℤ)
  have hdvd : ((n i) : ℤ) ∣ (x : ℤ) - a i := by
    rw [Int.modEq_iff_dvd] at hmod
    obtain ⟨t, ht⟩ := hmod
    exact ⟨-t, by linarith⟩
  have hr_eq : r (n i) = a i := by
    have hex : ∃ j, n j = n i := ⟨i, rfl⟩
    simp only [r, dif_pos hex]
    rw [hn_inj (Classical.choose_spec hex)]
  have hdvd_r : ((n i) : ℤ) ∣ (x : ℤ) - r (n i) := hr_eq ▸ hdvd
  have hpf_ne : (n i).primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr (hn_spec i).2.1
  have hpf_sub : ∀ q ∈ (n i).primeFactors, q ∈ ps := by
    intro q hq
    have hqP : q ∈ P := (hn_spec i).2.2.2 hq
    have hqprime : q.Prime := Nat.prime_of_mem_primeFactors hq
    have hqdvd : q ∣ n i := Nat.dvd_of_mem_primeFactors hq
    have hqne2 : q ≠ 2 := by
      rintro rfl
      obtain ⟨m₀, hm₀⟩ := (hn_spec i).1
      obtain ⟨m₁, hm₁⟩ := hqdvd
      omega
    have hqQ₀ : q ∈ Q₀ := Finset.mem_filter.mpr ⟨hqP, hqprime, by have := hqprime.two_le; omega⟩
    have hqQ : q ∈ Q := Finset.mem_union_left R hqQ₀
    have hqsorted : q ∈ [p₁, p₂, p₃, p₄, p₅, p₆, p₇, p₈, p₉, p₁₀, p₁₁, p₁₂] :=
      hlist ▸ (hmem_sorted q).mpr hqQ
    rwa [hps_rev, List.mem_reverse]
  have hprod_eq : ∏ q ∈ (n i).primeFactors, q = n i :=
    Nat.prod_primeFactors_of_squarefree (hn_spec i).2.2.1
  rcases prod_mem_primes_or_compPairs hps_nodup hpf_ne hpf_sub with hmem_ps | ⟨b, hb_comp⟩
  · rw [hprod_eq] at hmem_ps
    exact box_avoids_prime r hmem_ps x hx_box hdvd_r
  · rw [hprod_eq] at hb_comp
    exact hx_uncov (n i, b) hb_comp hdvd_r

end Gemini1OpgOddCoveringR1H2R2H1

theorem OMA.solution : OMA.R_opg_odd_incongruent_covering_systems_R1_H2_R2.H1 :=
  Gemini1OpgOddCoveringR1H2R2H1.no_odd_squarefree_tuple_twelve_primes
