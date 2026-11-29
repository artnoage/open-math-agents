import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H2_R1_H1_R3_H2_R1

import Mathlib

/-!
# Unitary perfect numbers with a bounded power of two

Classification of the unitary perfect numbers `n` with `n.factorization 2 ≤ 13`: they are
`6, 60, 90, 87360`.  The proof replays a finite certificate: the balance equation
`∏ (q + 1) = 2 n` over the unitary components is turned into a residual fraction, the least
odd component is confined to a finite list by an envelope bound, and every candidate is either
excluded by an arithmetic veto or passed to the next row.
-/

namespace Erdos1052Residual

structure Residual (S : Finset ℕ) (u v : ℕ) : Prop where
  hpp : ∀ q ∈ S, IsPrimePow q
  hodd : ∀ q ∈ S, Odd q
  hcop : (S : Set ℕ).Pairwise Nat.Coprime
  huv : u * ∏ q ∈ S, q = v * ∏ q ∈ S, (q + 1)
  huvc : Nat.Coprime u v
  hv : 0 < v

variable {S : Finset ℕ} {u v : ℕ}

theorem Residual.dvd_prod (h : Residual S u v) : v ∣ ∏ q ∈ S, q := by
  have h1 : v ∣ u * ∏ q ∈ S, q := by rw [h.huv]; exact dvd_mul_right _ _
  exact (Nat.Coprime.symm h.huvc).dvd_of_dvd_mul_left h1

theorem Residual.two_pow_card_dvd (h : Residual S u v) : 2 ^ S.card ∣ u := by
  have h1 : 2 ^ S.card ∣ ∏ q ∈ S, (q + 1) := by
    have : ∏ q ∈ S, (2 : ℕ) ∣ ∏ q ∈ S, (q + 1) := by
      apply Finset.prod_dvd_prod_of_dvd
      intro q hq
      exact even_iff_two_dvd.1 ((h.hodd q hq).add_one)
    simpa [Finset.prod_const] using this
  have h2 : 2 ^ S.card ∣ u * ∏ q ∈ S, q := by
    rw [h.huv]; exact h1.trans (dvd_mul_left _ _)
  have hodd : Odd (∏ q ∈ S, q) := by
    apply Finset.prod_induction _ Odd
    · intro a b ha hb; exact ha.mul hb
    · exact odd_one
    · exact h.hodd
  have hc : Nat.Coprime (2 ^ S.card) (∏ q ∈ S, q) :=
    Nat.Coprime.pow_left _ (Nat.coprime_two_left.2 hodd)
  exact hc.dvd_of_dvd_mul_right h2

theorem Residual.card_le_of_not_dvd (h : Residual S u v) {b : ℕ}
    (hb : ¬ 2 ^ (b + 1) ∣ u) : S.card ≤ b := by
  by_contra hlt
  push Not at hlt
  exact hb ((pow_dvd_pow 2 hlt).trans h.two_pow_card_dvd)

theorem Residual.forced_component (h : Residual S u v) {p f : ℕ} (hp : p.Prime)
    (hf : 1 ≤ f) (hpf : p ^ f ∣ v) :
    ∃ q ∈ S, ∃ j, f ≤ j ∧ q = p ^ j := by
  classical
  have hpv : p ∣ ∏ q ∈ S, q :=
    (dvd_pow_self p (by omega)).trans (hpf.trans h.dvd_prod)
  obtain ⟨q, hq, hpq⟩ := (Prime.dvd_finsetProd_iff hp.prime _).1 hpv
  have hcopR : Nat.Coprime (p ^ f) (∏ r ∈ S.erase q, r) := by
    apply Nat.Coprime.prod_right
    intro r hr
    have hrq : r ≠ q := (Finset.mem_erase.1 hr).1
    have hrS : r ∈ S := (Finset.mem_erase.1 hr).2
    apply Nat.Coprime.pow_left
    rw [Nat.Prime.coprime_iff_not_dvd hp]
    intro hpr
    have hc : Nat.gcd q r = 1 := h.hcop hq hrS (Ne.symm hrq)
    have : p ∣ Nat.gcd q r := Nat.dvd_gcd hpq hpr
    rw [hc] at this
    exact hp.one_lt.ne' (Nat.dvd_one.1 this)
  have hprod : ∏ r ∈ S, r = q * ∏ r ∈ S.erase q, r := by
    rw [Finset.mul_prod_erase S (fun r => r) hq]
  have hdq : p ^ f ∣ q := by
    have : p ^ f ∣ q * ∏ r ∈ S.erase q, r := by
      rw [← hprod]; exact hpf.trans h.dvd_prod
    exact hcopR.dvd_of_dvd_mul_right this
  obtain ⟨p', k, hp', hk, hkq⟩ := (isPrimePow_nat_iff q).1 (h.hpp q hq)
  have hpp' : p = p' := by
    rw [← hkq] at hpq
    exact (Nat.prime_dvd_prime_iff_eq hp hp').1 (hp.dvd_of_dvd_pow hpq)
  subst hpp'
  refine ⟨q, hq, k, ?_, hkq.symm⟩
  rw [← hkq] at hdq
  exact (Nat.pow_dvd_pow_iff_le_right hp.one_lt).1 hdq

theorem Residual.envelope (h : Residual S u v) (P : Finset ℕ) (f m : ℕ → ℕ) (L b : ℕ)
    (hL : 1 ≤ L)
    (hP : ∀ p ∈ P, p.Prime ∧ 1 ≤ f p ∧ p ^ f p ∣ v ∧ 1 ≤ m p ∧
      ∀ j, f p ≤ j → L ≤ p ^ j → m p ≤ p ^ j)
    (hS : ∀ q ∈ S, L ≤ q) (hb : S.card ≤ b) :
    u * (L ^ (b - P.card) * ∏ p ∈ P, m p) ≤
      v * ((L + 1) ^ (b - P.card) * ∏ p ∈ P, (m p + 1)) := by
  classical
  have hSpos : ∀ q ∈ S, (0 : ℚ) < q := fun q hq => by
    have := hS q hq
    exact_mod_cast (by omega : 0 < q)
  have hvQ : (0 : ℚ) < v := by exact_mod_cast h.hv
  have hLQ : (0 : ℚ) < L := by exact_mod_cast (by omega : 0 < L)
  have hcast := congrArg (Nat.cast : ℕ → ℚ) h.huv
  push_cast at hcast
  have hPpos : 0 < ∏ q ∈ S, (q : ℚ) := Finset.prod_pos hSpos
  have huv : (u : ℚ) / v = ∏ q ∈ S, (((q : ℚ) + 1) / q) := by
    rw [Finset.prod_div_distrib, div_eq_div_iff hvQ.ne' hPpos.ne']
    rw [hcast, mul_comm]
  have hex : ∀ p ∈ P, ∃ q ∈ S, ∃ j, f p ≤ j ∧ q = p ^ j := fun p hp =>
    h.forced_component (hP p hp).1 (hP p hp).2.1 (hP p hp).2.2.1
  choose! c hcS j hj hcj using hex
  have hinj : Set.InjOn c P := by
    intro p hp p' hp' hpp
    have h1 := hP p hp
    have h2 := hP p' hp'
    have : p ∣ p' ^ (j p') := by
      rw [← hcj p' hp', ← hpp, hcj p hp]
      exact dvd_pow_self p (by have := hj p hp; have := h1.2.1; omega)
    exact (Nat.prime_dvd_prime_iff_eq h1.1 h2.1).1 (h1.1.dvd_of_dvd_pow this)
  have hTS : P.image c ⊆ S := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hx
    exact hcS p hp
  have hTcard : (P.image c).card = P.card := Finset.card_image_of_injOn hinj
  have hRcard : (S \ P.image c).card = S.card - (P.image c).card :=
    Finset.card_sdiff_of_subset hTS
  have hRk : (S \ P.image c).card ≤ b - P.card := by omega
  have hsplit : ∏ q ∈ S, (((q : ℚ) + 1) / q) =
      (∏ q ∈ S \ P.image c, (((q : ℚ) + 1) / q)) *
        ∏ p ∈ P, ((((c p : ℕ) : ℚ) + 1) / (c p : ℕ)) := by
    rw [← Finset.prod_sdiff hTS, Finset.prod_image hinj]
  have hR : ∏ q ∈ S \ P.image c, (((q : ℚ) + 1) / q) ≤
      (((L : ℚ) + 1) / L) ^ (b - P.card) := by
    calc ∏ q ∈ S \ P.image c, (((q : ℚ) + 1) / q)
        ≤ ∏ q ∈ S \ P.image c, (((L : ℚ) + 1) / L) := by
          apply Finset.prod_le_prod
          · intro q hq
            have := hSpos q (Finset.mem_sdiff.1 hq).1
            positivity
          · intro q hq
            have hq' := hSpos q (Finset.mem_sdiff.1 hq).1
            have hLq : (L : ℚ) ≤ q := by exact_mod_cast hS q (Finset.mem_sdiff.1 hq).1
            rw [div_le_div_iff₀ hq' hLQ]
            nlinarith
      _ = (((L : ℚ) + 1) / L) ^ (S \ P.image c).card := Finset.prod_const _
      _ ≤ (((L : ℚ) + 1) / L) ^ (b - P.card) := by
          apply pow_le_pow_right₀ _ hRk
          rw [le_div_iff₀ hLQ]; linarith
  have hPP : ∏ p ∈ P, ((((c p : ℕ) : ℚ) + 1) / (c p : ℕ)) ≤
      ∏ p ∈ P, (((m p : ℚ) + 1) / (m p : ℕ)) := by
    apply Finset.prod_le_prod
    · intro p hp
      have := hSpos (c p) (hcS p hp)
      positivity
    · intro p hp
      have hc0 := hSpos (c p) (hcS p hp)
      have hmL := (hP p hp).2.2.2.2 (j p) (hj p hp) (by rw [← hcj p hp]; exact hS _ (hcS p hp))
      rw [← hcj p hp] at hmL
      have hm1 : (1 : ℚ) ≤ m p := by exact_mod_cast (hP p hp).2.2.2.1
      have hmc : (m p : ℚ) ≤ c p := by exact_mod_cast hmL
      rw [div_le_div_iff₀ hc0 (by linarith)]
      nlinarith
  have hm1 : ∀ p ∈ P, (1 : ℚ) ≤ m p := fun p hp => by exact_mod_cast (hP p hp).2.2.2.1
  have hY : 0 < (L : ℚ) ^ (b - P.card) * ∏ p ∈ P, (m p : ℚ) :=
    mul_pos (pow_pos hLQ _) (Finset.prod_pos fun p hp => by linarith [hm1 p hp])
  have key : (u : ℚ) / v ≤
      ((((L : ℚ) + 1) ^ (b - P.card) * ∏ p ∈ P, ((m p : ℚ) + 1)) /
        ((L : ℚ) ^ (b - P.card) * ∏ p ∈ P, (m p : ℚ))) := by
    calc (u : ℚ) / v = ∏ q ∈ S, (((q : ℚ) + 1) / q) := huv
      _ = _ := hsplit
      _ ≤ (((L : ℚ) + 1) / L) ^ (b - P.card) * ∏ p ∈ P, (((m p : ℚ) + 1) / (m p : ℕ)) := by
          apply mul_le_mul hR hPP
          · apply Finset.prod_nonneg
            intro p hp
            have := hSpos (c p) (hcS p hp)
            positivity
          · have : (0 : ℚ) ≤ ((L : ℚ) + 1) / L := by positivity
            positivity
      _ = _ := by
          rw [Finset.prod_div_distrib, div_pow, mul_div_mul_comm]
  have h2 := (div_le_div_iff₀ hvQ hY).1 key
  have h3 : (u : ℚ) * ((L : ℚ) ^ (b - P.card) * ∏ p ∈ P, (m p : ℚ)) ≤
      v * (((L : ℚ) + 1) ^ (b - P.card) * ∏ p ∈ P, ((m p : ℚ) + 1)) := by linarith
  exact_mod_cast h3

end Erdos1052Residual



namespace Claude1052

open Finset Erdos1052

def ustar (n : ℕ) : ℕ := ∑ d ∈ n.divisors.filter (fun d => d.Coprime (n / d)), d

theorem ustar_zero : ustar 0 = 0 := by simp [ustar]

theorem ustar_one : ustar 1 = 1 := by decide

theorem ustar_prime_pow {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    ustar (p ^ k) = p ^ k + 1 := by
  have hset : (p ^ k).divisors.filter (fun d => d.Coprime (p ^ k / d)) = {1, p ^ k} := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hd, hne⟩, hcop⟩
      obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow hp).1 hd
      rw [Nat.pow_div hi hp.pos] at hcop
      by_cases h0 : i = 0
      · left; simp [h0]
      by_cases h1 : k - i = 0
      · right; congr 1; omega
      exfalso
      have h2 : p ∣ p ^ i := dvd_pow_self p h0
      have h3 : p ∣ p ^ (k - i) := dvd_pow_self p h1
      exact Nat.not_coprime_of_dvd_of_dvd hp.one_lt h2 h3 hcop
    · rintro (rfl | rfl)
      · exact ⟨⟨one_dvd _, (pow_pos hp.pos k).ne'⟩, by simp⟩
      · exact ⟨⟨dvd_rfl, (pow_pos hp.pos k).ne'⟩, by simp [Nat.div_self (pow_pos hp.pos k)]⟩
  unfold ustar
  rw [hset, Finset.sum_pair]
  · ring
  · have : 1 < p ^ k := Nat.one_lt_pow (by omega) hp.one_lt
    omega

theorem ustar_mul_of_coprime {a b : ℕ} (hab : a.Coprime b) :
    ustar (a * b) = ustar a * ustar b := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp [ustar_zero]
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp [ustar_zero]
  unfold ustar
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  symm
  apply Finset.sum_bij (fun x _ => x.1 * x.2)
  · rintro ⟨d, e⟩ hx
    simp only [Finset.mem_product, Finset.mem_filter, Nat.mem_divisors] at hx ⊢
    obtain ⟨⟨⟨hda, -⟩, hdc⟩, ⟨⟨heb, -⟩, hec⟩⟩ := hx
    refine ⟨⟨mul_dvd_mul hda heb, by positivity⟩, ?_⟩
    rw [← Nat.div_mul_div_comm hda heb]
    have hd_b : d.Coprime (b / e) :=
      (hab.coprime_dvd_left hda).coprime_dvd_right (Nat.div_dvd_of_dvd heb)
    have he_a : e.Coprime (a / d) :=
      (hab.symm.coprime_dvd_left heb).coprime_dvd_right (Nat.div_dvd_of_dvd hda)
    exact Nat.Coprime.mul_left (Nat.Coprime.mul_right hdc hd_b)
      (Nat.Coprime.mul_right he_a hec)
  · rintro ⟨d, e⟩ hx ⟨d', e'⟩ hy hxy
    simp only [Finset.mem_product, Finset.mem_filter, Nat.mem_divisors] at hx hy
    simp only at hxy
    obtain ⟨⟨⟨hda, -⟩, -⟩, ⟨⟨heb, -⟩, -⟩⟩ := hx
    obtain ⟨⟨⟨hda', -⟩, -⟩, ⟨⟨heb', -⟩, -⟩⟩ := hy
    have key : ∀ d e : ℕ, d ∣ a → e ∣ b → Nat.gcd (d * e) a = d := by
      intro d e hd he
      have : (e).Coprime a := hab.symm.coprime_dvd_left he
      rw [Nat.Coprime.gcd_mul_right_cancel d this]
      exact Nat.gcd_eq_left hd
    have key2 : ∀ d e : ℕ, d ∣ a → e ∣ b → Nat.gcd (d * e) b = e := by
      intro d e hd he
      have : (d).Coprime b := hab.coprime_dvd_left hd
      rw [Nat.Coprime.gcd_mul_left_cancel e this]
      exact Nat.gcd_eq_left he
    have h1 := key d e hda heb
    have h2 := key2 d e hda heb
    rw [hxy] at h1 h2
    rw [key d' e' hda' heb'] at h1
    rw [key2 d' e' hda' heb'] at h2
    exact Prod.ext h1.symm h2.symm
  · intro m hm
    simp only [Finset.mem_filter, Nat.mem_divisors] at hm
    obtain ⟨⟨hm1, hne⟩, hmc⟩ := hm
    have hmd : m = Nat.gcd m a * Nat.gcd m b := by
      have := Nat.Coprime.gcd_mul m hab
      rw [Nat.gcd_eq_left hm1] at this
      exact this
    set d := Nat.gcd m a with hd
    set e := Nat.gcd m b with he
    have hda : d ∣ a := Nat.gcd_dvd_right _ _
    have heb : e ∣ b := Nat.gcd_dvd_right _ _
    refine ⟨(d, e), ?_, hmd.symm⟩
    simp only [Finset.mem_product, Finset.mem_filter, Nat.mem_divisors]
    have hq : a * b / m = (a / d) * (b / e) := by
      rw [hmd, Nat.div_mul_div_comm hda heb]
    rw [hq] at hmc
    have hmcd : (d * e).Coprime ((a / d) * (b / e)) := by rw [← hmd]; exact hmc
    refine ⟨⟨⟨hda, ha.ne'⟩, ?_⟩, ⟨⟨heb, hb.ne'⟩, ?_⟩⟩
    · exact Nat.Coprime.coprime_dvd_left (dvd_mul_right d e)
        (Nat.Coprime.coprime_dvd_right (dvd_mul_right _ _) hmcd)
    · exact Nat.Coprime.coprime_dvd_left (dvd_mul_left e d)
        (Nat.Coprime.coprime_dvd_right (dvd_mul_left _ _) hmcd)
  · intros; rfl

theorem ustar_eq_prod {n : ℕ} (hn : n ≠ 0) :
    ustar n = ∏ p ∈ n.primeFactors, (p ^ n.factorization p + 1) := by
  rw [Nat.multiplicative_factorization ustar (fun x y h => ustar_mul_of_coprime h) ustar_one hn]
  rw [Finsupp.prod, Nat.support_factorization]
  apply Finset.prod_congr rfl
  intro p hp
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
  exact ustar_prime_pow hpp (hpp.factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors hp))

theorem ustar_eq_sum_add {n : ℕ} (hn : 0 < n) :
    ustar n = (∑ i ∈ properUnitaryDivisors n, i) + n := by
  have hset : n.divisors.filter (fun d => d.Coprime (n / d)) =
      insert n (properUnitaryDivisors n) := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_insert, properUnitaryDivisors,
      Finset.mem_Ico]
    constructor
    · rintro ⟨⟨hd, -⟩, hc⟩
      have hle := Nat.le_of_dvd hn hd
      have hpos : 0 < d := Nat.pos_of_dvd_of_pos hd hn
      rcases hle.eq_or_lt with h | h
      · left; exact h
      · right; exact ⟨⟨hpos, h⟩, hd, hc⟩
    · rintro (rfl | ⟨-, hd, hc⟩)
      · exact ⟨⟨dvd_rfl, hn.ne'⟩, by rw [Nat.div_self hn]; exact Nat.coprime_one_right _⟩
      · exact ⟨⟨hd, hn.ne'⟩, hc⟩
  unfold ustar
  have hnot : n ∉ properUnitaryDivisors n := by simp [properUnitaryDivisors]
  rw [hset, Finset.sum_insert hnot, add_comm]

theorem isUnitaryPerfect_iff {n : ℕ} (hn : 0 < n) :
    IsUnitaryPerfect n ↔ ∏ p ∈ n.primeFactors, (p ^ n.factorization p + 1) = 2 * n := by
  rw [← ustar_eq_prod hn.ne', ustar_eq_sum_add hn]
  unfold IsUnitaryPerfect
  constructor
  · rintro ⟨h, -⟩; omega
  · intro h; exact ⟨by omega, hn⟩

theorem padicValNat_finset_prod_aux {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    (h : ∀ i ∈ s, f i ≠ 0) :
    padicValNat 2 (∏ i ∈ s, f i) = ∑ i ∈ s, padicValNat 2 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have h1 : f a ≠ 0 := h a (mem_insert_self _ _)
    have h2 : ∏ i ∈ s, f i ≠ 0 :=
      Finset.prod_ne_zero_iff.2 (fun i hi => h i (mem_insert_of_mem hi))
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    rw [padicValNat.mul h1 h2, ih (fun i hi => h i (mem_insert_of_mem hi))]

theorem two_adic_count {n : ℕ} (h : IsUnitaryPerfect n) :
    ∑ p ∈ n.primeFactors.filter (fun p => p ≠ 2), padicValNat 2 (p ^ n.factorization p + 1)
      = padicValNat 2 n + 1 := by
  have hn : 0 < n := h.2
  have hprod := (isUnitaryPerfect_iff hn).1 h
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hv := congrArg (padicValNat 2) hprod
  rw [padicValNat_finset_prod_aux _ _ (fun i _ => Nat.succ_ne_zero _),
    padicValNat.mul (by norm_num) hn.ne', padicValNat.self (by norm_num)] at hv
  rw [← Finset.sum_filter_add_sum_filter_not n.primeFactors (fun p => p ≠ 2)] at hv
  have hzero : ∑ p ∈ n.primeFactors.filter (fun p => ¬ p ≠ 2),
      padicValNat 2 (p ^ n.factorization p + 1) = 0 := by
    apply Finset.sum_eq_zero
    intro p hp
    simp only [Finset.mem_filter, not_not] at hp
    obtain ⟨hpn, rfl⟩ := hp
    have hpos : 0 < n.factorization 2 :=
      Nat.prime_two.factorization_pos_of_dvd hn.ne' (Nat.dvd_of_mem_primeFactors hpn)
    apply padicValNat.eq_zero_of_not_dvd
    have : 2 ∣ 2 ^ n.factorization 2 := dvd_pow_self 2 hpos.ne'
    omega
  rw [hzero] at hv
  simp only [Nat.succ_eq_add_one] at hv
  omega

theorem card_odd_primeFactors_le {n : ℕ} (h : IsUnitaryPerfect n) :
    (n.primeFactors.filter (fun p => p ≠ 2)).card ≤ padicValNat 2 n + 1 := by
  rw [← two_adic_count h, Finset.card_eq_sum_ones]
  apply Finset.sum_le_sum
  intro p hp
  simp only [Finset.mem_filter] at hp
  obtain ⟨hpn, hp2⟩ := hp
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hpn
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  apply one_le_padicValNat_of_dvd (Nat.succ_ne_zero _)
  have hodd : Odd p := hpp.odd_of_ne_two hp2
  have : Odd (p ^ n.factorization p) := hodd.pow
  obtain ⟨k, hk⟩ := this
  exact ⟨k + 1, by omega⟩

theorem two_dvd_of_isUnitaryPerfect {n : ℕ} (h : IsUnitaryPerfect n) : 2 ∣ n := by
  by_contra h2
  have hn : 0 < n := h.2
  have hprod := (isUnitaryPerfect_iff hn).1 h
  have hfilt : n.primeFactors.filter (fun p => p ≠ 2) = n.primeFactors := by
    apply Finset.filter_true_of_mem
    rintro p hp rfl
    exact h2 (Nat.dvd_of_mem_primeFactors hp)
  have hc := card_odd_primeFactors_le h
  rw [hfilt, padicValNat.eq_zero_of_not_dvd h2] at hc
  have hself := Nat.prod_factorization_pow_eq_self hn.ne'
  rw [Finsupp.prod, Nat.support_factorization] at hself
  rcases Nat.lt_or_ge n.primeFactors.card 1 with h0 | h1
  · have he : n.primeFactors = ∅ := Finset.card_eq_zero.1 (by omega)
    rw [he] at hprod hself
    simp at hprod hself
    omega
  · obtain ⟨p, hp⟩ := Finset.card_eq_one.1 (le_antisymm hc h1)
    rw [hp] at hprod hself
    simp only [Finset.prod_singleton] at hprod hself
    have hpm : p ∈ n.primeFactors := by rw [hp]; exact Finset.mem_singleton_self p
    have hpp := Nat.prime_of_mem_primeFactors hpm
    have : 2 ≤ n := by
      have := Nat.le_of_dvd hn (Nat.dvd_of_mem_primeFactors hpm)
      have := hpp.two_le
      omega
    omega

end Claude1052

namespace Erdos1052Residual

/-- The odd unitary components of `n`. -/
def oddComponents (n : ℕ) : Finset ℕ :=
  (n.primeFactors.erase 2).image (fun p => p ^ n.factorization p)

theorem comp_injOn (n : ℕ) :
    Set.InjOn (fun p => p ^ n.factorization p) (n.primeFactors.erase 2 : Finset ℕ) := by
  intro p hp q hq hpq
  have hp' := Finset.mem_erase.1 (Finset.mem_coe.1 hp)
  have hq' := Finset.mem_erase.1 (Finset.mem_coe.1 hq)
  have hpp := Nat.prime_of_mem_primeFactors hp'.2
  have hqp := Nat.prime_of_mem_primeFactors hq'.2
  have he : n.factorization p ≠ 0 := by
    have := (Nat.mem_primeFactors.1 hp'.2)
    exact (hpp.factorization_pos_of_dvd this.2.2 this.2.1).ne'
  have h1 : p ∣ q ^ n.factorization q := by
    have : p ∣ p ^ n.factorization p := dvd_pow_self p he
    have hpq' : p ^ n.factorization p = q ^ n.factorization q := hpq
    rwa [hpq'] at this
  exact (Nat.prime_dvd_prime_iff_eq hpp hqp).1 (hpp.dvd_of_dvd_pow h1)

/-- Root bridge: the product form of unitary perfection with `v₂(n) = a ≥ 1`
gives a residual instance with `u / v = 2^(a+1) / (2^a + 1)`. -/
theorem residual_of_prod {n a : ℕ} (hn : 0 < n) (ha : n.factorization 2 = a) (ha1 : 1 ≤ a)
    (hprod : ∏ p ∈ n.primeFactors, (p ^ n.factorization p + 1) = 2 * n) :
    Residual (oddComponents n) (2 ^ (a + 1)) (2 ^ a + 1) := by
  classical
  have hn0 : n ≠ 0 := hn.ne'
  have h2mem : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]; omega
  have hmemS : ∀ q ∈ oddComponents n, ∃ p, p.Prime ∧ p ≠ 2 ∧ n.factorization p ≠ 0 ∧
      q = p ^ n.factorization p := by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hq
    have hp' := Finset.mem_erase.1 hp
    have hpp := Nat.prime_of_mem_primeFactors hp'.2
    have := Nat.mem_primeFactors.1 hp'.2
    exact ⟨p, hpp, hp'.1, (hpp.factorization_pos_of_dvd this.2.2 this.2.1).ne', rfl⟩
  have hprodq : ∏ q ∈ oddComponents n, q = ∏ p ∈ n.primeFactors.erase 2, p ^ n.factorization p :=
    Finset.prod_image (comp_injOn n)
  have hprodq1 : ∏ q ∈ oddComponents n, (q + 1) =
      ∏ p ∈ n.primeFactors.erase 2, (p ^ n.factorization p + 1) :=
    Finset.prod_image (f := fun q => q + 1) (comp_injOn n)
  have hnfac : 2 ^ a * ∏ p ∈ n.primeFactors.erase 2, p ^ n.factorization p = n := by
    have h := Nat.prod_factorization_pow_eq_self hn0
    rw [Finsupp.prod, Nat.support_factorization, ← Finset.mul_prod_erase _ _ h2mem, ha] at h
    exact h
  have hsplit : (2 ^ a + 1) * ∏ p ∈ n.primeFactors.erase 2, (p ^ n.factorization p + 1) = 2 * n := by
    rw [← hprod, ← Finset.mul_prod_erase _ _ h2mem, ha]
  refine ⟨?_, ?_, ?_, ?_, ?_, by positivity⟩
  · intro q hq
    obtain ⟨p, hpp, -, he, rfl⟩ := hmemS q hq
    exact hpp.isPrimePow.pow he
  · intro q hq
    obtain ⟨p, hpp, h2, -, rfl⟩ := hmemS q hq
    exact (hpp.odd_of_ne_two h2).pow
  · intro q hq r hr hqr
    obtain ⟨p, hpp, -, -, rfl⟩ := hmemS q (Finset.mem_coe.1 hq)
    obtain ⟨p', hpp', -, -, rfl⟩ := hmemS r (Finset.mem_coe.1 hr)
    have hne : p ≠ p' := by rintro rfl; exact hqr rfl
    exact Nat.Coprime.pow _ _ ((Nat.coprime_primes hpp hpp').2 hne)
  · rw [hprodq, hprodq1, hsplit]
    calc 2 ^ (a + 1) * ∏ p ∈ n.primeFactors.erase 2, p ^ n.factorization p
        = 2 * (2 ^ a * ∏ p ∈ n.primeFactors.erase 2, p ^ n.factorization p) := by ring
      _ = 2 * n := by rw [hnfac]
  · have hodd : Odd (2 ^ a + 1) := by
      have : Even (2 ^ a) := (Nat.even_pow.2 ⟨even_two, by omega⟩)
      exact this.add_one
    exact Nat.Coprime.pow_left _ (Nat.coprime_two_left.2 hodd)


theorem mem_oddComponents {n q : ℕ} (hq : q ∈ oddComponents n) :
    ∃ p, p.Prime ∧ p ≠ 2 ∧ n.factorization p ≠ 0 ∧ q = p ^ n.factorization p := by
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hq
  have hp' := Finset.mem_erase.1 hp
  have hpp := Nat.prime_of_mem_primeFactors hp'.2
  have := Nat.mem_primeFactors.1 hp'.2
  exact ⟨p, hpp, hp'.1, (hpp.factorization_pos_of_dvd this.2.2 this.2.1).ne', rfl⟩

theorem two_pow_mul_prod_oddComponents {n : ℕ} (hn : 0 < n) (h2 : 2 ∣ n) :
    2 ^ n.factorization 2 * ∏ q ∈ oddComponents n, q = n := by
  classical
  have h2mem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.2 ⟨Nat.prime_two, h2, hn.ne'⟩
  have hprodq : ∏ q ∈ oddComponents n, q = ∏ p ∈ n.primeFactors.erase 2, p ^ n.factorization p :=
    Finset.prod_image (comp_injOn n)
  have h := Nat.prod_factorization_pow_eq_self hn.ne'
  rw [Finsupp.prod, Nat.support_factorization, ← Finset.mul_prod_erase _ _ h2mem] at h
  rw [hprodq]; exact h

/-- Final glue: a classification of residual instances layer by layer gives the classification
of unitary perfect numbers with a bounded power of two. -/
theorem classification_of_layers (A : ℕ) (T : Finset ℕ)
    (hcl : ∀ a ∈ Finset.Icc 1 A, ∀ S : Finset ℕ, Residual S (2 ^ (a + 1)) (2 ^ a + 1) →
      (∀ q ∈ S, 3 ≤ q) → (∀ q ∈ S, (2 ^ a).Coprime q) → 2 ^ a * ∏ q ∈ S, q ∈ T) :
    ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → n.factorization 2 ≤ A → n ∈ T := by
  intro n h hA
  have hn : 0 < n := h.2
  have h2 : 2 ∣ n := Claude1052.two_dvd_of_isUnitaryPerfect h
  have ha1 : 1 ≤ n.factorization 2 := Nat.prime_two.factorization_pos_of_dvd hn.ne' h2
  have hprod := (Claude1052.isUnitaryPerfect_iff hn).1 h
  have hres := residual_of_prod hn rfl ha1 hprod
  have key := hcl (n.factorization 2) (Finset.mem_Icc.2 ⟨ha1, hA⟩) (oddComponents n) hres ?_ ?_
  · rwa [two_pow_mul_prod_oddComponents hn h2] at key
  · intro q hq
    obtain ⟨p, hpp, hp2, he, rfl⟩ := mem_oddComponents hq
    have h3 : 3 ≤ p := by
      have := hpp.two_le
      omega
    exact h3.trans (Nat.le_self_pow he p)
  · intro q hq
    exact Nat.Coprime.pow_left _ (Nat.coprime_two_left.2 (hres.hodd q hq))

end Erdos1052Residual



namespace Codex1052Coverage

/-- Primality by trial division; cheap for the kernel. -/
def trial (p d : Nat) : Nat → Bool
  | 0 => p < d*d
  | k+1 => if p < d*d then true else p % d != 0 && trial p (d+1) k

theorem trial_sound {p m k d : Nat} (h : trial p d k = true)
    (hl : d ≤ m) (hs : m*m ≤ p) : ¬ m ∣ p := by
  induction k generalizing d with
  | zero =>
    simp only [trial, decide_eq_true_eq] at h
    have := Nat.mul_self_le_mul_self hl
    omega
  | succ k ih =>
    simp only [trial] at h
    split at h
    · have := Nat.mul_self_le_mul_self hl
      omega
    · obtain ⟨hn,hr⟩ := Bool.and_eq_true_iff.mp h
      rcases hl.eq_or_lt with rfl | hd
      · intro hdiv
        exact (bne_iff_ne.mp hn) (Nat.mod_eq_zero_of_dvd hdiv)
      · exact ih hr (by omega)

def isPrimeB (p : Nat) : Bool := 2 ≤ p && trial p 2 p

theorem isPrimeB_sound {p : Nat} (h : isPrimeB p = true) : p.Prime := by
  obtain ⟨h2,ht⟩ := Bool.and_eq_true_iff.mp h
  exact Nat.prime_def_le_sqrt.2 ⟨of_decide_eq_true h2,
    fun _ hm hs => trial_sound ht hm (Nat.le_sqrt.mp hs)⟩

inductive Reason where
  | live | over | common (r : Nat) | composite (r : Nat)
  | odd (scale : Nat) | stale (scale p : Nat) | many (scale : Nat) (ps : List Nat)

/-- A true result supplies an arithmetic contradiction to q being the next component. -/
def veto (M u v q : Nat) (reason : Reason) : Bool :=
  let x := u*q
  let y := v*(q+1)
  let scales := fun g => 0 < g && x % g == 0 && y % g == 0
  let forced := fun g p => isPrimeB p && (y/g) % p == 0 && (x/g) % p != 0
  match reason with
  | .live => false
  | .over => x < y
  | .common r => 1 < r && M % r == 0 && q % r == 0
  | .composite r => 1 < r && r < q && q % r == 0 && Nat.gcd r (q/r) == 1
  | .odd g => scales g && y < x && (x/g) % 2 == 1
  | .stale g p => scales g && forced g p && (M*q) % p == 0
  | .many g ps => scales g && (x/g) % (2^ps.length) != 0 &&
      decide ps.Nodup && ps.all (forced g)

/-- Unexplained positions are retained, so missing hints cannot silently omit a candidate. -/
def survivors (M u v : Nat) : List Nat → List Reason → List Nat
  | [], _ => []
  | qs, [] => qs
  | q::qs, h::hs =>
    if veto M u v q h then survivors M u v qs hs else q :: survivors M u v qs hs

def dense (lo L : Nat) : List Nat :=
  (List.range ((L-lo+1)/2)).map (fun j => lo+2*j)

def saturated (lo L : Nat) (ps : List Nat) : List Nat :=
  ps.flatMap (fun p => ((List.range 16).map (fun i => p^(i+1))).filter
    (fun q => lo <= q && q < L))

end Codex1052Coverage

namespace Claude1052Veto

open Erdos1052Residual Codex1052Coverage

variable {S : Finset ℕ} {u v : ℕ}

theorem prod_odd (h : Residual S u v) (T : Finset ℕ) (hT : T ⊆ S) : Odd (∏ r ∈ T, r) := by
  apply Finset.prod_induction _ Odd
  · intro a b ha hb; exact ha.mul hb
  · exact odd_one
  · intro r hr; exact h.hodd r (hT hr)

theorem two_pow_dvd_prod (h : Residual S u v) (T : Finset ℕ) (hT : T ⊆ S) :
    2 ^ T.card ∣ ∏ r ∈ T, (r + 1) := by
  have : ∏ r ∈ T, (2 : ℕ) ∣ ∏ r ∈ T, (r + 1) := by
    apply Finset.prod_dvd_prod_of_dvd
    intro r hr
    exact even_iff_two_dvd.1 ((h.hodd r (hT hr)).add_one)
  simpa [Finset.prod_const] using this

/-- The balance equation after removing the component `q`. -/
theorem erase_eq (h : Residual S u v) {q : ℕ} (hq : q ∈ S) :
    (u * q) * ∏ r ∈ S.erase q, r = (v * (q + 1)) * ∏ r ∈ S.erase q, (r + 1) := by
  have h1 := h.huv
  rw [← Finset.mul_prod_erase S _ hq, ← Finset.mul_prod_erase S (fun r => r + 1) hq] at h1
  rw [mul_assoc, mul_assoc]; exact h1

/-- The same equation divided by a common divisor `g`. -/
theorem erase_eq_div (h : Residual S u v) {q g : ℕ} (hq : q ∈ S) (hg : 0 < g)
    (hx : (u * q) % g = 0) (hy : (v * (q + 1)) % g = 0) :
    (u * q / g) * ∏ r ∈ S.erase q, r = (v * (q + 1) / g) * ∏ r ∈ S.erase q, (r + 1) := by
  have h1 := erase_eq h hq
  obtain ⟨a, ha⟩ := Nat.dvd_of_mod_eq_zero hx
  obtain ⟨b, hb⟩ := Nat.dvd_of_mod_eq_zero hy
  rw [ha, hb] at h1 ⊢
  rw [Nat.mul_div_cancel_left _ hg, Nat.mul_div_cancel_left _ hg]
  rw [mul_assoc, mul_assoc] at h1
  exact Nat.eq_of_mul_eq_mul_left hg h1

theorem two_pow_dvd_div (h : Residual S u v) {q g : ℕ} (hq : q ∈ S) (hg : 0 < g)
    (hx : (u * q) % g = 0) (hy : (v * (q + 1)) % g = 0) :
    2 ^ (S.erase q).card ∣ u * q / g := by
  have h1 := erase_eq_div h hq hg hx hy
  have h2 : 2 ^ (S.erase q).card ∣ (u * q / g) * ∏ r ∈ S.erase q, r := by
    rw [h1]; exact (two_pow_dvd_prod h _ (Finset.erase_subset _ _)).mul_left _
  have hodd := prod_odd h (S.erase q) (Finset.erase_subset _ _)
  have hc : Nat.Coprime (2 ^ (S.erase q).card) (∏ r ∈ S.erase q, r) :=
    Nat.Coprime.pow_left _ (Nat.coprime_two_left.2 hodd)
  exact hc.dvd_of_dvd_mul_right h2

/-- A prime dividing the scaled right side but not the scaled left side divides a remaining
component. -/
theorem forced_mem (h : Residual S u v) {q g p : ℕ} (hq : q ∈ S) (hg : 0 < g)
    (hx : (u * q) % g = 0) (hy : (v * (q + 1)) % g = 0) (hp : p.Prime)
    (hpy : (v * (q + 1) / g) % p = 0) (hpx : (u * q / g) % p ≠ 0) :
    ∃ r ∈ S.erase q, p ∣ r := by
  have h1 := erase_eq_div h hq hg hx hy
  have h2 : p ∣ (u * q / g) * ∏ r ∈ S.erase q, r := by
    rw [h1]; exact (Nat.dvd_of_mod_eq_zero hpy).mul_right _
  rcases (Nat.Prime.dvd_mul hp).1 h2 with h3 | h3
  · exact absurd (Nat.mod_eq_zero_of_dvd h3) hpx
  · exact (Prime.dvd_finsetProd_iff hp.prime _).1 h3

theorem prime_unique_of_primePow {r p p' : ℕ} (hr : IsPrimePow r) (hp : p.Prime) (hp' : p'.Prime)
    (h1 : p ∣ r) (h2 : p' ∣ r) : p = p' := by
  obtain ⟨s, k, hs, hk, rfl⟩ := (isPrimePow_nat_iff r).1 hr
  have e1 := (Nat.prime_dvd_prime_iff_eq hp hs).1 (hp.dvd_of_dvd_pow h1)
  have e2 := (Nat.prime_dvd_prime_iff_eq hp' hs).1 (hp'.dvd_of_dvd_pow h2)
  rw [e1, e2]

theorem length_le_card (h : Residual S u v) (T : Finset ℕ) (hT : T ⊆ S) (ps : List ℕ)
    (hnd : ps.Nodup) (hps : ∀ p ∈ ps, p.Prime ∧ ∃ r ∈ T, p ∣ r) : ps.length ≤ T.card := by
  classical
  have hcard : ps.length = ps.toFinset.card := (List.toFinset_card_of_nodup hnd).symm
  rw [hcard]
  choose! f hf using fun p (hp : p ∈ ps) => (hps p hp).2
  apply Finset.card_le_card_of_injOn f
  · intro p hp
    exact (hf p (List.mem_toFinset.1 hp)).1
  · intro p hp p' hp' hpp'
    have hp1 := List.mem_toFinset.1 hp
    have hp2 := List.mem_toFinset.1 hp'
    have hr := h.hpp _ (hT (hf p hp1).1)
    have d2 : p' ∣ f p := by
      have := (hf p' hp2).2
      rwa [← hpp'] at this
    exact prime_unique_of_primePow hr (hps p hp1).1 (hps p' hp2).1 (hf p hp1).2 d2

/-- Soundness of the veto: no component of a residual instance is vetoed. -/
theorem veto_sound (h : Residual S u v) {M q : ℕ} (hq : q ∈ S)
    (hM : ∀ r ∈ S, Nat.Coprime M r) (reason : Reason)
    (hveto : veto M u v q reason = true) : False := by
  classical
  have hPpos : 0 < ∏ r ∈ S.erase q, r := (prod_odd h _ (Finset.erase_subset _ _)).pos
  rcases reason with _ | _ | r | r | g | ⟨g, p⟩ | ⟨g, ps⟩
  · simp [veto] at hveto
  ·
    simp only [veto, decide_eq_true_eq] at hveto
    have h1 := erase_eq h hq
    have hle : ∏ r ∈ S.erase q, r ≤ ∏ r ∈ S.erase q, (r + 1) :=
      Finset.prod_le_prod' (fun r _ => Nat.le_succ r)
    have : (u * q) * ∏ r ∈ S.erase q, r < (v * (q + 1)) * ∏ r ∈ S.erase q, (r + 1) :=
      calc (u * q) * ∏ r ∈ S.erase q, r < (v * (q + 1)) * ∏ r ∈ S.erase q, r :=
            Nat.mul_lt_mul_of_pos_right hveto hPpos
        _ ≤ (v * (q + 1)) * ∏ r ∈ S.erase q, (r + 1) := Nat.mul_le_mul_left _ hle
    omega
  ·
    simp only [veto, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hveto
    obtain ⟨⟨hr, hrM⟩, hrq⟩ := hveto
    have := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero hrM) (Nat.dvd_of_mod_eq_zero hrq)
    rw [Nat.Coprime.gcd_eq_one (hM q hq)] at this
    have := Nat.dvd_one.1 this
    omega
  ·
    simp only [veto, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hveto
    obtain ⟨⟨⟨hr1, hrq⟩, hdvd⟩, hg⟩ := hveto
    obtain ⟨s, k, hs, hk, rfl⟩ := (isPrimePow_nat_iff q).1 (h.hpp q hq)
    obtain ⟨i, hik, rfl⟩ := (Nat.dvd_prime_pow hs).1 (Nat.dvd_of_mod_eq_zero hdvd)
    have hi0 : i ≠ 0 := by rintro rfl; simp at hr1
    have hik' : i < k := (Nat.pow_lt_pow_iff_right hs.one_lt).1 hrq
    have d1 : s ∣ s ^ i := dvd_pow_self s hi0
    have d2 : s ∣ s ^ k / s ^ i := by
      rw [Nat.pow_div hik hs.pos]; exact dvd_pow_self s (by omega)
    have := Nat.dvd_gcd d1 d2
    rw [hg] at this
    exact hs.one_lt.ne' (Nat.dvd_one.1 this)
  ·
    simp only [veto, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hveto
    obtain ⟨⟨⟨⟨hg, hx⟩, hy⟩, hlt⟩, hodd⟩ := hveto
    have h2 := two_pow_dvd_div h hq hg hx hy
    by_cases hc : (S.erase q).card = 0
    · have he : S.erase q = ∅ := Finset.card_eq_zero.1 hc
      have h1 := erase_eq h hq
      rw [he] at h1
      simp at h1
      omega
    · have : 2 ∣ u * q / g := (dvd_pow_self 2 hc).trans h2
      omega
  ·
    simp only [veto, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne, ne_eq] at hveto
    obtain ⟨⟨⟨⟨hg, hx⟩, hy⟩, ⟨⟨hp', hpy⟩, hpx⟩⟩, hMq⟩ := hveto
    have hp := isPrimeB_sound hp'
    obtain ⟨r, hr, hpr⟩ := forced_mem h hq hg hx hy hp hpy hpx
    have hrS := (Finset.mem_erase.1 hr).2
    have hrq := (Finset.mem_erase.1 hr).1
    rcases (Nat.Prime.dvd_mul hp).1 (Nat.dvd_of_mod_eq_zero hMq) with h3 | h3
    · have := Nat.dvd_gcd h3 hpr
      rw [Nat.Coprime.gcd_eq_one (hM r hrS)] at this
      exact hp.one_lt.ne' (Nat.dvd_one.1 this)
    · have := Nat.dvd_gcd h3 hpr
      rw [Nat.Coprime.gcd_eq_one (h.hcop hq hrS (Ne.symm hrq))] at this
      exact hp.one_lt.ne' (Nat.dvd_one.1 this)
  ·
    simp only [veto, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne, ne_eq,
      List.all_eq_true] at hveto
    obtain ⟨⟨⟨⟨⟨hg, hx⟩, hy⟩, hnd2⟩, hnd⟩, hall⟩ := hveto
    have h2 := two_pow_dvd_div h hq hg hx hy
    have hlen : ps.length ≤ (S.erase q).card := by
      apply length_le_card h _ (Finset.erase_subset _ _) ps hnd
      intro p hp
      obtain ⟨⟨hpp', hpy⟩, hpx⟩ := hall p hp
      have hpp := isPrimeB_sound hpp'
      exact ⟨hpp, forced_mem h hq hg hx hy hpp hpy hpx⟩
    exact hnd2 (Nat.mod_eq_zero_of_dvd ((pow_dvd_pow 2 hlen).trans h2))

/-- Removing a component gives a residual instance for the reduced fraction. -/
theorem residual_erase (h : Residual S u v) {q : ℕ} (hq : q ∈ S) :
    Residual (S.erase q) (u * q / Nat.gcd (u * q) (v * (q + 1)))
      (v * (q + 1) / Nat.gcd (u * q) (v * (q + 1))) := by
  have hy : 0 < v * (q + 1) := Nat.mul_pos h.hv (Nat.succ_pos q)
  have hg : 0 < Nat.gcd (u * q) (v * (q + 1)) := Nat.gcd_pos_of_pos_right _ hy
  refine ⟨fun r hr => h.hpp r (Finset.mem_of_mem_erase hr),
    fun r hr => h.hodd r (Finset.mem_of_mem_erase hr), ?_, ?_, ?_, ?_⟩
  · intro a ha b hb hab
    exact h.hcop (Finset.mem_of_mem_erase (Finset.mem_coe.1 ha))
      (Finset.mem_of_mem_erase (Finset.mem_coe.1 hb)) hab
  · exact erase_eq_div h hq hg (Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_left _ _))
      (Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_right _ _))
  · exact Nat.coprime_div_gcd_div_gcd hg
  · exact Nat.div_pos (Nat.le_of_dvd hy (Nat.gcd_dvd_right _ _)) hg

/-- The coprimality invariant is preserved when the removed component joins `M`. -/
theorem coprime_mul_erase (h : Residual S u v) {M q : ℕ} (hq : q ∈ S)
    (hM : ∀ r ∈ S, Nat.Coprime M r) : ∀ r ∈ S.erase q, Nat.Coprime (M * q) r := by
  intro r hr
  have hrS := (Finset.mem_erase.1 hr).2
  have hrq := (Finset.mem_erase.1 hr).1
  exact Nat.Coprime.mul_left (hM r hrS) (h.hcop hq hrS (Ne.symm hrq))

/-- A component that occurs in a candidate list occurs among the survivors. -/
theorem mem_survivors (h : Residual S u v) {M q : ℕ} (hq : q ∈ S)
    (hM : ∀ r ∈ S, Nat.Coprime M r) :
    ∀ (qs : List ℕ) (hs : List Reason), q ∈ qs → q ∈ survivors M u v qs hs := by
  intro qs
  induction qs with
  | nil => intro hs hmem; simp at hmem
  | cons a qs ih =>
    intro hs hmem
    cases hs with
    | nil => simpa [survivors] using hmem
    | cons r hs =>
      simp only [survivors]
      rcases List.mem_cons.1 hmem with rfl | hmem'
      · have : veto M u v q r = false := by
          by_contra hv
          exact veto_sound h hq hM r (by simpa using hv)
        simp [this]
      · split
        · exact ih hs hmem'
        · exact List.mem_cons_of_mem _ (ih hs hmem')

end Claude1052Veto

namespace Codex1052Replay
open Erdos1052Residual Codex1052Coverage Claude1052Veto

def Target (n : ℕ) : Prop := n ∈ ({6,60,90,87360} : Finset ℕ)

def Row (M lo u v : ℕ) : Prop := ∀ S : Finset ℕ, Residual S u v →
  (∀ q ∈ S, lo ≤ q) → (∀ q ∈ S, M.Coprime q) → Target (M*(∏ q ∈ S, q))

def Child (M u v q : ℕ) := Row (M*q) (q+2)
  (u*q / Nat.gcd (u*q) (v*(q+1))) (v*(q+1) / Nat.gcd (u*q) (v*(q+1)))

def Kids (M u v : ℕ) (xs : List ℕ) := ∀ q ∈ xs, Child M u v q

theorem knil (M u v : ℕ) : Kids M u v [] := by simp [Kids]

theorem kcons {M u v q : ℕ} {xs : List ℕ} (hq : Child M u v q) (hs : Kids M u v xs) :
    Kids M u v (q::xs) := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | h
  · exact hq
  · exact hs x h

def Cover (M u v : ℕ) (qs : List ℕ) := ∀ (S : Finset ℕ) (_h : Residual S u v)
    (_hc : ∀ q ∈ S, M.Coprime q) (q : ℕ), q ∈ S → q ∈ qs → Child M u v q

theorem certified {M u v : ℕ} {qs xs : List ℕ} {reasons : List Reason}
    (eqn : survivors M u v qs reasons = xs) (hs : Kids M u v xs) : Cover M u v qs := by
  intro S h hc q hq hqs
  apply hs q
  rw [← eqn]
  exact mem_survivors h hq hc qs reasons hqs

def Band (M u v lo L : ℕ) := ∀ (S : Finset ℕ) (_h : Residual S u v)
    (_hc : ∀ q ∈ S, M.Coprime q) (q : ℕ), q ∈ S → lo ≤ q → q < L → Child M u v q

theorem denseBand {M u v lo L : ℕ} (ho : Odd lo) (c : Cover M u v (dense lo L)) :
    Band M u v lo L := by
  intro S h hc q hq h1 h2
  apply c S h hc q hq
  rcases h.hodd q hq with ⟨k,hk⟩
  rcases ho with ⟨j,hj⟩
  apply List.mem_map.mpr
  refine ⟨k-j, List.mem_range.mpr ?_, ?_⟩ <;> omega

theorem join {M u v l k r : ℕ} (h₁ : Band M u v l k) (h₂ : Band M u v k r) :
    Band M u v l r := by
  intro S h hc q hq hl hr
  by_cases hk : q < k
  · exact h₁ S h hc q hq hl hk
  · exact h₂ S h hc q hq (by omega) hr

theorem narrow {M u v lo low L : ℕ} (hgate : low ≤ lo ∨
    (Odd low ∧ (low-2)*(u-v)<v)) (bl : Band M u v low L) : Band M u v lo L := by
  intro S h hc q hq hlo hL
  apply bl S h hc q hq _ hL
  rcases hgate with h1 | ⟨hlow, hsmall⟩
  · omega
  by_contra! hlt
  have oddq := h.hodd q hq
  have hle : q ≤ low-2 := by rcases oddq with ⟨i,hi⟩; rcases hlow with ⟨j,hj⟩; omega
  have ht := Nat.mul_le_mul_right (u-v) hle
  have ho : u*q < v*(q+1) := by
    by_cases hv : v ≤ u
    · have he : u=v+(u-v) := by omega
      calc u*q = v*q+q*(u-v) := by calc
             u*q = (v+(u-v))*q := congrArg (·*q) he
             _ = _ := by ring
           _ < v*(q+1) := by rw [Nat.mul_add, Nat.mul_one]; omega
    · exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.le_of_not_ge hv))
          (by have := h.hv; nlinarith)
  exact veto_sound h hq hc .over (by simpa [veto] using ho)

def Fact := ℕ × (ℕ × ℕ)
def primes (xs : List Fact) := xs.map Prod.fst
def exps (xs : List Fact) (p : ℕ) := (xs.lookup p).getD (0,0)
def power (xs : List Fact) (p : ℕ) := p ^ (exps xs p).2
def factOk (xs : List Fact) (v L p : ℕ) : Bool :=
  let (f,j) := exps xs p
  isPrimeB p && 0 < f && v % (p^f) == 0 && (j ≤ f || p^(j-1) < L)

def gate (u v L b : ℕ) (xs : List Fact) : Bool :=
  let ps := primes xs
  0 < L && u % 2^(b+1) != 0 && decide ps.Nodup && ps.all (factOk xs v L) &&
    Nat.blt (v*((L+1)^(b-ps.length) * (ps.map (fun p => power xs p+1)).prod))
      (u*(L^(b-ps.length) * (ps.map (power xs)).prod))

theorem outside {S : Finset ℕ} {u v L b : ℕ} {xs : List Fact}
    (h : Residual S u v) (hg : gate u v L b xs = true) (hl : ∀ q ∈ S, L ≤ q) : False := by
  simp only [gate, Nat.blt_eq, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, List.all_eq_true] at hg
  obtain ⟨⟨⟨⟨hL,hb⟩,hnd⟩,hok⟩,hlt⟩ := hg
  rw [← List.toFinset_card_of_nodup hnd, ← List.prod_toFinset _ hnd,
    ← List.prod_toFinset _ hnd] at hlt
  apply (Nat.not_le_of_lt hlt)
  apply h.envelope (primes xs).toFinset (fun p => (exps xs p).1) (power xs) L b hL _ hl
    (h.card_le_of_not_dvd (fun hd => hb (Nat.mod_eq_zero_of_dvd hd)))
  intro p hp
  have hh := hok p (List.mem_toFinset.mp hp)
  simp only [factOk, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hh
  obtain ⟨⟨⟨hprime,hf⟩,hd⟩,hc⟩ := hh
  have hp' := isPrimeB_sound hprime
  refine ⟨hp',hf,Nat.dvd_of_mod_eq_zero hd, Nat.one_le_pow _ _ hp'.pos, ?_⟩
  intro j hj hs
  apply Nat.pow_le_pow_right hp'.pos
  rcases hc with he | he
  · omega
  · by_contra! hlt'
    have := Nat.pow_le_pow_right hp'.pos (show j ≤ (exps xs p).2-1 by omega)
    omega

theorem bound {M lo u v b : ℕ} {xs : List Fact} (hg : gate u v lo b xs = true) :
    Row M lo u v := by
  intro S h hl _
  exact (outside h hg hl).elim

theorem split {M lo u v b L : ℕ} {xs : List Fact} (hu : v < u) (hg : gate u v L b xs = true)
    (band : Band M u v lo L) : Row M lo u v := by
  intro S h hl hc
  have hne : S.Nonempty := by
    by_contra! he
    have heq := h.huv
    simp [he] at heq
    omega
  let q := S.min' hne
  have hq := S.min'_mem hne
  have hmin : ∀ r ∈ S, q ≤ r := fun r hr => S.min'_le r hr
  have hql : q < L := by
    by_contra! hge
    exact outside h hg (fun r hr => hge.trans (hmin r hr))
  have child := band S h hc q hq (hl _ hq) hql
  have hlow : ∀ r ∈ S.erase q, q+2 ≤ r := by
    intro r hr
    obtain ⟨hne',hr'⟩ := Finset.mem_erase.mp hr
    have := hmin r hr'
    obtain ⟨i,hi⟩ := h.hodd r hr'
    obtain ⟨j,hj⟩ := h.hodd q hq
    omega
  have result := child (S.erase q) (residual_erase h hq) hlow (coprime_mul_erase h hq hc)
  simpa [← Finset.mul_prod_erase S (fun r => r) hq, Nat.mul_assoc] using result

def satOk (u v L : ℕ) (ps : List ℕ) : Bool :=
  L ≤ 2^17 && decide ps.Nodup && u % (2^(ps.length+1)) != 0 &&
    ps.all (fun p => isPrimeB p && v % p == 0)

theorem satBand {M u v lo L : ℕ} {ps : List ℕ} (hok : satOk u v L ps = true)
    (c : Cover M u v (saturated lo L ps)) : Band M u v lo L := by
  simp only [satOk, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, beq_iff_eq,
    List.all_eq_true] at hok
  obtain ⟨⟨⟨hL,hnd⟩,hb⟩,hprimes⟩ := hok
  have hps (p : ℕ) (hp : p ∈ ps) : p.Prime ∧ v % p = 0 :=
    ⟨isPrimeB_sound (hprimes p hp).1, (hprimes p hp).2⟩
  intro S h hc q hq hlo hlt
  have hcard := h.card_le_of_not_dvd (b := ps.length) (fun hd => hb (Nat.mod_eq_zero_of_dvd hd))
  have hex : ∃ p ∈ ps, p ∣ q := by
    by_contra! hn
    have hh := length_le_card h (S.erase q) (Finset.erase_subset _ _) ps hnd (by
      intro p hp
      obtain ⟨hprime,hdvd⟩ := hps p hp
      have hd : p^1 ∣ v := by simpa using Nat.dvd_of_mod_eq_zero hdvd
      obtain ⟨r,hr,j,hj,he⟩ := h.forced_component hprime (by decide : 1 ≤ 1) hd
      have hrp : p ∣ r := he ▸ dvd_pow_self p (by omega)
      exact ⟨hprime, r, Finset.mem_erase.mpr ⟨fun heq => hn p hp (heq ▸ hrp), hr⟩, hrp⟩)
    have := Finset.card_erase_lt_of_mem hq
    omega
  obtain ⟨p,hp,hdq⟩ := hex
  obtain ⟨base,j,hbase,hj,heq⟩ := (isPrimePow_nat_iff q).mp (h.hpp q hq)
  have he : p=base := (Nat.prime_dvd_prime_iff_eq (hps p hp).1 hbase).mp
    ((hps p hp).1.dvd_of_dvd_pow (heq ▸ hdq))
  subst base
  have hj17 : j < 17 := by
    by_contra! hj'
    have ha : 2^17 ≤ p^17 := Nat.pow_le_pow_left (hps p hp).1.two_le 17
    have hb' := Nat.pow_le_pow_right (hps p hp).1.pos hj'
    omega
  apply c S h hc q hq
  apply List.mem_flatMap.mpr
  refine ⟨p,hp,List.mem_filter.mpr ⟨List.mem_map.mpr ⟨j-1,List.mem_range.mpr (by omega),?_⟩,?_⟩⟩
  · simpa [Nat.sub_add_cancel hj] using heq
  · simp [hlo,hlt]

theorem doneRow {M lo : ℕ} (ht : Target M) : Row M lo 1 1 := by
  intro S h _ _
  have hc := h.card_le_of_not_dvd (b := 0) (by decide)
  have he := Finset.card_eq_zero.mp (by omega : S.card = 0)
  simpa [he] using ht

theorem lastRow {M lo u v : ℕ} (hv : v<u) (hc : ¬ 2^(1+1) ∣ u)
    (hlast : ∀ q : ℕ, u*q = v*(q+1) → Target (M*q)) : Row M lo u v := by
  intro S h _ _
  have h1 := h.card_le_of_not_dvd hc
  have hpos : S.Nonempty := by
    by_contra! he
    have heq := h.huv
    simp [he] at heq
    omega
  obtain ⟨q,hq⟩ := Finset.card_eq_one.mp (by have := Finset.card_pos.mpr hpos; omega : S.card = 1)
  subst S
  simpa using hlast q (by simpa using h.huv)

end Codex1052Replay

namespace Codex1052Coverage

set_option maxRecDepth 32768 in
theorem split_1 :
    survivors 2 4 3 (dense 3 6)
      [.live, .live] = [3, 5] := rfl

set_option maxRecDepth 32768 in
theorem split_2 :
    survivors 4 8 5 (dense 3 6)
      [.live, .live] = [3, 5] := rfl

set_option maxRecDepth 32768 in
theorem split_3 :
    survivors 8 16 9 (dense 3 6)
      [.stale 12 3, .live] = [5] := rfl

set_option maxRecDepth 32768 in
theorem split_4 :
    survivors 16 32 17 (dense 3 7)
      [.live, .live] = [3, 5] := rfl

set_option maxRecDepth 32768 in
theorem split_4_3 :
    survivors 48 24 17 (dense 5 7)
      [.live] = [5] := rfl

set_option maxRecDepth 32768 in
theorem split_4_3_5 :
    survivors 240 20 17 (dense 7 10)
      [.odd 4, .common 3] = [] := rfl

set_option maxRecDepth 32768 in
theorem split_5 :
    survivors 32 64 33 (dense 3 9)
      [.live, .live, .live] = [3, 5, 7] := rfl

set_option maxRecDepth 32768 in
theorem split_5_3 :
    survivors 96 16 11 (dense 5 10)
      [.stale 2 3, .live, .common 3] = [7] := rfl

set_option maxRecDepth 32768 in
theorem split_5_5 :
    survivors 160 160 99 (dense 7 10)
      [.live, .live] = [7, 9] := rfl

set_option maxRecDepth 32768 in
theorem split_6 :
    survivors 64 128 65 (dense 3 9)
      [.live, .live, .live] = [3, 5, 7] := rfl

set_option maxRecDepth 32768 in
theorem split_6_3 :
    survivors 192 96 65 (dense 5 11)
      [.live, .live, .common 3] = [5, 7] := rfl

set_option maxRecDepth 32768 in
theorem split_6_3_5 :
    survivors 960 16 13 (dense 7 15)
      [.live, .common 3, .stale 4 3, .live] = [7, 13] := rfl

set_option maxRecDepth 32768 in
theorem split_6_3_5_13 :
    survivors 12480 8 7 (dense 15 18)
      [.common 15, .stale 2 3] = [] := rfl

set_option maxRecDepth 32768 in
theorem split_6_5 :
    survivors 320 64 39 (dense 7 10)
      [.live, .stale 6 5] = [7] := rfl

set_option maxRecDepth 32768 in
theorem split_7 :
    survivors 128 256 129 (dense 3 10)
      [.live, .live, .live, .live] = [3, 5, 7, 9] := rfl

set_option maxRecDepth 32768 in
theorem split_7_3 :
    survivors 384 64 43 (dense 5 13)
      [.stale 2 3, .live, .common 3, .stale 4 3] = [7] := rfl

set_option maxRecDepth 32768 in
theorem split_7_5 :
    survivors 640 640 387 (dense 7 11)
      [.live, .live] = [7, 9] := rfl

set_option maxRecDepth 32768 in
theorem split_7_5_9 :
    survivors 5760 64 43 (dense 11 13)
      [.stale 4 3] = [] := rfl

set_option maxRecDepth 32768 in
theorem split_8 :
    survivors 256 512 257 (dense 3 12)
      [.live, .live, .live, .live, .live] = [3, 5, 7, 9, 11] := rfl

set_option maxRecDepth 32768 in
theorem split_8_3 :
    survivors 768 384 257 (dense 5 15)
      [.live, .live, .common 3, .live, .live] = [5, 7, 11, 13] := rfl

set_option maxRecDepth 32768 in
theorem split_8_3_5 :
    survivors 3840 320 257 (dense 7 23)
      [.live, .common 3, .stale 4 3, .live, .common 15, .stale 2 3, .live, .common 3] = [7, 13, 19] := rfl

set_option maxRecDepth 32768 in
theorem split_8_3_5_7 :
    survivors 26880 280 257 (dense 13 24)
      [.live, .common 15, .stale 2 3, .live, .common 21, .odd 8] = [13, 19] := rfl

set_option maxRecDepth 32768 in
theorem split_8_3_5_7_13 :
    survivors 349440 260 257 (dense 87 130)
      [.common 3, .stale 10 3, .common 91, .common 3, .common 5, .stale 2 7, .common 3, .stale 2 3, .odd 52, .common 105, .odd 4, .many 10 [11, 257], .common 3, .stale 2 3, .common 5, .common 39, .common 7, .many 2 [61, 257], .common 3, .common 5, .odd 4, .common 3] = [] := rfl

set_option maxRecDepth 32768 in
theorem split_8_3_5_13 :
    survivors 49920 2080 1799 (dense 15 25)
      [.common 15, .stale 2 3, .live, .common 3, .stale 8 3] = [19] := rfl

set_option maxRecDepth 32768 in
theorem split_8_3_7 :
    survivors 5376 336 257 (dense 9 11)
      [.common 3] = [] := rfl

set_option maxRecDepth 32768 in
theorem split_8_5 :
    survivors 1280 1280 771 (dense 7 13)
      [.live, .live, .live] = [7, 9, 11] := rfl

set_option maxRecDepth 32768 in
theorem split_8_5_7 :
    survivors 8960 1120 771 (dense 9 10)
      [.live] = [9] := rfl

set_option maxRecDepth 32768 in
theorem split_8_5_9 :
    survivors 11520 384 257 (dense 11 15)
      [.live, .live] = [11, 13] := rfl

set_option maxRecDepth 32768 in
theorem split_9 :
    survivors 512 1024 513 (dense 3 13)
      [.stale 12 3, .live, .live, .stale 18 3, .live] = [5, 7, 11] := rfl

set_option maxRecDepth 32768 in
theorem split_9_5 :
    survivors 2560 2560 1539 (dense 7 16)
      [.live, .stale 90 3, .live, .live, .common 5] = [7, 11, 13] := rfl

set_option maxRecDepth 32768 in
theorem split_9_5_7 :
    survivors 17920 2240 1539 (dense 9 13)
      [.stale 90 3, .live] = [11] := rfl

set_option maxRecDepth 32768 in
theorem split_9_5_11 :
    survivors 28160 7040 4617 (dense 13 14)
      [.live] = [13] := rfl

set_option maxRecDepth 32768 in
theorem split_9_7 :
    survivors 3584 896 513 (dense 9 11)
      [.stale 18 3] = [] := rfl

set_option maxRecDepth 32768 in
theorem split_10 :
    survivors 1024 2048 1025 (dense 3 14)
      [.live, .stale 10 5, .live, .live, .live, .live] = [3, 7, 9, 11, 13] := rfl

set_option maxRecDepth 32768 in
theorem split_10_3 :
    survivors 3072 1536 1025 (dense 5 21)
      [.stale 30 5, .live, .common 3, .live, .live, .common 3, .stale 6 3, .live] = [7, 11, 13, 19] := rfl

set_option maxRecDepth 32768 in
theorem split_10_3_7 :
    survivors 21504 1344 1025 (dense 9 19)
      [.common 3, .live, .live, .common 3, .stale 6 3] = [11, 13] := rfl

set_option maxRecDepth 32768 in
theorem split_10_3_7_11 :
    survivors 236544 1232 1025 (dense 13 17)
      [.live, .common 3] = [13] := rfl

set_option maxRecDepth 32768 in
theorem split_10_3_7_11_13 :
    survivors 3075072 1144 1025 (dense 15 22)
      [.common 3, .stale 2 3, .many 4 [5, 41], .common 21] = [] := rfl

set_option maxRecDepth 32768 in
theorem split_10_3_7_13 :
    survivors 279552 1248 1025 (dense 15 22)
      [.common 3, .stale 6 3, .live, .common 21] = [19] := rfl

set_option maxRecDepth 32768 in
theorem split_10_3_11 :
    survivors 33792 1408 1025 (dense 13 20)
      [.live, .common 3, .stale 2 3, .live] = [13, 19] := rfl

set_option maxRecDepth 32768 in
theorem split_10_3_11_13 :
    survivors 439296 9152 7175 (dense 15 19)
      [.common 3, .stale 2 3] = [] := rfl

set_option maxRecDepth 32768 in
theorem split_10_3_13 :
    survivors 39936 9984 7175 (dense 15 20)
      [.common 3, .stale 6 3, .live] = [19] := rfl

set_option maxRecDepth 32768 in
theorem split_10_7 :
    survivors 7168 1792 1025 (dense 9 12)
      [.live, .live] = [9, 11] := rfl

set_option maxRecDepth 32768 in
theorem split_10_7_9 :
    survivors 64512 8064 5125 (dense 11 12)
      [.live] = [11] := rfl

set_option maxRecDepth 32768 in
theorem split_10_9 :
    survivors 9216 9216 5125 (dense 11 14)
      [.live, .live] = [11, 13] := rfl

set_option maxRecDepth 32768 in
theorem split_11 :
    survivors 2048 4096 2049 (dense 3 15)
      [.live, .live, .live, .live, .live, .live] = [3, 5, 7, 9, 11, 13] := rfl

set_option maxRecDepth 32768 in
theorem split_11_3 :
    survivors 6144 1024 683 (dense 5 22)
      [.stale 2 3, .live, .common 3, .stale 4 3, .live, .common 3, .stale 2 3, .live, .common 3] = [7, 13, 19] := rfl

set_option maxRecDepth 32768 in
theorem split_11_3_7 :
    survivors 43008 896 683 (dense 9 22)
      [.common 3, .stale 4 3, .live, .common 3, .stale 2 3, .live, .common 21] = [13, 19] := rfl

set_option maxRecDepth 32768 in
theorem split_11_3_7_13 :
    survivors 559104 832 683 (dense 15 26)
      [.common 3, .stale 2 3, .live, .common 21, .stale 8 3, .live] = [19, 25] := rfl

set_option maxRecDepth 32768 in
theorem split_11_3_13 :
    survivors 79872 6656 4781 (dense 15 23)
      [.common 3, .stale 2 3, .live, .common 3] = [19] := rfl

set_option maxRecDepth 32768 in
theorem split_11_5 :
    survivors 10240 10240 6147 (dense 7 19)
      [.live, .live, .live, .live, .common 5, .live] = [7, 9, 11, 13, 17] := rfl

set_option maxRecDepth 32768 in
theorem split_11_5_7 :
    survivors 71680 8960 6147 (dense 9 18)
      [.live, .live, .live, .common 5, .live] = [9, 11, 13, 17] := rfl

set_option maxRecDepth 32768 in
theorem split_11_5_7_9 :
    survivors 645120 896 683 (dense 11 22)
      [.stale 4 3, .live, .common 15, .stale 2 3, .stale 4 5, .common 21] = [13] := rfl

set_option maxRecDepth 32768 in
theorem split_11_5_7_9_13 :
    survivors 8386560 832 683 (dense 15 26)
      [.common 15, .stale 2 3, .stale 4 5, .common 21, .stale 8 3, .common 5] = [] := rfl

set_option maxRecDepth 32768 in
theorem split_11_5_7_11 :
    survivors 788480 24640 18441 (dense 13 16)
      [.live, .common 5] = [13] := rfl

set_option maxRecDepth 32768 in
theorem split_11_5_7_11_13 :
    survivors 10250240 22880 18441 (dense 15 17)
      [.common 5] = [] := rfl

set_option maxRecDepth 32768 in
theorem split_11_5_7_13 :
    survivors 931840 8320 6147 (dense 15 19)
      [.common 5, .live] = [17] := rfl

set_option maxRecDepth 32768 in
theorem split_11_5_9 :
    survivors 92160 1024 683 (dense 11 22)
      [.stale 4 3, .live, .common 15, .stale 2 3, .stale 4 5, .common 3] = [13] := rfl

set_option maxRecDepth 32768 in
theorem split_11_5_9_13 :
    survivors 1198080 6656 4781 (dense 15 23)
      [.common 15, .stale 2 3, .stale 4 5, .common 3] = [] := rfl

set_option maxRecDepth 32768 in
theorem split_11_5_11 :
    survivors 112640 28160 18441 (dense 13 18)
      [.live, .common 5, .live] = [13, 17] := rfl

set_option maxRecDepth 32768 in
theorem split_11_5_11_13 :
    survivors 1464320 183040 129087 (dense 15 17)
      [.common 5] = [] := rfl

set_option maxRecDepth 32768 in
theorem split_11_5_13 :
    survivors 133120 66560 43029 (dense 15 19)
      [.common 5, .live] = [17] := rfl

set_option maxRecDepth 32768 in
theorem split_11_7 :
    survivors 14336 3584 2049 (dense 9 13)
      [.live, .live] = [9, 11] := rfl

set_option maxRecDepth 32768 in
theorem split_11_7_9 :
    survivors 129024 5376 3415 (dense 11 15)
      [.live, .live] = [11, 13] := rfl

set_option maxRecDepth 32768 in
theorem split_11_9 :
    survivors 18432 6144 3415 (dense 11 16)
      [.live, .live, .common 3] = [11, 13] := rfl

set_option maxRecDepth 32768 in
theorem split_11_9_11 :
    survivors 202752 5632 3415 (dense 13 15)
      [.live] = [13] := rfl

set_option maxRecDepth 32768 in
theorem split_11_11 :
    survivors 22528 11264 6147 (dense 13 14)
      [.live] = [13] := rfl

set_option maxRecDepth 32768 in
theorem split_12 :
    survivors 4096 8192 4097 (dense 3 17)
      [.live, .live, .live, .live, .live, .live, .composite 3] = [3, 5, 7, 9, 11, 13] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3 :
    survivors 12288 6144 4097 (dense 5 23)
      [.live, .live, .common 3, .live, .live, .common 3, .stale 102 3, .live, .common 3] = [5, 7, 11, 13, 19] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5 :
    survivors 61440 5120 4097 (dense 7 37)
      [.live, .common 3, .stale 4 3, .live, .common 15, .stale 34 3, .live, .common 3, .stale 8 3, .common 5, .common 3, .stale 10 3, .live, .common 3, .common 5] = [7, 13, 19, 31] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7 :
    survivors 430080 4480 4097 (dense 11 61)
      [.stale 4 3, .live, .common 15, .stale 34 3, .live, .common 21, .stale 8 3, .common 5, .common 3, .stale 10 3, .live, .common 3, .common 35, .live, .common 3, .stale 14 3, .live, .common 15, .stale 16 3, .common 7, .common 3, .stale 2 3, .common 5, .common 3, .stale 20 3] = [13, 19, 31, 37, 43] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_from_67 :
    survivors 5591040 4160 4097 (dense 67 131)
      [.live, .common 3, .stale 8 3, .live, .common 15, .common 7, .live, .common 3, .stale 4 3, .common 5, .common 3, .stale 10 3, .common 91, .common 3, .common 5, .stale 2 7, .common 3, .stale 2 3, .live, .common 105, .stale 4 3, .live, .common 3, .stale 2 3, .common 5, .common 39, .common 7, .live, .common 3, .common 5, .odd 64, .common 3] = [67, 73, 79, 103, 109, 121] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_from_131 :
    survivors 5591040 4160 4097 (dense 131 195)
      [.stale 4 3, .common 7, .common 15, .stale 2 3, .stale 20 7, .common 3, .common 13, .common 5, .common 21, .stale 10 3, .live, .common 3, .common 5, .live, .common 3, .common 7, .live, .common 15, .stale 8 3, .common 13, .common 3, .stale 2 3, .common 35, .common 3, .stale 20 3, .stale 26 7, .common 3, .common 5, .composite 11, .common 21, .odd 64, .live] = [151, 157, 163, 193] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_from_195 :
    survivors 5591040 4160 4097 (dense 195 259)
      [.common 195, .stale 2 3, .stale 40 5, .common 3, .common 7, .common 5, .common 3, .composite 11, .live, .common 3, .common 5, .common 7, .common 3, .common 13, .stale 32 7, .common 15, .stale 4 3, .live, .common 21, .stale 26 3, .common 5, .common 3, .stale 80 3, .live, .common 3, .common 35, .common 13, .common 3, .stale 4 3, .composite 11, .common 15, .stale 2 3] = [211, 229, 241] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_from_259 :
    survivors 5591040 4160 4097 (dense 259 290)
      [.common 7, .common 3, .stale 8 3, .common 5, .common 3, .stale 10 3, .live, .common 273, .common 5, .live, .common 3, .stale 2 3, .live, .common 15, .common 7, .live] = [271, 277, 283, 289] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_67_from_2247 :
    survivors 374599680 69680 69649 (dense 2247 2311)
      [.common 21, .common 13, .many 4 [17, 241, 563], .common 3, .common 5, .composite 37, .common 3, .common 7, .composite 31, .common 15, .stale 4 3, .live, .common 3, .stale 2 3, .common 455, .common 3, .composite 43, .stale 2 7, .common 3, .common 5, .odd 208, .common 21, .composite 29, .many 2 [17, 31, 37, 241], .common 15, .stale 2 3, .composite 121, .common 39, .common 7, .common 5, .common 3, .stale 10 3] = [2269] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_67_from_2311 :
    survivors 374599680 69680 69649 (dense 2311 2375)
      [.many 8 [17, 241], .common 3, .common 5, .common 7, .common 3, .composite 11, .composite 23, .common 15, .common 13, .composite 17, .common 21, .stale 2 3, .common 5, .common 3, .stale 260 3, .live, .common 3, .common 2345, .many 4 [17, 241, 587], .common 3, .odd 16, .common 13, .common 15, .stale 2 3, .common 7, .common 3, .composite 17, .common 5, .common 3, .composite 23, .many 4 [17, 241, 593], .common 21] = [2341] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_67_from_2375 :
    survivors 374599680 69680 69649 (dense 2375 2439)
      [.common 5, .many 2 [17, 29, 41, 241], .common 39, .stale 2 3, .odd 16, .common 15, .common 7, .live, .common 3, .stale 2 3, .common 5, .common 3, .odd 80, .common 7, .common 3, .common 65, .composite 29, .common 3, .stale 268 3, .composite 19, .common 105, .stale 26 3, .composite 41, .common 3, .stale 8 3, .common 5, .common 3, .common 7, .common 13, .common 3, .common 5, .many 2 [17, 23, 53, 241]] = [2389] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_67_from_2439 :
    survivors 374599680 69680 69649 (dense 2439 2503)
      [.common 3, .stale 2 3, .common 7, .common 15, .odd 16, .composite 31, .common 3, .composite 11, .common 5, .common 273, .stale 20 3, .composite 23, .common 3, .common 5, .many 4 [17, 241, 617], .common 3, .common 7, .live, .common 15, .stale 2 3, .common 67, .common 3, .common 13, .common 35, .common 3, .composite 19, .composite 47, .common 3, .common 5, .composite 11, .common 21, .composite 41] = [2473] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_67_from_2503 :
    survivors 374599680 69680 69649 (dense 2503 2567)
      [.many 8 [17, 241], .common 15, .composite 23, .common 13, .common 3, .common 7, .common 5, .common 3, .composite 11, .live, .common 3, .common 5, .common 7, .common 3, .stale 4 3, .composite 17, .common 195, .composite 43, .many 20 [17, 127, 241], .common 21, .odd 16, .common 5, .common 3, .stale 10 3, .many 8 [11, 17], .common 3, .common 35, .live, .common 3, .common 13, .composite 11, .common 15] = [2521, 2557] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_67_from_2567 :
    survivors 374599680 69680 69649 (dense 2567 2631)
      [.composite 17, .common 7, .common 3, .composite 31, .common 5, .common 3, .stale 20 3, .composite 29, .common 21, .common 5, .common 13, .common 3, .odd 16, .live, .common 15, .common 7, .composite 23, .common 3, .composite 19, .common 5, .common 3, .stale 10 3, .common 7, .common 2613, .common 5, .stale 2 7, .common 3, .stale 2 3, .composite 43, .common 105, .composite 37, .composite 11] = [2593] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_67_from_2631 :
    survivors 374599680 69680 69649 (dense 2631 2695)
      [.common 3, .stale 2 3, .common 5, .common 3, .common 91, .composite 19, .common 3, .common 5, .many 8 [17, 241], .common 3, .composite 11, .common 7, .common 15, .stale 2 3, .stale 20 7, .common 3, .stale 8 3, .common 65, .common 21, .composite 17, .odd 16, .common 3, .common 5, .live, .common 3, .common 7, .many 4 [11, 17, 61], .common 15, .odd 16, .live, .common 39, .stale 2 3] = [2677, 2689] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_67_from_2695 :
    survivors 374599680 69680 69649 (dense 2695 2759)
      [.common 35, .common 3, .stale 20 3, .composite 37, .common 3, .common 5, .many 4 [17, 241, 677], .common 21, .stale 8 3, .many 2 [17, 23, 59, 241], .common 15, .common 13, .odd 80, .common 3, .common 7, .common 5, .common 3, .stale 130 3, .many 4 [17, 241, 683], .common 3, .common 5, .common 7, .common 3, .stale 2 3, .common 13, .common 15, .common 67, .stale 10 5, .common 21, .stale 2 3, .common 5, .common 3] = [] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_67_from_2759 :
    survivors 374599680 69680 69649 (dense 2759 2823)
      [.composite 31, .composite 11, .common 3, .common 35, .odd 16, .common 39, .composite 17, .composite 47, .common 15, .stale 2 3, .common 7, .common 3, .composite 121, .common 5, .common 3, .stale 10 3, .many 8 [17, 241], .common 21, .common 65, .live, .common 3, .stale 2 3, .many 4 [17, 241, 701], .common 15, .common 7, .live, .common 3, .composite 29, .common 5, .common 3, .stale 20 3, .common 91] = [2797, 2809] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_67_from_2823 :
    survivors 374599680 69680 69649 (dense 2823 2887)
      [.common 3, .common 5, .composite 11, .common 3, .composite 19, .live, .common 105, .stale 2 3, .composite 17, .common 3, .stale 4 3, .common 5, .common 39, .common 7, .many 4 [17, 23, 31], .common 3, .common 5, .live, .common 3, .stale 2 3, .common 7, .common 15, .composite 47, .composite 19, .common 3, .common 13, .common 5, .common 21, .odd 80, .common 67, .common 3, .common 5] = [2833, 2857] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_67_from_2887 :
    survivors 374599680 69680 69649 (dense 2887 2951)
      [.many 8 [17, 19], .common 3, .common 7, .composite 11, .common 15, .stale 2 3, .common 13, .common 3, .stale 8 3, .common 35, .common 3, .stale 10 3, .composite 41, .common 3, .common 5, .live, .common 21, .composite 23, .composite 37, .common 195, .odd 16, .composite 29, .common 3, .common 7, .common 5, .common 3, .stale 20 3, .composite 17, .common 3, .common 5, .common 7, .common 3] = [2917] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_67_from_2951 :
    survivors 374599680 69680 69649 (dense 2951 3015)
      [.common 13, .stale 2 7, .common 15, .stale 2 3, .composite 11, .common 21, .stale 52 3, .common 5, .common 3, .stale 10 3, .many 4 [17, 241, 743], .common 3, .common 35, .common 13, .common 3, .composite 11, .composite 19, .common 15, .composite 29, .common 7, .common 3, .composite 41, .common 5, .common 3, .stale 40 3, .many 2 [17, 19, 79, 241], .common 273, .common 5, .composite 31, .common 3, .stale 4 3, .composite 23] = [] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_67_from_3015 :
    survivors 374599680 69680 69649 (dense 3015 3079)
      [.common 1005, .common 7, .many 20 [17, 151, 241], .common 3, .odd 16, .common 5, .common 3, .common 13, .common 7, .common 3, .common 5, .stale 2 7, .common 3, .stale 26 3, .composite 17, .common 105, .composite 11, .stale 10 5, .common 3, .composite 43, .common 65, .common 3, .common 7, .live, .common 3, .common 5, .many 52 [17, 59, 241], .common 3, .composite 37, .common 7, .common 15, .composite 17] = [3061] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_67_from_3079 :
    survivors 374599680 69680 69649 (dense 3079 3143)
      [.stale 40 7, .common 39, .stale 4 3, .common 5, .common 21, .stale 10 3, .composite 11, .common 3, .common 5, .composite 19, .common 3, .common 7, .composite 29, .common 15, .common 13, .live, .common 3, .composite 11, .common 35, .common 3, .odd 1040, .stale 2 7, .common 3, .common 5, .composite 53, .common 21, .composite 31, .common 13, .common 15, .stale 2 3, .composite 43, .common 3] = [3109] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_67_from_3143 :
    survivors 374599680 69680 69649 (dense 3143 3207)
      [.common 7, .common 5, .common 3, .common 67, .composite 23, .common 3, .common 5, .common 7, .common 39, .composite 29, .stale 4 7, .common 15, .odd 16, .live, .common 21, .composite 19, .common 5, .common 3, .composite 11, .many 2 [17, 37, 43, 241], .common 3, .common 455, .many 4 [17, 241, 797], .common 3, .stale 8 3, .composite 31, .common 15, .composite 23, .common 7, .common 3, .stale 4 3, .common 5] = [3169] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_67_from_3207 :
    survivors 374599680 69680 69649 (dense 3207 3271)
      [.common 3, .stale 10 3, .common 13, .common 21, .common 5, .live, .common 3, .stale 2 3, .composite 11, .common 15, .common 7, .live, .common 3, .composite 53, .common 5, .common 39, .composite 41, .common 7, .common 3, .common 5, .composite 17, .common 3, .stale 4 3, .live, .common 105, .stale 2 3, .many 20 [17, 163, 241], .common 3, .common 13, .common 5, .common 3, .common 7] = [3217, 3229, 3253] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_67_from_3271 :
    survivors 374599680 69680 69649 (dense 3271 3335)
      [.many 8 [17, 241], .common 3, .common 5, .composite 29, .common 3, .composite 17, .common 469, .common 15, .composite 19, .common 13, .common 3, .composite 37, .common 5, .common 21, .stale 20 3, .live, .common 3, .common 5, .many 4 [17, 241, 827], .common 3, .common 7, .live, .common 195, .composite 31, .many 40 [17, 83], .common 3, .stale 4 3, .common 35, .common 3, .stale 10 3, .stale 4 7, .common 3] = [3301, 3313] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_67_from_3335 :
    survivors 374599680 69680 69649 (dense 3335 3399)
      [.common 5, .composite 47, .common 21, .common 13, .odd 16, .common 15, .stale 4 3, .composite 17, .common 3, .common 7, .common 5, .common 3, .odd 80, .live, .common 3, .common 5, .common 91, .common 3, .stale 4 3, .stale 2 7, .common 15, .composite 11, .composite 31, .common 21, .composite 17, .common 5, .common 3, .stale 10 3, .odd 16, .common 39, .common 35, .composite 43] = [3361] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_67_from_3399 :
    survivors 374599680 69680 69649 (dense 3399 3463)
      [.common 3, .composite 19, .composite 41, .common 15, .odd 16, .common 7, .common 3, .stale 2 3, .common 5, .common 201, .common 13, .composite 11, .common 21, .common 5, .composite 23, .common 3, .composite 47, .live, .common 15, .common 7, .composite 19, .common 3, .composite 11, .common 65, .common 3, .stale 10 3, .common 7, .common 3, .common 5, .stale 26 7, .common 3, .stale 2 3] = [3433] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_67_from_3463 :
    survivors 374599680 69680 69649 (dense 3463 3527)
      [.many 8 [17, 241], .common 105, .stale 4 3, .live, .common 39, .composite 23, .common 5, .common 3, .common 7, .live, .common 3, .common 5, .composite 11, .common 3, .stale 4 3, .common 7, .common 15, .common 13, .stale 20 5, .common 3, .composite 31, .common 5, .common 21, .composite 121, .many 8 [17, 241], .common 3, .common 5, .live, .common 3, .common 7, .common 13, .common 15] = [3469, 3481, 3517] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_67_from_3527 :
    survivors 374599680 69680 69649 (dense 3527 3591)
      [.stale 8 3, .live, .common 3, .stale 2 3, .common 35, .common 3, .stale 20 3, .stale 2 7, .common 3, .common 5, .many 4 [17, 241, 887], .common 273, .common 67, .composite 11, .common 15, .stale 2 3, .many 40 [17, 89], .common 3, .common 7, .common 5, .common 3, .composite 43, .many 4 [17, 19, 47], .common 3, .common 65, .common 7, .common 3, .stale 2 3, .odd 16, .common 15, .composite 17, .composite 37] = [3529] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_67_from_3591 :
    survivors 374599680 69680 69649 (dense 3591 3655)
      [.common 21, .stale 2 3, .common 5, .common 3, .composite 59, .common 13, .common 3, .common 35, .many 8 [11, 17], .common 3, .composite 23, .live, .common 15, .stale 134 3, .common 7, .common 3, .stale 8 3, .common 5, .common 39, .composite 19, .odd 16, .common 21, .common 5, .live, .common 3, .composite 11, .many 4 [17, 241, 911], .common 15, .common 7, .composite 41, .common 3, .common 13] = [3613, 3637] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_67_from_3655 :
    survivors 374599680 69680 69649 (dense 3655 3719)
      [.common 5, .common 3, .stale 20 3, .common 7, .common 3, .common 5, .composite 19, .common 3, .stale 8 3, .many 2 [11, 17, 167, 241], .common 105, .stale 2 3, .common 13, .common 3, .composite 29, .common 335, .common 3, .common 7, .many 52 [17, 71, 241], .common 3, .common 5, .live, .common 3, .stale 2 3, .common 7, .common 195, .composite 11, .stale 10 7, .common 3, .composite 47, .common 5, .common 21] = [3697] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_67_from_3719 :
    survivors 374599680 69680 69649 (dense 3719 3783)
      [.stale 40 3, .live, .common 3, .common 5, .odd 16, .common 3, .common 91, .live, .common 15, .composite 37, .many 20 [11, 17, 241], .common 3, .composite 19, .common 35, .common 3, .composite 23, .composite 121, .common 3, .common 5, .common 13, .common 21, .stale 2 3, .composite 53, .common 15, .stale 8 3, .live, .common 3, .common 7, .common 5, .common 3, .stale 20 3, .composite 19] = [3721, 3733, 3769] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_67_from_3783 :
    survivors 374599680 69680 69649 (dense 3783 3847)
      [.common 39, .common 5, .common 7, .common 3, .composite 17, .stale 2 7, .common 15, .stale 2 3, .composite 29, .common 21, .stale 4 3, .common 5, .common 3, .common 13, .composite 37, .common 3, .common 35, .composite 11, .common 201, .stale 26 3, .odd 16, .common 15, .composite 43, .common 7, .common 3, .stale 2 3, .common 65, .common 3, .composite 11, .composite 23, .common 21, .common 5] = [] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_67_from_3847 :
    survivors 374599680 69680 69649 (dense 3847 3911)
      [.many 104 [17, 37], .common 3, .stale 4 3, .many 2 [17, 41, 47, 241], .common 15, .common 7, .composite 17, .common 39, .stale 8 3, .common 5, .common 3, .composite 53, .common 7, .common 3, .common 5, .stale 2 7, .common 3, .stale 2 3, .composite 11, .common 105, .common 13, .live, .common 3, .composite 17, .common 5, .common 3, .common 7, .composite 47, .common 3, .common 5, .many 4 [17, 241, 977], .common 3] = [3889] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_67_from_3911 :
    survivors 374599680 69680 69649 (dense 3911 3975)
      [.stale 8 3, .common 91, .common 15, .stale 2 3, .odd 80, .common 3, .stale 4 3, .common 5, .common 21, .stale 10 3, .many 4 [17, 241, 983], .common 3, .common 5, .composite 31, .common 39, .common 7, .many 8 [17, 29], .common 15, .stale 4 3, .composite 11, .common 3, .common 67, .common 35, .common 3, .composite 37, .composite 17, .common 3, .common 65, .odd 16, .common 21, .composite 11, .composite 29] = [] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_67_from_3975 :
    survivors 374599680 69680 69649 (dense 3975 4039)
      [.common 15, .composite 41, .composite 23, .common 3, .common 7, .common 5, .common 3, .stale 10 3, .common 13, .common 3, .common 5, .common 7, .common 3, .stale 2 3, .stale 52 7, .common 15, .stale 8 3, .composite 19, .common 21, .stale 2 3, .common 5, .common 39, .stale 1340 3, .live, .common 3, .common 35, .many 4 [17, 19, 53], .common 3, .composite 29, .composite 37, .common 15, .composite 11] = [4021] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_67_from_4039 :
    survivors 374599680 69680 69649 (dense 4039 4103)
      [.common 7, .common 3, .common 13, .common 5, .common 3, .stale 10 3, .many 4 [17, 241, 1013], .common 21, .common 5, .live, .common 3, .composite 31, .composite 17, .common 15, .common 7, .common 13, .common 3, .stale 2 3, .common 5, .common 3, .odd 80, .common 7, .common 3, .common 5, .common 67, .common 3, .stale 4 3, .many 2 [17, 23, 89, 241], .common 1365, .composite 17, .stale 20 5, .common 3] = [4057] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_67_from_4103 :
    survivors 374599680 69680 69649 (dense 4103 4167)
      [.composite 11, .common 5, .common 3, .common 7, .odd 16, .common 3, .common 5, .composite 23, .common 3, .common 13, .common 7, .common 15, .odd 16, .stale 10 7, .common 3, .stale 26 3, .common 5, .common 21, .stale 20 3, .composite 41, .common 3, .common 5, .common 13, .common 3, .common 7, .live, .common 15, .stale 2 3, .odd 1040, .common 3, .composite 23, .common 35] = [4153] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_67_from_4167 :
    survivors 374599680 69680 69649 (dense 4167 4231)
      [.common 3, .composite 11, .composite 43, .common 39, .common 5, .live, .common 21, .composite 37, .composite 47, .common 15, .composite 53, .composite 59, .common 3, .common 7, .common 5, .common 3, .common 13, .many 2 [11, 17, 191, 241], .common 3, .common 5, .common 7, .common 3, .stale 52 3, .composite 11, .common 15, .stale 2 3, .many 20 [17, 211, 241], .common 1407, .composite 41, .common 65, .common 3, .stale 10 3] = [4177] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_67_from_4231 :
    survivors 374599680 69680 69649 (dense 4231 4295)
      [.many 8 [17, 23], .common 3, .common 35, .composite 19, .common 3, .stale 2 3, .many 4 [17, 241, 1061], .common 15, .composite 31, .common 7, .common 39, .stale 2 3, .common 5, .common 3, .stale 20 3, .live, .common 21, .common 5, .composite 17, .common 3, .odd 16, .live, .common 15, .common 91, .composite 11, .common 3, .stale 4 3, .common 5, .common 3, .stale 130 3, .common 7, .common 3] = [4261, 4273] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_67_from_4295 :
    survivors 374599680 69680 69649 (dense 4295 4359)
      [.common 5, .stale 2 7, .common 3, .composite 11, .common 13, .common 105, .composite 59, .composite 31, .common 3, .composite 19, .common 5, .common 3, .common 7, .composite 29, .common 3, .common 5, .many 8 [17, 241], .common 39, .composite 61, .common 7, .common 15, .stale 2 3, .stale 20 7, .common 3, .composite 43, .common 5, .common 21, .stale 10 3, .composite 19, .common 3, .common 4355, .live] = [4357] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_67_from_4359 :
    survivors 374599680 69680 69649 (dense 4359 4423)
      [.common 3, .common 7, .many 4 [17, 241, 1091], .common 15, .composite 11, .composite 17, .common 3, .stale 2 3, .common 35, .common 3, .composite 29, .common 13, .common 3, .common 5, .composite 41, .common 21, .stale 8 3, .composite 23, .common 15, .stale 2 3, .composite 53, .common 3, .common 7, .common 5, .common 39, .stale 10 3, .composite 11, .common 3, .common 5, .common 7, .common 3, .stale 134 3] = [] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_67_from_4423 :
    survivors 374599680 69680 69649 (dense 4423 4487)
      [.stale 8 7, .common 15, .composite 19, .composite 43, .common 21, .common 13, .common 5, .common 3, .composite 23, .live, .common 3, .common 35, .odd 16, .common 3, .stale 4 3, .composite 61, .common 15, .stale 2 3, .common 91, .common 3, .odd 16, .common 5, .common 3, .composite 41, .composite 17, .common 21, .common 5, .composite 121, .common 3, .stale 2 3, .many 4 [17, 19, 59], .common 195] = [4441] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_67_from_4487 :
    survivors 374599680 69680 69649 (dense 4487 4551)
      [.common 7, .common 67, .common 3, .stale 2 3, .common 5, .common 3, .composite 11, .common 7, .common 3, .common 5, .stale 4 7, .common 3, .common 13, .many 2 [17, 37, 61, 241], .common 105, .stale 2 3, .many 40 [17, 113], .common 3, .stale 52 3, .common 5, .common 3, .common 7, .composite 23, .common 3, .common 5, .common 13, .common 3, .composite 19, .common 7, .common 15, .stale 4 3, .stale 130 5] = [] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_67_from_4551 :
    survivors 374599680 69680 69649 (dense 4551 4615)
      [.common 3, .composite 29, .common 5, .common 21, .composite 47, .live, .common 39, .common 5, .many 8 [17, 241], .common 3, .common 7, .composite 17, .common 15, .composite 23, .composite 19, .common 3, .stale 8 3, .common 35, .common 3, .common 13, .odd 16, .common 3, .common 5, .many 2 [11, 17, 19, 241], .common 21, .composite 43, .many 4 [17, 241, 1151], .common 15, .composite 17, .composite 11, .common 3, .common 7] = [4561] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_67_from_4615 :
    survivors 374599680 69680 69649 (dense 4615 4679)
      [.common 65, .common 3, .composite 31, .live, .common 201, .common 5, .common 7, .common 3, .composite 11, .composite 41, .common 15, .stale 2 3, .odd 80, .common 273, .stale 4 3, .common 5, .common 3, .stale 10 3, .many 4 [17, 241, 1163], .common 3, .common 35, .live, .common 3, .composite 59, .many 8 [11, 17], .common 15, .common 13, .common 7, .common 3, .stale 2 3, .common 5, .common 3] = [4621, 4657] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_67_from_4679 :
    survivors 374599680 69680 69649 (dense 4679 4743)
      [.stale 520 3, .composite 31, .common 21, .common 5, .composite 43, .common 3, .stale 4 3, .common 13, .common 15, .common 7, .composite 37, .common 3, .odd 16, .common 5, .common 3, .composite 17, .common 7, .common 3, .common 5, .composite 53, .common 39, .stale 2 3, .many 4 [17, 241, 1181], .common 105, .composite 29, .many 10 [11, 17, 43, 241], .common 3, .stale 2 3, .common 5, .common 3, .common 7, .composite 11] = [] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_67_from_4743 :
    survivors 374599680 69680 69649 (dense 4743 4807)
      [.common 3, .common 65, .composite 47, .common 3, .odd 16, .common 7, .common 15, .common 67, .stale 40 7, .common 3, .composite 11, .common 5, .common 21, .composite 19, .common 13, .common 3, .common 5, .composite 17, .common 3, .common 7, .odd 208, .common 15, .stale 4 3, .live, .common 3, .stale 2 3, .common 35, .common 39, .odd 80, .stale 2 7, .common 3, .common 5] = [4789] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_67_from_4807 :
    survivors 374599680 69680 69649 (dense 4807 4871)
      [.composite 11, .common 21, .composite 17, .many 2 [17, 29, 83, 241], .common 15, .stale 2 3, .composite 61, .common 3, .common 91, .common 5, .common 3, .composite 11, .odd 16, .common 3, .common 5, .common 7, .common 3, .composite 47, .composite 29, .common 15, .composite 37, .common 13, .common 21, .composite 23, .common 5, .common 3, .composite 43, .live, .common 3, .common 35, .composite 31, .common 3] = [4861] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_67_from_4871 :
    survivors 374599680 69680 69649 (dense 4871 4914)
      [.stale 8 3, .composite 11, .common 195, .stale 2 3, .common 7, .common 3, .composite 19, .common 5, .common 3, .stale 10 3, .common 67, .common 21, .common 5, .composite 59, .common 3, .common 13, .many 8 [17, 241], .common 15, .common 7, .live, .common 3, .stale 7514 3] = [4909] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_67_2269 :
    survivors 849966673920 15810392 15810323 (saturated 2271 83522 [17, 227, 241])
      [.over, .over, .over, .over] = [] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_67_2341 :
    survivors 876937850880 81560440 81558979 (saturated 2343 58082 [17, 241, 1171])
      [.over, .many 482 [17, 113, 257]] = [] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_67_2389 :
    survivors 894918635520 16646552 16646111 (saturated 2391 58082 [17, 239, 241])
      [.over, .stale 6214 13, .many 482 [17, 113, 239]] = [] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_67_2473 :
    survivors 926385008640 86159320 86155813 (saturated 2475 4914 [17, 241, 1237])
      [.over] = [] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_67_2521 :
    survivors 944365793280 6756280 6755953 (saturated 2523 9410 [17, 97, 241])
      [.over, .over] = [] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_67_2557 :
    survivors 957851381760 89085880 89081071 (saturated 2559 4914 [17, 241, 1279])
      [.over] = [] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_67_2593 :
    survivors 971336970240 90340120 90334753 (saturated 2595 4914 [17, 241, 1297])
      [.over] = [] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_67_2677 :
    survivors 1002803343360 7174360 7173847 (saturated 2679 10610 [17, 103, 241])
      [.over, .over] = [] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_67_2689 :
    survivors 1007298539520 18736952 18735581 (saturated 2691 4914 [17, 241, 269])
      [.over] = [] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_67_2797 :
    survivors 1047755304960 97447480 97438951 (saturated 2799 4914 [17, 241, 1399])
      [.over] = [] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_67_2809 :
    survivors 1052250501120 19573112 19571369 (saturated 2811 4914 [17, 241, 281])
      [.over] = [] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_67_2833 :
    survivors 1061240893440 7592440 7591741 (saturated 2835 11882 [17, 109, 241])
      [.over, .stale 218 13] = [] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_67_2857 :
    survivors 1070231285760 99537880 99528421 (saturated 2859 4914 [17, 241, 1429])
      [.over] = [] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_67_2917 :
    survivors 1092707266560 101628280 101617891 (saturated 2919 4914 [17, 241, 1459])
      [.over] = [] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_67_3061 :
    survivors 1146649620480 106645240 106632619 (saturated 3063 4914 [17, 241, 1531])
      [.over] = [] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_67_3109 :
    survivors 1164630405120 21663512 21660839 (saturated 3111 4914 [17, 241, 311])
      [.over] = [] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_67_3169 :
    survivors 1187106385920 22081592 22078733 (saturated 3171 4914 [17, 241, 317])
      [.over] = [] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_67_3217 :
    survivors 1205087170560 112080280 112065241 (saturated 3219 4914 [17, 241, 1609])
      [.over] = [] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_67_3229 :
    survivors 1209582366720 22499672 22496627 (saturated 3231 6860 [17, 19, 241])
      [.over, .over] = [] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_67_3253 :
    survivors 1218572759040 113334520 113318923 (saturated 3255 4914 [17, 241, 1627])
      [.over] = [] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_67_3301 :
    survivors 1236553543680 8846680 8845423 (saturated 3303 4914 [17, 127, 241])
      [.over] = [] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_67_3313 :
    survivors 1241048739840 115424920 115408393 (saturated 3315 4914 [17, 241, 1657])
      [.over] = [] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_67_3361 :
    survivors 1259029524480 117097240 117079969 (saturated 3363 4914 [17, 41, 241])
      [.over] = [] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_67_3433 :
    survivors 1286000701440 119605720 119587333 (saturated 3435 4914 [17, 101, 241])
      [.over] = [] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_67_3469 :
    survivors 1299486289920 24171992 24168203 (saturated 3471 4914 [17, 241, 347])
      [.over] = [] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_67_3481 :
    survivors 1303981486080 121278040 121258909 (saturated 3483 4914 [17, 241, 1741])
      [.over] = [] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_67_3517 :
    survivors 1317467074560 122532280 122512591 (saturated 3519 4914 [17, 241, 1759])
      [.over] = [] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_67_3529 :
    survivors 1321962270720 24590072 24586097 (saturated 3531 4914 [17, 241, 353])
      [.over] = [] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_67_3613 :
    survivors 1353428643840 9682840 9681211 (saturated 3615 4914 [17, 139, 241])
      [.over] = [] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_67_3637 :
    survivors 1362419036160 126713080 126691531 (saturated 3639 4914 [17, 107, 241])
      [.over] = [] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_67_3697 :
    survivors 1384895016960 128803480 128781001 (saturated 3699 4914 [17, 43, 241])
      [.over] = [] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_67_3721 :
    survivors 1393885409280 129639640 129616789 (saturated 3723 4914 [17, 241, 1861])
      [.over] = [] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_67_3733 :
    survivors 1398380605440 130057720 130034683 (saturated 3735 4914 [17, 241, 1867])
      [.over] = [] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_67_3769 :
    survivors 1411866193920 2020184 2019821 (saturated 3771 4914 [17, 29, 241])
      [.over] = [] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_67_3889 :
    survivors 1456818155520 27098552 27093461 (saturated 3891 4914 [17, 241, 389])
      [.over] = [] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_67_4021 :
    survivors 1506265313280 140091640 140064139 (saturated 4023 4914 [17, 241, 2011])
      [.over] = [] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_67_4057 :
    survivors 1519750901760 141345880 141317821 (saturated 4059 4914 [17, 241, 2029])
      [.over] = [] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_67_4153 :
    survivors 1555712471040 2159560 2159119 (saturated 4155 4914 [17, 31, 241])
      [.stale 7514 3] = [] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_67_4177 :
    survivors 1564702863360 145526680 145496761 (saturated 4179 4914 [17, 241, 2089])
      [.stale 7514 3] = [] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_67_4261 :
    survivors 1596169236480 148453240 148422019 (saturated 4263 4914 [17, 241, 2131])
      [.stale 7514 3] = [] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_67_4273 :
    survivors 1600664432640 148871320 148839913 (saturated 4275 4914 [17, 241, 2137])
      [.stale 7514 3] = [] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_67_4357 :
    survivors 1632130805760 151797880 151765171 (saturated 4359 4914 [17, 241, 2179])
      [.stale 7514 3] = [] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_67_4441 :
    survivors 1663597178880 154724440 154690429 (saturated 4443 4914 [17, 241, 2221])
      [.stale 7514 3] = [] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_67_4657 :
    survivors 1744510709760 162249880 162212521 (saturated 4659 4914 [17, 137, 241])
      [.stale 127738 3] = [] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_67_4861 :
    survivors 1820929044480 13027480 13024363 (saturated 4863 4914 [11, 17, 241])
      [.stale 9826 3] = [] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_73_from_605 :
    survivors 408145920 151840 151589 (dense 605 669)
      [.common 5, .odd 32, .common 21, .common 13, .live, .common 15, .stale 2 3, .many 20 [17, 31, 37, 241], .common 3, .common 7, .common 5, .common 3, .composite 17, .many 8 [17, 37, 79], .common 3, .common 5, .common 91, .common 3, .stale 2 3, .stale 4 7, .common 15, .stale 8 3, .composite 11, .common 21, .stale 2 3, .common 5, .common 219, .stale 20 3, .live, .common 39, .common 35, .composite 23] = [613, 661] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_73_from_669 :
    survivors 408145920 151840 151589 (dense 669 733)
      [.common 3, .composite 11, .live, .common 15, .stale 2 3, .common 7, .common 3, .stale 4 3, .common 5, .common 3, .common 13, .many 4 [17, 37, 173, 241], .common 21, .common 5, .composite 17, .common 3, .stale 26 3, .composite 19, .common 15, .common 7, .live, .common 3, .composite 23, .common 65, .common 3, .stale 80 3, .common 7, .common 3, .common 5, .stale 104 7, .common 3, .composite 17] = [673, 709] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_73_from_733 :
    survivors 408145920 151840 151589 (dense 733 797)
      [.live, .common 105, .composite 11, .live, .common 39, .stale 8 3, .common 5, .common 3, .common 7, .many 16 [17, 37], .common 3, .common 5, .live, .common 3, .stale 2 3, .common 7, .common 15, .common 13, .stale 10 7, .common 3, .stale 2 3, .common 5, .common 21, .composite 19, .composite 11, .common 3, .common 5, .many 4 [17, 37, 197, 241], .common 3, .common 7, .common 13, .common 15] = [733, 739, 757] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_73_from_797 :
    survivors 408145920 151840 151589 (dense 797 861)
      [.stale 2 3, .composite 17, .common 3, .common 73, .common 35, .common 3, .stale 10 3, .stale 4 7, .common 3, .common 5, .composite 19, .common 273, .stale 2 3, .many 8 [17, 37, 103], .common 15, .stale 4 3, .live, .common 3, .common 7, .common 5, .common 3, .stale 40 3, .live, .common 3, .common 65, .common 7, .common 3, .composite 23, .stale 2 7, .common 15, .stale 26 3, .many 20 [17, 37, 43, 241]] = [829, 841] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_73_from_861 :
    survivors 408145920 151840 151589 (dense 861 925)
      [.common 21, .odd 32, .common 5, .common 3, .composite 11, .common 13, .common 3, .common 35, .live, .common 3, .stale 2 3, .live, .common 15, .stale 8 3, .common 7, .common 3, .composite 19, .common 5, .common 39, .composite 29, .composite 17, .common 21, .common 5, .many 4 [17, 37, 227, 241], .common 3, .stale 16 3, .composite 11, .common 15, .common 7, .many 40 [17, 23, 37], .common 3, .common 13] = [877, 883] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_73_from_925 :
    survivors 408145920 151840 151589 (dense 925 989)
      [.common 5, .common 3, .stale 10 3, .common 7, .common 3, .common 5, .stale 2 7, .common 3, .stale 2 3, .composite 23, .common 105, .stale 4 3, .common 949, .common 3, .stale 2 3, .common 5, .common 3, .common 7, .live, .common 3, .common 5, .many 8 [11, 17, 37], .common 3, .stale 4 3, .common 7, .common 195, .stale 2 3, .composite 11, .common 3, .stale 8 3, .common 5, .common 21] = [961] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_73_from_989 :
    survivors 408145920 151840 151589 (dense 989 1053)
      [.composite 23, .odd 32, .common 3, .common 5, .live, .common 3, .common 91, .composite 17, .common 15, .composite 19, .live, .common 3, .stale 26 3, .common 35, .common 3, .stale 20 3, .stale 146 7, .common 3, .common 5, .common 13, .common 21, .stale 8 3, .many 2 [11, 17, 37, 47, 241], .common 15, .composite 17, .many 1040 [17, 37], .common 3, .common 7, .common 5, .common 3, .stale 10 3, .many 4 [17, 37, 241, 263]] = [997, 1009] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_73_from_1053 :
    survivors 408145920 151840 151589 (dense 1053 1117)
      [.common 39, .common 5, .common 7, .common 3, .stale 2 3, .stale 8 7, .common 15, .composite 11, .live, .common 21, .composite 29, .common 5, .common 3, .common 13, .composite 23, .common 3, .common 35, .odd 32, .common 3, .stale 52 3, .live, .common 1095, .stale 2 3, .common 7, .common 3, .stale 16 3, .common 65, .common 3, .stale 10 3, .composite 11, .common 21, .common 5] = [1069, 1093] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_73_from_1117 :
    survivors 408145920 151840 151589 (dense 1117 1181)
      [.live, .common 3, .composite 19, .many 4 [17, 37, 241, 281], .common 15, .common 7, .live, .common 39, .composite 11, .common 5, .common 3, .composite 17, .common 7, .common 3, .common 5, .composite 31, .common 3, .odd 32, .live, .common 105, .common 13, .composite 19, .common 3, .stale 4 3, .common 5, .common 3, .common 7, .many 4 [17, 37, 241, 293], .common 3, .common 5, .composite 11, .common 3] = [1117, 1129, 1153] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_73_from_1181 :
    survivors 408145920 151840 151589 (dense 1181 1245)
      [.stale 2 3, .common 91, .common 15, .stale 4 3, .composite 29, .common 3, .stale 2 3, .common 5, .common 21, .composite 11, .live, .common 3, .common 5, .composite 17, .common 39, .common 7, .live, .common 15, .stale 2 3, .composite 23, .common 3, .stale 8 3, .common 35, .common 3, .stale 10 3, .stale 16 7, .common 3, .common 65, .live, .common 21, .common 73, .composite 11] = [1201, 1213, 1237] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_73_from_1245 :
    survivors 408145920 151840 151589 (dense 1245 1309)
      [.common 15, .composite 29, .stale 10 5, .common 3, .common 7, .common 5, .common 3, .stale 20 3, .common 13, .common 3, .common 5, .common 7, .common 3, .composite 31, .composite 19, .common 15, .stale 2 3, .odd 160, .common 21, .stale 4 3, .common 5, .common 39, .stale 10 3, .many 4 [17, 19, 37, 241], .common 3, .common 35, .many 2 [11, 17, 37, 59, 241], .common 3, .stale 2 3, .many 8 [17, 37, 163], .common 15, .stale 4 3] = [] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_73_from_1309 :
    survivors 408145920 151840 151589 (dense 1309 1373)
      [.common 7, .common 3, .common 13, .common 5, .common 3, .stale 40 3, .live, .common 21, .common 5, .many 16 [17, 37], .common 3, .stale 4 3, .composite 31, .common 15, .common 7, .common 13, .common 3, .composite 17, .common 5, .common 3, .composite 19, .common 7, .common 3, .common 5, .composite 23, .common 3, .stale 2 3, .composite 29, .common 1365, .stale 8 3, .live, .common 3] = [1321, 1369] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_73_from_1373 :
    survivors 408145920 151840 151589 (dense 1373 1414)
      [.stale 2 3, .common 5, .common 3, .common 7, .live, .common 3, .common 5, .common 73, .common 3, .common 13, .common 7, .common 15, .composite 11, .stale 40 5, .common 3, .composite 23, .common 5, .common 21, .stale 10 3, .composite 17, .common 3] = [1381] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_73_613 :
    survivors 250193448960 46538960 46537823 (saturated 615 58082 [17, 37, 241, 307])
      [.over, .over, .many 74 [17, 19, 31, 43], .many 482 [17, 37, 113, 257]] = [] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_73_661 :
    survivors 269784453120 50183120 50175959 (saturated 663 4914 [17, 37, 241, 331])
      [.over, .over] = [] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_73_673 :
    survivors 274682204160 51094160 51085493 (saturated 675 4914 [17, 37, 241, 337])
      [.over, .over] = [] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_73_709 :
    survivors 289375457280 10765456 10762819 (saturated 711 5042 [17, 37, 71, 241])
      [.stale 442 3, .over, .many 142 [17, 37, 241, 2521]] = [] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_73_733 :
    survivors 299170959360 55649360 55633163 (saturated 735 1370 [17, 37, 241, 367])
      [.over] = [] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_73_739 :
    survivors 301619834880 5610488 5608793 (saturated 741 1370 [17, 37, 241])
      [.over] = [] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_73_757 :
    survivors 308966461440 57471440 57452231 (saturated 759 1370 [17, 37, 241, 379])
      [.over] = [] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_73_829 :
    survivors 338352967680 12587536 12581887 (saturated 831 1370 [17, 37, 83, 241])
      [.over] = [] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_73_841 :
    survivors 343250718720 63848720 63818969 (saturated 843 1370 [17, 37, 241, 421])
      [.over] = [] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_73_877 :
    survivors 357943971840 66581840 66547571 (saturated 879 1370 [17, 37, 241, 439])
      [.over] = [] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_73_883 :
    survivors 360392847360 2578360 2577013 (saturated 885 1370 [17, 37, 241])
      [.over] = [] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_73_961_from_1629 :
    survivors 392228229120 5612240 5608793 (dense 1629 1693)
      [.common 3, .common 7, .composite 23, .common 15, .stale 2 3, .composite 11, .common 3, .common 31, .common 35, .common 3, .composite 17, .common 13, .common 3, .common 5, .many 2 [17, 37, 241, 829], .common 21, .composite 11, .odd 16, .common 15, .stale 4 3, .many 10 [17, 37, 167, 241], .common 3, .common 7, .common 5, .common 39, .common 73, .many 2 [17, 29, 37, 241], .common 3, .common 5, .common 7, .common 3, .composite 19] = [] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_73_961_from_1693 :
    survivors 392228229120 5612240 5608793 (dense 1693 1757)
      [.stale 2 7, .common 15, .stale 2 3, .stale 20 5, .common 21, .common 13, .common 155, .common 3, .stale 10 3, .composite 29, .common 3, .common 35, .composite 17, .common 3, .stale 2 3, .many 4 [17, 37, 241], .common 15, .composite 11, .common 91, .common 3, .stale 2 3, .common 5, .common 3, .composite 37, .stale 2 13, .common 21, .common 5, .many 4 [17, 19, 23], .common 3, .composite 17, .many 2 [17, 37, 241, 877], .common 195] = [] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_73_961_from_1757 :
    survivors 392228229120 5612240 5608793 (dense 1757 1821)
      [.common 7, .odd 80, .common 3, .composite 41, .common 5, .common 93, .composite 29, .common 7, .common 3, .common 5, .stale 2 7, .common 3, .common 13, .many 8 [17, 37], .common 105, .stale 4 3, .many 10 [17, 37, 179, 241], .common 3, .composite 11, .common 5, .common 3, .common 7, .many 2 [17, 37, 53, 241], .common 3, .common 5, .common 13, .common 3, .stale 4 3, .common 7, .common 15, .composite 23, .composite 17] = [] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_73_961_from_1821 :
    survivors 392228229120 5612240 5608793 (dense 1821 1885)
      [.common 3, .odd 16, .common 365, .common 21, .common 31, .many 8 [17, 37], .common 39, .common 5, .composite 11, .common 3, .common 7, .composite 19, .common 15, .stale 8 3, .stale 10 5, .common 3, .composite 17, .common 35, .common 3, .common 13, .stale 2 7, .common 3, .common 5, .many 4 [17, 37, 241], .common 21, .odd 16, .many 2 [17, 37, 241, 937], .common 15, .stale 2 3, .many 40 [17, 37], .common 3, .common 7] = [] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_73_961_from_1885 :
    survivors 392228229120 5612240 5608793 (dense 1885 1949)
      [.common 65, .common 3, .stale 10 3, .common 31, .common 3, .common 5, .common 7, .common 3, .stale 2 3, .composite 11, .common 15, .stale 4 3, .composite 23, .common 273, .stale 2 3, .common 5, .common 3, .composite 19, .composite 17, .common 3, .common 35, .composite 41, .common 3, .stale 4 3, .many 2 [17, 37, 241, 967], .common 15, .common 13, .common 7, .common 3, .composite 29, .common 5, .common 3] = [] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_73_961_from_1949 :
    survivors 392228229120 5612240 5608793 (dense 1949 2013)
      [.stale 10 3, .odd 16, .common 651, .common 5, .composite 19, .common 3, .composite 37, .common 13, .common 15, .common 7, .composite 11, .common 219, .stale 2 3, .common 5, .common 3, .stale 20 3, .common 7, .common 3, .common 5, .stale 4 7, .common 39, .composite 11, .many 2 [17, 37, 241, 997], .common 105, .stale 2 3, .odd 80, .common 3, .stale 4 3, .common 5, .common 3, .common 7, .many 4 [17, 37, 241]] = [] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_73_961_from_2013 :
    survivors 392228229120 5612240 5608793 (dense 2013 2077)
      [.common 3, .common 2015, .many 2 [17, 37, 241, 1009], .common 3, .composite 43, .common 7, .common 15, .stale 4 3, .stale 10 7, .common 3, .composite 19, .common 5, .common 21, .stale 40 3, .common 13, .common 3, .common 5, .composite 23, .common 3, .common 7, .stale 2 13, .common 15, .composite 121, .composite 29, .common 3, .odd 16, .common 35, .common 39, .stale 10 3, .composite 19, .common 3, .common 5] = [] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_73_961_from_2077 :
    survivors 392228229120 5612240 5608793 (dense 2077 2141)
      [.common 31, .common 21, .stale 2 3, .many 4 [17, 37, 241], .common 15, .stale 8 3, .many 10 [11, 17, 19, 37], .common 3, .common 91, .common 5, .common 3, .stale 20 3, .composite 11, .common 3, .common 5, .common 7, .common 3, .odd 16, .stale 2 7, .common 15, .common 73, .common 13, .common 21, .composite 11, .common 5, .common 3, .stale 10 3, .stale 4 13, .common 3, .common 35, .many 2 [17, 37, 241, 1069], .common 93] = [] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_73_961_from_2141 :
    survivors 392228229120 5612240 5608793 (dense 2141 2205)
      [.stale 2 3, .odd 16, .common 195, .composite 19, .common 7, .common 3, .stale 2 3, .common 5, .common 3, .composite 17, .many 2 [17, 23, 37, 47], .common 21, .common 5, .composite 11, .common 3, .common 13, .composite 41, .common 15, .common 7, .many 20 [17, 37, 109], .common 3, .composite 37, .common 5, .common 3, .composite 11, .common 7, .common 3, .common 5, .common 13, .common 3, .common 31, .many 4 [17, 19, 29]] = [] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_73_961_from_2205 :
    survivors 392228229120 5612240 5608793 (dense 2205 2269)
      [.common 105, .odd 16, .stale 10 13, .common 3, .stale 2 3, .common 5, .common 3, .common 7, .many 2 [11, 17, 37, 101], .common 39, .common 5, .composite 17, .common 3, .composite 23, .common 7, .common 15, .stale 2 3, .odd 80, .common 3, .stale 4 3, .common 5, .common 21, .common 13, .many 4 [17, 37, 241], .common 3, .common 5, .composite 37, .common 3, .common 7, .common 2263, .common 15, .stale 4 3] = [] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_73_961_from_2269 :
    survivors 392228229120 5612240 5608793 (dense 2269 2333)
      [.many 10 [17, 37, 227, 241], .common 3, .stale 2 3, .common 455, .common 3, .composite 43, .stale 2 7, .common 3, .common 5, .odd 16, .common 21, .composite 29, .live, .common 15, .stale 2 3, .composite 121, .common 39, .common 7, .common 5, .common 3, .stale 10 3, .many 8 [17, 37], .common 3, .common 5, .common 7, .common 3, .composite 11, .composite 23, .common 465, .common 13, .composite 17, .common 21] = [2293] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_73_961_from_2333 :
    survivors 392228229120 5612240 5608793 (dense 2333 2397)
      [.stale 2 3, .common 5, .common 3, .stale 20 3, .many 2 [17, 37, 241, 1171], .common 3, .common 35, .many 4 [17, 37, 241], .common 3, .odd 16, .common 13, .common 15, .stale 2 3, .common 7, .common 3, .composite 17, .common 5, .common 3, .composite 23, .many 4 [17, 37, 241], .common 21, .common 5, .many 2 [17, 29, 37, 41], .common 39, .stale 2 3, .odd 16, .common 15, .common 217, .many 10 [17, 37, 239, 241], .common 3, .stale 2 3, .common 5] = [] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_73_961_from_2397 :
    survivors 392228229120 5612240 5608793 (dense 2397 2461)
      [.common 3, .odd 80, .common 7, .common 3, .common 65, .composite 29, .common 219, .stale 4 3, .composite 19, .common 105, .stale 62 3, .composite 41, .common 3, .stale 8 3, .common 5, .common 3, .common 7, .common 13, .common 3, .common 5, .many 2 [17, 23, 37, 53], .common 3, .stale 2 3, .common 7, .common 15, .odd 16, .common 31, .common 3, .composite 11, .common 5, .common 273, .stale 20 3] = [] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_73_961_from_2461 :
    survivors 392228229120 5612240 5608793 (dense 2461 2525)
      [.composite 23, .common 3, .common 5, .many 4 [17, 37, 241], .common 3, .common 7, .many 2 [17, 37, 241, 1237], .common 15, .stale 2 3, .composite 37, .common 3, .common 13, .common 35, .common 3, .composite 19, .composite 47, .common 3, .common 5, .composite 11, .common 21, .composite 41, .many 8 [17, 37], .common 15, .composite 23, .common 13, .common 93, .common 7, .common 5, .common 3, .composite 11, .stale 2 13, .common 3] = [] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_73_961_from_2525 :
    survivors 392228229120 5612240 5608793 (dense 2525 2589)
      [.common 5, .common 7, .common 3, .stale 4 3, .composite 17, .common 195, .composite 43, .many 20 [17, 37, 127], .common 21, .odd 16, .common 5, .common 3, .stale 10 3, .many 8 [11, 17], .common 3, .common 2555, .many 2 [17, 37, 241, 1279], .common 3, .common 13, .composite 11, .common 15, .composite 17, .common 7, .common 3, .common 31, .common 5, .common 3, .stale 20 3, .composite 29, .common 21, .common 5, .common 13] = [] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_73_961_from_2589 :
    survivors 392228229120 5612240 5608793 (dense 2589 2653)
      [.common 3, .odd 16, .many 2 [17, 37, 241, 1297], .common 15, .common 7, .composite 23, .common 3, .composite 19, .common 5, .common 3, .stale 10 3, .common 7, .common 39, .common 5, .stale 2 7, .common 3, .stale 2 3, .composite 43, .common 105, .composite 37, .composite 11, .common 3, .stale 2 3, .common 155, .common 3, .common 91, .composite 19, .common 3, .common 5, .many 8 [17, 37], .common 3, .composite 11] = [] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_73_961_from_2653 :
    survivors 392228229120 5612240 5608793 (dense 2653 2674)
      [.common 7, .common 15, .stale 2 3, .stale 20 7, .common 3, .stale 8 3, .common 65, .common 21, .composite 17, .odd 16, .common 3] = [] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_73_961_2293 :
    survivors 899379329372160 207562360 207525341 (saturated 2295 4914 [17, 37, 241])
      [.over] = [] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_73_997 :
    survivors 406921482240 75692240 75642911 (saturated 999 1370 [17, 37, 241, 499])
      [.over] = [] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_73_1009 :
    survivors 411819233280 15320656 15310489 (saturated 1011 1370 [17, 37, 101, 241])
      [.over] = [] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_73_1069 :
    survivors 436307988480 16231696 16220023 (saturated 1071 1370 [17, 37, 107, 241])
      [.over] = [] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_73_1093 :
    survivors 446103490560 82980560 82919183 (saturated 1095 1370 [17, 37, 241, 547])
      [.many 370 [17, 137, 241, 547]] = [] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_73_1117 :
    survivors 455898992640 6523280 6518327 (saturated 1119 1850 [17, 37, 43, 241])
      [.many 370 [17, 43, 137, 241], .stale 430 5] = [] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_73_1129 :
    survivors 460796743680 17142736 17129557 (saturated 1131 1370 [17, 37, 113, 241])
      [.stale 74 5] = [] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_73_1153 :
    survivors 470592245760 87535760 87466853 (saturated 1155 1370 [17, 37, 241, 577])
      [.many 370 [17, 137, 241, 577]] = [] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_73_1201 :
    survivors 490183249920 91179920 91104989 (saturated 1203 1370 [17, 37, 241, 601])
      [.many 370 [17, 137, 241, 601]] = [] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_73_1213 :
    survivors 495081000960 92090960 92014523 (saturated 1215 1370 [17, 37, 241, 607])
      [.many 370 [17, 137, 241, 607]] = [] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_73_1237 :
    survivors 504876503040 93913040 93833591 (saturated 1239 1370 [17, 37, 241, 619])
      [.many 370 [17, 137, 241, 619]] = [] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_73_1321 :
    survivors 539160760320 100290320 100200329 (saturated 1323 1370 [17, 37, 241, 661])
      [.many 370 [17, 137, 241, 661]] = [] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_73_1369_from_1371 :
    survivors 558751764480 561808 561289 (dense 1371 1435)
      [.common 3, .stale 2 3, .common 5, .common 3, .common 7, .many 2 [17, 137, 241, 691], .common 3, .common 5, .common 73, .common 3, .common 13, .common 7, .common 15, .composite 11, .stale 8 5, .common 3, .composite 23, .common 5, .common 21, .stale 2 3, .composite 17, .common 3, .common 5, .common 13, .common 3, .common 7, .odd 16, .common 15, .stale 4 3, .stale 26 5, .common 3, .stale 2 3] = [] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_73_1369_from_1435 :
    survivors 558751764480 561808 561289 (dense 1435 1499)
      [.common 35, .common 3, .odd 16, .composite 11, .common 1443, .common 5, .many 8 [17, 137], .common 21, .stale 4 3, .many 2 [17, 137, 241, 727], .common 15, .composite 31, .stale 292 5, .common 3, .common 7, .common 5, .common 3, .common 13, .odd 16, .common 3, .common 5, .common 7, .common 3, .stale 26 3, .stale 4 7, .common 15, .odd 16, .stale 2 5, .common 21, .stale 2 3, .common 65, .common 3] = [] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_73_1369_from_1499 :
    survivors 558751764480 561808 561289 (dense 1499 1538)
      [.stale 4 3, .composite 19, .common 3, .common 35, .composite 11, .common 3, .stale 8 3, .composite 17, .common 15, .common 37, .common 7, .common 39, .stale 4 3, .common 5, .common 3, .composite 11, .many 4 [17, 137, 241], .common 1533, .common 5, .composite 29] = [] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_79 :
    survivors 441692160 4108 4097 (saturated 81 290 [17, 241])
      [.over, .over] = [] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_103_from_179 :
    survivors 575877120 4120 4097 (dense 179 243)
      [.stale 20 3, .stale 2 7, .common 3, .common 5, .composite 11, .common 21, .odd 8, .many 2 [17, 97, 241], .common 195, .stale 2 3, .odd 40, .common 3, .common 7, .common 5, .common 3, .composite 11, .many 4 [17, 53], .common 3, .common 5, .common 7, .common 3, .common 13, .odd 8, .common 15, .stale 4 3, .many 10 [17, 23, 241], .common 21, .stale 2 3, .common 5, .common 3, .odd 40, .live] = [241] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_103_from_243 :
    survivors 575877120 4120 4097 (dense 243 290)
      [.common 3, .common 35, .common 13, .common 3, .stale 4 3, .composite 11, .common 15, .stale 2 3, .common 7, .common 3, .odd 8, .common 5, .common 3, .stale 10 3, .odd 8, .common 273, .common 5, .many 2 [17, 139, 241], .common 3, .stale 2 3, .many 4 [17, 71], .common 15, .common 7, .live] = [289] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_103_241 :
    survivors 138786385920 2060 2057 (saturated 243 290 [11, 17])
      [.over] = [] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_109_from_163 :
    survivors 609423360 45344 45067 (dense 163 227)
      [.many 4 [11, 17, 41, 241], .common 15, .stale 8 3, .common 13, .common 3, .stale 2 3, .common 35, .common 3, .stale 4 3, .stale 26 7, .common 3, .common 5, .composite 11, .common 21, .odd 32, .live, .common 195, .stale 2 3, .stale 8 5, .common 3, .common 7, .common 5, .common 3, .composite 11, .many 4 [11, 17, 53, 241], .common 3, .common 5, .common 7, .common 3, .common 13, .odd 32, .common 15] = [193] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_109_from_227 :
    survivors 609423360 45344 45067 (dense 227 291)
      [.stale 4 3, .stale 2 5, .common 21, .stale 26 3, .common 5, .common 3, .stale 16 3, .live, .common 3, .common 35, .common 13, .common 3, .stale 4 3, .composite 11, .common 15, .stale 2 3, .common 7, .common 3, .stale 8 3, .common 5, .common 3, .stale 2 3, .many 16 [11, 17], .common 273, .common 5, .live, .common 3, .stale 2 3, .many 4 [11, 17, 71, 241], .common 15, .common 7, .stale 34 5] = [241, 277] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_109_from_291 :
    survivors 609423360 45344 45067 (dense 291 355)
      [.common 3, .stale 2 3, .common 5, .common 3, .common 13, .common 7, .common 3, .common 5, .stale 4 7, .common 3, .stale 104 3, .live, .common 105, .stale 2 3, .composite 11, .common 3, .composite 17, .common 65, .common 327, .common 7, .many 4 [11, 17, 83, 241], .common 3, .common 5, .stale 26 13, .common 3, .composite 11, .common 7, .common 15, .stale 4 3, .stale 2 5, .common 39, .stale 2 3] = [313] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_109_from_355 :
    survivors 609423360 45344 45067 (dense 355 388)
      [.common 5, .common 21, .stale 8 3, .live, .common 3, .common 5, .many 16 [11, 17], .common 3, .common 7, .live, .common 15, .common 13, .stale 4 5, .common 3, .odd 32, .common 35, .common 3] = [361, 373] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_109_193 :
    survivors 117618708480 4375696 4371499 (saturated 195 1332 [11, 17, 97, 241])
      [.stale 44 3, .over, .over] = [] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_109_241_from_503 :
    survivors 146871029760 22672 22627 (dense 503 567)
      [.stale 8 3, .common 5, .common 39, .stale 2 3, .common 7, .common 3, .common 5, .composite 11, .common 3, .stale 2 3, .many 4 [11, 17, 131], .common 105, .composite 17, .stale 2 5, .common 3, .common 13, .common 5, .common 3, .common 7, .live, .common 3, .common 545, .many 4 [11, 17, 137], .common 3, .composite 19, .common 7, .common 15, .stale 2 3, .common 13, .common 3, .stale 4 3, .common 5] = [541] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_109_241_from_567 :
    survivors 146871029760 22672 22627 (dense 567 631)
      [.common 21, .stale 2 3, .live, .common 3, .common 5, .live, .common 3, .common 7, .composite 11, .common 195, .stale 4 3, .composite 19, .common 3, .stale 2 3, .common 35, .common 3, .stale 8 3, .stale 2 7, .common 3, .common 5, .odd 16, .common 21, .common 13, .live, .common 15, .stale 2 3, .stale 4 5, .common 3, .common 7, .common 5, .common 3, .composite 17] = [571, 577, 613] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_109_241_from_631 :
    survivors 146871029760 22672 22627 (dense 631 695)
      [.many 8 [11, 17], .common 3, .common 5, .common 91, .common 3, .stale 2 3, .stale 4 7, .common 15, .stale 8 3, .composite 11, .common 21, .stale 218 3, .common 5, .common 3, .stale 4 3, .live, .common 39, .common 35, .composite 23, .common 3, .composite 11, .live, .common 15, .stale 2 3, .common 7, .common 3, .stale 4 3, .common 5, .common 3, .common 13, .many 4 [11, 17, 173], .common 21] = [661, 673] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_109_241_from_695 :
    survivors 146871029760 22672 22627 (dense 695 759)
      [.common 5, .composite 17, .common 3, .stale 26 3, .composite 19, .common 15, .common 7, .stale 2 5, .common 3, .composite 23, .common 65, .common 3, .odd 16, .common 7, .common 723, .common 5, .stale 104 7, .common 3, .composite 17, .live, .common 105, .composite 11, .stale 4 5, .common 39, .stale 8 3, .common 5, .common 3, .common 7, .odd 16, .common 3, .common 5, .live] = [733, 757] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_109_241_from_759 :
    survivors 146871029760 22672 22627 (dense 759 823)
      [.common 3, .stale 2 3, .common 763, .common 15, .common 13, .stale 2 5, .common 3, .stale 2 3, .common 5, .common 21, .composite 19, .composite 11, .common 3, .common 5, .many 4 [11, 17, 197], .common 3, .common 7, .common 13, .common 15, .stale 2 3, .composite 17, .common 3, .composite 11, .common 35, .common 3, .stale 2 3, .stale 4 7, .common 3, .common 5, .composite 19, .common 273, .stale 2 3] = [] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_109_241_from_823 :
    survivors 146871029760 22672 22627 (dense 823 887)
      [.many 8 [11, 17], .common 15, .stale 4 3, .stale 2 5, .common 3, .common 7, .common 5, .common 3, .stale 8 3, .live, .common 3, .common 65, .common 7, .common 3, .composite 23, .stale 2 7, .common 15, .stale 26 3, .stale 4 5, .common 21, .odd 16, .common 5, .common 3, .composite 11, .common 13, .common 3, .common 35, .live, .common 3, .stale 2 3, .live, .common 15] = [841, 877, 883] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_109_241_from_887 :
    survivors 146871029760 22672 22627 (dense 887 951)
      [.stale 8 3, .common 7, .common 3, .composite 19, .common 5, .common 39, .composite 29, .composite 17, .common 21, .common 5, .many 4 [11, 17, 227], .common 3, .odd 16, .composite 11, .common 15, .common 7, .stale 8 5, .common 3, .common 13, .common 5, .common 3, .stale 2 3, .common 7, .common 3, .common 5, .stale 2 7, .common 3, .stale 2 3, .composite 23, .common 105, .stale 4 3, .common 13] = [] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_109_241_from_951 :
    survivors 146871029760 22672 22627 (dense 951 1015)
      [.common 3, .stale 2 3, .common 5, .common 3, .common 7, .live, .common 3, .common 5, .many 8 [11, 17], .common 3, .stale 4 3, .common 7, .common 195, .stale 2 3, .composite 11, .common 327, .stale 8 3, .common 5, .common 21, .composite 23, .odd 16, .common 3, .common 5, .live, .common 3, .common 91, .composite 17, .common 15, .composite 19, .stale 2 5, .common 3, .stale 26 3] = [961, 997] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_109_241_from_1015 :
    survivors 146871029760 22672 22627 (dense 1015 1079)
      [.common 35, .common 3, .stale 4 3, .stale 2 7, .common 3, .common 5, .common 13, .common 21, .stale 8 3, .live, .common 15, .composite 17, .odd 208, .common 3, .common 7, .common 5, .common 3, .stale 2 3, .many 4 [11, 17, 263], .common 39, .common 5, .common 7, .common 3, .stale 2 3, .stale 8 7, .common 15, .composite 11, .stale 2 5, .common 21, .composite 29, .common 5, .common 3] = [1033] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_109_241_from_1079 :
    survivors 146871029760 22672 22627 (dense 1079 1143)
      [.common 13, .composite 23, .common 3, .common 35, .odd 16, .common 3, .stale 52 3, .live, .common 15, .stale 2 3, .common 7, .common 3, .odd 16, .common 65, .common 3, .stale 2 3, .composite 11, .common 21, .common 5, .live, .common 3, .composite 19, .many 4 [11, 17, 281], .common 15, .common 7, .stale 2 5, .common 39, .composite 11, .common 5, .common 3, .composite 17, .common 7] = [1093, 1117] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_109_241_from_1143 :
    survivors 146871029760 22672 22627 (dense 1143 1207)
      [.common 3, .common 5, .composite 31, .common 3, .odd 16, .live, .common 105, .common 13, .composite 19, .common 3, .stale 4 3, .common 5, .common 3, .common 7, .many 4 [11, 17, 293], .common 3, .common 5, .composite 11, .common 3, .stale 2 3, .common 91, .common 15, .stale 4 3, .composite 29, .common 3, .stale 2 3, .common 5, .common 21, .common 109, .live, .common 3, .common 1205] = [1153, 1201] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_109_241_from_1207 :
    survivors 146871029760 22672 22627 (dense 1207 1271)
      [.composite 17, .common 39, .common 7, .live, .common 15, .stale 2 3, .composite 23, .common 3, .stale 8 3, .common 35, .common 3, .stale 2 3, .odd 16, .common 3, .common 65, .live, .common 21, .composite 17, .composite 11, .common 15, .composite 29, .stale 2 5, .common 3, .common 7, .common 5, .common 3, .stale 4 3, .common 13, .common 3, .common 5, .common 7, .common 3] = [1213, 1237] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_109_241_from_1271 :
    survivors 146871029760 22672 22627 (dense 1271 1332)
      [.composite 31, .composite 19, .common 15, .stale 2 3, .odd 16, .common 21, .stale 4 3, .common 5, .common 39, .stale 2 3, .many 4 [11, 17, 19], .common 3, .common 35, .live, .common 3, .stale 2 3, .many 8 [11, 17], .common 15, .stale 436 3, .common 7, .common 3, .common 13, .common 5, .common 3, .stale 8 3, .live, .common 21, .common 5, .odd 16, .common 3, .stale 5324 3] = [1297, 1321] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_109_241_541 :
    survivors 79457227100160 6132776 6131917 (saturated 543 4914 [11, 17, 271])
      [.over, .over] = [] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_109_241_571 :
    survivors 83863357992960 248956 248897 (saturated 573 4914 [11, 17])
      [.over, .stale 34 3] = [] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_109_241_577_from_3919 :
    survivors 84744584171520 6540872 6539203 (dense 3919 3983)
      [.odd 8, .common 3, .stale 436 3, .common 5, .common 21, .stale 2 3, .many 4 [11, 17], .common 3, .common 5, .composite 31, .common 39, .common 7, .odd 8, .common 15, .stale 4 3, .composite 11, .common 3, .composite 59, .common 35, .common 3, .composite 37, .composite 17, .common 3, .common 65, .odd 8, .common 21, .composite 11, .composite 29, .common 15, .composite 41, .composite 23, .common 3] = [] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_109_241_577_from_3983 :
    survivors 84744584171520 6540872 6539203 (dense 3983 4047)
      [.common 7, .common 5, .common 3, .stale 2 3, .common 13, .common 3, .common 5, .common 7, .common 3, .stale 2 3, .stale 52 7, .common 15, .odd 8, .composite 19, .common 21, .stale 2 3, .common 5, .common 39, .stale 4 3, .many 2 [11, 17, 2011], .common 3, .common 35, .many 4 [11, 17], .common 3, .composite 29, .common 109, .common 15, .composite 11, .common 4039, .common 3, .common 13, .common 5] = [] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_109_241_577_from_4047 :
    survivors 84744584171520 6540872 6539203 (dense 4047 4111)
      [.common 3, .stale 2 3, .many 4 [11, 17], .common 21, .common 5, .many 2 [11, 17, 2029], .common 3, .composite 31, .composite 17, .common 15, .common 7, .common 13, .common 3, .stale 2 3, .common 5, .common 3, .odd 8, .common 7, .common 3, .common 5, .composite 61, .common 3, .stale 4 3, .many 2 [11, 17, 23], .common 1365, .common 241, .stale 4 5, .common 3, .composite 11, .common 5, .common 3, .common 7] = [] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_109_241_577_from_4111 :
    survivors 84744584171520 6540872 6539203 (dense 4111 4175)
      [.odd 8, .common 3, .common 5, .composite 23, .common 3, .common 13, .common 7, .common 15, .odd 8, .stale 2 5, .common 3, .stale 26 3, .common 5, .common 21, .stale 4 3, .composite 41, .common 3, .common 5, .common 13, .common 3, .common 7, .many 2 [11, 17, 31], .common 15, .stale 2 3, .odd 104, .common 3, .composite 23, .common 35, .common 3, .composite 11, .composite 43, .common 39] = [] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_109_241_577_from_4175 :
    survivors 84744584171520 6540872 6539203 (dense 4175 4239)
      [.common 5, .many 2 [11, 17, 2089], .common 21, .composite 37, .composite 47, .common 15, .composite 53, .composite 59, .common 3, .common 7, .common 5, .common 3, .common 13, .many 2 [11, 17, 191], .common 3, .common 5, .common 7, .common 3, .stale 52 3, .composite 11, .common 15, .stale 2 3, .stale 4 5, .common 21, .composite 41, .common 65, .common 3, .stale 2 3, .odd 8, .common 3, .common 35, .composite 19] = [] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_109_241_577_from_4239 :
    survivors 84744584171520 6540872 6539203 (dense 4239 4303)
      [.common 3, .stale 2 3, .many 4 [11, 17], .common 15, .composite 31, .common 7, .common 4251, .stale 2 3, .common 5, .common 3, .stale 4 3, .many 2 [11, 17, 2131], .common 21, .common 5, .composite 17, .common 3, .odd 8, .many 2 [11, 17, 2137], .common 15, .common 91, .composite 11, .common 3, .stale 4 3, .common 5, .common 3, .stale 26 3, .common 7, .common 3, .common 5, .stale 2 7, .common 3, .composite 11] = [] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_109_241_577_from_4303 :
    survivors 84744584171520 6540872 6539203 (dense 4303 4367)
      [.common 13, .common 105, .composite 59, .composite 31, .common 3, .composite 19, .common 5, .common 3, .common 7, .composite 29, .common 3, .common 5, .odd 8, .common 39, .composite 61, .common 7, .common 15, .stale 2 3, .stale 4 5, .common 3, .composite 43, .common 5, .common 21, .stale 2 3, .composite 19, .common 3, .common 65, .many 2 [11, 17, 2179], .common 3, .common 7, .many 4 [11, 17], .common 15] = [] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_109_241_577_from_4367 :
    survivors 84744584171520 6540872 6539203 (dense 4367 4431)
      [.composite 11, .composite 17, .common 3, .stale 2 3, .common 35, .common 3, .composite 29, .common 13, .common 3, .common 5, .composite 41, .common 21, .odd 8, .composite 23, .common 15, .stale 2 3, .composite 53, .common 3, .common 7, .common 5, .common 39, .stale 2 3, .composite 11, .common 3, .common 5, .common 7, .common 3, .stale 2 3, .odd 8, .common 15, .composite 19, .composite 43] = [] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_109_241_577_from_4431 :
    survivors 84744584171520 6540872 6539203 (dense 4431 4495)
      [.common 21, .common 13, .common 5, .common 3, .composite 23, .many 2 [11, 17, 2221], .common 3, .common 35, .odd 8, .common 3, .stale 4 3, .composite 61, .common 15, .stale 2 3, .common 91, .common 3, .odd 8, .common 5, .common 3, .common 109, .composite 17, .common 21, .common 5, .composite 121, .common 3, .stale 2 3, .many 4 [11, 17], .common 195, .common 7, .stale 2 5, .common 3, .stale 2 3] = [] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_109_241_577_from_4495 :
    survivors 84744584171520 6540872 6539203 (dense 4495 4559)
      [.common 5, .common 3, .composite 11, .common 7, .common 3, .common 5, .stale 4 7, .common 3, .common 13, .many 2 [11, 17, 37], .common 105, .stale 2 3, .odd 8, .common 3, .stale 52 3, .common 5, .common 3, .common 7, .composite 23, .common 3, .common 5, .common 13, .common 3, .composite 19, .common 7, .common 15, .stale 4 3, .stale 26 5, .common 3, .composite 29, .common 5, .common 21] = [] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_109_241_577_from_4559 :
    survivors 84744584171520 6540872 6539203 (dense 4559 4623)
      [.composite 47, .many 2 [11, 17, 2281], .common 39, .common 5, .odd 8, .common 3, .common 7, .composite 17, .common 15, .composite 23, .common 241, .common 3, .odd 8, .common 35, .common 3, .common 13, .odd 8, .common 3, .common 5, .many 2 [11, 17, 19], .common 21, .composite 43, .many 4 [11, 17], .common 15, .composite 17, .composite 11, .common 3, .common 7, .common 65, .common 3, .composite 31, .many 2 [11, 17, 2311]] = [] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_109_241_577_from_4623 :
    survivors 84744584171520 6540872 6539203 (dense 4623 4687)
      [.common 3, .common 5, .common 7, .common 3, .composite 11, .composite 41, .common 15, .stale 2 3, .odd 8, .common 273, .stale 4 3, .common 5, .common 3, .stale 2 3, .many 4 [11, 17], .common 3, .common 35, .many 2 [11, 17, 137], .common 3, .composite 59, .odd 8, .common 15, .common 13, .common 7, .common 3, .stale 2 3, .common 5, .common 3, .odd 104, .composite 31, .common 21, .common 5] = [] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_109_241_577_from_4687 :
    survivors 84744584171520 6540872 6539203 (dense 4687 4751)
      [.common 109, .common 3, .stale 4 3, .common 13, .common 15, .common 7, .composite 37, .common 3, .odd 8, .common 5, .common 3, .composite 17, .common 7, .common 3, .common 5, .composite 53, .common 39, .stale 2 3, .many 4 [11, 17], .common 105, .composite 29, .stale 2 5, .common 3, .stale 2 3, .common 5, .common 3, .common 7, .composite 11, .common 3, .common 65, .composite 47, .common 3] = [] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_109_241_577_from_4751 :
    survivors 84744584171520 6540872 6539203 (dense 4751 4815)
      [.odd 8, .common 7, .common 15, .composite 67, .odd 8, .common 3, .composite 11, .common 5, .common 21, .composite 19, .common 13, .common 3, .common 5, .composite 17, .common 3, .common 7, .odd 104, .common 15, .stale 4 3, .stale 2 5, .common 3, .stale 2 3, .common 35, .common 39, .odd 8, .stale 2 7, .common 3, .common 5, .composite 11, .common 21, .composite 17, .many 2 [11, 17, 29]] = [] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_109_241_577_from_4815 :
    survivors 84744584171520 6540872 6539203 (dense 4815 4879)
      [.common 15, .stale 2 3, .composite 61, .common 3, .common 91, .common 5, .common 3, .composite 11, .odd 8, .common 3, .common 5, .common 7, .common 3, .composite 47, .composite 29, .common 15, .composite 37, .common 13, .common 21, .composite 23, .common 5, .common 3, .composite 43, .live, .common 3, .common 35, .composite 31, .common 3, .odd 8, .composite 11, .common 195, .stale 2 3] = [4861] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_109_241_577_from_4879 :
    survivors 84744584171520 6540872 6539203 (dense 4879 4943)
      [.common 7, .common 3, .composite 19, .common 5, .common 3, .stale 2 3, .composite 67, .common 21, .common 5, .composite 59, .common 3, .common 13, .odd 8, .common 1635, .common 7, .stale 2 5, .common 3, .stale 127738 3, .common 5, .common 3, .odd 8, .common 7, .common 3, .common 5, .common 13, .common 3, .stale 4 3, .many 2 [11, 17, 2467], .common 105, .stale 2 3, .composite 11, .common 3] = [] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_109_241_577_from_4943 :
    survivors 84744584171520 6540872 6539203 (dense 4943 5007)
      [.odd 8, .common 5, .common 3, .common 7, .odd 8, .common 39, .common 5, .many 2 [11, 17, 37], .common 3, .composite 121, .common 7, .common 15, .odd 8, .stale 2 5, .common 3, .stale 2 3, .common 5, .common 21, .common 13, .composite 17, .common 3, .common 5, .many 4 [11, 17], .common 3, .common 7, .many 2 [11, 17, 227], .common 15, .composite 19, .odd 8, .common 3, .stale 4 3, .common 455] = [] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_109_241_577_from_5007 :
    survivors 84744584171520 6540872 6539203 (dense 5007 5071)
      [.common 3, .stale 2 3, .stale 4 7, .common 3, .common 5, .composite 29, .common 21, .stale 2 3, .odd 8, .common 15, .composite 11, .composite 47, .common 39, .common 7, .common 5, .common 3, .odd 8, .many 2 [11, 17, 2521], .common 3, .common 5, .common 7, .common 3, .stale 4 3, .composite 31, .common 15, .common 13, .stale 4 5, .common 5061, .composite 61, .common 5, .common 3, .composite 37] = [] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_109_241_577_from_5071 :
    survivors 84744584171520 6540872 6539203 (dense 5071 5135)
      [.composite 11, .common 3, .common 35, .many 2 [11, 17, 2539], .common 3, .stale 2 3, .common 13, .common 15, .odd 8, .common 7, .common 3, .composite 11, .common 5, .common 3, .stale 4 3, .many 2 [11, 17, 2551], .common 21, .common 5, .many 4 [11, 17], .common 39, .composite 19, .many 2 [11, 17, 2557], .common 15, .common 7, .odd 8, .common 3, .common 109, .common 5, .common 3, .composite 23, .common 7, .common 3] = [] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_109_241_577_from_5135 :
    survivors 84744584171520 6540872 6539203 (dense 5135 5199)
      [.common 65, .composite 11, .common 3, .composite 53, .composite 37, .common 105, .stale 52 3, .composite 19, .common 3, .stale 2 3, .common 5, .common 3, .common 7, .common 13, .common 3, .common 5, .odd 8, .common 3, .stale 4 3, .common 7, .common 15, .composite 31, .stale 4 5, .common 3, .composite 71, .common 5, .common 273, .stale 2 3, .composite 29, .common 1731, .common 5, .many 2 [11, 17, 23]] = [] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_109_241_577_from_5199 :
    survivors 84744584171520 6540872 6539203 (dense 5199 5263)
      [.common 3, .common 7, .composite 121, .common 15, .composite 41, .stale 2 5, .common 3, .common 13, .common 35, .common 3, .composite 17, .composite 23, .common 3, .common 5, .many 4 [11, 17], .common 21, .odd 872, .many 2 [11, 17, 2617], .common 15, .stale 2 3, .common 13, .common 3, .common 7, .common 5, .common 3, .composite 29, .composite 59, .common 3, .common 5, .common 7, .common 3, .stale 2 3] = [] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_109_241_577_from_5263 :
    survivors 84744584171520 6540872 6539203 (dense 5263 5327)
      [.composite 19, .common 195, .composite 23, .composite 11, .common 21, .stale 2 3, .common 5, .common 3, .odd 8, .many 2 [11, 17, 19], .common 3, .common 35, .composite 17, .common 3, .common 13, .composite 67, .common 15, .stale 2 3, .common 7, .common 3, .odd 104, .common 5, .common 3, .stale 2 3, .composite 47, .common 21, .common 5, .common 13, .common 3, .composite 17, .many 4 [11, 17], .common 15] = [] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_109_241_577_from_5327 :
    survivors 84744584171520 6540872 6539203 (dense 5327 5391)
      [.common 7, .stale 26 5, .common 3, .stale 2 3, .common 5, .common 3, .composite 19, .common 763, .common 39, .common 5, .stale 4 7, .common 3, .odd 8, .composite 53, .common 105, .composite 11, .composite 23, .common 3, .composite 31, .common 5, .common 3, .common 91, .composite 41, .common 3, .common 5, .composite 19, .common 3, .stale 26 3, .common 7, .common 15, .stale 4 3, .composite 17] = [] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_109_241_577_from_5391 :
    survivors 84744584171520 6540872 6539203 (dense 5391 5455)
      [.common 3, .stale 2 3, .common 65, .common 21, .odd 8, .composite 11, .common 3, .common 5, .odd 104, .common 3, .common 7, .many 2 [11, 17, 2707], .common 15, .stale 2 3, .stale 4 5, .common 39, .composite 11, .common 35, .common 3, .composite 61, .odd 8, .common 3, .common 5, .many 2 [11, 17, 2719], .common 21, .stale 2 3, .many 4 [11, 17], .common 15, .common 13, .stale 218 5, .common 3, .common 7] = [] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_109_241_577_from_5455 :
    survivors 84744584171520 6540872 6539203 (dense 5455 5519)
      [.common 5, .common 3, .composite 53, .composite 43, .common 3, .common 5, .common 7, .common 3, .odd 8, .common 13, .common 15, .stale 2 3, .odd 8, .common 21, .stale 4 3, .common 5, .common 3, .composite 11, .composite 289, .common 3, .common 35, .composite 23, .common 39, .stale 2 3, .odd 8, .common 15, .stale 4 3, .common 7, .common 3, .composite 37, .common 5, .common 3] = [] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_109_241_577_from_5519 :
    survivors 84744584171520 6540872 6539203 (dense 5519 5583)
      [.odd 8, .many 2 [11, 17, 251], .common 21, .common 65, .odd 8, .common 3, .stale 4 3, .composite 11, .common 15, .common 7, .composite 29, .common 3, .common 241, .common 5, .common 3, .composite 31, .common 91, .common 3, .common 5, .stale 2 7, .common 327, .composite 67, .many 52 [11, 17], .common 105, .composite 19, .stale 2 5, .common 3, .stale 2 3, .common 5, .common 39, .common 7, .many 2 [11, 17, 2791]] = [] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_109_241_577_from_5583 :
    survivors 84744584171520 6540872 6539203 (dense 5583 5647)
      [.common 3, .common 5, .composite 37, .common 3, .odd 8, .common 7, .common 15, .composite 29, .composite 11, .common 3, .common 13, .common 5, .common 21, .composite 71, .composite 31, .common 3, .common 5, .composite 41, .common 3, .common 7, .odd 8, .common 15, .composite 17, .common 13, .common 3, .composite 43, .common 35, .common 3, .odd 8, .stale 26 7, .common 3, .common 5] = [] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_109_241_577_from_5647 :
    survivors 84744584171520 6540872 6539203 (dense 5647 5711)
      [.odd 8, .common 21, .stale 4 3, .many 2 [11, 17, 257], .common 195, .stale 2 3, .stale 4 5, .common 3, .common 7, .common 5, .common 3, .stale 2 3, .composite 53, .common 3, .common 5, .common 7, .common 3, .common 13, .stale 4 7, .common 15, .composite 121, .stale 2 5, .common 21, .stale 26 3, .common 5, .common 3, .composite 41, .many 2 [11, 17, 2851], .common 3, .common 35, .common 13, .common 3] = [] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_109_241_577_from_5711 :
    survivors 84744584171520 6540872 6539203 (dense 5711 5717)
      [.odd 8, .composite 29, .common 15] = [] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_109_241_577_4861 :
    survivors 411943423657758720 1222891492 1222830961 (saturated 4863 14642 [11, 17])
      [.over, .over] = [] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_109_241_613 :
    survivors 90031941242880 6948968 6946489 (saturated 615 1332 [11, 17, 307])
      [.over] = [] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_109_241_661 :
    survivors 97081750671360 7493096 7489537 (saturated 663 1332 [11, 17, 331])
      [.over] = [] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_109_241_673 :
    survivors 98844203028480 7629128 7625299 (saturated 675 1332 [11, 17, 337])
      [.over] = [] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_109_241_733 :
    survivors 107656464814080 8309288 8304109 (saturated 735 1332 [11, 17, 367])
      [.over] = [] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_109_241_757 :
    survivors 111181369528320 8581352 8575633 (saturated 759 1332 [11, 17, 379])
      [.over] = [] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_109_241_841 :
    survivors 123518536028160 9533576 9525967 (saturated 843 1332 [11, 17, 421])
      [.stale 5324 3] = [] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_109_241_877 :
    survivors 128805893099520 9941672 9933253 (saturated 879 1332 [11, 17, 439])
      [.stale 5324 3] = [] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_109_241_883 :
    survivors 129687119278080 384988 384659 (saturated 885 1332 [11, 17])
      [.odd 5324] = [] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_109_241_961 :
    survivors 141143059599360 837992 837199 (saturated 963 1370 [11, 17, 37])
      [.stale 5324 3, .stale 74 5] = [] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_109_241_1117 :
    survivors 164054940241920 974024 972961 (saturated 1119 1332 [11, 17, 43])
      [.stale 5324 3] = [] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_109_277 :
    survivors 168810270720 6280144 6264313 (saturated 279 290 [11, 17, 139, 241])
      [.over] = [] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_109_373 :
    survivors 227314913280 8456656 8427529 (dense 375 403)
      [.common 15, .common 13, .stale 4 5, .common 3, .odd 16, .common 35, .common 3, .stale 26 3, .composite 17, .common 3, .common 5, .many 2 [11, 17, 199, 241], .common 21, .stale 2 3] = [] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_121_from_143 :
    survivors 676515840 251680 249917 (dense 143 207)
      [.common 143, .common 5, .common 21, .stale 10 3, .many 8 [17, 19, 61], .common 3, .common 5, .live, .common 3, .common 7, .many 4 [17, 41, 61, 241], .common 165, .stale 8 3, .common 13, .common 3, .stale 2 3, .common 35, .common 3, .stale 20 3, .stale 26 7, .common 3, .common 5, .common 11, .common 21, .odd 32, .live, .common 195, .stale 22 3, .stale 40 5, .common 3, .common 7, .common 5] = [157, 193] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_121_from_207 :
    survivors 676515840 251680 249917 (dense 207 271)
      [.common 3, .common 11, .many 4 [17, 53, 61, 241], .common 3, .common 5, .common 7, .common 3, .common 13, .odd 32, .common 15, .stale 4 3, .live, .common 231, .stale 26 3, .common 5, .common 3, .stale 80 3, .live, .common 3, .common 35, .common 13, .common 3, .stale 4 3, .common 11, .common 15, .stale 2 3, .common 7, .common 3, .stale 88 3, .common 5, .common 3, .stale 10 3] = [229, 241] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_121_from_271 :
    survivors 676515840 251680 249917 (dense 271 306)
      [.many 16 [17, 61], .common 273, .common 55, .live, .common 3, .stale 2 3, .many 4 [17, 61, 71, 241], .common 15, .common 7, .live, .common 3, .stale 2 3, .common 5, .common 33, .common 13, .common 7, .common 3, .common 5] = [277, 289] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_121_157 :
    survivors 106212986880 19756880 19743443 (saturated 159 290 [17, 61, 79, 241])
      [.over, .over] = [] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_121_193 :
    survivors 130567557120 24287120 24241949 (saturated 195 290 [17, 61, 97, 241])
      [.over, .over] = [] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_121_229 :
    survivors 154922127360 5763472 5748091 (saturated 231 290 [17, 23, 61, 241])
      [.over, .over] = [] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_121_241_from_347 :
    survivors 163040317440 1040 1037 (dense 347 411)
      [.stale 4 3, .stale 10 5, .common 39, .stale 2 3, .common 5, .common 21, .stale 40 3, .live, .common 363, .common 5, .odd 16, .common 3, .common 7, .stale 2 11, .common 15, .common 13, .many 20 [17, 19, 61], .common 3, .odd 16, .common 385, .common 3, .stale 130 3, .composite 17, .common 3, .common 5, .live, .common 21, .stale 2 3, .common 13, .common 15, .common 11, .live] = [361, 397, 409] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_121_241_from_411 :
    survivors 163040317440 1040 1037 (dense 411 475)
      [.common 3, .common 7, .common 5, .common 3, .stale 20 3, .live, .common 3, .common 5, .common 7, .common 429, .odd 16, .stale 2 7, .common 15, .composite 19, .stale 40 11, .common 21, .stale 4 3, .common 5, .common 3, .stale 10 3, .common 11, .common 3, .common 455, .live, .common 3, .stale 2 3, .odd 16, .common 15, .stale 52 3, .common 7, .common 3, .common 11] = [421, 457] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_121_241_from_475 :
    survivors 163040317440 1040 1037 (dense 475 539)
      [.common 5, .common 3, .odd 80, .common 13, .common 21, .common 5, .many 8 [17, 61], .common 3, .stale 4 3, .composite 17, .common 165, .common 7, .stale 20 5, .common 3, .stale 8 3, .common 5, .common 39, .stale 10 3, .common 7, .common 3, .common 5, .common 11, .common 3, .stale 2 3, .many 4 [17, 61, 131], .common 105, .composite 17, .live, .common 3, .common 13, .common 5, .common 3] = [529] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_121_241_from_539 :
    survivors 163040317440 1040 1037 (dense 539 603)
      [.common 77, .live, .common 3, .common 5, .many 4 [17, 61, 137], .common 3, .composite 19, .common 7, .common 15, .stale 2 3, .common 13, .common 33, .stale 4 3, .common 5, .common 21, .stale 10 3, .stale 52 11, .common 3, .common 5, .live, .common 3, .common 7, .common 11, .common 195, .stale 4 3, .composite 19, .common 3, .stale 2 3, .common 35, .common 3, .stale 40 3, .stale 2 7] = [541, 577] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_121_241_from_603 :
    survivors 163040317440 1040 1037 (dense 603 667)
      [.common 3, .common 605, .odd 16, .common 21, .common 13, .live, .common 15, .stale 2 3, .many 20 [17, 31, 61], .common 3, .common 7, .common 5, .common 33, .composite 17, .many 8 [17, 61], .common 3, .common 5, .common 91, .common 3, .stale 2 3, .stale 4 7, .common 15, .stale 8 3, .common 11, .common 21, .stale 2 3, .common 5, .common 3, .stale 20 3, .live, .common 39, .common 35] = [613, 661] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_121_241_from_667 :
    survivors 163040317440 1040 1037 (dense 667 731)
      [.composite 23, .common 3, .common 11, .live, .common 15, .stale 2 3, .common 7, .common 3, .stale 4 3, .common 5, .common 3, .common 13, .many 4 [17, 61, 173], .common 231, .common 5, .composite 17, .common 3, .stale 26 3, .composite 19, .common 15, .common 7, .live, .common 3, .composite 23, .common 715, .common 3, .odd 80, .common 7, .common 723, .common 5, .stale 104 7, .common 3] = [673, 709] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_121_241_from_731 :
    survivors 163040317440 1040 1037 (dense 731 795)
      [.composite 17, .live, .common 105, .common 11, .many 20 [17, 37, 61], .common 39, .stale 8 3, .common 5, .common 3, .common 7, .odd 16, .common 3, .common 5, .live, .common 33, .stale 2 3, .common 7, .common 15, .common 13, .stale 10 7, .common 3, .stale 2 3, .common 5, .common 21, .composite 19, .common 11, .common 3, .common 5, .many 4 [17, 61, 197], .common 3, .common 7, .common 13] = [733, 757] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_121_241_from_795 :
    survivors 163040317440 1040 1037 (dense 795 828)
      [.common 15, .stale 2 3, .composite 17, .common 3, .common 11, .common 35, .common 3, .stale 10 3, .stale 4 7, .common 3, .common 5, .composite 19, .common 273, .stale 2 3, .many 8 [17, 61], .common 165, .stale 4 3] = [] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_121_241_361 :
    survivors 58857554595840 187720 187697 (saturated 363 4914 [17, 61, 181])
      [.over, .over] = [] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_121_241_397 :
    survivors 64727006023680 206440 206363 (saturated 399 3722 [17, 61, 199])
      [.many 122 [17, 199, 1861]] = [] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_121_241_409 :
    survivors 66683489832960 42536 42517 (saturated 411 3722 [17, 41, 61])
      [.over, .many 122 [17, 41, 1861]] = [] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_121_241_577_from_865 :
    survivors 94074263162880 300040 299693 (dense 865 929)
      [.common 5, .common 3, .common 11, .common 13, .common 3, .common 35, .many 2 [17, 61, 439], .common 3, .stale 2 3, .many 52 [17, 61], .common 15, .odd 8, .common 7, .common 33, .composite 19, .common 5, .common 39, .composite 29, .composite 17, .common 21, .common 5, .many 4 [17, 61], .common 3, .odd 8, .common 11, .common 15, .common 7, .odd 40, .common 3, .common 13, .common 5, .common 3] = [] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_121_241_577_from_929 :
    survivors 94074263162880 300040 299693 (dense 929 993)
      [.stale 10 3, .common 7, .common 3, .common 55, .stale 2 7, .common 3, .stale 2 3, .composite 23, .common 105, .stale 4 3, .common 13, .common 3, .stale 2 3, .common 5, .common 33, .common 7, .many 26 [17, 37, 61], .common 3, .common 5, .odd 8, .common 3, .stale 4 3, .common 7, .common 195, .stale 2 3, .common 11, .common 3, .odd 8, .common 5, .common 21, .composite 23, .odd 8] = [] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_121_241_577_from_993 :
    survivors 94074263162880 300040 299693 (dense 993 1057)
      [.common 3, .common 5, .many 2 [17, 61, 499], .common 3, .common 1001, .composite 17, .common 15, .composite 19, .many 10 [17, 61, 101], .common 3, .stale 26 3, .common 35, .common 3, .stale 20 3, .stale 2 7, .common 33, .common 5, .common 13, .common 21, .odd 8, .stale 2 11, .common 15, .composite 17, .odd 520, .common 3, .common 7, .common 55, .common 3, .stale 10 3, .many 4 [17, 61], .common 39, .common 5] = [] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_121_241_577_from_1057 :
    survivors 94074263162880 300040 299693 (dense 1057 1121)
      [.common 7, .common 3, .stale 2 3, .odd 8, .common 15, .common 11, .many 10 [17, 61, 107], .common 21, .composite 29, .common 5, .common 3, .common 13, .composite 23, .common 3, .common 35, .odd 8, .common 363, .stale 52 3, .many 2 [17, 61, 547], .common 15, .stale 2 3, .common 7, .common 3, .odd 8, .common 65, .common 3, .stale 10 3, .common 11, .common 21, .common 5, .many 26 [17, 43, 61], .common 3] = [] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_121_241_577_from_1121 :
    survivors 94074263162880 300040 299693 (dense 1121 1185)
      [.composite 19, .many 4 [17, 61], .common 15, .common 7, .many 10 [17, 61, 113], .common 39, .common 11, .common 5, .common 3, .composite 17, .common 7, .common 3, .common 5, .composite 31, .common 3, .odd 8, .live, .common 1155, .common 13, .composite 19, .common 3, .stale 4 3, .common 5, .common 3, .common 7, .many 4 [17, 61], .common 3, .common 5, .common 11, .common 3, .stale 2 3, .common 91] = [1153] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_121_241_577_from_1185 :
    survivors 94074263162880 300040 299693 (dense 1185 1249)
      [.common 15, .stale 4 3, .composite 29, .common 3, .stale 2 3, .common 5, .common 21, .common 11, .many 2 [17, 61, 601], .common 3, .common 1205, .composite 17, .common 39, .common 7, .many 2 [17, 61, 607], .common 15, .stale 2 3, .composite 23, .common 33, .odd 8, .common 35, .common 3, .stale 10 3, .odd 8, .common 3, .common 65, .many 2 [17, 61, 619], .common 21, .composite 17, .common 11, .common 15, .composite 29] = [] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_121_241_577_from_1249 :
    survivors 94074263162880 300040 299693 (dense 1249 1313)
      [.stale 10 5, .common 3, .common 7, .common 5, .common 3, .stale 20 3, .common 13, .common 3, .common 55, .common 7, .common 3, .composite 31, .composite 19, .common 15, .stale 2 3, .odd 40, .common 21, .stale 4 3, .common 5, .common 429, .stale 10 3, .many 4 [17, 19], .common 3, .common 35, .stale 2 11, .common 3, .stale 2 3, .odd 8, .common 15, .stale 4 3, .common 77, .common 3] = [] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_121_241_577_from_1313 :
    survivors 94074263162880 300040 299693 (dense 1313 1377)
      [.common 13, .common 5, .common 3, .odd 40, .many 2 [17, 61, 661], .common 21, .common 5, .odd 8, .common 3, .common 121, .composite 31, .common 15, .common 7, .common 13, .common 3, .composite 17, .common 5, .common 3, .composite 19, .common 7, .common 33, .common 5, .composite 23, .common 3, .stale 2 3, .composite 29, .common 1365, .odd 8, .many 10 [17, 61, 137], .common 3, .stale 2 3, .common 55] = [] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_121_241_577_from_1377 :
    survivors 94074263162880 300040 299693 (dense 1377 1441)
      [.common 3, .common 7, .many 2 [17, 61, 691], .common 3, .common 5, .composite 19, .common 3, .common 13, .common 7, .common 15, .common 11, .odd 40, .common 3, .composite 23, .common 5, .common 21, .stale 10 3, .composite 17, .common 3, .common 5, .common 13, .common 33, .common 7, .odd 8, .common 15, .stale 4 3, .stale 130 11, .common 3, .stale 2 3, .common 35, .common 3, .odd 40] = [] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_121_241_577_from_1441 :
    survivors 94074263162880 300040 299693 (dense 1441 1460)
      [.common 11, .common 39, .common 5, .odd 8, .common 21, .stale 4 3, .many 2 [17, 61, 727], .common 15, .composite 31, .many 20 [17, 61]] = [] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_121_241_577_1153 :
    survivors 108467625426800640 299780 299693 (saturated 1155 3722 [17, 61])
      [.many 122 [17, 1861]] = [] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_121_277 :
    survivors 187394887680 34857680 34738463 (saturated 279 290 [17, 61, 139, 241])
      [.over] = [] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_121_289_from_291 :
    survivors 195513077760 427856 426329 (dense 291 355)
      [.common 3, .stale 2 3, .common 5, .common 33, .common 13, .common 7, .common 3, .common 5, .stale 44 7, .common 3, .stale 104 3, .many 2 [29, 61, 157, 241], .common 105, .stale 2 3, .common 11, .common 3, .common 17, .common 65, .common 3, .common 7, .many 4 [29, 61, 83], .common 3, .common 5, .stale 26 13, .common 3, .common 11, .common 7, .common 15, .stale 4 3, .stale 2 5, .common 39, .stale 2 3] = [] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_121_289_from_355 :
    survivors 195513077760 427856 426329 (dense 355 419)
      [.common 5, .common 357, .stale 8 3, .many 2 [29, 61, 181, 241], .common 363, .common 5, .odd 16, .common 3, .common 7, .live, .common 15, .common 13, .stale 4 5, .common 3, .odd 16, .common 385, .common 3, .stale 26 3, .common 17, .common 3, .common 5, .many 2 [29, 61, 199, 241], .common 21, .stale 2 3, .common 13, .common 15, .common 11, .stale 2 5, .common 3, .common 7, .common 5, .common 3] = [373] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_121_289_from_419 :
    survivors 195513077760 427856 426329 (dense 419 476)
      [.stale 4 3, .many 2 [29, 61, 211, 241], .common 3, .common 85, .common 7, .common 429, .odd 16, .stale 2 7, .common 15, .composite 19, .stale 88 5, .common 21, .stale 4 3, .common 5, .common 3, .stale 2 3, .common 11, .common 3, .common 455, .many 2 [29, 61, 229, 241], .common 51, .stale 22 3, .odd 16, .common 15, .stale 52 3, .common 7, .common 3, .common 11, .common 5] = [] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_121_289_373 :
    survivors 72926378004480 426712 426329 (saturated 375 842 [29, 61, 241])
      [.over] = [] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_151 :
    survivors 844247040 78520 77843 (saturated 153 242 [17, 19, 241])
      [.many 482 [11, 17, 19]] = [] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_157_from_159 :
    survivors 877793280 326560 323663 (dense 159 223)
      [.common 3, .common 7, .many 4 [17, 41, 79, 241], .common 15, .stale 8 3, .common 13, .common 3, .stale 2 3, .common 35, .common 3, .stale 20 3, .stale 26 7, .common 3, .common 5, .composite 11, .common 21, .odd 32, .live, .common 195, .stale 2 3, .stale 40 5, .common 3, .common 7, .common 5, .common 3, .composite 11, .many 4 [17, 53, 79, 241], .common 3, .common 5, .common 7, .common 3, .common 13] = [193] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_157_from_223 :
    survivors 877793280 326560 323663 (dense 223 287)
      [.odd 32, .common 15, .stale 4 3, .live, .common 21, .stale 26 3, .common 5, .common 3, .stale 80 3, .live, .common 3, .common 35, .common 13, .common 3, .stale 4 3, .composite 11, .common 15, .stale 2 3, .common 7, .common 3, .stale 8 3, .common 5, .common 3, .stale 10 3, .many 16 [17, 79], .common 273, .common 5, .live, .common 3, .stale 2 3, .many 4 [17, 71, 79, 241], .common 15] = [229, 241, 277] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_157_from_287 :
    survivors 877793280 326560 323663 (dense 287 290)
      [.common 7, .live] = [289] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_157_193 :
    survivors 169414103040 31513040 31395311 (saturated 195 242 [17, 79, 97, 241])
      [.over] = [] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_157_229 :
    survivors 201014661120 7478224 7444249 (saturated 231 290 [17, 23, 79, 241])
      [.stale 34 5, .many 482 [11, 17, 23, 79]] = [] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_157_241 :
    survivors 211548180480 163280 162503 (dense 243 290)
      [.common 3, .common 35, .common 13, .common 3, .stale 4 3, .composite 11, .common 15, .stale 2 3, .common 7, .common 3, .stale 8 3, .common 5, .common 3, .stale 10 3, .odd 16, .common 273, .common 5, .many 2 [11, 17, 79, 139], .common 3, .stale 2 3, .many 4 [11, 17, 71], .common 15, .common 7, .live] = [289] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_157_241_289 :
    survivors 61137424158720 277576 277211 (saturated 291 842 [11, 29, 79])
      [.many 58 [11, 79, 421]] = [] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_163_from_165 :
    survivors 911339520 169520 167977 (dense 165 229)
      [.common 15, .stale 8 3, .common 13, .common 3, .stale 2 3, .common 35, .common 3, .stale 20 3, .stale 26 7, .common 3, .common 5, .composite 11, .common 21, .odd 16, .many 2 [17, 41, 97, 241], .common 195, .stale 2 3, .stale 40 5, .common 3, .common 7, .common 5, .common 3, .composite 11, .many 4 [17, 41, 53], .common 3, .common 5, .common 7, .common 3, .common 13, .odd 16, .common 15, .stale 4 3] = [] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_163_from_229 :
    survivors 911339520 169520 167977 (dense 229 242)
      [.many 10 [17, 23, 41, 241], .common 21, .stale 26 3, .common 5, .common 3, .odd 80, .live] = [241] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_193_from_195 :
    survivors 1079070720 401440 397409 (dense 195 259)
      [.common 195, .stale 2 3, .stale 40 5, .common 3, .common 7, .common 5, .common 3, .composite 11, .many 4 [17, 53, 97, 241], .common 3, .common 5, .common 7, .common 3, .common 13, .odd 32, .common 15, .stale 4 3, .live, .common 21, .stale 26 3, .common 5, .common 3, .stale 80 3, .live, .common 3, .common 35, .common 13, .common 3, .stale 4 3, .composite 11, .common 15, .stale 2 3] = [229, 241] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_193_from_259 :
    survivors 1079070720 401440 397409 (dense 259 290)
      [.common 7, .common 3, .stale 8 3, .common 5, .common 3, .stale 10 3, .many 16 [17, 97], .common 273, .common 5, .live, .common 3, .stale 2 3, .many 4 [17, 71, 97, 241], .common 15, .common 7, .live] = [277, 289] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_193_229 :
    survivors 247107194880 9192976 9140407 (saturated 231 242 [17, 23, 97, 241])
      [.many 482 [11, 17, 23, 97]] = [] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_193_241 :
    survivors 260056043520 200720 199529 (dense 243 290)
      [.common 3, .common 35, .common 13, .common 3, .stale 4 3, .composite 11, .common 15, .stale 2 3, .common 7, .common 3, .stale 8 3, .common 5, .common 3, .stale 10 3, .odd 16, .common 273, .common 5, .many 2 [11, 17, 97, 139], .common 3, .stale 2 3, .many 4 [11, 17, 71], .common 15, .common 7, .live] = [289] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_211 :
    survivors 1179709440 219440 217141 (dense 213 242)
      [.common 3, .common 5, .common 7, .common 3, .common 13, .odd 16, .common 15, .stale 4 3, .many 10 [17, 23, 53, 241], .common 21, .stale 26 3, .common 5, .common 3, .odd 80, .live] = [241] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_229 :
    survivors 1280348160 95264 94231 (dense 231 290)
      [.common 21, .stale 26 3, .common 5, .common 3, .stale 16 3, .live, .common 3, .common 35, .common 13, .common 3, .stale 4 3, .composite 11, .common 15, .stale 2 3, .common 7, .common 3, .stale 8 3, .common 5, .common 3, .stale 2 3, .many 16 [17, 23], .common 273, .common 5, .live, .common 3, .stale 2 3, .many 4 [17, 23, 71, 241], .common 15, .common 7, .stale 34 5] = [241, 277] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_229_241 :
    survivors 308563906560 47632 47311 (dense 243 290)
      [.common 3, .common 35, .common 13, .common 3, .stale 4 3, .composite 11, .common 15, .stale 2 3, .common 7, .common 3, .stale 8 3, .common 5, .common 3, .stale 2 3, .odd 16, .common 273, .common 5, .many 2 [11, 17, 23, 139], .common 3, .stale 2 3, .many 4 [11, 17, 23], .common 15, .common 7, .stale 34 5] = [] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_241 :
    survivors 1347440640 2080 2057 (dense 243 295)
      [.common 3, .common 35, .common 13, .common 3, .stale 4 3, .composite 11, .common 15, .stale 2 3, .common 7, .common 3, .stale 8 3, .common 5, .common 3, .stale 10 3, .many 16 [11, 17], .common 273, .common 5, .live, .common 3, .stale 2 3, .live, .common 15, .common 7, .live, .common 3, .stale 2 3] = [277, 283, 289] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_241_277 :
    survivors 373241057280 288080 285923 (dense 279 290)
      [.common 3, .stale 2 3, .many 4 [11, 17, 71], .common 15, .common 7, .live] = [289] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_13_241_289 :
    survivors 389410344960 3536 3509 (dense 291 349)
      [.common 3, .stale 2 3, .common 5, .common 3, .common 13, .common 7, .common 3, .common 5, .stale 4 7, .common 3, .stale 104 3, .live, .common 105, .stale 2 3, .composite 11, .common 3, .common 17, .common 65, .common 3, .common 7, .many 4 [11, 29, 83], .common 3, .common 5, .stale 26 13, .common 3, .composite 11, .common 7, .common 15, .stale 4 3] = [313] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_19_from_27 :
    survivors 8171520 4256 4097 (dense 27 91)
      [.common 3, .stale 2 3, .odd 32, .common 3, .common 35, .live, .common 3, .stale 14 3, .live, .common 15, .stale 16 3, .common 7, .common 3, .stale 2 3, .common 5, .common 57, .stale 4 3, .live, .common 21, .common 5, .live, .common 3, .stale 8 3, .live, .common 15, .common 7, .stale 16 5, .common 3, .stale 28 3, .common 5, .common 3, .stale 2 3] = [37, 43, 61, 67, 73] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_19_from_91 :
    survivors 8171520 4256 4097 (dense 91 98)
      [.common 7, .common 3, .common 95, .stale 14 7] = [] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_19_37_from_89 :
    survivors 302346240 4144 4097 (dense 89 153)
      [.stale 2 3, .common 7, .common 3, .common 95, .stale 14 7, .common 3, .stale 2 3, .many 8 [13, 17], .common 105, .stale 4 3, .stale 2 5, .common 111, .stale 2 3, .common 5, .common 3, .common 7, .live, .common 3, .common 5, .odd 16, .common 3, .stale 4 3, .common 133, .common 15, .stale 2 3, .stale 28 5, .common 3, .composite 11, .common 5, .common 21, .stale 2 3, .stale 8 19] = [121] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_19_37_from_153 :
    survivors 302346240 4144 4097 (dense 153 217)
      [.common 3, .common 5, .live, .common 3, .common 7, .many 4 [17, 41, 241], .common 15, .stale 56 3, .stale 2 5, .common 57, .stale 2 3, .common 35, .common 3, .stale 4 3, .live, .common 3, .common 185, .composite 11, .common 21, .odd 16, .live, .common 15, .stale 2 3, .stale 8 5, .common 3, .common 7, .common 5, .common 3, .common 19, .many 4 [17, 53, 241], .common 3, .common 5] = [157, 181, 193] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_19_37_from_217 :
    survivors 302346240 4144 4097 (dense 217 252)
      [.common 7, .common 3, .composite 13, .odd 112, .common 15, .stale 4 3, .stale 2 5, .common 21, .stale 2 3, .common 5, .common 3, .odd 16, .live, .common 3, .common 35, .common 19, .common 3, .stale 28 3] = [241] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_19_37_121 :
    survivors 36583895040 250712 249917 (saturated 123 290 [17, 61, 241])
      [.over, .over] = [] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_19_37_157 :
    survivors 47468359680 325304 323663 (saturated 159 242 [17, 79, 241])
      [.many 482 [11, 17, 79]] = [] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_19_37_181 :
    survivors 54724669440 53576 53261 (saturated 183 242 [13, 17, 241])
      [.many 482 [11, 13, 17]] = [] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_19_37_193 :
    survivors 58352824320 399896 397409 (saturated 195 242 [17, 97, 241])
      [.many 482 [11, 17, 97]] = [] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_19_37_241 :
    survivors 72865443840 2072 2057 (dense 243 290)
      [.common 3, .common 35, .common 19, .common 3, .stale 28 3, .composite 11, .common 15, .stale 2 3, .common 259, .common 3, .odd 8, .common 5, .common 3, .stale 2 3, .odd 8, .common 21, .common 5, .many 2 [11, 17, 139], .common 3, .stale 2 3, .many 4 [11, 17], .common 285, .common 7, .stale 34 5] = [] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_19_43 :
    survivors 351375360 45752 45067 (saturated 45 122 [11, 17, 241])
      [.many 22 [17, 61, 241]] = [] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_19_61 :
    survivors 498462720 129808 127007 (dense 63 76)
      [.common 21, .common 5, .many 4 [17, 31, 241], .common 3, .stale 8 3, .many 2 [17, 31, 37, 241], .common 15] = [] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_7_37 :
    survivors 15912960 82880 77843 (dense 39 57)
      [.common 3, .stale 14 3, .live, .common 15, .stale 16 3, .common 7, .common 3, .stale 2 3, .common 5] = [43] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_13 :
    survivors 798720 33280 28679 (dense 15 50)
      [.common 15, .stale 34 3, .live, .common 3, .stale 8 3, .common 5, .common 3, .stale 10 3, .live, .common 3, .common 5, .live, .common 39, .stale 2 3, .live, .common 15, .stale 16 3, .stale 70 5] = [19, 31, 37, 43] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_13_19 :
    survivors 15175680 31616 28679 (dense 21 50)
      [.common 3, .stale 8 3, .common 5, .common 3, .stale 2 3, .many 32 [7, 17, 241], .common 3, .common 5, .live, .common 39, .stale 2 3, .live, .common 15, .stale 16 3, .stale 14 5] = [37, 43] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_13_19_37 :
    survivors 561500160 30784 28679 (dense 39 50)
      [.common 39, .stale 2 3, .live, .common 15, .stale 16 3, .stale 14 5] = [43] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_13_37 :
    survivors 29552640 615680 544901 (dense 39 44)
      [.common 39, .stale 2 3, .live] = [43] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_5_19 :
    survivors 1167360 4864 4097 (dense 21 37)
      [.common 3, .stale 8 3, .common 5, .common 3, .stale 2 3, .live, .common 3, .common 5] = [31] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_7 :
    survivors 86016 5376 4097 (dense 9 23)
      [.common 3, .live, .live, .common 3, .stale 102 3, .live, .common 21] = [11, 13, 19] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_7_11 :
    survivors 946176 4928 4097 (dense 13 23)
      [.live, .common 3, .stale 34 3, .live, .common 21] = [13, 19] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_7_11_13 :
    survivors 12300288 4576 4097 (dense 15 29)
      [.common 3, .stale 34 3, .live, .common 21, .stale 8 3, .live, .common 3] = [19, 25] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_7_11_13_25 :
    survivors 307507200 4400 4097 (dense 27 31)
      [.common 3, .stale 10 3] = [] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_7_13 :
    survivors 1118208 4992 4097 (dense 15 26)
      [.common 3, .stale 102 3, .live, .common 21, .live, .live] = [19, 23, 25] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_11 :
    survivors 135168 5632 4097 (dense 13 23)
      [.live, .common 3, .stale 34 3, .live, .common 3] = [13, 19] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_11_13 :
    survivors 1757184 36608 28679 (dense 15 23)
      [.common 3, .stale 34 3, .live, .common 3] = [19] := rfl

set_option maxRecDepth 32768 in
theorem split_12_3_13 :
    survivors 159744 39936 28679 (dense 15 23)
      [.common 3, .stale 102 3, .live, .common 3] = [19] := rfl

set_option maxRecDepth 32768 in
theorem split_12_5 :
    survivors 20480 20480 12291 (dense 7 19)
      [.live, .live, .live, .live, .common 5, .live] = [7, 9, 11, 13, 17] := rfl

set_option maxRecDepth 32768 in
theorem split_12_5_7 :
    survivors 143360 17920 12291 (dense 9 18)
      [.live, .live, .live, .common 5, .live] = [9, 11, 13, 17] := rfl

set_option maxRecDepth 32768 in
theorem split_12_5_7_9 :
    survivors 1290240 5376 4097 (dense 11 23)
      [.live, .live, .common 15, .stale 102 3, .stale 4 5, .common 21] = [11, 13] := rfl

set_option maxRecDepth 32768 in
theorem split_12_5_7_9_11 :
    survivors 14192640 4928 4097 (dense 13 23)
      [.live, .common 15, .stale 34 3, .stale 4 5, .common 21] = [13] := rfl

set_option maxRecDepth 32768 in
theorem split_12_5_7_9_11_13 :
    survivors 184504320 4576 4097 (dense 15 29)
      [.common 15, .stale 34 3, .stale 4 5, .common 21, .stale 8 3, .common 5, .common 9] = [] := rfl

set_option maxRecDepth 32768 in
theorem split_12_5_7_9_13 :
    survivors 16773120 4992 4097 (dense 15 26)
      [.common 15, .stale 102 3, .stale 4 5, .common 21, .live, .common 5] = [23] := rfl

set_option maxRecDepth 32768 in
theorem split_12_5_7_11 :
    survivors 1576960 49280 36873 (dense 13 18)
      [.live, .common 5, .live] = [13, 17] := rfl

set_option maxRecDepth 32768 in
theorem split_12_5_7_11_13 :
    survivors 20500480 45760 36873 (dense 15 18)
      [.common 5, .live] = [17] := rfl

set_option maxRecDepth 32768 in
theorem split_12_5_7_11_13_17 :
    survivors 348508160 22880 19521 (dense 19 21)
      [.live] = [19] := rfl

set_option maxRecDepth 32768 in
theorem split_12_5_7_13 :
    survivors 1863680 16640 12291 (dense 15 19)
      [.common 5, .live] = [17] := rfl

set_option maxRecDepth 32768 in
theorem split_12_5_7_13_17 :
    survivors 31682560 8320 6507 (dense 19 24)
      [.live, .common 7, .live] = [19, 23] := rfl

set_option maxRecDepth 32768 in
theorem split_12_5_7_17 :
    survivors 2437120 8960 6507 (dense 19 21)
      [.live] = [19] := rfl

set_option maxRecDepth 32768 in
theorem split_12_5_9 :
    survivors 184320 6144 4097 (dense 11 23)
      [.live, .live, .common 15, .stale 102 3, .stale 4 5, .common 3] = [11, 13] := rfl

set_option maxRecDepth 32768 in
theorem split_12_5_9_11 :
    survivors 2027520 5632 4097 (dense 13 23)
      [.live, .common 15, .stale 34 3, .stale 4 5, .common 3] = [13] := rfl

set_option maxRecDepth 32768 in
theorem split_12_5_9_11_13 :
    survivors 26357760 36608 28679 (dense 15 23)
      [.common 15, .stale 34 3, .stale 4 5, .common 3] = [] := rfl

set_option maxRecDepth 32768 in
theorem split_12_5_9_13 :
    survivors 2396160 39936 28679 (dense 15 23)
      [.common 15, .stale 102 3, .stale 4 5, .common 3] = [] := rfl

set_option maxRecDepth 32768 in
theorem split_12_5_11 :
    survivors 225280 56320 36873 (dense 13 18)
      [.live, .common 5, .live] = [13, 17] := rfl

set_option maxRecDepth 32768 in
theorem split_12_5_11_13 :
    survivors 2928640 366080 258111 (dense 15 18)
      [.common 5, .live] = [17] := rfl

set_option maxRecDepth 32768 in
theorem split_12_5_11_13_17 :
    survivors 49786880 183040 136647 (dense 19 20)
      [.live] = [19] := rfl

set_option maxRecDepth 32768 in
theorem split_12_5_11_17 :
    survivors 3829760 28160 19521 (dense 19 20)
      [.live] = [19] := rfl

set_option maxRecDepth 32768 in
theorem split_12_5_13 :
    survivors 266240 133120 86037 (dense 15 19)
      [.common 5, .live] = [17] := rfl

set_option maxRecDepth 32768 in
theorem split_12_5_13_17 :
    survivors 4526080 66560 45549 (dense 19 22)
      [.live, .composite 3] = [19] := rfl

set_option maxRecDepth 32768 in
theorem split_12_5_17 :
    survivors 348160 10240 6507 (dense 19 22)
      [.live, .composite 3] = [19] := rfl

set_option maxRecDepth 32768 in
theorem split_12_7 :
    survivors 28672 7168 4097 (dense 9 16)
      [.live, .live, .live, .composite 3] = [9, 11, 13] := rfl

set_option maxRecDepth 32768 in
theorem split_12_7_9 :
    survivors 258048 32256 20485 (dense 11 17)
      [.live, .live, .common 3] = [11, 13] := rfl

set_option maxRecDepth 32768 in
theorem split_12_7_9_11 :
    survivors 2838528 29568 20485 (dense 13 15)
      [.live] = [13] := rfl

set_option maxRecDepth 32768 in
theorem split_12_7_9_11_13 :
    survivors 36900864 27456 20485 (dense 15 16)
      [.common 3] = [] := rfl

set_option maxRecDepth 32768 in
theorem split_12_7_9_13 :
    survivors 3354624 29952 20485 (dense 15 18)
      [.common 3, .live] = [17] := rfl

set_option maxRecDepth 32768 in
theorem split_12_7_13 :
    survivors 372736 6656 4097 (dense 15 17)
      [.composite 3] = [] := rfl

set_option maxRecDepth 32768 in
theorem split_12_9 :
    survivors 36864 36864 20485 (dense 11 18)
      [.live, .live, .common 3, .live] = [11, 13, 17] := rfl

set_option maxRecDepth 32768 in
theorem split_12_9_11 :
    survivors 405504 33792 20485 (dense 13 18)
      [.live, .common 3, .stale 102 3] = [13] := rfl

set_option maxRecDepth 32768 in
theorem split_12_9_11_13 :
    survivors 5271552 219648 143395 (dense 15 16)
      [.common 3] = [] := rfl

set_option maxRecDepth 32768 in
theorem split_12_9_13 :
    survivors 479232 239616 143395 (dense 15 18)
      [.common 3, .live] = [17] := rfl

set_option maxRecDepth 32768 in
theorem split_12_11 :
    survivors 45056 22528 12291 (dense 13 16)
      [.live, .composite 3] = [13] := rfl

set_option maxRecDepth 32768 in
theorem split_12_13 :
    survivors 53248 53248 28679 (dense 15 17)
      [.composite 3] = [] := rfl

set_option maxRecDepth 32768 in
theorem split_13 :
    survivors 8192 16384 8193 (dense 3 18)
      [.live, .live, .live, .live, .live, .live, .composite 3, .live] = [3, 5, 7, 9, 11, 13, 17] := rfl

set_option maxRecDepth 32768 in
theorem split_13_3 :
    survivors 24576 4096 2731 (dense 5 27)
      [.stale 2 3, .live, .common 3, .stale 4 3, .live, .common 3, .stale 2 3, .live, .common 3, .stale 8 3, .live] = [7, 13, 19, 25] := rfl

set_option maxRecDepth 32768 in
theorem split_13_3_7 :
    survivors 172032 3584 2731 (dense 9 29)
      [.common 3, .stale 4 3, .live, .common 3, .stale 2 3, .live, .common 21, .stale 8 3, .live, .common 3] = [13, 19, 25] := rfl

set_option maxRecDepth 32768 in
theorem split_13_3_7_13 :
    survivors 2236416 3328 2731 (dense 15 35)
      [.common 3, .stale 2 3, .live, .common 21, .stale 8 3, .live, .common 3, .stale 2 3, .live, .common 3] = [19, 25, 31] := rfl

set_option maxRecDepth 32768 in
theorem split_13_3_7_13_19 :
    survivors 42491904 15808 13655 (dense 21 29)
      [.common 21, .stale 8 3, .live, .common 3] = [25] := rfl

set_option maxRecDepth 32768 in
theorem split_13_3_7_13_19_25 :
    survivors 1062297600 3040 2731 (dense 27 37)
      [.common 3, .stale 10 3, .odd 32, .common 3, .common 35] = [] := rfl

set_option maxRecDepth 32768 in
theorem split_13_3_7_13_25 :
    survivors 55910400 3200 2731 (dense 27 38)
      [.common 3, .stale 10 3, .live, .common 3, .common 35, .live] = [31, 37] := rfl

set_option maxRecDepth 32768 in
theorem split_13_3_7_19 :
    survivors 3268608 17024 13655 (dense 21 26)
      [.common 21, .stale 8 3, .live] = [25] := rfl

set_option maxRecDepth 32768 in
theorem split_13_3_13 :
    survivors 319488 26624 19117 (dense 15 29)
      [.common 3, .stale 2 3, .live, .common 3, .stale 8 3, .live, .common 3] = [19, 25] := rfl

set_option maxRecDepth 32768 in
theorem split_13_3_13_19 :
    survivors 6070272 126464 95585 (dense 21 26)
      [.common 3, .stale 8 3, .live] = [25] := rfl

set_option maxRecDepth 32768 in
theorem split_13_3_13_25 :
    survivors 7987200 25600 19117 (dense 27 29)
      [.common 3] = [] := rfl

set_option maxRecDepth 32768 in
theorem split_13_3_19 :
    survivors 466944 19456 13655 (dense 21 25)
      [.common 3, .stale 8 3] = [] := rfl

set_option maxRecDepth 32768 in
theorem split_13_5 :
    survivors 40960 40960 24579 (dense 7 23)
      [.live, .live, .live, .live, .common 5, .live, .live, .composite 3] = [7, 9, 11, 13, 17, 19] := rfl

set_option maxRecDepth 32768 in
theorem split_13_5_7 :
    survivors 286720 35840 24579 (dense 9 24)
      [.live, .live, .live, .common 5, .live, .live, .common 7, .live] = [9, 11, 13, 17, 19, 23] := rfl

set_option maxRecDepth 32768 in
theorem split_13_5_7_9 :
    survivors 2580480 3584 2731 (dense 11 29)
      [.stale 4 3, .live, .common 15, .stale 2 3, .stale 4 5, .common 21, .stale 8 3, .common 5, .common 9] = [13] := rfl

set_option maxRecDepth 32768 in
theorem split_13_5_7_9_13 :
    survivors 33546240 3328 2731 (dense 15 35)
      [.common 15, .stale 2 3, .stale 4 5, .common 21, .stale 8 3, .common 5, .common 9, .stale 2 3, .live, .common 3] = [31] := rfl

set_option maxRecDepth 32768 in
theorem split_13_5_7_11 :
    survivors 3153920 98560 73737 (dense 13 24)
      [.live, .common 5, .live, .live, .common 7, .live] = [13, 17, 19, 23] := rfl

set_option maxRecDepth 32768 in
theorem split_13_5_7_11_13 :
    survivors 41000960 91520 73737 (dense 15 28)
      [.common 5, .live, .live, .common 7, .live, .common 5, .stale 108 7] = [17, 19, 23] := rfl

set_option maxRecDepth 32768 in
theorem split_13_5_7_11_13_17 :
    survivors 697016320 777920 663633 (dense 19 26)
      [.live, .common 7, .live, .common 5] = [19, 23] := rfl

set_option maxRecDepth 32768 in
theorem split_13_5_7_11_13_19 :
    survivors 779018240 86944 73737 (dense 21 23)
      [.common 7] = [] := rfl

set_option maxRecDepth 32768 in
theorem split_13_5_7_11_17 :
    survivors 53616640 837760 663633 (dense 19 22)
      [.live, .common 7] = [19] := rfl

set_option maxRecDepth 32768 in
theorem split_13_5_7_13 :
    survivors 3727360 33280 24579 (dense 15 26)
      [.common 5, .live, .live, .common 7, .live, .common 5] = [17, 19, 23] := rfl

set_option maxRecDepth 32768 in
theorem split_13_5_7_13_17 :
    survivors 63365120 282880 221211 (dense 19 26)
      [.live, .common 7, .live, .common 5] = [19, 23] := rfl

set_option maxRecDepth 32768 in
theorem split_13_5_7_13_17_19 :
    survivors 1203937280 268736 221211 (dense 21 22)
      [.common 7] = [] := rfl

set_option maxRecDepth 32768 in
theorem split_13_5_7_13_19 :
    survivors 70819840 31616 24579 (dense 21 23)
      [.common 7] = [] := rfl

set_option maxRecDepth 32768 in
theorem split_13_5_7_17 :
    survivors 4874240 304640 221211 (dense 19 23)
      [.live, .common 7] = [19] := rfl

set_option maxRecDepth 32768 in
theorem split_13_5_9 :
    survivors 368640 4096 2731 (dense 11 27)
      [.stale 4 3, .live, .common 15, .stale 2 3, .stale 4 5, .common 3, .stale 8 3, .common 5] = [13] := rfl

set_option maxRecDepth 32768 in
theorem split_13_5_9_13 :
    survivors 4792320 26624 19117 (dense 15 29)
      [.common 15, .stale 2 3, .stale 4 5, .common 3, .stale 8 3, .common 5, .common 9] = [] := rfl

set_option maxRecDepth 32768 in
theorem split_13_5_11 :
    survivors 450560 112640 73737 (dense 13 23)
      [.live, .common 5, .live, .live, .composite 3] = [13, 17, 19] := rfl

set_option maxRecDepth 32768 in
theorem split_13_5_11_13 :
    survivors 5857280 732160 516159 (dense 15 24)
      [.common 5, .live, .live, .composite 3, .live] = [17, 19, 23] := rfl

set_option maxRecDepth 32768 in
theorem split_13_5_11_13_17 :
    survivors 99573760 6223360 4645431 (dense 19 22)
      [.live, .composite 3] = [19] := rfl

set_option maxRecDepth 32768 in
theorem split_13_5_11_17 :
    survivors 7659520 957440 663633 (dense 19 22)
      [.live, .composite 3] = [19] := rfl

set_option maxRecDepth 32768 in
theorem split_13_5_13 :
    survivors 532480 266240 172053 (dense 15 24)
      [.common 5, .live, .live, .composite 3, .live] = [17, 19, 23] := rfl

set_option maxRecDepth 32768 in
theorem split_13_5_13_17 :
    survivors 9052160 2263040 1548477 (dense 19 23)
      [.live, .composite 3] = [19] := rfl

set_option maxRecDepth 32768 in
theorem split_13_5_17 :
    survivors 696320 348160 221211 (dense 19 23)
      [.live, .composite 3] = [19] := rfl

set_option maxRecDepth 32768 in
theorem split_13_7 :
    survivors 57344 14336 8193 (dense 9 17)
      [.live, .live, .live, .composite 3] = [9, 11, 13] := rfl

set_option maxRecDepth 32768 in
theorem split_13_7_9 :
    survivors 516096 21504 13655 (dense 11 19)
      [.live, .live, .common 3, .stale 6 3] = [11, 13] := rfl

set_option maxRecDepth 32768 in
theorem split_13_7_9_11 :
    survivors 5677056 19712 13655 (dense 13 18)
      [.live, .common 3, .stale 2 3] = [13] := rfl

set_option maxRecDepth 32768 in
theorem split_13_7_9_11_13 :
    survivors 73801728 18304 13655 (dense 15 20)
      [.common 3, .stale 2 3, .live] = [19] := rfl

set_option maxRecDepth 32768 in
theorem split_13_7_9_13 :
    survivors 6709248 19968 13655 (dense 15 21)
      [.common 3, .stale 6 3, .live] = [19] := rfl

set_option maxRecDepth 32768 in
theorem split_13_7_11 :
    survivors 630784 39424 24579 (dense 13 16)
      [.live, .composite 3] = [13] := rfl

set_option maxRecDepth 32768 in
theorem split_13_7_11_13 :
    survivors 8200192 36608 24579 (dense 15 17)
      [.composite 3] = [] := rfl

set_option maxRecDepth 32768 in
theorem split_13_7_13 :
    survivors 745472 13312 8193 (dense 15 18)
      [.composite 3, .live] = [17] := rfl

set_option maxRecDepth 32768 in
theorem split_13_9 :
    survivors 73728 24576 13655 (dense 11 20)
      [.live, .live, .common 3, .stale 6 3, .live] = [11, 13, 19] := rfl

set_option maxRecDepth 32768 in
theorem split_13_9_11 :
    survivors 811008 22528 13655 (dense 13 20)
      [.live, .common 3, .stale 2 3, .live] = [13, 19] := rfl

set_option maxRecDepth 32768 in
theorem split_13_9_11_13 :
    survivors 10543104 146432 95585 (dense 15 19)
      [.common 3, .stale 2 3] = [] := rfl

set_option maxRecDepth 32768 in
theorem split_13_9_13 :
    survivors 958464 159744 95585 (dense 15 20)
      [.common 3, .stale 6 3, .live] = [19] := rfl

set_option maxRecDepth 32768 in
theorem split_13_11 :
    survivors 90112 45056 24579 (dense 13 18)
      [.live, .composite 3, .live] = [13, 17] := rfl

set_option maxRecDepth 32768 in
theorem split_13_11_13 :
    survivors 1171456 292864 172053 (dense 15 17)
      [.composite 3] = [] := rfl

set_option maxRecDepth 32768 in
theorem split_13_13 :
    survivors 106496 106496 57351 (dense 15 18)
      [.composite 3, .live] = [17] := rfl

end Codex1052Coverage

namespace Codex1052Replay
open Codex1052Coverage Erdos1052Residual

set_option maxRecDepth 32768 in
theorem row_1_5_9 : Row 90 11 1 1 := by
  apply doneRow
  norm_num [Target]

set_option maxRecDepth 32768 in
theorem row_1_3 : Row 6 5 1 1 := by
  apply doneRow
  norm_num [Target]

set_option maxRecDepth 32768 in
theorem row_1_5 : Row 10 7 10 9 := by
  apply lastRow (by decide) (by decide)
  intro q h
  norm_num [Target] at *
  omega

set_option maxRecDepth 32768 in
theorem row_1 : Row 2 3 4 3 := by
  apply split (b := 2) (L := 6) (xs := [(3,1,2)]) (by decide) (by rfl)
  exact (denseBand (by decide) (certified split_1 (kcons row_1_3 (kcons row_1_5 (knil _ _ _)))))

set_option maxRecDepth 32768 in
theorem row_2_3_5 : Row 60 7 1 1 := by
  apply doneRow
  norm_num [Target]

set_option maxRecDepth 32768 in
theorem row_2_3 : Row 12 5 6 5 := by
  apply lastRow (by decide) (by decide)
  intro q h
  norm_num [Target] at *
  omega

set_option maxRecDepth 32768 in
theorem row_2_5 : Row 20 7 4 3 := by
  exact bound (b := 2) (xs := [(3,1,2)]) (by rfl)

set_option maxRecDepth 32768 in
theorem row_2 : Row 4 3 8 5 := by
  apply split (b := 3) (L := 6) (xs := [(5,1,2)]) (by decide) (by rfl)
  exact (denseBand (by decide) (certified split_2 (kcons row_2_3 (kcons row_2_5 (knil _ _ _)))))

set_option maxRecDepth 32768 in
theorem row_3_5 : Row 40 7 40 27 := by
  exact bound (b := 3) (xs := [(3,3,3)]) (by rfl)

set_option maxRecDepth 32768 in
theorem row_3 : Row 8 3 16 9 := by
  apply split (b := 4) (L := 6) (xs := [(3,2,2)]) (by decide) (by rfl)
  exact (denseBand (by decide) (certified split_3 (kcons row_3_5 (knil _ _ _))))

set_option maxRecDepth 32768 in
theorem row_4_3_5 : Row 240 7 20 17 := by
  apply split (b := 2) (L := 10) (xs := [(17,1,1)]) (by decide) (by rfl)
  exact (denseBand (by decide) (certified split_4_3_5 (knil _ _ _)))

set_option maxRecDepth 32768 in
theorem row_4_3 : Row 48 5 24 17 := by
  apply split (b := 3) (L := 7) (xs := [(17,1,1)]) (by decide) (by rfl)
  exact (denseBand (by decide) (certified split_4_3 (kcons row_4_3_5 (knil _ _ _))))

set_option maxRecDepth 32768 in
theorem row_4_5 : Row 80 7 80 51 := by
  exact bound (b := 4) (xs := [(3,1,2), (17,1,1)]) (by rfl)

set_option maxRecDepth 32768 in
theorem row_4 : Row 16 3 32 17 := by
  apply split (b := 5) (L := 7) (xs := [(17,1,1)]) (by decide) (by rfl)
  exact (denseBand (by decide) (certified split_4 (kcons row_4_3 (kcons row_4_5 (knil _ _ _)))))

set_option maxRecDepth 32768 in
theorem row_5_3_7 : Row 672 9 14 11 := by
  exact bound (b := 1) (xs := [(11,1,1)]) (by rfl)

set_option maxRecDepth 32768 in
theorem row_5_5_7 : Row 1120 9 140 99 := by
  exact bound (b := 2) (xs := [(3,2,2), (11,1,1)]) (by rfl)

set_option maxRecDepth 32768 in
theorem row_5_5_9 : Row 1440 11 16 11 := by
  exact bound (b := 4) (xs := [(11,1,1)]) (by rfl)

set_option maxRecDepth 32768 in
theorem row_5_3 : Row 96 5 16 11 := by
  apply split (b := 4) (L := 10) (xs := [(11,1,1)]) (by decide) (by rfl)
  exact (denseBand (by decide) (certified split_5_3 (kcons row_5_3_7 (knil _ _ _))))

set_option maxRecDepth 32768 in
theorem row_5_5 : Row 160 7 160 99 := by
  apply split (b := 5) (L := 10) (xs := [(3,2,3), (11,1,1)]) (by decide) (by rfl)
  exact (denseBand (by decide) (certified split_5_5 (kcons row_5_5_7 (kcons row_5_5_9 (knil _ _ _)))))

set_option maxRecDepth 32768 in
theorem row_5_7 : Row 224 9 56 33 := by
  exact bound (b := 3) (xs := [(3,1,2), (11,1,1)]) (by rfl)

set_option maxRecDepth 32768 in
theorem row_5 : Row 32 3 64 33 := by
  apply split (b := 6) (L := 9) (xs := [(3,1,2), (11,1,1)]) (by decide) (by rfl)
  exact (denseBand (by decide) (certified split_5 (kcons row_5_3 (kcons row_5_5 (kcons row_5_7 (knil _ _ _))))))

set_option maxRecDepth 32768 in
theorem row_6_3_5_7_13 : Row 87360 15 1 1 := by
  apply doneRow
  norm_num [Target]

set_option maxRecDepth 32768 in
theorem row_6_3_5_7 : Row 6720 9 14 13 := by
  apply lastRow (by decide) (by decide)
  intro q h
  norm_num [Target] at *
  omega

set_option maxRecDepth 32768 in
theorem row_6_3_5_13 : Row 12480 15 8 7 := by
  apply split (b := 3) (L := 18) (xs := [(7,1,2)]) (by decide) (by rfl)
  exact (denseBand (by decide) (certified split_6_3_5_13 (knil _ _ _)))

set_option maxRecDepth 32768 in
theorem row_6_3_5 : Row 960 7 16 13 := by
  apply split (b := 4) (L := 15) (xs := [(13,1,2)]) (by decide) (by rfl)
  exact (denseBand (by decide) (certified split_6_3_5 (kcons row_6_3_5_7 (kcons row_6_3_5_13 (knil _ _ _)))))

set_option maxRecDepth 32768 in
theorem row_6_3_7 : Row 1344 9 84 65 := by
  exact bound (b := 2) (xs := [(5,1,2), (13,1,1)]) (by rfl)

set_option maxRecDepth 32768 in
theorem row_6_5_7 : Row 2240 9 56 39 := by
  exact bound (b := 3) (xs := [(3,1,2), (13,1,1)]) (by rfl)

set_option maxRecDepth 32768 in
theorem row_6_3 : Row 192 5 96 65 := by
  apply split (b := 5) (L := 11) (xs := [(5,1,2), (13,1,1)]) (by decide) (by rfl)
  exact (denseBand (by decide) (certified split_6_3 (kcons row_6_3_5 (kcons row_6_3_7 (knil _ _ _)))))

set_option maxRecDepth 32768 in
theorem row_6_5 : Row 320 7 64 39 := by
  apply split (b := 6) (L := 10) (xs := [(3,1,3), (13,1,1)]) (by decide) (by rfl)
  exact (denseBand (by decide) (certified split_6_5 (kcons row_6_5_7 (knil _ _ _))))

set_option maxRecDepth 32768 in
theorem row_6_7 : Row 448 9 112 65 := by
  exact bound (b := 4) (xs := [(5,1,2), (13,1,1)]) (by rfl)

set_option maxRecDepth 32768 in
theorem row_6 : Row 64 3 128 65 := by
  apply split (b := 7) (L := 9) (xs := [(5,1,2), (13,1,1)]) (by decide) (by rfl)
  exact (denseBand (by decide) (certified split_6 (kcons row_6_3 (kcons row_6_5 (kcons row_6_7 (knil _ _ _))))))

set_option maxRecDepth 32768 in
theorem row_7_3_7 : Row 2688 9 56 43 := by
  exact bound (b := 3) (xs := [(43,1,1)]) (by rfl)

set_option maxRecDepth 32768 in
theorem row_7_5_7 : Row 4480 9 560 387 := by
  exact bound (b := 4) (xs := [(3,2,2), (43,1,1)]) (by rfl)

set_option maxRecDepth 32768 in
theorem row_7_5_9 : Row 5760 11 64 43 := by
  apply split (b := 6) (L := 13) (xs := [(43,1,1)]) (by decide) (by rfl)
  exact (denseBand (by decide) (certified split_7_5_9 (knil _ _ _)))

set_option maxRecDepth 32768 in
theorem row_7_3 : Row 384 5 64 43 := by
  apply split (b := 6) (L := 13) (xs := [(43,1,1)]) (by decide) (by rfl)
  exact (denseBand (by decide) (certified split_7_3 (kcons row_7_3_7 (knil _ _ _))))

set_option maxRecDepth 32768 in
theorem row_7_5 : Row 640 7 640 387 := by
  apply split (b := 7) (L := 11) (xs := [(3,2,3), (43,1,1)]) (by decide) (by rfl)
  exact (denseBand (by decide) (certified split_7_5 (kcons row_7_5_7 (kcons row_7_5_9 (knil _ _ _)))))

set_option maxRecDepth 32768 in
theorem row_7_7 : Row 896 9 224 129 := by
  exact bound (b := 5) (xs := [(3,1,2), (43,1,1)]) (by rfl)

set_option maxRecDepth 32768 in
theorem row_7_9 : Row 1152 11 384 215 := by
  exact bound (b := 7) (xs := [(5,1,2), (43,1,1)]) (by rfl)

set_option maxRecDepth 32768 in
theorem row_7 : Row 128 3 256 129 := by
  apply split (b := 8) (L := 10) (xs := [(3,1,3), (43,1,1)]) (by decide) (by rfl)
  exact (denseBand (by decide) (certified split_7 (kcons row_7_3 (kcons row_7_5 (kcons row_7_7 (kcons row_7_9 (knil _ _ _)))))))

set_option maxRecDepth 32768 in
theorem row_8_3_5_7_13 : Row 349440 15 260 257 := by
  apply split (b := 2) (L := 130) (xs := [(257,1,1)]) (by decide) (by rfl)
  apply narrow (low := 87) (by decide)
  exact (denseBand (by decide) (certified split_8_3_5_7_13 (knil _ _ _)))

set_option maxRecDepth 32768 in
theorem row_8_3_5_7_19 : Row 510720 21 266 257 := by
  exact bound (b := 1) (xs := [(257,1,1)]) (by rfl)

set_option maxRecDepth 32768 in
theorem row_8_3_5_13_19 : Row 948480 21 1976 1799 := by
  exact bound (b := 3) (xs := [(7,1,2), (257,1,1)]) (by rfl)

set_option maxRecDepth 32768 in
theorem row_8_3_5_7 : Row 26880 9 280 257 := by
  apply split (b := 3) (L := 24) (xs := [(257,1,1)]) (by decide) (by rfl)
  apply narrow (low := 13) (by decide)
  exact (denseBand (by decide) (certified split_8_3_5_7 (kcons row_8_3_5_7_13 (kcons row_8_3_5_7_19 (knil _ _ _)))))

set_option maxRecDepth 32768 in
theorem row_8_3_5_13 : Row 49920 15 2080 1799 := by
  apply split (b := 5) (L := 25) (xs := [(7,1,2), (257,1,1)]) (by decide) (by rfl)
  exact (denseBand (by decide) (certified split_8_3_5_13 (kcons row_8_3_5_13_19 (knil _ _ _))))

set_option maxRecDepth 32768 in
theorem row_8_3_5_19 : Row 72960 21 304 257 := by
  exact bound (b := 4) (xs := [(257,1,1)]) (by rfl)

set_option maxRecDepth 32768 in
theorem row_8_5_7_9 : Row 80640 11 336 257 := by
  exact bound (b := 4) (xs := [(257,1,1)]) (by rfl)

set_option maxRecDepth 32768 in
theorem row_8_5_9_11 : Row 126720 13 352 257 := by
  exact bound (b := 5) (xs := [(257,1,1)]) (by rfl)

set_option maxRecDepth 32768 in
theorem row_8_5_9_13 : Row 149760 15 2496 1799 := by
  exact bound (b := 6) (xs := [(7,1,2), (257,1,1)]) (by rfl)

set_option maxRecDepth 32768 in
theorem row_8_3_5 : Row 3840 7 320 257 := by
  apply split (b := 6) (L := 23) (xs := [(257,1,1)]) (by decide) (by rfl)
  exact (denseBand (by decide) (certified split_8_3_5 (kcons row_8_3_5_7 (kcons row_8_3_5_13 (kcons row_8_3_5_19 (knil _ _ _))))))

set_option maxRecDepth 32768 in
theorem row_8_3_7 : Row 5376 9 336 257 := by
  apply split (b := 4) (L := 11) (xs := [(257,1,1)]) (by decide) (by rfl)
  exact (denseBand (by decide) (certified split_8_3_7 (knil _ _ _)))

set_option maxRecDepth 32768 in
theorem row_8_3_11 : Row 8448 13 352 257 := by
  exact bound (b := 5) (xs := [(257,1,1)]) (by rfl)

set_option maxRecDepth 32768 in
theorem row_8_3_13 : Row 9984 15 2496 1799 := by
  exact bound (b := 6) (xs := [(7,1,2), (257,1,1)]) (by rfl)

set_option maxRecDepth 32768 in
theorem row_8_5_7 : Row 8960 9 1120 771 := by
  apply split (b := 5) (L := 10) (xs := [(3,1,3), (257,1,1)]) (by decide) (by rfl)
  exact (denseBand (by decide) (certified split_8_5_7 (kcons row_8_5_7_9 (knil _ _ _))))

set_option maxRecDepth 32768 in
theorem row_8_5_9 : Row 11520 11 384 257 := by
  apply split (b := 7) (L := 15) (xs := [(257,1,1)]) (by decide) (by rfl)
  exact (denseBand (by decide) (certified split_8_5_9 (kcons row_8_5_9_11 (kcons row_8_5_9_13 (knil _ _ _)))))

set_option maxRecDepth 32768 in
theorem row_8_5_11 : Row 14080 13 3520 2313 := by
  exact bound (b := 6) (xs := [(3,2,3), (257,1,1)]) (by rfl)

set_option maxRecDepth 32768 in
theorem row_8_3 : Row 768 5 384 257 := by
  apply split (b := 7) (L := 15) (xs := [(257,1,1)]) (by decide) (by rfl)
  exact (denseBand (by decide) (certified split_8_3 (kcons row_8_3_5 (kcons row_8_3_7 (kcons row_8_3_11 (kcons row_8_3_13 (knil _ _ _)))))))

set_option maxRecDepth 32768 in
theorem row_8_5 : Row 1280 7 1280 771 := by
  apply split (b := 8) (L := 13) (xs := [(3,1,3), (257,1,1)]) (by decide) (by rfl)
  exact (denseBand (by decide) (certified split_8_5 (kcons row_8_5_7 (kcons row_8_5_9 (kcons row_8_5_11 (knil _ _ _))))))

set_option maxRecDepth 32768 in
theorem row_8_7 : Row 1792 9 448 257 := by
  exact bound (b := 6) (xs := [(257,1,1)]) (by rfl)

set_option maxRecDepth 32768 in
theorem row_8_9 : Row 2304 11 2304 1285 := by
  exact bound (b := 8) (xs := [(5,1,2), (257,1,1)]) (by rfl)

set_option maxRecDepth 32768 in
theorem row_8_11 : Row 2816 13 1408 771 := by
  exact bound (b := 7) (xs := [(3,1,3), (257,1,1)]) (by rfl)

set_option maxRecDepth 32768 in
theorem row_8 : Row 256 3 512 257 := by
  apply split (b := 9) (L := 12) (xs := [(257,1,1)]) (by decide) (by rfl)
  exact (denseBand (by decide) (certified split_8 (kcons row_8_3 (kcons row_8_5 (kcons row_8_7 (kcons row_8_9 (kcons row_8_11 (knil _ _ _))))))))

set_option maxRecDepth 32768 in
theorem row_9_5_7_11 : Row 197120 13 6160 4617 := by
  exact bound (b := 4) (xs := [(3,5,5), (19,1,1)]) (by rfl)

set_option maxRecDepth 32768 in
theorem row_9_5_11_13 : Row 366080 15 45760 32319 := by
  exact bound (b := 6) (xs := [(3,5,5), (7,1,2), (19,1,1)]) (by rfl)

set_option maxRecDepth 32768 in
theorem row_9_5_7 : Row 17920 9 2240 1539 := by
  apply split (b := 6) (L := 13) (xs := [(3,4,4), (19,1,1)]) (by decide) (by rfl)
  exact (denseBand (by decide) (certified split_9_5_7 (kcons row_9_5_7_11 (knil _ _ _))))

set_option maxRecDepth 32768 in
theorem row_9_5_11 : Row 28160 13 7040 4617 := by
  apply split (b := 7) (L := 14) (xs := [(3,5,5), (19,1,1)]) (by decide) (by rfl)
  exact (denseBand (by decide) (certified split_9_5_11 (kcons row_9_5_11_13 (knil _ _ _))))

set_option maxRecDepth 32768 in
theorem row_9_5_13 : Row 33280 15 16640 10773 := by
  exact bound (b := 8) (xs := [(3,4,4), (7,1,2), (19,1,1)]) (by rfl)

set_option maxRecDepth 32768 in
theorem row_9_5 : Row 2560 7 2560 1539 := by
  apply split (b := 9) (L := 16) (xs := [(3,4,4), (19,1,1)]) (by decide) (by rfl)
  exact (denseBand (by decide) (certified split_9_5 (kcons row_9_5_7 (kcons row_9_5_11 (kcons row_9_5_13 (knil _ _ _))))))

set_option maxRecDepth 32768 in
theorem row_9_7 : Row 3584 9 896 513 := by
  apply split (b := 7) (L := 11) (xs := [(3,3,3), (19,1,1)]) (by decide) (by rfl)
  exact (denseBand (by decide) (certified split_9_7 (knil _ _ _)))

set_option maxRecDepth 32768 in
theorem row_9_11 : Row 5632 13 2816 1539 := by
  exact bound (b := 8) (xs := [(3,4,4), (19,1,1)]) (by rfl)

set_option maxRecDepth 32768 in
theorem row_9 : Row 512 3 1024 513 := by
  apply split (b := 10) (L := 13) (xs := [(3,3,3), (19,1,1)]) (by decide) (by rfl)
  exact (denseBand (by decide) (certified split_9 (kcons row_9_5 (kcons row_9_7 (kcons row_9_11 (knil _ _ _))))))

set_option maxRecDepth 32768 in
theorem row_10_3_7_11_13 : Row 3075072 15 1144 1025 := by
  apply split (b := 3) (L := 22) (xs := [(5,2,2), (41,1,1)]) (by decide) (by rfl)
  exact (denseBand (by decide) (certified split_10_3_7_11_13 (knil _ _ _)))

set_option maxRecDepth 32768 in
theorem row_10_3_7_13_19 : Row 5311488 21 5928 5125 := by
  exact bound (b := 3) (xs := [(5,3,3), (41,1,1)]) (by rfl)

set_option maxRecDepth 32768 in
theorem row_10_3_7_11 : Row 236544 13 1232 1025 := by
  apply split (b := 4) (L := 17) (xs := [(5,2,2), (41,1,1)]) (by decide) (by rfl)
  exact (denseBand (by decide) (certified split_10_3_7_11 (kcons row_10_3_7_11_13 (knil _ _ _))))

set_option maxRecDepth 32768 in
theorem row_10_3_7_13 : Row 279552 15 1248 1025 := by
  apply split (b := 5) (L := 22) (xs := [(5,2,2), (41,1,1)]) (by decide) (by rfl)
  exact (denseBand (by decide) (certified split_10_3_7_13 (kcons row_10_3_7_13_19 (knil _ _ _))))

set_option maxRecDepth 32768 in
theorem row_10_3_11_13 : Row 439296 15 9152 7175 := by
  apply split (b := 6) (L := 19) (xs := [(5,2,2), (7,1,2), (41,1,1)]) (by decide) (by rfl)
  exact (denseBand (by decide) (certified split_10_3_11_13 (knil _ _ _)))

set_option maxRecDepth 32768 in
theorem row_10_3_11_19 : Row 642048 21 6688 5125 := by
  exact bound (b := 5) (xs := [(5,3,3), (41,1,1)]) (by rfl)

set_option maxRecDepth 32768 in
theorem row_10_3_13_19 : Row 758784 21 47424 35875 := by
  exact bound (b := 6) (xs := [(5,3,3), (7,1,2), (41,1,1)]) (by rfl)

set_option maxRecDepth 32768 in
theorem row_10_7_9_11 : Row 709632 13 7392 5125 := by
  exact bound (b := 5) (xs := [(5,3,3), (41,1,1)]) (by rfl)

set_option maxRecDepth 32768 in
theorem row_10_3_7 : Row 21504 9 1344 1025 := by
  apply split (b := 6) (L := 19) (xs := [(5,2,2), (41,1,1)]) (by decide) (by rfl)
  exact (denseBand (by decide) (certified split_10_3_7 (kcons row_10_3_7_11 (kcons row_10_3_7_13 (knil _ _ _)))))

set_option maxRecDepth 32768 in
theorem row_10_3_11 : Row 33792 13 1408 1025 := by
  apply split (b := 7) (L := 20) (xs := [(5,2,2), (41,1,1)]) (by decide) (by rfl)
  exact (denseBand (by decide) (certified split_10_3_11 (kcons row_10_3_11_13 (kcons row_10_3_11_19 (knil _ _ _)))))

set_option maxRecDepth 32768 in
theorem row_10_3_13 : Row 39936 15 9984 7175 := by
  apply split (b := 8) (L := 20) (xs := [(5,2,2), (7,1,2), (41,1,1)]) (by decide) (by rfl)
  exact (denseBand (by decide) (certified split_10_3_13 (kcons row_10_3_13_19 (knil _ _ _))))

set_option maxRecDepth 32768 in
theorem row_10_3_19 : Row 58368 21 7296 5125 := by
  exact bound (b := 7) (xs := [(5,3,3), (41,1,1)]) (by rfl)

set_option maxRecDepth 32768 in
theorem row_10_7_9 : Row 64512 11 8064 5125 := by
  apply split (b := 7) (L := 12) (xs := [(5,3,3), (41,1,1)]) (by decide) (by rfl)
  exact (denseBand (by decide) (certified split_10_7_9 (kcons row_10_7_9_11 (knil _ _ _))))

set_option maxRecDepth 32768 in
theorem row_10_7_11 : Row 78848 13 4928 3075 := by
  exact bound (b := 6) (xs := [(3,1,3), (5,2,2), (41,1,1)]) (by rfl)

set_option maxRecDepth 32768 in
theorem row_10_9_11 : Row 101376 13 8448 5125 := by
  exact bound (b := 8) (xs := [(5,3,3), (41,1,1)]) (by rfl)

set_option maxRecDepth 32768 in
theorem row_10_9_13 : Row 119808 15 59904 35875 := by
  exact bound (b := 9) (xs := [(5,3,3), (7,1,2), (41,1,1)]) (by rfl)

set_option maxRecDepth 32768 in
theorem row_10_3 : Row 3072 5 1536 1025 := by
  apply split (b := 9) (L := 21) (xs := [(5,2,2), (41,1,1)]) (by decide) (by rfl)
  exact (denseBand (by decide) (certified split_10_3 (kcons row_10_3_7 (kcons row_10_3_11 (kcons row_10_3_13 (kcons row_10_3_19 (knil _ _ _)))))))

set_option maxRecDepth 32768 in
theorem row_10_7 : Row 7168 9 1792 1025 := by
  apply split (b := 8) (L := 12) (xs := [(5,2,2), (41,1,1)]) (by decide) (by rfl)
  exact (denseBand (by decide) (certified split_10_7 (kcons row_10_7_9 (kcons row_10_7_11 (knil _ _ _)))))

set_option maxRecDepth 32768 in
theorem row_10_9 : Row 9216 11 9216 5125 := by
  apply split (b := 10) (L := 14) (xs := [(5,3,3), (41,1,1)]) (by decide) (by rfl)
  exact (denseBand (by decide) (certified split_10_9 (kcons row_10_9_11 (kcons row_10_9_13 (knil _ _ _)))))

set_option maxRecDepth 32768 in
theorem row_10_11 : Row 11264 13 5632 3075 := by
  exact bound (b := 9) (xs := [(3,1,3), (5,2,2), (41,1,1)]) (by rfl)

set_option maxRecDepth 32768 in
theorem row_10_13 : Row 13312 15 13312 7175 := by
  exact bound (b := 10) (xs := [(5,2,2), (7,1,2), (41,1,1)]) (by rfl)

set_option maxRecDepth 32768 in
theorem row_10 : Row 1024 3 2048 1025 := by
  apply split (b := 11) (L := 14) (xs := [(5,2,2), (41,1,1)]) (by decide) (by rfl)
  exact (denseBand (by decide) (certified split_10 (kcons row_10_3 (kcons row_10_7 (kcons row_10_9 (kcons row_10_11 (kcons row_10_13 (knil _ _ _))))))))

set_option maxRecDepth 32768 in
theorem row_11_3_7_13_19 : Row 10622976 21 3952 3415 := by
  exact bound (b := 4) (xs := [(5,1,2), (683,1,1)]) (by rfl)

set_option maxRecDepth 32768 in
theorem row_11_3_7_13_25 : Row 13977600 27 800 683 := by
  exact bound (b := 5) (xs := [(683,1,1)]) (by rfl)

set_option maxRecDepth 32768 in
theorem row_11_5_7_9_13 : Row 8386560 15 832 683 := by
  apply split (b := 6) (L := 26) (xs := [(683,1,1)]) (by decide) (by rfl)
  exact (denseBand (by decide) (certified split_11_5_7_9_13 (knil _ _ _)))

set_option maxRecDepth 32768 in
theorem row_11_5_7_11_13 : Row 10250240 15 22880 18441 := by
  apply split (b := 5) (L := 17) (xs := [(3,3,3), (683,1,1)]) (by decide) (by rfl)
  exact (denseBand (by decide) (certified split_11_5_7_11_13 (knil _ _ _)))

set_option maxRecDepth 32768 in
theorem row_11_5_7_13_17 : Row 15841280 19 70720 55323 := by
  exact bound (b := 6) (xs := [(3,4,4), (683,1,1)]) (by rfl)

set_option maxRecDepth 32768 in
theorem row_11_3_7_13 : Row 559104 15 832 683 := by
  apply split (b := 6) (L := 26) (xs := [(683,1,1)]) (by decide) (by rfl)
  exact (denseBand (by decide) (certified split_11_3_7_13 (kcons row_11_3_7_13_19 (kcons row_11_3_7_13_25 (knil _ _ _)))))

set_option maxRecDepth 32768 in
theorem row_11_3_7_19 : Row 817152 21 4256 3415 := by
  exact bound (b := 5) (xs := [(5,1,2), (683,1,1)]) (by rfl)

set_option maxRecDepth 32768 in
theorem row_11_3_13_19 : Row 1517568 21 31616 23905 := by
  exact bound (b := 7) (xs := [(5,1,2), (7,1,2), (683,1,1)]) (by rfl)

set_option maxRecDepth 32768 in
theorem row_11_5_7_9 : Row 645120 11 896 683 := by
  apply split (b := 7) (L := 22) (xs := [(683,1,1)]) (by decide) (by rfl)
  exact (denseBand (by decide) (certified split_11_5_7_9 (kcons row_11_5_7_9_13 (knil _ _ _))))

set_option maxRecDepth 32768 in
theorem row_11_5_7_11 : Row 788480 13 24640 18441 := by
  apply split (b := 6) (L := 16) (xs := [(3,3,3), (683,1,1)]) (by decide) (by rfl)
  exact (denseBand (by decide) (certified split_11_5_7_11 (kcons row_11_5_7_11_13 (knil _ _ _))))

set_option maxRecDepth 32768 in
theorem row_11_5_7_13 : Row 931840 15 8320 6147 := by
  apply split (b := 7) (L := 19) (xs := [(3,2,3), (683,1,1)]) (by decide) (by rfl)
  exact (denseBand (by decide) (certified split_11_5_7_13 (kcons row_11_5_7_13_17 (knil _ _ _))))

set_option maxRecDepth 32768 in
theorem row_11_5_7_17 : Row 1218560 19 76160 55323 := by
  exact bound (b := 7) (xs := [(3,4,4), (683,1,1)]) (by rfl)

set_option maxRecDepth 32768 in
theorem row_11_5_9_13 : Row 1198080 15 6656 4781 := by
  apply split (b := 9) (L := 23) (xs := [(7,1,2), (683,1,1)]) (by decide) (by rfl)
  exact (denseBand (by decide) (certified split_11_5_9_13 (knil _ _ _)))

set_option maxRecDepth 32768 in
theorem row_11_5_11_13 : Row 1464320 15 183040 129087 := by
  apply split (b := 8) (L := 17) (xs := [(3,3,3), (7,1,2), (683,1,1)]) (by decide) (by rfl)
  exact (denseBand (by decide) (certified split_11_5_11_13 (knil _ _ _)))

set_option maxRecDepth 32768 in
theorem row_11_5_11_17 : Row 1914880 19 239360 165969 := by
  exact bound (b := 8) (xs := [(3,5,5), (683,1,1)]) (by rfl)

set_option maxRecDepth 32768 in
theorem row_11_5_13_17 : Row 2263040 19 565760 387261 := by
  exact bound (b := 9) (xs := [(3,4,4), (7,1,2), (683,1,1)]) (by rfl)

set_option maxRecDepth 32768 in
theorem row_11_7_9_11 : Row 1419264 13 4928 3415 := by
  exact bound (b := 6) (xs := [(5,1,2), (683,1,1)]) (by rfl)

set_option maxRecDepth 32768 in
theorem row_11_7_9_13 : Row 1677312 15 4992 3415 := by
  exact bound (b := 7) (xs := [(5,1,2), (683,1,1)]) (by rfl)

set_option maxRecDepth 32768 in
theorem row_11_9_11_13 : Row 2635776 15 36608 23905 := by
  exact bound (b := 8) (xs := [(5,1,2), (7,1,2), (683,1,1)]) (by rfl)

set_option maxRecDepth 32768 in
theorem row_11_3_7 : Row 43008 9 896 683 := by
  apply split (b := 7) (L := 22) (xs := [(683,1,1)]) (by decide) (by rfl)
  exact (denseBand (by decide) (certified split_11_3_7 (kcons row_11_3_7_13 (kcons row_11_3_7_19 (knil _ _ _)))))

set_option maxRecDepth 32768 in
theorem row_11_3_13 : Row 79872 15 6656 4781 := by
  apply split (b := 9) (L := 23) (xs := [(7,1,2), (683,1,1)]) (by decide) (by rfl)
  exact (denseBand (by decide) (certified split_11_3_13 (kcons row_11_3_13_19 (knil _ _ _))))

set_option maxRecDepth 32768 in
theorem row_11_3_19 : Row 116736 21 4864 3415 := by
  exact bound (b := 8) (xs := [(5,1,2), (683,1,1)]) (by rfl)

set_option maxRecDepth 32768 in
theorem row_11_5_7 : Row 71680 9 8960 6147 := by
  apply split (b := 8) (L := 18) (xs := [(3,2,3), (683,1,1)]) (by decide) (by rfl)
  exact (denseBand (by decide) (certified split_11_5_7 (kcons row_11_5_7_9 (kcons row_11_5_7_11 (kcons row_11_5_7_13 (kcons row_11_5_7_17 (knil _ _ _)))))))

set_option maxRecDepth 32768 in
theorem row_11_5_9 : Row 92160 11 1024 683 := by
  apply split (b := 10) (L := 22) (xs := [(683,1,1)]) (by decide) (by rfl)
  exact (denseBand (by decide) (certified split_11_5_9 (kcons row_11_5_9_13 (knil _ _ _))))

set_option maxRecDepth 32768 in
theorem row_11_5_11 : Row 112640 13 28160 18441 := by
  apply split (b := 9) (L := 18) (xs := [(3,3,3), (683,1,1)]) (by decide) (by rfl)
  exact (denseBand (by decide) (certified split_11_5_11 (kcons row_11_5_11_13 (kcons row_11_5_11_17 (knil _ _ _)))))

set_option maxRecDepth 32768 in
theorem row_11_5_13 : Row 133120 15 66560 43029 := by
  apply split (b := 10) (L := 19) (xs := [(3,2,3), (7,1,2), (683,1,1)]) (by decide) (by rfl)
  exact (denseBand (by decide) (certified split_11_5_13 (kcons row_11_5_13_17 (knil _ _ _))))

set_option maxRecDepth 32768 in
theorem row_11_5_17 : Row 174080 19 87040 55323 := by
  exact bound (b := 10) (xs := [(3,4,4), (683,1,1)]) (by rfl)

set_option maxRecDepth 32768 in
theorem row_11_7_9 : Row 129024 11 5376 3415 := by
  apply split (b := 8) (L := 15) (xs := [(5,1,2), (683,1,1)]) (by decide) (by rfl)
  exact (denseBand (by decide) (certified split_11_7_9 (kcons row_11_7_9_11 (kcons row_11_7_9_13 (knil _ _ _)))))

set_option maxRecDepth 32768 in
theorem row_11_7_11 : Row 157696 13 9856 6147 := by
  exact bound (b := 7) (xs := [(3,2,3), (683,1,1)]) (by rfl)

set_option maxRecDepth 32768 in
theorem row_11_9_11 : Row 202752 13 5632 3415 := by
  apply split (b := 9) (L := 15) (xs := [(5,1,2), (683,1,1)]) (by decide) (by rfl)
  exact (denseBand (by decide) (certified split_11_9_11 (kcons row_11_9_11_13 (knil _ _ _))))

set_option maxRecDepth 32768 in
theorem row_11_9_13 : Row 239616 15 39936 23905 := by
  exact bound (b := 10) (xs := [(5,1,2), (7,1,2), (683,1,1)]) (by rfl)

set_option maxRecDepth 32768 in
theorem row_11_11_13 : Row 292864 15 73216 43029 := by
  exact bound (b := 9) (xs := [(3,2,3), (7,1,2), (683,1,1)]) (by rfl)

set_option maxRecDepth 32768 in
theorem row_11_3 : Row 6144 5 1024 683 := by
  apply split (b := 10) (L := 22) (xs := [(683,1,1)]) (by decide) (by rfl)
  exact (denseBand (by decide) (certified split_11_3 (kcons row_11_3_7 (kcons row_11_3_13 (kcons row_11_3_19 (knil _ _ _))))))

set_option maxRecDepth 32768 in
theorem row_11_5 : Row 10240 7 10240 6147 := by
  apply split (b := 11) (L := 19) (xs := [(3,2,3), (683,1,1)]) (by decide) (by rfl)
  exact (denseBand (by decide) (certified split_11_5 (kcons row_11_5_7 (kcons row_11_5_9 (kcons row_11_5_11 (kcons row_11_5_13 (kcons row_11_5_17 (knil _ _ _))))))))

set_option maxRecDepth 32768 in
theorem row_11_7 : Row 14336 9 3584 2049 := by
  apply split (b := 9) (L := 13) (xs := [(3,1,3), (683,1,1)]) (by decide) (by rfl)
  exact (denseBand (by decide) (certified split_11_7 (kcons row_11_7_9 (kcons row_11_7_11 (knil _ _ _)))))

set_option maxRecDepth 32768 in
theorem row_11_9 : Row 18432 11 6144 3415 := by
  apply split (b := 11) (L := 16) (xs := [(5,1,2), (683,1,1)]) (by decide) (by rfl)
  exact (denseBand (by decide) (certified split_11_9 (kcons row_11_9_11 (kcons row_11_9_13 (knil _ _ _)))))

set_option maxRecDepth 32768 in
theorem row_11_11 : Row 22528 13 11264 6147 := by
  apply split (b := 10) (L := 14) (xs := [(3,2,3), (683,1,1)]) (by decide) (by rfl)
  exact (denseBand (by decide) (certified split_11_11 (kcons row_11_11_13 (knil _ _ _))))

set_option maxRecDepth 32768 in
theorem row_11_13 : Row 26624 15 26624 14343 := by
  exact bound (b := 11) (xs := [(3,1,3), (7,1,2), (683,1,1)]) (by rfl)

set_option maxRecDepth 32768 in
theorem row_11 : Row 2048 3 4096 2049 := by
  apply split (b := 12) (L := 15) (xs := [(3,1,3), (683,1,1)]) (by decide) (by rfl)
  exact (denseBand (by decide) (certified split_11 (kcons row_11_3 (kcons row_11_5 (kcons row_11_7 (kcons row_11_9 (kcons row_11_11 (kcons row_11_13 (knil _ _ _)))))))))

set_option maxRecDepth 32768 in
theorem row_12_3_5_7_13_109_241_577_4861 : Row 411943423657758720 4863 1222891492 1222830961 := by
  apply split (b := 2) (L := 14642) (xs := [(11,4,5), (17,4,4)]) (by decide) (by rfl)
  exact (satBand (ps := [11, 17]) (by rfl) (certified split_12_3_5_7_13_109_241_577_4861 (knil _ _ _)))

set_option maxRecDepth 32768 in
theorem row_12_3_5_7_13_121_241_577_1153 : Row 108467625426800640 1155 299780 299693 := by
  apply split (b := 2) (L := 3722) (xs := [(17,3,3), (61,1,3)]) (by decide) (by rfl)
  exact (satBand (ps := [17, 61]) (by rfl) (certified split_12_3_5_7_13_121_241_577_1153 (knil _ _ _)))

set_option maxRecDepth 32768 in
theorem row_12_3_5_7_13_73_961_2293 : Row 899379329372160 2295 207562360 207525341 := by
  apply split (b := 3) (L := 4914) (xs := [(17,1,4), (37,3,3), (241,1,2)]) (by decide) (by rfl)
  exact (satBand (ps := [17, 37, 241]) (by rfl) (certified split_12_3_5_7_13_73_961_2293 (knil _ _ _)))

set_option maxRecDepth 32768 in
theorem row_12_3_5_7_13_109_241_541 : Row 79457227100160 543 6132776 6131917 := by
  apply split (b := 3) (L := 4914) (xs := [(11,3,4), (17,1,4), (271,1,2)]) (by decide) (by rfl)
  exact (satBand (ps := [11, 17, 271]) (by rfl) (certified split_12_3_5_7_13_109_241_541 (knil _ _ _)))

set_option maxRecDepth 32768 in
theorem row_12_3_5_7_13_109_241_571 : Row 83863357992960 573 248956 248897 := by
  apply split (b := 2) (L := 4914) (xs := [(11,4,4), (17,1,4)]) (by decide) (by rfl)
  exact (satBand (ps := [11, 17]) (by rfl) (certified split_12_3_5_7_13_109_241_571 (knil _ _ _)))

set_option maxRecDepth 32768 in
theorem row_12_3_5_7_13_109_241_577 : Row 84744584171520 579 6540872 6539203 := by
  apply split (b := 3) (L := 5717) (xs := [(11,3,4), (17,3,4)]) (by decide) (by rfl)
  apply narrow (low := 3919) (by decide)
  exact (join (join (join (join (denseBand (by decide) (certified split_12_3_5_7_13_109_241_577_from_3919 (knil _ _ _))) (join (denseBand (by decide) (certified split_12_3_5_7_13_109_241_577_from_3983 (knil _ _ _))) (denseBand (by decide) (certified split_12_3_5_7_13_109_241_577_from_4047 (knil _ _ _))))) (join (join (denseBand (by decide) (certified split_12_3_5_7_13_109_241_577_from_4111 (knil _ _ _))) (denseBand (by decide) (certified split_12_3_5_7_13_109_241_577_from_4175 (knil _ _ _)))) (join (denseBand (by decide) (certified split_12_3_5_7_13_109_241_577_from_4239 (knil _ _ _))) (denseBand (by decide) (certified split_12_3_5_7_13_109_241_577_from_4303 (knil _ _ _)))))) (join (join (denseBand (by decide) (certified split_12_3_5_7_13_109_241_577_from_4367 (knil _ _ _))) (join (denseBand (by decide) (certified split_12_3_5_7_13_109_241_577_from_4431 (knil _ _ _))) (denseBand (by decide) (certified split_12_3_5_7_13_109_241_577_from_4495 (knil _ _ _))))) (join (join (denseBand (by decide) (certified split_12_3_5_7_13_109_241_577_from_4559 (knil _ _ _))) (denseBand (by decide) (certified split_12_3_5_7_13_109_241_577_from_4623 (knil _ _ _)))) (join (denseBand (by decide) (certified split_12_3_5_7_13_109_241_577_from_4687 (knil _ _ _))) (denseBand (by decide) (certified split_12_3_5_7_13_109_241_577_from_4751 (knil _ _ _))))))) (join (join (join (denseBand (by decide) (certified split_12_3_5_7_13_109_241_577_from_4815 (kcons row_12_3_5_7_13_109_241_577_4861 (knil _ _ _)))) (join (denseBand (by decide) (certified split_12_3_5_7_13_109_241_577_from_4879 (knil _ _ _))) (denseBand (by decide) (certified split_12_3_5_7_13_109_241_577_from_4943 (knil _ _ _))))) (join (join (denseBand (by decide) (certified split_12_3_5_7_13_109_241_577_from_5007 (knil _ _ _))) (denseBand (by decide) (certified split_12_3_5_7_13_109_241_577_from_5071 (knil _ _ _)))) (join (denseBand (by decide) (certified split_12_3_5_7_13_109_241_577_from_5135 (knil _ _ _))) (denseBand (by decide) (certified split_12_3_5_7_13_109_241_577_from_5199 (knil _ _ _)))))) (join (join (join (denseBand (by decide) (certified split_12_3_5_7_13_109_241_577_from_5263 (knil _ _ _))) (denseBand (by decide) (certified split_12_3_5_7_13_109_241_577_from_5327 (knil _ _ _)))) (join (denseBand (by decide) (certified split_12_3_5_7_13_109_241_577_from_5391 (knil _ _ _))) (denseBand (by decide) (certified split_12_3_5_7_13_109_241_577_from_5455 (knil _ _ _))))) (join (join (denseBand (by decide) (certified split_12_3_5_7_13_109_241_577_from_5519 (knil _ _ _))) (denseBand (by decide) (certified split_12_3_5_7_13_109_241_577_from_5583 (knil _ _ _)))) (join (denseBand (by decide) (certified split_12_3_5_7_13_109_241_577_from_5647 (knil _ _ _))) (denseBand (by decide) (certified split_12_3_5_7_13_109_241_577_from_5711 (knil _ _ _))))))))

set_option maxRecDepth 32768 in
theorem row_12_3_5_7_13_109_241_613 : Row 90031941242880 615 6948968 6946489 := by
  apply split (b := 3) (L := 1332) (xs := [(11,3,4), (17,1,3), (307,1,2)]) (by decide) (by rfl)
  exact (satBand (ps := [11, 17, 307]) (by rfl) (certified split_12_3_5_7_13_109_241_613 (knil _ _ _)))

set_option maxRecDepth 32768 in
theorem row_12_3_5_7_13_109_241_661 : Row 97081750671360 663 7493096 7489537 := by
  apply split (b := 3) (L := 1332) (xs := [(11,3,4), (17,1,3), (331,1,2)]) (by decide) (by rfl)
  exact (satBand (ps := [11, 17, 331]) (by rfl) (certified split_12_3_5_7_13_109_241_661 (knil _ _ _)))

set_option maxRecDepth 32768 in
theorem row_12_3_5_7_13_109_241_673 : Row 98844203028480 675 7629128 7625299 := by
  apply split (b := 3) (L := 1332) (xs := [(11,3,4), (17,1,3), (337,1,2)]) (by decide) (by rfl)
  exact (satBand (ps := [11, 17, 337]) (by rfl) (certified split_12_3_5_7_13_109_241_673 (knil _ _ _)))

set_option maxRecDepth 32768 in
theorem row_12_3_5_7_13_109_241_733 : Row 107656464814080 735 8309288 8304109 := by
  apply split (b := 3) (L := 1332) (xs := [(11,3,4), (17,1,3), (367,1,2)]) (by decide) (by rfl)
  exact (satBand (ps := [11, 17, 367]) (by rfl) (certified split_12_3_5_7_13_109_241_733 (knil _ _ _)))

set_option maxRecDepth 32768 in
theorem row_12_3_5_7_13_109_241_757 : Row 111181369528320 759 8581352 8575633 := by
  apply split (b := 3) (L := 1332) (xs := [(11,3,4), (17,1,3), (379,1,2)]) (by decide) (by rfl)
  exact (satBand (ps := [11, 17, 379]) (by rfl) (certified split_12_3_5_7_13_109_241_757 (knil _ _ _)))

set_option maxRecDepth 32768 in
theorem row_12_3_5_7_13_109_241_841 : Row 123518536028160 843 9533576 9525967 := by
  apply split (b := 3) (L := 1332) (xs := [(11,3,4), (17,1,3), (421,1,2)]) (by decide) (by rfl)
  exact (satBand (ps := [11, 17, 421]) (by rfl) (certified split_12_3_5_7_13_109_241_841 (knil _ _ _)))

set_option maxRecDepth 32768 in
theorem row_12_3_5_7_13_109_241_877 : Row 128805893099520 879 9941672 9933253 := by
  apply split (b := 3) (L := 1332) (xs := [(11,3,4), (17,1,3), (439,1,2)]) (by decide) (by rfl)
  exact (satBand (ps := [11, 17, 439]) (by rfl) (certified split_12_3_5_7_13_109_241_877 (knil _ _ _)))

set_option maxRecDepth 32768 in
theorem row_12_3_5_7_13_109_241_883 : Row 129687119278080 885 384988 384659 := by
  apply split (b := 2) (L := 1332) (xs := [(11,3,4), (17,2,3)]) (by decide) (by rfl)
  exact (satBand (ps := [11, 17]) (by rfl) (certified split_12_3_5_7_13_109_241_883 (knil _ _ _)))

set_option maxRecDepth 32768 in
theorem row_12_3_5_7_13_109_241_961 : Row 141143059599360 963 837992 837199 := by
  apply split (b := 3) (L := 1370) (xs := [(11,3,4), (17,1,3), (37,1,3)]) (by decide) (by rfl)
  exact (satBand (ps := [11, 17, 37]) (by rfl) (certified split_12_3_5_7_13_109_241_961 (knil _ _ _)))

set_option maxRecDepth 32768 in
theorem row_12_3_5_7_13_109_241_997 : Row 146430416670720 999 11301992 11290873 := by
  exact bound (b := 3) (xs := [(11,3,3), (17,1,3), (499,1,2)]) (by rfl)

set_option maxRecDepth 32768 in
theorem row_12_3_5_7_13_109_241_1033 : Row 151717773742080 1035 11710088 11698159 := by
  exact bound (b := 3) (xs := [(11,4,4), (17,1,3), (47,1,2)]) (by rfl)

set_option maxRecDepth 32768 in
theorem row_12_3_5_7_13_109_241_1093 : Row 160530035527680 1095 12390248 12376969 := by
  exact bound (b := 3) (xs := [(11,3,3), (17,1,3), (547,1,2)]) (by rfl)

set_option maxRecDepth 32768 in
theorem row_12_3_5_7_13_109_241_1117 : Row 164054940241920 1119 974024 972961 := by
  apply split (b := 3) (L := 1332) (xs := [(11,3,4), (17,1,3), (43,1,2)]) (by decide) (by rfl)
  exact (satBand (ps := [11, 17, 43]) (by rfl) (certified split_12_3_5_7_13_109_241_1117 (knil _ _ _)))

set_option maxRecDepth 32768 in
theorem row_12_3_5_7_13_109_241_1153 : Row 169342297313280 1155 13070408 13055779 := by
  exact bound (b := 3) (xs := [(11,3,3), (17,1,3), (577,1,2)]) (by rfl)

set_option maxRecDepth 32768 in
theorem row_12_3_5_7_13_109_241_1201 : Row 176392106741760 1203 13614536 13598827 := by
  exact bound (b := 3) (xs := [(11,3,3), (17,1,3), (601,1,2)]) (by rfl)

set_option maxRecDepth 32768 in
theorem row_12_3_5_7_13_109_241_1213 : Row 178154559098880 1215 13750568 13734589 := by
  exact bound (b := 3) (xs := [(11,3,3), (17,1,3), (607,1,2)]) (by rfl)

set_option maxRecDepth 32768 in
theorem row_12_3_5_7_13_109_241_1237 : Row 181679463813120 1239 14022632 14006113 := by
  exact bound (b := 3) (xs := [(11,3,3), (17,1,3), (619,1,2)]) (by rfl)

set_option maxRecDepth 32768 in
theorem row_12_3_5_7_13_109_241_1297 : Row 190491725598720 1299 14702792 14684923 := by
  exact bound (b := 3) (xs := [(11,4,4), (17,1,3), (59,1,2)]) (by rfl)

set_option maxRecDepth 32768 in
theorem row_12_3_5_7_13_109_241_1321 : Row 194016630312960 1323 14974856 14956447 := by
  exact bound (b := 3) (xs := [(11,3,3), (17,1,3), (661,1,2)]) (by rfl)

set_option maxRecDepth 32768 in
theorem row_12_3_5_7_13_121_241_361 : Row 58857554595840 363 187720 187697 := by
  apply split (b := 3) (L := 4914) (xs := [(17,1,4), (61,1,3), (181,1,2)]) (by decide) (by rfl)
  exact (satBand (ps := [17, 61, 181]) (by rfl) (certified split_12_3_5_7_13_121_241_361 (knil _ _ _)))

set_option maxRecDepth 32768 in
theorem row_12_3_5_7_13_121_241_397 : Row 64727006023680 399 206440 206363 := by
  apply split (b := 3) (L := 3722) (xs := [(17,1,3), (61,1,3), (199,1,2)]) (by decide) (by rfl)
  exact (satBand (ps := [17, 61, 199]) (by rfl) (certified split_12_3_5_7_13_121_241_397 (knil _ _ _)))

set_option maxRecDepth 32768 in
theorem row_12_3_5_7_13_121_241_409 : Row 66683489832960 411 42536 42517 := by
  apply split (b := 3) (L := 3722) (xs := [(17,1,3), (41,1,3), (61,1,3)]) (by decide) (by rfl)
  exact (satBand (ps := [17, 41, 61]) (by rfl) (certified split_12_3_5_7_13_121_241_409 (knil _ _ _)))

set_option maxRecDepth 32768 in
theorem row_12_3_5_7_13_121_241_421 : Row 68639973642240 423 218920 218807 := by
  exact bound (b := 3) (xs := [(17,1,3), (61,1,2), (211,1,2)]) (by rfl)

set_option maxRecDepth 32768 in
theorem row_12_3_5_7_13_121_241_457 : Row 74509425070080 459 237640 237473 := by
  exact bound (b := 3) (xs := [(17,1,3), (61,1,2), (229,1,2)]) (by rfl)

set_option maxRecDepth 32768 in
theorem row_12_3_5_7_13_121_241_529 : Row 86248327925760 531 55016 54961 := by
  exact bound (b := 3) (xs := [(17,1,3), (53,1,2), (61,1,2)]) (by rfl)

set_option maxRecDepth 32768 in
theorem row_12_3_5_7_13_121_241_541 : Row 88204811735040 543 281320 281027 := by
  exact bound (b := 3) (xs := [(17,1,3), (61,1,2), (271,1,2)]) (by rfl)

set_option maxRecDepth 32768 in
theorem row_12_3_5_7_13_121_241_577 : Row 94074263162880 579 300040 299693 := by
  apply split (b := 3) (L := 1460) (xs := [(17,3,3), (61,1,2)]) (by decide) (by rfl)
  apply narrow (low := 865) (by decide)
  exact (join (join (join (denseBand (by decide) (certified split_12_3_5_7_13_121_241_577_from_865 (knil _ _ _))) (denseBand (by decide) (certified split_12_3_5_7_13_121_241_577_from_929 (knil _ _ _)))) (join (denseBand (by decide) (certified split_12_3_5_7_13_121_241_577_from_993 (knil _ _ _))) (join (denseBand (by decide) (certified split_12_3_5_7_13_121_241_577_from_1057 (knil _ _ _))) (denseBand (by decide) (certified split_12_3_5_7_13_121_241_577_from_1121 (kcons row_12_3_5_7_13_121_241_577_1153 (knil _ _ _))))))) (join (join (denseBand (by decide) (certified split_12_3_5_7_13_121_241_577_from_1185 (knil _ _ _))) (denseBand (by decide) (certified split_12_3_5_7_13_121_241_577_from_1249 (knil _ _ _)))) (join (denseBand (by decide) (certified split_12_3_5_7_13_121_241_577_from_1313 (knil _ _ _))) (join (denseBand (by decide) (certified split_12_3_5_7_13_121_241_577_from_1377 (knil _ _ _))) (denseBand (by decide) (certified split_12_3_5_7_13_121_241_577_from_1441 (knil _ _ _)))))))

set_option maxRecDepth 32768 in
theorem row_12_3_5_7_13_121_241_613 : Row 99943714590720 615 318760 318359 := by
  exact bound (b := 3) (xs := [(17,1,3), (61,1,2), (307,1,2)]) (by rfl)

set_option maxRecDepth 32768 in
theorem row_12_3_5_7_13_121_241_661 : Row 107769649827840 663 343720 343247 := by
  exact bound (b := 3) (xs := [(17,1,3), (61,1,2), (331,1,2)]) (by rfl)

set_option maxRecDepth 32768 in
theorem row_12_3_5_7_13_121_241_673 : Row 109726133637120 675 349960 349469 := by
  exact bound (b := 3) (xs := [(17,1,3), (61,1,2), (337,1,2)]) (by rfl)

set_option maxRecDepth 32768 in
theorem row_12_3_5_7_13_121_241_709 : Row 115595585064960 711 73736 73627 := by
  exact bound (b := 3) (xs := [(17,1,3), (61,1,2), (71,1,2)]) (by rfl)

set_option maxRecDepth 32768 in
theorem row_12_3_5_7_13_121_241_733 : Row 119508552683520 735 381160 380579 := by
  exact bound (b := 3) (xs := [(17,1,3), (61,1,2), (367,1,2)]) (by rfl)

set_option maxRecDepth 32768 in
theorem row_12_3_5_7_13_121_241_757 : Row 123421520302080 759 393640 393023 := by
  exact bound (b := 3) (xs := [(17,1,3), (61,1,2), (379,1,2)]) (by rfl)

set_option maxRecDepth 32768 in
theorem row_12_3_5_7_13_121_289_373 : Row 72926378004480 375 426712 426329 := by
  apply split (b := 3) (L := 842) (xs := [(29,1,3), (61,1,2), (241,1,2)]) (by decide) (by rfl)
  exact (satBand (ps := [29, 61, 241]) (by rfl) (certified split_12_3_5_7_13_121_289_373 (knil _ _ _)))

set_option maxRecDepth 32768 in
theorem row_12_3_5_7_13_157_241_289 : Row 61137424158720 291 277576 277211 := by
  apply split (b := 3) (L := 842) (xs := [(11,2,3), (29,1,3), (79,1,2)]) (by decide) (by rfl)
  exact (satBand (ps := [11, 29, 79]) (by rfl) (certified split_12_3_5_7_13_157_241_289 (knil _ _ _)))

set_option maxRecDepth 32768 in
theorem row_12_3_5_7_13_193_241_289 : Row 75156196577280 291 341224 340373 := by
  exact bound (b := 3) (xs := [(11,2,3), (29,1,2), (97,1,2)]) (by rfl)

set_option maxRecDepth 32768 in
theorem row_12_3_5_7_13_241_277_289 : Row 107866665553920 291 489736 487751 := by
  exact bound (b := 3) (xs := [(11,2,3), (29,1,2), (139,1,2)]) (by rfl)

set_option maxRecDepth 32768 in
theorem row_12_3_5_7_13_241_289_313 : Row 121885437972480 315 553384 550913 := by
  exact bound (b := 3) (xs := [(11,2,3), (29,1,2), (157,1,2)]) (by rfl)

set_option maxRecDepth 32768 in
theorem row_12_3_5_7_13_67_2269 : Row 849966673920 2271 15810392 15810323 := by
  apply split (b := 3) (L := 83522) (xs := [(17,2,5), (227,1,3), (241,1,3)]) (by decide) (by rfl)
  exact (satBand (ps := [17, 227, 241]) (by rfl) (certified split_12_3_5_7_13_67_2269 (knil _ _ _)))

set_option maxRecDepth 32768 in
theorem row_12_3_5_7_13_67_2341 : Row 876937850880 2343 81560440 81558979 := by
  apply split (b := 3) (L := 58082) (xs := [(17,2,4), (241,1,3), (1171,1,2)]) (by decide) (by rfl)
  exact (satBand (ps := [17, 241, 1171]) (by rfl) (certified split_12_3_5_7_13_67_2341 (knil _ _ _)))

set_option maxRecDepth 32768 in
theorem row_12_3_5_7_13_67_2389 : Row 894918635520 2391 16646552 16646111 := by
  apply split (b := 3) (L := 58082) (xs := [(17,2,4), (239,1,3), (241,1,3)]) (by decide) (by rfl)
  exact (satBand (ps := [17, 239, 241]) (by rfl) (certified split_12_3_5_7_13_67_2389 (knil _ _ _)))

set_option maxRecDepth 32768 in
theorem row_12_3_5_7_13_67_2473 : Row 926385008640 2475 86159320 86155813 := by
  apply split (b := 3) (L := 4914) (xs := [(17,2,4), (241,1,2), (1237,1,2)]) (by decide) (by rfl)
  exact (satBand (ps := [17, 241, 1237]) (by rfl) (certified split_12_3_5_7_13_67_2473 (knil _ _ _)))

set_option maxRecDepth 32768 in
theorem row_12_3_5_7_13_67_2521 : Row 944365793280 2523 6756280 6755953 := by
  apply split (b := 3) (L := 9410) (xs := [(17,2,4), (97,1,3), (241,1,2)]) (by decide) (by rfl)
  exact (satBand (ps := [17, 97, 241]) (by rfl) (certified split_12_3_5_7_13_67_2521 (knil _ _ _)))

set_option maxRecDepth 32768 in
theorem row_12_3_5_7_13_67_2557 : Row 957851381760 2559 89085880 89081071 := by
  apply split (b := 3) (L := 4914) (xs := [(17,2,4), (241,1,2), (1279,1,2)]) (by decide) (by rfl)
  exact (satBand (ps := [17, 241, 1279]) (by rfl) (certified split_12_3_5_7_13_67_2557 (knil _ _ _)))

set_option maxRecDepth 32768 in
theorem row_12_3_5_7_13_67_2593 : Row 971336970240 2595 90340120 90334753 := by
  apply split (b := 3) (L := 4914) (xs := [(17,2,4), (241,1,2), (1297,1,2)]) (by decide) (by rfl)
  exact (satBand (ps := [17, 241, 1297]) (by rfl) (certified split_12_3_5_7_13_67_2593 (knil _ _ _)))

set_option maxRecDepth 32768 in
theorem row_12_3_5_7_13_67_2677 : Row 1002803343360 2679 7174360 7173847 := by
  apply split (b := 3) (L := 10610) (xs := [(17,2,4), (103,1,3), (241,1,2)]) (by decide) (by rfl)
  exact (satBand (ps := [17, 103, 241]) (by rfl) (certified split_12_3_5_7_13_67_2677 (knil _ _ _)))

set_option maxRecDepth 32768 in
theorem row_12_3_5_7_13_67_2689 : Row 1007298539520 2691 18736952 18735581 := by
  apply split (b := 3) (L := 4914) (xs := [(17,2,4), (241,1,2), (269,1,2)]) (by decide) (by rfl)
  exact (satBand (ps := [17, 241, 269]) (by rfl) (certified split_12_3_5_7_13_67_2689 (knil _ _ _)))

set_option maxRecDepth 32768 in
theorem row_12_3_5_7_13_67_2797 : Row 1047755304960 2799 97447480 97438951 := by
  apply split (b := 3) (L := 4914) (xs := [(17,2,4), (241,1,2), (1399,1,2)]) (by decide) (by rfl)
  exact (satBand (ps := [17, 241, 1399]) (by rfl) (certified split_12_3_5_7_13_67_2797 (knil _ _ _)))

set_option maxRecDepth 32768 in
theorem row_12_3_5_7_13_67_2809 : Row 1052250501120 2811 19573112 19571369 := by
  apply split (b := 3) (L := 4914) (xs := [(17,2,4), (241,1,2), (281,1,2)]) (by decide) (by rfl)
  exact (satBand (ps := [17, 241, 281]) (by rfl) (certified split_12_3_5_7_13_67_2809 (knil _ _ _)))

set_option maxRecDepth 32768 in
theorem row_12_3_5_7_13_67_2833 : Row 1061240893440 2835 7592440 7591741 := by
  apply split (b := 3) (L := 11882) (xs := [(17,2,4), (109,1,3), (241,1,2)]) (by decide) (by rfl)
  exact (satBand (ps := [17, 109, 241]) (by rfl) (certified split_12_3_5_7_13_67_2833 (knil _ _ _)))

set_option maxRecDepth 32768 in
theorem row_12_3_5_7_13_67_2857 : Row 1070231285760 2859 99537880 99528421 := by
  apply split (b := 3) (L := 4914) (xs := [(17,2,4), (241,1,2), (1429,1,2)]) (by decide) (by rfl)
  exact (satBand (ps := [17, 241, 1429]) (by rfl) (certified split_12_3_5_7_13_67_2857 (knil _ _ _)))

set_option maxRecDepth 32768 in
theorem row_12_3_5_7_13_67_2917 : Row 1092707266560 2919 101628280 101617891 := by
  apply split (b := 3) (L := 4914) (xs := [(17,2,4), (241,1,2), (1459,1,2)]) (by decide) (by rfl)
  exact (satBand (ps := [17, 241, 1459]) (by rfl) (certified split_12_3_5_7_13_67_2917 (knil _ _ _)))

set_option maxRecDepth 32768 in
theorem row_12_3_5_7_13_67_3061 : Row 1146649620480 3063 106645240 106632619 := by
  apply split (b := 3) (L := 4914) (xs := [(17,2,4), (241,1,2), (1531,1,2)]) (by decide) (by rfl)
  exact (satBand (ps := [17, 241, 1531]) (by rfl) (certified split_12_3_5_7_13_67_3061 (knil _ _ _)))

set_option maxRecDepth 32768 in
theorem row_12_3_5_7_13_67_3109 : Row 1164630405120 3111 21663512 21660839 := by
  apply split (b := 3) (L := 4914) (xs := [(17,2,4), (241,1,2), (311,1,2)]) (by decide) (by rfl)
  exact (satBand (ps := [17, 241, 311]) (by rfl) (certified split_12_3_5_7_13_67_3109 (knil _ _ _)))

set_option maxRecDepth 32768 in
theorem row_12_3_5_7_13_67_3169 : Row 1187106385920 3171 22081592 22078733 := by
  apply split (b := 3) (L := 4914) (xs := [(17,2,4), (241,1,2), (317,1,2)]) (by decide) (by rfl)
  exact (satBand (ps := [17, 241, 317]) (by rfl) (certified split_12_3_5_7_13_67_3169 (knil _ _ _)))

set_option maxRecDepth 32768 in
theorem row_12_3_5_7_13_67_3217 : Row 1205087170560 3219 112080280 112065241 := by
  apply split (b := 3) (L := 4914) (xs := [(17,2,4), (241,1,2), (1609,1,2)]) (by decide) (by rfl)
  exact (satBand (ps := [17, 241, 1609]) (by rfl) (certified split_12_3_5_7_13_67_3217 (knil _ _ _)))

set_option maxRecDepth 32768 in
theorem row_12_3_5_7_13_67_3229 : Row 1209582366720 3231 22499672 22496627 := by
  apply split (b := 3) (L := 6860) (xs := [(17,3,4), (19,1,4), (241,1,2)]) (by decide) (by rfl)
  exact (satBand (ps := [17, 19, 241]) (by rfl) (certified split_12_3_5_7_13_67_3229 (knil _ _ _)))

set_option maxRecDepth 32768 in
theorem row_12_3_5_7_13_67_3253 : Row 1218572759040 3255 113334520 113318923 := by
  apply split (b := 3) (L := 4914) (xs := [(17,2,4), (241,1,2), (1627,1,2)]) (by decide) (by rfl)
  exact (satBand (ps := [17, 241, 1627]) (by rfl) (certified split_12_3_5_7_13_67_3253 (knil _ _ _)))

set_option maxRecDepth 32768 in
theorem row_12_3_5_7_13_67_3301 : Row 1236553543680 3303 8846680 8845423 := by
  apply split (b := 3) (L := 4914) (xs := [(17,2,4), (127,1,2), (241,1,2)]) (by decide) (by rfl)
  exact (satBand (ps := [17, 127, 241]) (by rfl) (certified split_12_3_5_7_13_67_3301 (knil _ _ _)))

set_option maxRecDepth 32768 in
theorem row_12_3_5_7_13_67_3313 : Row 1241048739840 3315 115424920 115408393 := by
  apply split (b := 3) (L := 4914) (xs := [(17,2,4), (241,1,2), (1657,1,2)]) (by decide) (by rfl)
  exact (satBand (ps := [17, 241, 1657]) (by rfl) (certified split_12_3_5_7_13_67_3313 (knil _ _ _)))

set_option maxRecDepth 32768 in
theorem row_12_3_5_7_13_67_3361 : Row 1259029524480 3363 117097240 117079969 := by
  apply split (b := 3) (L := 4914) (xs := [(17,2,4), (41,2,3), (241,1,2)]) (by decide) (by rfl)
  exact (satBand (ps := [17, 41, 241]) (by rfl) (certified split_12_3_5_7_13_67_3361 (knil _ _ _)))

set_option maxRecDepth 32768 in
theorem row_12_3_5_7_13_67_3433 : Row 1286000701440 3435 119605720 119587333 := by
  apply split (b := 3) (L := 4914) (xs := [(17,3,4), (101,1,2), (241,1,2)]) (by decide) (by rfl)
  exact (satBand (ps := [17, 101, 241]) (by rfl) (certified split_12_3_5_7_13_67_3433 (knil _ _ _)))

set_option maxRecDepth 32768 in
theorem row_12_3_5_7_13_67_3469 : Row 1299486289920 3471 24171992 24168203 := by
  apply split (b := 3) (L := 4914) (xs := [(17,2,4), (241,1,2), (347,1,2)]) (by decide) (by rfl)
  exact (satBand (ps := [17, 241, 347]) (by rfl) (certified split_12_3_5_7_13_67_3469 (knil _ _ _)))

set_option maxRecDepth 32768 in
theorem row_12_3_5_7_13_67_3481 : Row 1303981486080 3483 121278040 121258909 := by
  apply split (b := 3) (L := 4914) (xs := [(17,2,4), (241,1,2), (1741,1,2)]) (by decide) (by rfl)
  exact (satBand (ps := [17, 241, 1741]) (by rfl) (certified split_12_3_5_7_13_67_3481 (knil _ _ _)))

set_option maxRecDepth 32768 in
theorem row_12_3_5_7_13_67_3517 : Row 1317467074560 3519 122532280 122512591 := by
  apply split (b := 3) (L := 4914) (xs := [(17,2,4), (241,1,2), (1759,1,2)]) (by decide) (by rfl)
  exact (satBand (ps := [17, 241, 1759]) (by rfl) (certified split_12_3_5_7_13_67_3517 (knil _ _ _)))

set_option maxRecDepth 32768 in
theorem row_12_3_5_7_13_67_3529 : Row 1321962270720 3531 24590072 24586097 := by
  apply split (b := 3) (L := 4914) (xs := [(17,2,4), (241,1,2), (353,1,2)]) (by decide) (by rfl)
  exact (satBand (ps := [17, 241, 353]) (by rfl) (certified split_12_3_5_7_13_67_3529 (knil _ _ _)))

set_option maxRecDepth 32768 in
theorem row_12_3_5_7_13_67_3613 : Row 1353428643840 3615 9682840 9681211 := by
  apply split (b := 3) (L := 4914) (xs := [(17,2,4), (139,1,2), (241,1,2)]) (by decide) (by rfl)
  exact (satBand (ps := [17, 139, 241]) (by rfl) (certified split_12_3_5_7_13_67_3613 (knil _ _ _)))

set_option maxRecDepth 32768 in
theorem row_12_3_5_7_13_67_3637 : Row 1362419036160 3639 126713080 126691531 := by
  apply split (b := 3) (L := 4914) (xs := [(17,3,4), (107,1,2), (241,1,2)]) (by decide) (by rfl)
  exact (satBand (ps := [17, 107, 241]) (by rfl) (certified split_12_3_5_7_13_67_3637 (knil _ _ _)))

set_option maxRecDepth 32768 in
theorem row_12_3_5_7_13_67_3697 : Row 1384895016960 3699 128803480 128781001 := by
  apply split (b := 3) (L := 4914) (xs := [(17,2,4), (43,2,3), (241,1,2)]) (by decide) (by rfl)
  exact (satBand (ps := [17, 43, 241]) (by rfl) (certified split_12_3_5_7_13_67_3697 (knil _ _ _)))

set_option maxRecDepth 32768 in
theorem row_12_3_5_7_13_67_3721 : Row 1393885409280 3723 129639640 129616789 := by
  apply split (b := 3) (L := 4914) (xs := [(17,2,4), (241,1,2), (1861,1,2)]) (by decide) (by rfl)
  exact (satBand (ps := [17, 241, 1861]) (by rfl) (certified split_12_3_5_7_13_67_3721 (knil _ _ _)))

set_option maxRecDepth 32768 in
theorem row_12_3_5_7_13_67_3733 : Row 1398380605440 3735 130057720 130034683 := by
  apply split (b := 3) (L := 4914) (xs := [(17,2,4), (241,1,2), (1867,1,2)]) (by decide) (by rfl)
  exact (satBand (ps := [17, 241, 1867]) (by rfl) (certified split_12_3_5_7_13_67_3733 (knil _ _ _)))

set_option maxRecDepth 32768 in
theorem row_12_3_5_7_13_67_3769 : Row 1411866193920 3771 2020184 2019821 := by
  apply split (b := 3) (L := 4914) (xs := [(17,2,4), (29,1,3), (241,1,2)]) (by decide) (by rfl)
  exact (satBand (ps := [17, 29, 241]) (by rfl) (certified split_12_3_5_7_13_67_3769 (knil _ _ _)))

set_option maxRecDepth 32768 in
theorem row_12_3_5_7_13_67_3889 : Row 1456818155520 3891 27098552 27093461 := by
  apply split (b := 3) (L := 4914) (xs := [(17,2,4), (241,1,2), (389,1,2)]) (by decide) (by rfl)
  exact (satBand (ps := [17, 241, 389]) (by rfl) (certified split_12_3_5_7_13_67_3889 (knil _ _ _)))

set_option maxRecDepth 32768 in
theorem row_12_3_5_7_13_67_4021 : Row 1506265313280 4023 140091640 140064139 := by
  apply split (b := 3) (L := 4914) (xs := [(17,2,4), (241,1,2), (2011,1,2)]) (by decide) (by rfl)
  exact (satBand (ps := [17, 241, 2011]) (by rfl) (certified split_12_3_5_7_13_67_4021 (knil _ _ _)))

set_option maxRecDepth 32768 in
theorem row_12_3_5_7_13_67_4057 : Row 1519750901760 4059 141345880 141317821 := by
  apply split (b := 3) (L := 4914) (xs := [(17,2,4), (241,1,2), (2029,1,2)]) (by decide) (by rfl)
  exact (satBand (ps := [17, 241, 2029]) (by rfl) (certified split_12_3_5_7_13_67_4057 (knil _ _ _)))

set_option maxRecDepth 32768 in
theorem row_12_3_5_7_13_67_4153 : Row 1555712471040 4155 2159560 2159119 := by
  apply split (b := 3) (L := 4914) (xs := [(17,2,4), (31,1,3), (241,1,2)]) (by decide) (by rfl)
  exact (satBand (ps := [17, 31, 241]) (by rfl) (certified split_12_3_5_7_13_67_4153 (knil _ _ _)))

set_option maxRecDepth 32768 in
theorem row_12_3_5_7_13_67_4177 : Row 1564702863360 4179 145526680 145496761 := by
  apply split (b := 3) (L := 4914) (xs := [(17,2,4), (241,1,2), (2089,1,2)]) (by decide) (by rfl)
  exact (satBand (ps := [17, 241, 2089]) (by rfl) (certified split_12_3_5_7_13_67_4177 (knil _ _ _)))

set_option maxRecDepth 32768 in
theorem row_12_3_5_7_13_67_4261 : Row 1596169236480 4263 148453240 148422019 := by
  apply split (b := 3) (L := 4914) (xs := [(17,2,4), (241,1,2), (2131,1,2)]) (by decide) (by rfl)
  exact (satBand (ps := [17, 241, 2131]) (by rfl) (certified split_12_3_5_7_13_67_4261 (knil _ _ _)))

set_option maxRecDepth 32768 in
theorem row_12_3_5_7_13_67_4273 : Row 1600664432640 4275 148871320 148839913 := by
  apply split (b := 3) (L := 4914) (xs := [(17,2,4), (241,1,2), (2137,1,2)]) (by decide) (by rfl)
  exact (satBand (ps := [17, 241, 2137]) (by rfl) (certified split_12_3_5_7_13_67_4273 (knil _ _ _)))

set_option maxRecDepth 32768 in
theorem row_12_3_5_7_13_67_4357 : Row 1632130805760 4359 151797880 151765171 := by
  apply split (b := 3) (L := 4914) (xs := [(17,2,4), (241,1,2), (2179,1,2)]) (by decide) (by rfl)
  exact (satBand (ps := [17, 241, 2179]) (by rfl) (certified split_12_3_5_7_13_67_4357 (knil _ _ _)))

set_option maxRecDepth 32768 in
theorem row_12_3_5_7_13_67_4441 : Row 1663597178880 4443 154724440 154690429 := by
  apply split (b := 3) (L := 4914) (xs := [(17,2,4), (241,1,2), (2221,1,2)]) (by decide) (by rfl)
  exact (satBand (ps := [17, 241, 2221]) (by rfl) (certified split_12_3_5_7_13_67_4441 (knil _ _ _)))

set_option maxRecDepth 32768 in
theorem row_12_3_5_7_13_67_4561 : Row 1708549140480 4563 158905240 158869369 := by
  exact bound (b := 3) (xs := [(17,2,3), (241,1,2), (2281,1,2)]) (by rfl)

set_option maxRecDepth 32768 in
theorem row_12_3_5_7_13_67_4621 : Row 1731025121280 4623 160995640 160958839 := by
  exact bound (b := 3) (xs := [(17,2,3), (241,1,2), (2311,1,2)]) (by rfl)

set_option maxRecDepth 32768 in
theorem row_12_3_5_7_13_67_4657 : Row 1744510709760 4659 162249880 162212521 := by
  apply split (b := 3) (L := 4914) (xs := [(17,3,4), (137,1,2), (241,1,2)]) (by decide) (by rfl)
  exact (satBand (ps := [17, 137, 241]) (by rfl) (certified split_12_3_5_7_13_67_4657 (knil _ _ _)))

set_option maxRecDepth 32768 in
theorem row_12_3_5_7_13_67_4789 : Row 1793957867520 4791 33369752 33361871 := by
  exact bound (b := 3) (xs := [(17,2,3), (241,1,2), (479,1,2)]) (by rfl)

set_option maxRecDepth 32768 in
theorem row_12_3_5_7_13_67_4861 : Row 1820929044480 4863 13027480 13024363 := by
  apply split (b := 3) (L := 4914) (xs := [(11,1,4), (17,3,4), (241,1,2)]) (by decide) (by rfl)
  exact (satBand (ps := [11, 17, 241]) (by rfl) (certified split_12_3_5_7_13_67_4861 (knil _ _ _)))

set_option maxRecDepth 32768 in
theorem row_12_3_5_7_13_67_4909 : Row 1838909829120 4911 34205912 34197659 := by
  exact bound (b := 3) (xs := [(17,2,3), (241,1,2), (491,1,2)]) (by rfl)

set_option maxRecDepth 32768 in
theorem row_12_3_5_7_13_73_613 : Row 250193448960 615 46538960 46537823 := by
  apply split (b := 4) (L := 58082) (xs := [(17,1,4), (37,1,4), (241,1,3), (307,1,2)]) (by decide) (by rfl)
  exact (satBand (ps := [17, 37, 241, 307]) (by rfl) (certified split_12_3_5_7_13_73_613 (knil _ _ _)))

set_option maxRecDepth 32768 in
theorem row_12_3_5_7_13_73_661 : Row 269784453120 663 50183120 50175959 := by
  apply split (b := 4) (L := 4914) (xs := [(17,1,4), (37,1,3), (241,1,2), (331,1,2)]) (by decide) (by rfl)
  exact (satBand (ps := [17, 37, 241, 331]) (by rfl) (certified split_12_3_5_7_13_73_661 (knil _ _ _)))

set_option maxRecDepth 32768 in
theorem row_12_3_5_7_13_73_673 : Row 274682204160 675 51094160 51085493 := by
  apply split (b := 4) (L := 4914) (xs := [(17,1,4), (37,1,3), (241,1,2), (337,1,2)]) (by decide) (by rfl)
  exact (satBand (ps := [17, 37, 241, 337]) (by rfl) (certified split_12_3_5_7_13_73_673 (knil _ _ _)))

set_option maxRecDepth 32768 in
theorem row_12_3_5_7_13_73_709 : Row 289375457280 711 10765456 10762819 := by
  apply split (b := 4) (L := 5042) (xs := [(17,1,4), (37,1,3), (71,1,3), (241,1,2)]) (by decide) (by rfl)
  exact (satBand (ps := [17, 37, 71, 241]) (by rfl) (certified split_12_3_5_7_13_73_709 (knil _ _ _)))

set_option maxRecDepth 32768 in
theorem row_12_3_5_7_13_73_733 : Row 299170959360 735 55649360 55633163 := by
  apply split (b := 4) (L := 1370) (xs := [(17,1,3), (37,1,3), (241,1,2), (367,1,2)]) (by decide) (by rfl)
  exact (satBand (ps := [17, 37, 241, 367]) (by rfl) (certified split_12_3_5_7_13_73_733 (knil _ _ _)))

set_option maxRecDepth 32768 in
theorem row_12_3_5_7_13_73_739 : Row 301619834880 741 5610488 5608793 := by
  apply split (b := 3) (L := 1370) (xs := [(17,1,3), (37,2,3), (241,1,2)]) (by decide) (by rfl)
  exact (satBand (ps := [17, 37, 241]) (by rfl) (certified split_12_3_5_7_13_73_739 (knil _ _ _)))

set_option maxRecDepth 32768 in
theorem row_12_3_5_7_13_73_757 : Row 308966461440 759 57471440 57452231 := by
  apply split (b := 4) (L := 1370) (xs := [(17,1,3), (37,1,3), (241,1,2), (379,1,2)]) (by decide) (by rfl)
  exact (satBand (ps := [17, 37, 241, 379]) (by rfl) (certified split_12_3_5_7_13_73_757 (knil _ _ _)))

set_option maxRecDepth 32768 in
theorem row_12_3_5_7_13_73_829 : Row 338352967680 831 12587536 12581887 := by
  apply split (b := 4) (L := 1370) (xs := [(17,1,3), (37,1,3), (83,1,2), (241,1,2)]) (by decide) (by rfl)
  exact (satBand (ps := [17, 37, 83, 241]) (by rfl) (certified split_12_3_5_7_13_73_829 (knil _ _ _)))

set_option maxRecDepth 32768 in
theorem row_12_3_5_7_13_73_841 : Row 343250718720 843 63848720 63818969 := by
  apply split (b := 4) (L := 1370) (xs := [(17,1,3), (37,1,3), (241,1,2), (421,1,2)]) (by decide) (by rfl)
  exact (satBand (ps := [17, 37, 241, 421]) (by rfl) (certified split_12_3_5_7_13_73_841 (knil _ _ _)))

set_option maxRecDepth 32768 in
theorem row_12_3_5_7_13_73_877 : Row 357943971840 879 66581840 66547571 := by
  apply split (b := 4) (L := 1370) (xs := [(17,1,3), (37,1,3), (241,1,2), (439,1,2)]) (by decide) (by rfl)
  exact (satBand (ps := [17, 37, 241, 439]) (by rfl) (certified split_12_3_5_7_13_73_877 (knil _ _ _)))

set_option maxRecDepth 32768 in
theorem row_12_3_5_7_13_73_883 : Row 360392847360 885 2578360 2577013 := by
  apply split (b := 3) (L := 1370) (xs := [(17,2,3), (37,1,3), (241,1,2)]) (by decide) (by rfl)
  exact (satBand (ps := [17, 37, 241]) (by rfl) (certified split_12_3_5_7_13_73_883 (knil _ _ _)))

set_option maxRecDepth 32768 in
theorem row_12_3_5_7_13_73_961 : Row 392228229120 963 5612240 5608793 := by
  apply split (b := 4) (L := 2674) (xs := [(17,1,3), (37,2,3), (241,1,2)]) (by decide) (by rfl)
  apply narrow (low := 1629) (by decide)
  exact (join (join (join (join (denseBand (by decide) (certified split_12_3_5_7_13_73_961_from_1629 (knil _ _ _))) (denseBand (by decide) (certified split_12_3_5_7_13_73_961_from_1693 (knil _ _ _)))) (join (denseBand (by decide) (certified split_12_3_5_7_13_73_961_from_1757 (knil _ _ _))) (denseBand (by decide) (certified split_12_3_5_7_13_73_961_from_1821 (knil _ _ _))))) (join (join (denseBand (by decide) (certified split_12_3_5_7_13_73_961_from_1885 (knil _ _ _))) (denseBand (by decide) (certified split_12_3_5_7_13_73_961_from_1949 (knil _ _ _)))) (join (denseBand (by decide) (certified split_12_3_5_7_13_73_961_from_2013 (knil _ _ _))) (denseBand (by decide) (certified split_12_3_5_7_13_73_961_from_2077 (knil _ _ _)))))) (join (join (join (denseBand (by decide) (certified split_12_3_5_7_13_73_961_from_2141 (knil _ _ _))) (denseBand (by decide) (certified split_12_3_5_7_13_73_961_from_2205 (knil _ _ _)))) (join (denseBand (by decide) (certified split_12_3_5_7_13_73_961_from_2269 (kcons row_12_3_5_7_13_73_961_2293 (knil _ _ _)))) (denseBand (by decide) (certified split_12_3_5_7_13_73_961_from_2333 (knil _ _ _))))) (join (join (denseBand (by decide) (certified split_12_3_5_7_13_73_961_from_2397 (knil _ _ _))) (denseBand (by decide) (certified split_12_3_5_7_13_73_961_from_2461 (knil _ _ _)))) (join (denseBand (by decide) (certified split_12_3_5_7_13_73_961_from_2525 (knil _ _ _))) (join (denseBand (by decide) (certified split_12_3_5_7_13_73_961_from_2589 (knil _ _ _))) (denseBand (by decide) (certified split_12_3_5_7_13_73_961_from_2653 (knil _ _ _))))))))

set_option maxRecDepth 32768 in
theorem row_12_3_5_7_13_73_997 : Row 406921482240 999 75692240 75642911 := by
  apply split (b := 4) (L := 1370) (xs := [(17,1,3), (37,1,3), (241,1,2), (499,1,2)]) (by decide) (by rfl)
  exact (satBand (ps := [17, 37, 241, 499]) (by rfl) (certified split_12_3_5_7_13_73_997 (knil _ _ _)))

set_option maxRecDepth 32768 in
theorem row_12_3_5_7_13_73_1009 : Row 411819233280 1011 15320656 15310489 := by
  apply split (b := 4) (L := 1370) (xs := [(17,1,3), (37,1,3), (101,1,2), (241,1,2)]) (by decide) (by rfl)
  exact (satBand (ps := [17, 37, 101, 241]) (by rfl) (certified split_12_3_5_7_13_73_1009 (knil _ _ _)))

set_option maxRecDepth 32768 in
theorem row_12_3_5_7_13_73_1069 : Row 436307988480 1071 16231696 16220023 := by
  apply split (b := 4) (L := 1370) (xs := [(17,1,3), (37,1,3), (107,1,2), (241,1,2)]) (by decide) (by rfl)
  exact (satBand (ps := [17, 37, 107, 241]) (by rfl) (certified split_12_3_5_7_13_73_1069 (knil _ _ _)))

set_option maxRecDepth 32768 in
theorem row_12_3_5_7_13_73_1093 : Row 446103490560 1095 82980560 82919183 := by
  apply split (b := 4) (L := 1370) (xs := [(17,1,3), (37,1,3), (241,1,2), (547,1,2)]) (by decide) (by rfl)
  exact (satBand (ps := [17, 37, 241, 547]) (by rfl) (certified split_12_3_5_7_13_73_1093 (knil _ _ _)))

set_option maxRecDepth 32768 in
theorem row_12_3_5_7_13_73_1117 : Row 455898992640 1119 6523280 6518327 := by
  apply split (b := 4) (L := 1850) (xs := [(17,1,3), (37,1,3), (43,1,3), (241,1,2)]) (by decide) (by rfl)
  exact (satBand (ps := [17, 37, 43, 241]) (by rfl) (certified split_12_3_5_7_13_73_1117 (knil _ _ _)))

set_option maxRecDepth 32768 in
theorem row_12_3_5_7_13_73_1129 : Row 460796743680 1131 17142736 17129557 := by
  apply split (b := 4) (L := 1370) (xs := [(17,1,3), (37,1,3), (113,1,2), (241,1,2)]) (by decide) (by rfl)
  exact (satBand (ps := [17, 37, 113, 241]) (by rfl) (certified split_12_3_5_7_13_73_1129 (knil _ _ _)))

set_option maxRecDepth 32768 in
theorem row_12_3_5_7_13_73_1153 : Row 470592245760 1155 87535760 87466853 := by
  apply split (b := 4) (L := 1370) (xs := [(17,1,3), (37,1,3), (241,1,2), (577,1,2)]) (by decide) (by rfl)
  exact (satBand (ps := [17, 37, 241, 577]) (by rfl) (certified split_12_3_5_7_13_73_1153 (knil _ _ _)))

set_option maxRecDepth 32768 in
theorem row_12_3_5_7_13_73_1201 : Row 490183249920 1203 91179920 91104989 := by
  apply split (b := 4) (L := 1370) (xs := [(17,1,3), (37,1,3), (241,1,2), (601,1,2)]) (by decide) (by rfl)
  exact (satBand (ps := [17, 37, 241, 601]) (by rfl) (certified split_12_3_5_7_13_73_1201 (knil _ _ _)))

set_option maxRecDepth 32768 in
theorem row_12_3_5_7_13_73_1213 : Row 495081000960 1215 92090960 92014523 := by
  apply split (b := 4) (L := 1370) (xs := [(17,1,3), (37,1,3), (241,1,2), (607,1,2)]) (by decide) (by rfl)
  exact (satBand (ps := [17, 37, 241, 607]) (by rfl) (certified split_12_3_5_7_13_73_1213 (knil _ _ _)))

set_option maxRecDepth 32768 in
theorem row_12_3_5_7_13_73_1237 : Row 504876503040 1239 93913040 93833591 := by
  apply split (b := 4) (L := 1370) (xs := [(17,1,3), (37,1,3), (241,1,2), (619,1,2)]) (by decide) (by rfl)
  exact (satBand (ps := [17, 37, 241, 619]) (by rfl) (certified split_12_3_5_7_13_73_1237 (knil _ _ _)))

set_option maxRecDepth 32768 in
theorem row_12_3_5_7_13_73_1321 : Row 539160760320 1323 100290320 100200329 := by
  apply split (b := 4) (L := 1370) (xs := [(17,1,3), (37,1,3), (241,1,2), (661,1,2)]) (by decide) (by rfl)
  exact (satBand (ps := [17, 37, 241, 661]) (by rfl) (certified split_12_3_5_7_13_73_1321 (knil _ _ _)))

set_option maxRecDepth 32768 in
theorem row_12_3_5_7_13_73_1369 : Row 558751764480 1371 561808 561289 := by
  apply split (b := 4) (L := 1538) (xs := [(17,1,3), (137,1,2), (241,1,2)]) (by decide) (by rfl)
  exact (join (denseBand (by decide) (certified split_12_3_5_7_13_73_1369_from_1371 (knil _ _ _))) (join (denseBand (by decide) (certified split_12_3_5_7_13_73_1369_from_1435 (knil _ _ _))) (denseBand (by decide) (certified split_12_3_5_7_13_73_1369_from_1499 (knil _ _ _)))))

set_option maxRecDepth 32768 in
theorem row_12_3_5_7_13_73_1381 : Row 563649515520 1383 104845520 104747999 := by
  exact bound (b := 4) (xs := [(17,1,3), (37,1,3), (241,1,2), (691,1,2)]) (by rfl)

set_option maxRecDepth 32768 in
theorem row_12_3_5_7_13_103_241 : Row 138786385920 243 2060 2057 := by
  apply split (b := 2) (L := 290) (xs := [(11,2,3), (17,1,3)]) (by decide) (by rfl)
  exact (satBand (ps := [11, 17]) (by rfl) (certified split_12_3_5_7_13_103_241 (knil _ _ _)))

set_option maxRecDepth 32768 in
theorem row_12_3_5_7_13_103_289 : Row 166428487680 291 7004 6989 := by
  exact bound (b := 2) (xs := [(29,1,2), (241,1,2)]) (by rfl)

set_option maxRecDepth 32768 in
theorem row_12_3_5_7_13_109_193 : Row 117618708480 195 4375696 4371499 := by
  apply split (b := 4) (L := 1332) (xs := [(11,1,4), (17,1,3), (97,1,2), (241,1,2)]) (by decide) (by rfl)
  exact (satBand (ps := [11, 17, 97, 241]) (by rfl) (certified split_12_3_5_7_13_109_193 (knil _ _ _)))

set_option maxRecDepth 32768 in
theorem row_12_3_5_7_13_109_241 : Row 146871029760 243 22672 22627 := by
  apply split (b := 4) (L := 1332) (xs := [(11,3,4), (17,1,3)]) (by decide) (by rfl)
  apply narrow (low := 503) (by decide)
  exact (join (join (join (denseBand (by decide) (certified split_12_3_5_7_13_109_241_from_503 (kcons row_12_3_5_7_13_109_241_541 (knil _ _ _)))) (join (denseBand (by decide) (certified split_12_3_5_7_13_109_241_from_567 (kcons row_12_3_5_7_13_109_241_571 (kcons row_12_3_5_7_13_109_241_577 (kcons row_12_3_5_7_13_109_241_613 (knil _ _ _)))))) (denseBand (by decide) (certified split_12_3_5_7_13_109_241_from_631 (kcons row_12_3_5_7_13_109_241_661 (kcons row_12_3_5_7_13_109_241_673 (knil _ _ _))))))) (join (denseBand (by decide) (certified split_12_3_5_7_13_109_241_from_695 (kcons row_12_3_5_7_13_109_241_733 (kcons row_12_3_5_7_13_109_241_757 (knil _ _ _))))) (join (denseBand (by decide) (certified split_12_3_5_7_13_109_241_from_759 (knil _ _ _))) (denseBand (by decide) (certified split_12_3_5_7_13_109_241_from_823 (kcons row_12_3_5_7_13_109_241_841 (kcons row_12_3_5_7_13_109_241_877 (kcons row_12_3_5_7_13_109_241_883 (knil _ _ _))))))))) (join (join (denseBand (by decide) (certified split_12_3_5_7_13_109_241_from_887 (knil _ _ _))) (join (denseBand (by decide) (certified split_12_3_5_7_13_109_241_from_951 (kcons row_12_3_5_7_13_109_241_961 (kcons row_12_3_5_7_13_109_241_997 (knil _ _ _))))) (denseBand (by decide) (certified split_12_3_5_7_13_109_241_from_1015 (kcons row_12_3_5_7_13_109_241_1033 (knil _ _ _)))))) (join (join (denseBand (by decide) (certified split_12_3_5_7_13_109_241_from_1079 (kcons row_12_3_5_7_13_109_241_1093 (kcons row_12_3_5_7_13_109_241_1117 (knil _ _ _))))) (denseBand (by decide) (certified split_12_3_5_7_13_109_241_from_1143 (kcons row_12_3_5_7_13_109_241_1153 (kcons row_12_3_5_7_13_109_241_1201 (knil _ _ _)))))) (join (denseBand (by decide) (certified split_12_3_5_7_13_109_241_from_1207 (kcons row_12_3_5_7_13_109_241_1213 (kcons row_12_3_5_7_13_109_241_1237 (knil _ _ _))))) (denseBand (by decide) (certified split_12_3_5_7_13_109_241_from_1271 (kcons row_12_3_5_7_13_109_241_1297 (kcons row_12_3_5_7_13_109_241_1321 (knil _ _ _)))))))))

set_option maxRecDepth 32768 in
theorem row_12_3_5_7_13_109_277 : Row 168810270720 279 6280144 6264313 := by
  apply split (b := 4) (L := 290) (xs := [(11,1,3), (17,1,3), (139,1,2), (241,1,2)]) (by decide) (by rfl)
  exact (satBand (ps := [11, 17, 139, 241]) (by rfl) (certified split_12_3_5_7_13_109_277 (knil _ _ _)))

set_option maxRecDepth 32768 in
theorem row_12_3_5_7_13_109_313 : Row 190749511680 315 7096336 7075519 := by
  exact bound (b := 4) (xs := [(11,1,3), (17,1,3), (157,1,2), (241,1,2)]) (by rfl)

set_option maxRecDepth 32768 in
theorem row_12_3_5_7_13_109_361 : Row 220001832960 363 8184592 8157127 := by
  exact bound (b := 4) (xs := [(11,1,3), (17,1,3), (181,1,2), (241,1,2)]) (by rfl)

set_option maxRecDepth 32768 in
theorem row_12_3_5_7_13_109_373 : Row 227314913280 375 8456656 8427529 := by
  apply split (b := 4) (L := 403) (xs := [(11,2,3), (17,2,3), (241,1,2)]) (by decide) (by rfl)
  exact (denseBand (by decide) (certified split_12_3_5_7_13_109_373 (knil _ _ _)))

set_option maxRecDepth 32768 in
theorem row_12_3_5_7_13_121_157 : Row 106212986880 159 19756880 19743443 := by
  apply split (b := 4) (L := 290) (xs := [(17,1,3), (61,1,2), (79,1,2), (241,1,2)]) (by decide) (by rfl)
  exact (satBand (ps := [17, 61, 79, 241]) (by rfl) (certified split_12_3_5_7_13_121_157 (knil _ _ _)))

set_option maxRecDepth 32768 in
theorem row_12_3_5_7_13_121_193 : Row 130567557120 195 24287120 24241949 := by
  apply split (b := 4) (L := 290) (xs := [(17,1,3), (61,1,2), (97,1,2), (241,1,2)]) (by decide) (by rfl)
  exact (satBand (ps := [17, 61, 97, 241]) (by rfl) (certified split_12_3_5_7_13_121_193 (knil _ _ _)))

set_option maxRecDepth 32768 in
theorem row_12_3_5_7_13_121_229 : Row 154922127360 231 5763472 5748091 := by
  apply split (b := 4) (L := 290) (xs := [(17,1,3), (23,1,2), (61,1,2), (241,1,2)]) (by decide) (by rfl)
  exact (satBand (ps := [17, 23, 61, 241]) (by rfl) (certified split_12_3_5_7_13_121_229 (knil _ _ _)))

set_option maxRecDepth 32768 in
theorem row_12_3_5_7_13_121_241 : Row 163040317440 243 1040 1037 := by
  apply split (b := 4) (L := 828) (xs := [(17,1,3), (61,1,2)]) (by decide) (by rfl)
  apply narrow (low := 347) (by decide)
  exact (join (join (join (denseBand (by decide) (certified split_12_3_5_7_13_121_241_from_347 (kcons row_12_3_5_7_13_121_241_361 (kcons row_12_3_5_7_13_121_241_397 (kcons row_12_3_5_7_13_121_241_409 (knil _ _ _)))))) (denseBand (by decide) (certified split_12_3_5_7_13_121_241_from_411 (kcons row_12_3_5_7_13_121_241_421 (kcons row_12_3_5_7_13_121_241_457 (knil _ _ _)))))) (join (denseBand (by decide) (certified split_12_3_5_7_13_121_241_from_475 (kcons row_12_3_5_7_13_121_241_529 (knil _ _ _)))) (denseBand (by decide) (certified split_12_3_5_7_13_121_241_from_539 (kcons row_12_3_5_7_13_121_241_541 (kcons row_12_3_5_7_13_121_241_577 (knil _ _ _))))))) (join (join (denseBand (by decide) (certified split_12_3_5_7_13_121_241_from_603 (kcons row_12_3_5_7_13_121_241_613 (kcons row_12_3_5_7_13_121_241_661 (knil _ _ _))))) (denseBand (by decide) (certified split_12_3_5_7_13_121_241_from_667 (kcons row_12_3_5_7_13_121_241_673 (kcons row_12_3_5_7_13_121_241_709 (knil _ _ _)))))) (join (denseBand (by decide) (certified split_12_3_5_7_13_121_241_from_731 (kcons row_12_3_5_7_13_121_241_733 (kcons row_12_3_5_7_13_121_241_757 (knil _ _ _))))) (denseBand (by decide) (certified split_12_3_5_7_13_121_241_from_795 (knil _ _ _))))))

set_option maxRecDepth 32768 in
theorem row_12_3_5_7_13_121_277 : Row 187394887680 279 34857680 34738463 := by
  apply split (b := 4) (L := 290) (xs := [(17,1,3), (61,1,2), (139,1,2), (241,1,2)]) (by decide) (by rfl)
  exact (satBand (ps := [17, 61, 139, 241]) (by rfl) (certified split_12_3_5_7_13_121_277 (knil _ _ _)))

set_option maxRecDepth 32768 in
theorem row_12_3_5_7_13_121_289 : Row 195513077760 291 427856 426329 := by
  apply split (b := 4) (L := 476) (xs := [(29,1,2), (61,1,2), (241,1,2)]) (by decide) (by rfl)
  exact (join (denseBand (by decide) (certified split_12_3_5_7_13_121_289_from_291 (knil _ _ _))) (join (denseBand (by decide) (certified split_12_3_5_7_13_121_289_from_355 (kcons row_12_3_5_7_13_121_289_373 (knil _ _ _)))) (denseBand (by decide) (certified split_12_3_5_7_13_121_289_from_419 (knil _ _ _)))))

set_option maxRecDepth 32768 in
theorem row_12_3_5_7_13_157_193 : Row 169414103040 195 31513040 31395311 := by
  apply split (b := 4) (L := 242) (xs := [(17,1,2), (79,1,2), (97,1,2), (241,1,2)]) (by decide) (by rfl)
  exact (satBand (ps := [17, 79, 97, 241]) (by rfl) (certified split_12_3_5_7_13_157_193 (knil _ _ _)))

set_option maxRecDepth 32768 in
theorem row_12_3_5_7_13_157_229 : Row 201014661120 231 7478224 7444249 := by
  apply split (b := 4) (L := 290) (xs := [(17,1,3), (23,1,2), (79,1,2), (241,1,2)]) (by decide) (by rfl)
  exact (satBand (ps := [17, 23, 79, 241]) (by rfl) (certified split_12_3_5_7_13_157_229 (knil _ _ _)))

set_option maxRecDepth 32768 in
theorem row_12_3_5_7_13_157_241 : Row 211548180480 243 163280 162503 := by
  apply split (b := 4) (L := 290) (xs := [(11,2,3), (17,1,3), (79,1,2)]) (by decide) (by rfl)
  exact (denseBand (by decide) (certified split_12_3_5_7_13_157_241 (kcons row_12_3_5_7_13_157_241_289 (knil _ _ _))))

set_option maxRecDepth 32768 in
theorem row_12_3_5_7_13_157_277 : Row 243148738560 279 45228560 44989157 := by
  exact bound (b := 4) (xs := [(17,1,2), (79,1,2), (139,1,2), (241,1,2)]) (by rfl)

set_option maxRecDepth 32768 in
theorem row_12_3_5_7_13_157_289 : Row 253682257920 291 555152 552131 := by
  exact bound (b := 4) (xs := [(29,1,2), (79,1,2), (241,1,2)]) (by rfl)

set_option maxRecDepth 32768 in
theorem row_12_3_5_7_13_163_241 : Row 219632824320 243 84760 84337 := by
  exact bound (b := 3) (xs := [(11,2,3), (17,1,2), (41,1,2)]) (by rfl)

set_option maxRecDepth 32768 in
theorem row_12_3_5_7_13_193_229 : Row 247107194880 231 9192976 9140407 := by
  apply split (b := 4) (L := 242) (xs := [(17,1,2), (23,1,2), (97,1,2), (241,1,2)]) (by decide) (by rfl)
  exact (satBand (ps := [17, 23, 97, 241]) (by rfl) (certified split_12_3_5_7_13_193_229 (knil _ _ _)))

set_option maxRecDepth 32768 in
theorem row_12_3_5_7_13_193_241 : Row 260056043520 243 200720 199529 := by
  apply split (b := 4) (L := 290) (xs := [(11,2,3), (17,1,3), (97,1,2)]) (by decide) (by rfl)
  exact (denseBand (by decide) (certified split_12_3_5_7_13_193_241 (kcons row_12_3_5_7_13_193_241_289 (knil _ _ _))))

set_option maxRecDepth 32768 in
theorem row_12_3_5_7_13_193_277 : Row 298902589440 279 55599440 55239851 := by
  exact bound (b := 4) (xs := [(17,1,2), (97,1,2), (139,1,2), (241,1,2)]) (by rfl)

set_option maxRecDepth 32768 in
theorem row_12_3_5_7_13_193_289 : Row 311851438080 291 682448 677933 := by
  exact bound (b := 4) (xs := [(29,1,2), (97,1,2), (241,1,2)]) (by rfl)

set_option maxRecDepth 32768 in
theorem row_12_3_5_7_13_211_241 : Row 284309975040 243 109720 109021 := by
  exact bound (b := 3) (xs := [(11,2,3), (17,1,2), (53,1,2)]) (by rfl)

set_option maxRecDepth 32768 in
theorem row_12_3_5_7_13_229_241 : Row 308563906560 243 47632 47311 := by
  apply split (b := 4) (L := 290) (xs := [(11,2,3), (17,1,3), (23,1,2)]) (by decide) (by rfl)
  exact (denseBand (by decide) (certified split_12_3_5_7_13_229_241 (knil _ _ _)))

set_option maxRecDepth 32768 in
theorem row_12_3_5_7_13_229_277 : Row 354656440320 279 13194064 13098109 := by
  exact bound (b := 4) (xs := [(17,1,2), (23,1,2), (139,1,2), (241,1,2)]) (by rfl)

set_option maxRecDepth 32768 in
theorem row_12_3_5_7_13_241_277 : Row 373241057280 279 288080 285923 := by
  apply split (b := 4) (L := 290) (xs := [(11,2,3), (17,1,3), (139,1,2)]) (by decide) (by rfl)
  exact (denseBand (by decide) (certified split_12_3_5_7_13_241_277 (kcons row_12_3_5_7_13_241_277_289 (knil _ _ _))))

set_option maxRecDepth 32768 in
theorem row_12_3_5_7_13_241_283 : Row 381325701120 285 147160 146047 := by
  exact bound (b := 3) (xs := [(11,2,3), (17,1,2), (71,1,2)]) (by rfl)

set_option maxRecDepth 32768 in
theorem row_12_3_5_7_13_241_289 : Row 389410344960 291 3536 3509 := by
  apply split (b := 4) (L := 349) (xs := [(11,2,3), (29,1,2)]) (by decide) (by rfl)
  exact (denseBand (by decide) (certified split_12_3_5_7_13_241_289 (kcons row_12_3_5_7_13_241_289_313 (knil _ _ _))))

set_option maxRecDepth 32768 in
theorem row_12_3_5_7_19_37_121 : Row 36583895040 123 250712 249917 := by
  apply split (b := 3) (L := 290) (xs := [(17,1,3), (61,1,2), (241,1,2)]) (by decide) (by rfl)
  exact (satBand (ps := [17, 61, 241]) (by rfl) (certified split_12_3_5_7_19_37_121 (knil _ _ _)))

set_option maxRecDepth 32768 in
theorem row_12_3_5_7_19_37_157 : Row 47468359680 159 325304 323663 := by
  apply split (b := 3) (L := 242) (xs := [(17,1,2), (79,1,2), (241,1,2)]) (by decide) (by rfl)
  exact (satBand (ps := [17, 79, 241]) (by rfl) (certified split_12_3_5_7_19_37_157 (knil _ _ _)))

set_option maxRecDepth 32768 in
theorem row_12_3_5_7_19_37_181 : Row 54724669440 183 53576 53261 := by
  apply split (b := 3) (L := 242) (xs := [(13,1,3), (17,1,2), (241,1,2)]) (by decide) (by rfl)
  exact (satBand (ps := [13, 17, 241]) (by rfl) (certified split_12_3_5_7_19_37_181 (knil _ _ _)))

set_option maxRecDepth 32768 in
theorem row_12_3_5_7_19_37_193 : Row 58352824320 195 399896 397409 := by
  apply split (b := 3) (L := 242) (xs := [(17,1,2), (97,1,2), (241,1,2)]) (by decide) (by rfl)
  exact (satBand (ps := [17, 97, 241]) (by rfl) (certified split_12_3_5_7_19_37_193 (knil _ _ _)))

set_option maxRecDepth 32768 in
theorem row_12_3_5_7_19_37_241 : Row 72865443840 243 2072 2057 := by
  apply split (b := 3) (L := 290) (xs := [(11,2,3), (17,1,3)]) (by decide) (by rfl)
  exact (denseBand (by decide) (certified split_12_3_5_7_19_37_241 (knil _ _ _)))

set_option maxRecDepth 32768 in
theorem row_12_3_5_13_19_37_43 : Row 24144506880 45 330928 315469 := by
  exact bound (b := 4) (xs := [(7,1,2), (11,1,2), (17,1,2), (241,1,1)]) (by rfl)

set_option maxRecDepth 32768 in
theorem row_12_5_7_11_13_17_19 : Row 6621655040 21 21736 19521 := by
  exact bound (b := 3) (xs := [(3,4,4), (241,1,1)]) (by rfl)

set_option maxRecDepth 32768 in
theorem row_12_3_5_7_13_67 : Row 374599680 69 69680 69649 := by
  apply split (b := 4) (L := 4914) (xs := [(17,2,4), (241,1,2)]) (by decide) (by rfl)
  apply narrow (low := 2247) (by decide)
  exact (join (join (join (join (join (denseBand (by decide) (certified split_12_3_5_7_13_67_from_2247 (kcons row_12_3_5_7_13_67_2269 (knil _ _ _)))) (denseBand (by decide) (certified split_12_3_5_7_13_67_from_2311 (kcons row_12_3_5_7_13_67_2341 (knil _ _ _))))) (join (denseBand (by decide) (certified split_12_3_5_7_13_67_from_2375 (kcons row_12_3_5_7_13_67_2389 (knil _ _ _)))) (join (denseBand (by decide) (certified split_12_3_5_7_13_67_from_2439 (kcons row_12_3_5_7_13_67_2473 (knil _ _ _)))) (denseBand (by decide) (certified split_12_3_5_7_13_67_from_2503 (kcons row_12_3_5_7_13_67_2521 (kcons row_12_3_5_7_13_67_2557 (knil _ _ _)))))))) (join (join (denseBand (by decide) (certified split_12_3_5_7_13_67_from_2567 (kcons row_12_3_5_7_13_67_2593 (knil _ _ _)))) (denseBand (by decide) (certified split_12_3_5_7_13_67_from_2631 (kcons row_12_3_5_7_13_67_2677 (kcons row_12_3_5_7_13_67_2689 (knil _ _ _)))))) (join (denseBand (by decide) (certified split_12_3_5_7_13_67_from_2695 (knil _ _ _))) (join (denseBand (by decide) (certified split_12_3_5_7_13_67_from_2759 (kcons row_12_3_5_7_13_67_2797 (kcons row_12_3_5_7_13_67_2809 (knil _ _ _))))) (denseBand (by decide) (certified split_12_3_5_7_13_67_from_2823 (kcons row_12_3_5_7_13_67_2833 (kcons row_12_3_5_7_13_67_2857 (knil _ _ _))))))))) (join (join (join (denseBand (by decide) (certified split_12_3_5_7_13_67_from_2887 (kcons row_12_3_5_7_13_67_2917 (knil _ _ _)))) (denseBand (by decide) (certified split_12_3_5_7_13_67_from_2951 (knil _ _ _)))) (join (denseBand (by decide) (certified split_12_3_5_7_13_67_from_3015 (kcons row_12_3_5_7_13_67_3061 (knil _ _ _)))) (join (denseBand (by decide) (certified split_12_3_5_7_13_67_from_3079 (kcons row_12_3_5_7_13_67_3109 (knil _ _ _)))) (denseBand (by decide) (certified split_12_3_5_7_13_67_from_3143 (kcons row_12_3_5_7_13_67_3169 (knil _ _ _))))))) (join (join (denseBand (by decide) (certified split_12_3_5_7_13_67_from_3207 (kcons row_12_3_5_7_13_67_3217 (kcons row_12_3_5_7_13_67_3229 (kcons row_12_3_5_7_13_67_3253 (knil _ _ _)))))) (join (denseBand (by decide) (certified split_12_3_5_7_13_67_from_3271 (kcons row_12_3_5_7_13_67_3301 (kcons row_12_3_5_7_13_67_3313 (knil _ _ _))))) (denseBand (by decide) (certified split_12_3_5_7_13_67_from_3335 (kcons row_12_3_5_7_13_67_3361 (knil _ _ _)))))) (join (denseBand (by decide) (certified split_12_3_5_7_13_67_from_3399 (kcons row_12_3_5_7_13_67_3433 (knil _ _ _)))) (join (denseBand (by decide) (certified split_12_3_5_7_13_67_from_3463 (kcons row_12_3_5_7_13_67_3469 (kcons row_12_3_5_7_13_67_3481 (kcons row_12_3_5_7_13_67_3517 (knil _ _ _)))))) (denseBand (by decide) (certified split_12_3_5_7_13_67_from_3527 (kcons row_12_3_5_7_13_67_3529 (knil _ _ _))))))))) (join (join (join (join (denseBand (by decide) (certified split_12_3_5_7_13_67_from_3591 (kcons row_12_3_5_7_13_67_3613 (kcons row_12_3_5_7_13_67_3637 (knil _ _ _))))) (denseBand (by decide) (certified split_12_3_5_7_13_67_from_3655 (kcons row_12_3_5_7_13_67_3697 (knil _ _ _))))) (join (denseBand (by decide) (certified split_12_3_5_7_13_67_from_3719 (kcons row_12_3_5_7_13_67_3721 (kcons row_12_3_5_7_13_67_3733 (kcons row_12_3_5_7_13_67_3769 (knil _ _ _)))))) (join (denseBand (by decide) (certified split_12_3_5_7_13_67_from_3783 (knil _ _ _))) (denseBand (by decide) (certified split_12_3_5_7_13_67_from_3847 (kcons row_12_3_5_7_13_67_3889 (knil _ _ _))))))) (join (join (denseBand (by decide) (certified split_12_3_5_7_13_67_from_3911 (knil _ _ _))) (denseBand (by decide) (certified split_12_3_5_7_13_67_from_3975 (kcons row_12_3_5_7_13_67_4021 (knil _ _ _))))) (join (denseBand (by decide) (certified split_12_3_5_7_13_67_from_4039 (kcons row_12_3_5_7_13_67_4057 (knil _ _ _)))) (join (denseBand (by decide) (certified split_12_3_5_7_13_67_from_4103 (kcons row_12_3_5_7_13_67_4153 (knil _ _ _)))) (denseBand (by decide) (certified split_12_3_5_7_13_67_from_4167 (kcons row_12_3_5_7_13_67_4177 (knil _ _ _)))))))) (join (join (join (denseBand (by decide) (certified split_12_3_5_7_13_67_from_4231 (kcons row_12_3_5_7_13_67_4261 (kcons row_12_3_5_7_13_67_4273 (knil _ _ _))))) (denseBand (by decide) (certified split_12_3_5_7_13_67_from_4295 (kcons row_12_3_5_7_13_67_4357 (knil _ _ _))))) (join (denseBand (by decide) (certified split_12_3_5_7_13_67_from_4359 (knil _ _ _))) (join (denseBand (by decide) (certified split_12_3_5_7_13_67_from_4423 (kcons row_12_3_5_7_13_67_4441 (knil _ _ _)))) (denseBand (by decide) (certified split_12_3_5_7_13_67_from_4487 (knil _ _ _)))))) (join (join (denseBand (by decide) (certified split_12_3_5_7_13_67_from_4551 (kcons row_12_3_5_7_13_67_4561 (knil _ _ _)))) (join (denseBand (by decide) (certified split_12_3_5_7_13_67_from_4615 (kcons row_12_3_5_7_13_67_4621 (kcons row_12_3_5_7_13_67_4657 (knil _ _ _))))) (denseBand (by decide) (certified split_12_3_5_7_13_67_from_4679 (knil _ _ _))))) (join (denseBand (by decide) (certified split_12_3_5_7_13_67_from_4743 (kcons row_12_3_5_7_13_67_4789 (knil _ _ _)))) (join (denseBand (by decide) (certified split_12_3_5_7_13_67_from_4807 (kcons row_12_3_5_7_13_67_4861 (knil _ _ _)))) (denseBand (by decide) (certified split_12_3_5_7_13_67_from_4871 (kcons row_12_3_5_7_13_67_4909 (knil _ _ _))))))))))

set_option maxRecDepth 32768 in
theorem row_12_3_5_7_13_73 : Row 408145920 75 151840 151589 := by
  apply split (b := 5) (L := 1414) (xs := [(17,1,3), (37,1,3), (241,1,2)]) (by decide) (by rfl)
  apply narrow (low := 605) (by decide)
  exact (join (join (join (denseBand (by decide) (certified split_12_3_5_7_13_73_from_605 (kcons row_12_3_5_7_13_73_613 (kcons row_12_3_5_7_13_73_661 (knil _ _ _))))) (join (denseBand (by decide) (certified split_12_3_5_7_13_73_from_669 (kcons row_12_3_5_7_13_73_673 (kcons row_12_3_5_7_13_73_709 (knil _ _ _))))) (denseBand (by decide) (certified split_12_3_5_7_13_73_from_733 (kcons row_12_3_5_7_13_73_733 (kcons row_12_3_5_7_13_73_739 (kcons row_12_3_5_7_13_73_757 (knil _ _ _)))))))) (join (denseBand (by decide) (certified split_12_3_5_7_13_73_from_797 (kcons row_12_3_5_7_13_73_829 (kcons row_12_3_5_7_13_73_841 (knil _ _ _))))) (join (denseBand (by decide) (certified split_12_3_5_7_13_73_from_861 (kcons row_12_3_5_7_13_73_877 (kcons row_12_3_5_7_13_73_883 (knil _ _ _))))) (denseBand (by decide) (certified split_12_3_5_7_13_73_from_925 (kcons row_12_3_5_7_13_73_961 (knil _ _ _))))))) (join (join (denseBand (by decide) (certified split_12_3_5_7_13_73_from_989 (kcons row_12_3_5_7_13_73_997 (kcons row_12_3_5_7_13_73_1009 (knil _ _ _))))) (join (denseBand (by decide) (certified split_12_3_5_7_13_73_from_1053 (kcons row_12_3_5_7_13_73_1069 (kcons row_12_3_5_7_13_73_1093 (knil _ _ _))))) (denseBand (by decide) (certified split_12_3_5_7_13_73_from_1117 (kcons row_12_3_5_7_13_73_1117 (kcons row_12_3_5_7_13_73_1129 (kcons row_12_3_5_7_13_73_1153 (knil _ _ _)))))))) (join (join (denseBand (by decide) (certified split_12_3_5_7_13_73_from_1181 (kcons row_12_3_5_7_13_73_1201 (kcons row_12_3_5_7_13_73_1213 (kcons row_12_3_5_7_13_73_1237 (knil _ _ _)))))) (denseBand (by decide) (certified split_12_3_5_7_13_73_from_1245 (knil _ _ _)))) (join (denseBand (by decide) (certified split_12_3_5_7_13_73_from_1309 (kcons row_12_3_5_7_13_73_1321 (kcons row_12_3_5_7_13_73_1369 (knil _ _ _))))) (denseBand (by decide) (certified split_12_3_5_7_13_73_from_1373 (kcons row_12_3_5_7_13_73_1381 (knil _ _ _))))))))

set_option maxRecDepth 32768 in
theorem row_12_3_5_7_13_79 : Row 441692160 81 4108 4097 := by
  apply split (b := 2) (L := 290) (xs := [(17,1,3), (241,1,2)]) (by decide) (by rfl)
  exact (satBand (ps := [17, 241]) (by rfl) (certified split_12_3_5_7_13_79 (knil _ _ _)))

set_option maxRecDepth 32768 in
theorem row_12_3_5_7_13_103 : Row 575877120 105 4120 4097 := by
  apply split (b := 3) (L := 290) (xs := [(17,1,3), (241,1,2)]) (by decide) (by rfl)
  apply narrow (low := 179) (by decide)
  exact (join (denseBand (by decide) (certified split_12_3_5_7_13_103_from_179 (kcons row_12_3_5_7_13_103_241 (knil _ _ _)))) (denseBand (by decide) (certified split_12_3_5_7_13_103_from_243 (kcons row_12_3_5_7_13_103_289 (knil _ _ _)))))

set_option maxRecDepth 32768 in
theorem row_12_3_5_7_13_109 : Row 609423360 111 45344 45067 := by
  apply split (b := 5) (L := 388) (xs := [(11,1,3), (17,1,3), (241,1,2)]) (by decide) (by rfl)
  apply narrow (low := 163) (by decide)
  exact (join (join (denseBand (by decide) (certified split_12_3_5_7_13_109_from_163 (kcons row_12_3_5_7_13_109_193 (knil _ _ _)))) (denseBand (by decide) (certified split_12_3_5_7_13_109_from_227 (kcons row_12_3_5_7_13_109_241 (kcons row_12_3_5_7_13_109_277 (knil _ _ _)))))) (join (denseBand (by decide) (certified split_12_3_5_7_13_109_from_291 (kcons row_12_3_5_7_13_109_313 (knil _ _ _)))) (denseBand (by decide) (certified split_12_3_5_7_13_109_from_355 (kcons row_12_3_5_7_13_109_361 (kcons row_12_3_5_7_13_109_373 (knil _ _ _)))))))

set_option maxRecDepth 32768 in
theorem row_12_3_5_7_13_121 : Row 676515840 123 251680 249917 := by
  apply split (b := 5) (L := 306) (xs := [(17,1,3), (61,1,2), (241,1,2)]) (by decide) (by rfl)
  apply narrow (low := 143) (by decide)
  exact (join (denseBand (by decide) (certified split_12_3_5_7_13_121_from_143 (kcons row_12_3_5_7_13_121_157 (kcons row_12_3_5_7_13_121_193 (knil _ _ _))))) (join (denseBand (by decide) (certified split_12_3_5_7_13_121_from_207 (kcons row_12_3_5_7_13_121_229 (kcons row_12_3_5_7_13_121_241 (knil _ _ _))))) (denseBand (by decide) (certified split_12_3_5_7_13_121_from_271 (kcons row_12_3_5_7_13_121_277 (kcons row_12_3_5_7_13_121_289 (knil _ _ _)))))))

set_option maxRecDepth 32768 in
theorem row_12_3_5_7_13_151 : Row 844247040 153 78520 77843 := by
  apply split (b := 3) (L := 242) (xs := [(17,1,2), (19,1,2), (241,1,2)]) (by decide) (by rfl)
  exact (satBand (ps := [17, 19, 241]) (by rfl) (certified split_12_3_5_7_13_151 (knil _ _ _)))

set_option maxRecDepth 32768 in
theorem row_12_3_5_7_13_157 : Row 877793280 159 326560 323663 := by
  apply split (b := 5) (L := 290) (xs := [(17,1,3), (79,1,2), (241,1,2)]) (by decide) (by rfl)
  exact (join (denseBand (by decide) (certified split_12_3_5_7_13_157_from_159 (kcons row_12_3_5_7_13_157_193 (knil _ _ _)))) (join (denseBand (by decide) (certified split_12_3_5_7_13_157_from_223 (kcons row_12_3_5_7_13_157_229 (kcons row_12_3_5_7_13_157_241 (kcons row_12_3_5_7_13_157_277 (knil _ _ _)))))) (denseBand (by decide) (certified split_12_3_5_7_13_157_from_287 (kcons row_12_3_5_7_13_157_289 (knil _ _ _))))))

set_option maxRecDepth 32768 in
theorem row_12_3_5_7_13_163 : Row 911339520 165 169520 167977 := by
  apply split (b := 4) (L := 242) (xs := [(17,1,2), (41,1,2), (241,1,2)]) (by decide) (by rfl)
  exact (join (denseBand (by decide) (certified split_12_3_5_7_13_163_from_165 (knil _ _ _))) (denseBand (by decide) (certified split_12_3_5_7_13_163_from_229 (kcons row_12_3_5_7_13_163_241 (knil _ _ _)))))

set_option maxRecDepth 32768 in
theorem row_12_3_5_7_13_193 : Row 1079070720 195 401440 397409 := by
  apply split (b := 5) (L := 290) (xs := [(17,1,3), (97,1,2), (241,1,2)]) (by decide) (by rfl)
  exact (join (denseBand (by decide) (certified split_12_3_5_7_13_193_from_195 (kcons row_12_3_5_7_13_193_229 (kcons row_12_3_5_7_13_193_241 (knil _ _ _))))) (denseBand (by decide) (certified split_12_3_5_7_13_193_from_259 (kcons row_12_3_5_7_13_193_277 (kcons row_12_3_5_7_13_193_289 (knil _ _ _))))))

set_option maxRecDepth 32768 in
theorem row_12_3_5_7_13_211 : Row 1179709440 213 219440 217141 := by
  apply split (b := 4) (L := 242) (xs := [(17,1,2), (53,1,2), (241,1,2)]) (by decide) (by rfl)
  exact (denseBand (by decide) (certified split_12_3_5_7_13_211 (kcons row_12_3_5_7_13_211_241 (knil _ _ _))))

set_option maxRecDepth 32768 in
theorem row_12_3_5_7_13_229 : Row 1280348160 231 95264 94231 := by
  apply split (b := 5) (L := 290) (xs := [(17,1,3), (23,1,2), (241,1,2)]) (by decide) (by rfl)
  exact (denseBand (by decide) (certified split_12_3_5_7_13_229 (kcons row_12_3_5_7_13_229_241 (kcons row_12_3_5_7_13_229_277 (knil _ _ _)))))

set_option maxRecDepth 32768 in
theorem row_12_3_5_7_13_241 : Row 1347440640 243 2080 2057 := by
  apply split (b := 5) (L := 295) (xs := [(11,2,3), (17,1,3)]) (by decide) (by rfl)
  exact (denseBand (by decide) (certified split_12_3_5_7_13_241 (kcons row_12_3_5_7_13_241_277 (kcons row_12_3_5_7_13_241_283 (kcons row_12_3_5_7_13_241_289 (knil _ _ _))))))

set_option maxRecDepth 32768 in
theorem row_12_3_5_7_13_271 : Row 1515171840 273 70460 69649 := by
  exact bound (b := 2) (xs := [(17,2,2), (241,1,2)]) (by rfl)

set_option maxRecDepth 32768 in
theorem row_12_3_5_7_13_277 : Row 1548718080 279 576160 569483 := by
  exact bound (b := 5) (xs := [(17,1,2), (139,1,2), (241,1,2)]) (by rfl)

set_option maxRecDepth 32768 in
theorem row_12_3_5_7_13_283 : Row 1582264320 285 294320 290887 := by
  exact bound (b := 4) (xs := [(17,1,2), (71,1,2), (241,1,2)]) (by rfl)

set_option maxRecDepth 32768 in
theorem row_12_3_5_7_13_289 : Row 1615810560 291 7072 6989 := by
  exact bound (b := 5) (xs := [(29,1,2), (241,1,2)]) (by rfl)

set_option maxRecDepth 32768 in
theorem row_12_3_5_7_19_37 : Row 302346240 39 4144 4097 := by
  apply split (b := 4) (L := 252) (xs := [(17,1,2), (241,1,2)]) (by decide) (by rfl)
  apply narrow (low := 89) (by decide)
  exact (join (denseBand (by decide) (certified split_12_3_5_7_19_37_from_89 (kcons row_12_3_5_7_19_37_121 (knil _ _ _)))) (join (denseBand (by decide) (certified split_12_3_5_7_19_37_from_153 (kcons row_12_3_5_7_19_37_157 (kcons row_12_3_5_7_19_37_181 (kcons row_12_3_5_7_19_37_193 (knil _ _ _)))))) (denseBand (by decide) (certified split_12_3_5_7_19_37_from_217 (kcons row_12_3_5_7_19_37_241 (knil _ _ _))))))

set_option maxRecDepth 32768 in
theorem row_12_3_5_7_19_43 : Row 351375360 45 45752 45067 := by
  apply split (b := 3) (L := 122) (xs := [(11,1,3), (17,1,2), (241,1,1)]) (by decide) (by rfl)
  exact (satBand (ps := [11, 17, 241]) (by rfl) (certified split_12_3_5_7_19_43 (knil _ _ _)))

set_option maxRecDepth 32768 in
theorem row_12_3_5_7_19_61 : Row 498462720 63 129808 127007 := by
  apply split (b := 4) (L := 76) (xs := [(17,1,2), (31,1,2), (241,1,1)]) (by decide) (by rfl)
  exact (denseBand (by decide) (certified split_12_3_5_7_19_61 (knil _ _ _)))

set_option maxRecDepth 32768 in
theorem row_12_3_5_7_19_67 : Row 547491840 69 71288 69649 := by
  exact bound (b := 3) (xs := [(17,2,2), (241,1,1)]) (by rfl)

set_option maxRecDepth 32768 in
theorem row_12_3_5_7_19_73 : Row 596520960 75 155344 151589 := by
  exact bound (b := 4) (xs := [(17,1,2), (37,1,2), (241,1,1)]) (by rfl)

set_option maxRecDepth 32768 in
theorem row_12_3_5_7_37_43 : Row 684257280 45 890960 856273 := by
  exact bound (b := 4) (xs := [(11,1,2), (17,1,2), (19,1,2), (241,1,1)]) (by rfl)

set_option maxRecDepth 32768 in
theorem row_12_3_5_13_19_37 : Row 561500160 39 30784 28679 := by
  apply split (b := 6) (L := 50) (xs := [(7,1,3), (17,1,2), (241,1,1)]) (by decide) (by rfl)
  exact (denseBand (by decide) (certified split_12_3_5_13_19_37 (kcons row_12_3_5_13_19_37_43 (knil _ _ _))))

set_option maxRecDepth 32768 in
theorem row_12_3_5_13_19_43 : Row 652554240 45 339872 315469 := by
  exact bound (b := 5) (xs := [(7,1,2), (11,1,2), (17,1,2), (241,1,1)]) (by rfl)

set_option maxRecDepth 32768 in
theorem row_12_3_5_13_37_43 : Row 1270763520 45 6618560 5993911 := by
  exact bound (b := 6) (xs := [(7,1,2), (11,1,2), (17,1,2), (19,1,2), (241,1,1)]) (by rfl)

set_option maxRecDepth 32768 in
theorem row_12_3_7_11_13_19 : Row 233705472 21 21736 20485 := by
  exact bound (b := 3) (xs := [(5,1,2), (17,1,2), (241,1,1)]) (by rfl)

set_option maxRecDepth 32768 in
theorem row_12_3_7_11_13_25 : Row 307507200 27 4400 4097 := by
  apply split (b := 4) (L := 31) (xs := [(17,1,2), (241,1,1)]) (by decide) (by rfl)
  exact (denseBand (by decide) (certified split_12_3_7_11_13_25 (knil _ _ _)))

set_option maxRecDepth 32768 in
theorem row_12_5_7_9_11_13 : Row 184504320 15 4576 4097 := by
  apply split (b := 5) (L := 29) (xs := [(17,1,2), (241,1,1)]) (by decide) (by rfl)
  exact (denseBand (by decide) (certified split_12_5_7_9_11_13 (knil _ _ _)))

set_option maxRecDepth 32768 in
theorem row_12_5_7_9_13_23 : Row 385781760 25 4784 4097 := by
  exact bound (b := 4) (xs := [(17,1,2), (241,1,1)]) (by rfl)

set_option maxRecDepth 32768 in
theorem row_12_5_7_11_13_17 : Row 348508160 19 22880 19521 := by
  apply split (b := 5) (L := 21) (xs := [(3,4,4), (241,1,1)]) (by decide) (by rfl)
  exact (denseBand (by decide) (certified split_12_5_7_11_13_17 (kcons row_12_5_7_11_13_17_19 (knil _ _ _))))

set_option maxRecDepth 32768 in
theorem row_12_5_7_13_17_19 : Row 601968640 21 7904 6507 := by
  exact bound (b := 5) (xs := [(3,3,3), (241,1,1)]) (by rfl)

set_option maxRecDepth 32768 in
theorem row_12_5_7_13_17_23 : Row 728698880 25 23920 19521 := by
  exact bound (b := 4) (xs := [(3,4,4), (241,1,1)]) (by rfl)

set_option maxRecDepth 32768 in
theorem row_12_5_11_13_17_19 : Row 945950720 21 173888 136647 := by
  exact bound (b := 6) (xs := [(3,4,4), (7,1,2), (241,1,1)]) (by rfl)

set_option maxRecDepth 32768 in
theorem row_12_3_5_7_13 : Row 5591040 15 4160 4097 := by
  apply split (b := 6) (L := 290) (xs := [(17,1,3), (241,1,2)]) (by decide) (by rfl)
  apply narrow (low := 67) (by decide)
  exact (join (join (denseBand (by decide) (certified split_12_3_5_7_13_from_67 (kcons row_12_3_5_7_13_67 (kcons row_12_3_5_7_13_73 (kcons row_12_3_5_7_13_79 (kcons row_12_3_5_7_13_103 (kcons row_12_3_5_7_13_109 (kcons row_12_3_5_7_13_121 (knil _ _ _))))))))) (denseBand (by decide) (certified split_12_3_5_7_13_from_131 (kcons row_12_3_5_7_13_151 (kcons row_12_3_5_7_13_157 (kcons row_12_3_5_7_13_163 (kcons row_12_3_5_7_13_193 (knil _ _ _)))))))) (join (denseBand (by decide) (certified split_12_3_5_7_13_from_195 (kcons row_12_3_5_7_13_211 (kcons row_12_3_5_7_13_229 (kcons row_12_3_5_7_13_241 (knil _ _ _)))))) (denseBand (by decide) (certified split_12_3_5_7_13_from_259 (kcons row_12_3_5_7_13_271 (kcons row_12_3_5_7_13_277 (kcons row_12_3_5_7_13_283 (kcons row_12_3_5_7_13_289 (knil _ _ _)))))))))

set_option maxRecDepth 32768 in
theorem row_12_3_5_7_19 : Row 8171520 21 4256 4097 := by
  apply split (b := 5) (L := 98) (xs := [(17,1,2), (241,1,1)]) (by decide) (by rfl)
  apply narrow (low := 27) (by decide)
  exact (join (denseBand (by decide) (certified split_12_3_5_7_19_from_27 (kcons row_12_3_5_7_19_37 (kcons row_12_3_5_7_19_43 (kcons row_12_3_5_7_19_61 (kcons row_12_3_5_7_19_67 (kcons row_12_3_5_7_19_73 (knil _ _ _)))))))) (denseBand (by decide) (certified split_12_3_5_7_19_from_91 (knil _ _ _))))

set_option maxRecDepth 32768 in
theorem row_12_3_5_7_31 : Row 13332480 33 4340 4097 := by
  exact bound (b := 2) (xs := [(17,1,2), (241,1,1)]) (by rfl)

set_option maxRecDepth 32768 in
theorem row_12_3_5_7_37 : Row 15912960 39 82880 77843 := by
  apply split (b := 6) (L := 57) (xs := [(17,1,2), (19,1,2), (241,1,1)]) (by decide) (by rfl)
  exact (denseBand (by decide) (certified split_12_3_5_7_37 (kcons row_12_3_5_7_37_43 (knil _ _ _))))

set_option maxRecDepth 32768 in
theorem row_12_3_5_7_43 : Row 18493440 45 48160 45067 := by
  exact bound (b := 5) (xs := [(11,1,2), (17,1,2), (241,1,1)]) (by rfl)

set_option maxRecDepth 32768 in
theorem row_12_3_5_13_19 : Row 15175680 21 31616 28679 := by
  apply split (b := 7) (L := 50) (xs := [(7,1,3), (17,1,2), (241,1,1)]) (by decide) (by rfl)
  exact (denseBand (by decide) (certified split_12_3_5_13_19 (kcons row_12_3_5_13_19_37 (kcons row_12_3_5_13_19_43 (knil _ _ _)))))

set_option maxRecDepth 32768 in
theorem row_12_3_5_13_31 : Row 24760320 33 32240 28679 := by
  exact bound (b := 4) (xs := [(7,1,2), (17,1,2), (241,1,1)]) (by rfl)

set_option maxRecDepth 32768 in
theorem row_12_3_5_13_37 : Row 29552640 39 615680 544901 := by
  apply split (b := 8) (L := 44) (xs := [(7,1,2), (17,1,2), (19,1,2), (241,1,1)]) (by decide) (by rfl)
  exact (denseBand (by decide) (certified split_12_3_5_13_37 (kcons row_12_3_5_13_37_43 (knil _ _ _))))

set_option maxRecDepth 32768 in
theorem row_12_3_5_13_43 : Row 34344960 45 357760 315469 := by
  exact bound (b := 7) (xs := [(7,1,2), (11,1,2), (17,1,2), (241,1,1)]) (by rfl)

set_option maxRecDepth 32768 in
theorem row_12_3_5_19_31 : Row 36188160 33 4712 4097 := by
  exact bound (b := 3) (xs := [(17,1,2), (241,1,1)]) (by rfl)

set_option maxRecDepth 32768 in
theorem row_12_3_7_11_13 : Row 12300288 15 4576 4097 := by
  apply split (b := 5) (L := 29) (xs := [(17,1,2), (241,1,1)]) (by decide) (by rfl)
  exact (denseBand (by decide) (certified split_12_3_7_11_13 (kcons row_12_3_7_11_13_19 (kcons row_12_3_7_11_13_25 (knil _ _ _)))))

set_option maxRecDepth 32768 in
theorem row_12_3_7_11_19 : Row 17977344 21 23408 20485 := by
  exact bound (b := 4) (xs := [(5,1,2), (17,1,2), (241,1,1)]) (by rfl)

set_option maxRecDepth 32768 in
theorem row_12_3_7_13_19 : Row 21245952 21 23712 20485 := by
  exact bound (b := 5) (xs := [(5,1,2), (17,1,2), (241,1,1)]) (by rfl)

set_option maxRecDepth 32768 in
theorem row_12_3_7_13_23 : Row 25718784 25 4784 4097 := by
  exact bound (b := 4) (xs := [(17,1,2), (241,1,1)]) (by rfl)

set_option maxRecDepth 32768 in
theorem row_12_3_7_13_25 : Row 27955200 27 4800 4097 := by
  exact bound (b := 6) (xs := [(17,1,2), (241,1,1)]) (by rfl)

set_option maxRecDepth 32768 in
theorem row_12_3_11_13_19 : Row 33386496 21 173888 143395 := by
  exact bound (b := 6) (xs := [(5,1,2), (7,1,2), (17,1,2), (241,1,1)]) (by rfl)

set_option maxRecDepth 32768 in
theorem row_12_5_7_9_11 : Row 14192640 13 4928 4097 := by
  apply split (b := 6) (L := 23) (xs := [(17,1,2), (241,1,1)]) (by decide) (by rfl)
  exact (denseBand (by decide) (certified split_12_5_7_9_11 (kcons row_12_5_7_9_11_13 (knil _ _ _))))

set_option maxRecDepth 32768 in
theorem row_12_5_7_9_13 : Row 16773120 15 4992 4097 := by
  apply split (b := 7) (L := 26) (xs := [(17,1,2), (241,1,1)]) (by decide) (by rfl)
  exact (denseBand (by decide) (certified split_12_5_7_9_13 (kcons row_12_5_7_9_13_23 (knil _ _ _))))

set_option maxRecDepth 32768 in
theorem row_12_5_7_11_13 : Row 20500480 15 45760 36873 := by
  apply split (b := 6) (L := 18) (xs := [(3,2,3), (17,1,2), (241,1,1)]) (by decide) (by rfl)
  exact (denseBand (by decide) (certified split_12_5_7_11_13 (kcons row_12_5_7_11_13_17 (knil _ _ _))))

set_option maxRecDepth 32768 in
theorem row_12_5_7_11_17 : Row 26808320 19 24640 19521 := by
  exact bound (b := 6) (xs := [(3,4,4), (241,1,1)]) (by rfl)

set_option maxRecDepth 32768 in
theorem row_12_5_7_13_17 : Row 31682560 19 8320 6507 := by
  apply split (b := 7) (L := 24) (xs := [(3,3,3), (241,1,1)]) (by decide) (by rfl)
  exact (denseBand (by decide) (certified split_12_5_7_13_17 (kcons row_12_5_7_13_17_19 (kcons row_12_5_7_13_17_23 (knil _ _ _)))))

set_option maxRecDepth 32768 in
theorem row_12_5_7_17_19 : Row 46305280 21 8512 6507 := by
  exact bound (b := 6) (xs := [(3,3,3), (241,1,1)]) (by rfl)

set_option maxRecDepth 32768 in
theorem row_12_5_9_11_13 : Row 26357760 15 36608 28679 := by
  apply split (b := 8) (L := 23) (xs := [(7,1,2), (17,1,2), (241,1,1)]) (by decide) (by rfl)
  exact (denseBand (by decide) (certified split_12_5_9_11_13 (knil _ _ _)))

set_option maxRecDepth 32768 in
theorem row_12_5_11_13_17 : Row 49786880 19 183040 136647 := by
  apply split (b := 8) (L := 20) (xs := [(3,4,4), (7,1,2), (241,1,1)]) (by decide) (by rfl)
  exact (denseBand (by decide) (certified split_12_5_11_13_17 (kcons row_12_5_11_13_17_19 (knil _ _ _))))

set_option maxRecDepth 32768 in
theorem row_12_5_11_17_19 : Row 72765440 21 26752 19521 := by
  exact bound (b := 7) (xs := [(3,4,4), (241,1,1)]) (by rfl)

set_option maxRecDepth 32768 in
theorem row_12_5_13_17_19 : Row 85995520 21 63232 45549 := by
  exact bound (b := 8) (xs := [(3,3,3), (7,1,2), (241,1,1)]) (by rfl)

set_option maxRecDepth 32768 in
theorem row_12_7_9_11_13 : Row 36900864 15 27456 20485 := by
  apply split (b := 6) (L := 16) (xs := [(5,1,2), (17,1,1), (241,1,1)]) (by decide) (by rfl)
  exact (denseBand (by decide) (certified split_12_7_9_11_13 (knil _ _ _)))

set_option maxRecDepth 32768 in
theorem row_12_7_9_13_17 : Row 57028608 19 1664 1205 := by
  exact bound (b := 7) (xs := [(5,1,2), (241,1,1)]) (by rfl)

set_option maxRecDepth 32768 in
theorem row_12_3_5_7 : Row 430080 9 4480 4097 := by
  apply split (b := 7) (L := 61) (xs := [(17,1,2), (241,1,1)]) (by decide) (by rfl)
  apply narrow (low := 11) (by decide)
  exact (denseBand (by decide) (certified split_12_3_5_7 (kcons row_12_3_5_7_13 (kcons row_12_3_5_7_19 (kcons row_12_3_5_7_31 (kcons row_12_3_5_7_37 (kcons row_12_3_5_7_43 (knil _ _ _))))))))

set_option maxRecDepth 32768 in
theorem row_12_3_5_13 : Row 798720 15 33280 28679 := by
  apply split (b := 9) (L := 50) (xs := [(7,1,3), (17,1,2), (241,1,1)]) (by decide) (by rfl)
  exact (denseBand (by decide) (certified split_12_3_5_13 (kcons row_12_3_5_13_19 (kcons row_12_3_5_13_31 (kcons row_12_3_5_13_37 (kcons row_12_3_5_13_43 (knil _ _ _)))))))

set_option maxRecDepth 32768 in
theorem row_12_3_5_19 : Row 1167360 21 4864 4097 := by
  apply split (b := 8) (L := 37) (xs := [(17,1,2), (241,1,1)]) (by decide) (by rfl)
  exact (denseBand (by decide) (certified split_12_3_5_19 (kcons row_12_3_5_19_31 (knil _ _ _))))

set_option maxRecDepth 32768 in
theorem row_12_3_5_31 : Row 1904640 33 4960 4097 := by
  exact bound (b := 5) (xs := [(17,1,2), (241,1,1)]) (by rfl)

set_option maxRecDepth 32768 in
theorem row_12_3_7_11 : Row 946176 13 4928 4097 := by
  apply split (b := 6) (L := 23) (xs := [(17,1,2), (241,1,1)]) (by decide) (by rfl)
  exact (denseBand (by decide) (certified split_12_3_7_11 (kcons row_12_3_7_11_13 (kcons row_12_3_7_11_19 (knil _ _ _)))))

set_option maxRecDepth 32768 in
theorem row_12_3_7_13 : Row 1118208 15 4992 4097 := by
  apply split (b := 7) (L := 26) (xs := [(17,1,2), (241,1,1)]) (by decide) (by rfl)
  exact (denseBand (by decide) (certified split_12_3_7_13 (kcons row_12_3_7_13_19 (kcons row_12_3_7_13_23 (kcons row_12_3_7_13_25 (knil _ _ _))))))

set_option maxRecDepth 32768 in
theorem row_12_3_7_19 : Row 1634304 21 25536 20485 := by
  exact bound (b := 6) (xs := [(5,1,2), (17,1,2), (241,1,1)]) (by rfl)

set_option maxRecDepth 32768 in
theorem row_12_3_11_13 : Row 1757184 15 36608 28679 := by
  apply split (b := 8) (L := 23) (xs := [(7,1,2), (17,1,2), (241,1,1)]) (by decide) (by rfl)
  exact (denseBand (by decide) (certified split_12_3_11_13 (kcons row_12_3_11_13_19 (knil _ _ _))))

set_option maxRecDepth 32768 in
theorem row_12_3_11_19 : Row 2568192 21 26752 20485 := by
  exact bound (b := 7) (xs := [(5,1,2), (17,1,2), (241,1,1)]) (by rfl)

set_option maxRecDepth 32768 in
theorem row_12_3_13_19 : Row 3035136 21 189696 143395 := by
  exact bound (b := 8) (xs := [(5,1,2), (7,1,2), (17,1,2), (241,1,1)]) (by rfl)

set_option maxRecDepth 32768 in
theorem row_12_5_7_9 : Row 1290240 11 5376 4097 := by
  apply split (b := 8) (L := 23) (xs := [(17,1,2), (241,1,1)]) (by decide) (by rfl)
  exact (denseBand (by decide) (certified split_12_5_7_9 (kcons row_12_5_7_9_11 (kcons row_12_5_7_9_13 (knil _ _ _)))))

set_option maxRecDepth 32768 in
theorem row_12_5_7_11 : Row 1576960 13 49280 36873 := by
  apply split (b := 7) (L := 18) (xs := [(3,2,3), (17,1,2), (241,1,1)]) (by decide) (by rfl)
  exact (denseBand (by decide) (certified split_12_5_7_11 (kcons row_12_5_7_11_13 (kcons row_12_5_7_11_17 (knil _ _ _)))))

set_option maxRecDepth 32768 in
theorem row_12_5_7_13 : Row 1863680 15 16640 12291 := by
  apply split (b := 8) (L := 19) (xs := [(3,1,3), (17,1,2), (241,1,1)]) (by decide) (by rfl)
  exact (denseBand (by decide) (certified split_12_5_7_13 (kcons row_12_5_7_13_17 (knil _ _ _))))

set_option maxRecDepth 32768 in
theorem row_12_5_7_17 : Row 2437120 19 8960 6507 := by
  apply split (b := 8) (L := 21) (xs := [(3,3,3), (241,1,1)]) (by decide) (by rfl)
  exact (denseBand (by decide) (certified split_12_5_7_17 (kcons row_12_5_7_17_19 (knil _ _ _))))

set_option maxRecDepth 32768 in
theorem row_12_5_9_11 : Row 2027520 13 5632 4097 := by
  apply split (b := 9) (L := 23) (xs := [(17,1,2), (241,1,1)]) (by decide) (by rfl)
  exact (denseBand (by decide) (certified split_12_5_9_11 (kcons row_12_5_9_11_13 (knil _ _ _))))

set_option maxRecDepth 32768 in
theorem row_12_5_9_13 : Row 2396160 15 39936 28679 := by
  apply split (b := 10) (L := 23) (xs := [(7,1,2), (17,1,2), (241,1,1)]) (by decide) (by rfl)
  exact (denseBand (by decide) (certified split_12_5_9_13 (knil _ _ _)))

set_option maxRecDepth 32768 in
theorem row_12_5_11_13 : Row 2928640 15 366080 258111 := by
  apply split (b := 9) (L := 18) (xs := [(3,2,3), (7,1,2), (17,1,2), (241,1,1)]) (by decide) (by rfl)
  exact (denseBand (by decide) (certified split_12_5_11_13 (kcons row_12_5_11_13_17 (knil _ _ _))))

set_option maxRecDepth 32768 in
theorem row_12_5_11_17 : Row 3829760 19 28160 19521 := by
  apply split (b := 9) (L := 20) (xs := [(3,4,4), (241,1,1)]) (by decide) (by rfl)
  exact (denseBand (by decide) (certified split_12_5_11_17 (kcons row_12_5_11_17_19 (knil _ _ _))))

set_option maxRecDepth 32768 in
theorem row_12_5_13_17 : Row 4526080 19 66560 45549 := by
  apply split (b := 10) (L := 22) (xs := [(3,3,3), (7,1,2), (241,1,1)]) (by decide) (by rfl)
  exact (denseBand (by decide) (certified split_12_5_13_17 (kcons row_12_5_13_17_19 (knil _ _ _))))

set_option maxRecDepth 32768 in
theorem row_12_5_17_19 : Row 6615040 21 9728 6507 := by
  exact bound (b := 9) (xs := [(3,3,3), (241,1,1)]) (by rfl)

set_option maxRecDepth 32768 in
theorem row_12_7_9_11 : Row 2838528 13 29568 20485 := by
  apply split (b := 7) (L := 15) (xs := [(5,1,2), (17,1,1), (241,1,1)]) (by decide) (by rfl)
  exact (denseBand (by decide) (certified split_12_7_9_11 (kcons row_12_7_9_11_13 (knil _ _ _))))

set_option maxRecDepth 32768 in
theorem row_12_7_9_13 : Row 3354624 15 29952 20485 := by
  apply split (b := 8) (L := 18) (xs := [(5,1,2), (17,1,2), (241,1,1)]) (by decide) (by rfl)
  exact (denseBand (by decide) (certified split_12_7_9_13 (kcons row_12_7_9_13_17 (knil _ _ _))))

set_option maxRecDepth 32768 in
theorem row_12_9_11_13 : Row 5271552 15 219648 143395 := by
  apply split (b := 9) (L := 16) (xs := [(5,1,2), (7,1,2), (17,1,1), (241,1,1)]) (by decide) (by rfl)
  exact (denseBand (by decide) (certified split_12_9_11_13 (knil _ _ _)))

set_option maxRecDepth 32768 in
theorem row_12_9_13_17 : Row 8146944 19 13312 8435 := by
  exact bound (b := 10) (xs := [(5,1,2), (7,1,2), (241,1,1)]) (by rfl)

set_option maxRecDepth 32768 in
theorem row_12_3_5 : Row 61440 7 5120 4097 := by
  apply split (b := 10) (L := 37) (xs := [(17,1,2), (241,1,1)]) (by decide) (by rfl)
  exact (denseBand (by decide) (certified split_12_3_5 (kcons row_12_3_5_7 (kcons row_12_3_5_13 (kcons row_12_3_5_19 (kcons row_12_3_5_31 (knil _ _ _)))))))

set_option maxRecDepth 32768 in
theorem row_12_3_7 : Row 86016 9 5376 4097 := by
  apply split (b := 8) (L := 23) (xs := [(17,1,2), (241,1,1)]) (by decide) (by rfl)
  exact (denseBand (by decide) (certified split_12_3_7 (kcons row_12_3_7_11 (kcons row_12_3_7_13 (kcons row_12_3_7_19 (knil _ _ _))))))

set_option maxRecDepth 32768 in
theorem row_12_3_11 : Row 135168 13 5632 4097 := by
  apply split (b := 9) (L := 23) (xs := [(17,1,2), (241,1,1)]) (by decide) (by rfl)
  exact (denseBand (by decide) (certified split_12_3_11 (kcons row_12_3_11_13 (kcons row_12_3_11_19 (knil _ _ _)))))

set_option maxRecDepth 32768 in
theorem row_12_3_13 : Row 159744 15 39936 28679 := by
  apply split (b := 10) (L := 23) (xs := [(7,1,2), (17,1,2), (241,1,1)]) (by decide) (by rfl)
  exact (denseBand (by decide) (certified split_12_3_13 (kcons row_12_3_13_19 (knil _ _ _))))

set_option maxRecDepth 32768 in
theorem row_12_3_19 : Row 233472 21 29184 20485 := by
  exact bound (b := 9) (xs := [(5,1,2), (17,1,2), (241,1,1)]) (by rfl)

set_option maxRecDepth 32768 in
theorem row_12_5_7 : Row 143360 9 17920 12291 := by
  apply split (b := 9) (L := 18) (xs := [(3,1,3), (17,1,2), (241,1,1)]) (by decide) (by rfl)
  exact (denseBand (by decide) (certified split_12_5_7 (kcons row_12_5_7_9 (kcons row_12_5_7_11 (kcons row_12_5_7_13 (kcons row_12_5_7_17 (knil _ _ _)))))))

set_option maxRecDepth 32768 in
theorem row_12_5_9 : Row 184320 11 6144 4097 := by
  apply split (b := 11) (L := 23) (xs := [(17,1,2), (241,1,1)]) (by decide) (by rfl)
  exact (denseBand (by decide) (certified split_12_5_9 (kcons row_12_5_9_11 (kcons row_12_5_9_13 (knil _ _ _)))))

set_option maxRecDepth 32768 in
theorem row_12_5_11 : Row 225280 13 56320 36873 := by
  apply split (b := 10) (L := 18) (xs := [(3,2,3), (17,1,2), (241,1,1)]) (by decide) (by rfl)
  exact (denseBand (by decide) (certified split_12_5_11 (kcons row_12_5_11_13 (kcons row_12_5_11_17 (knil _ _ _)))))

set_option maxRecDepth 32768 in
theorem row_12_5_13 : Row 266240 15 133120 86037 := by
  apply split (b := 11) (L := 19) (xs := [(3,1,3), (7,1,2), (17,1,2), (241,1,1)]) (by decide) (by rfl)
  exact (denseBand (by decide) (certified split_12_5_13 (kcons row_12_5_13_17 (knil _ _ _))))

set_option maxRecDepth 32768 in
theorem row_12_5_17 : Row 348160 19 10240 6507 := by
  apply split (b := 11) (L := 22) (xs := [(3,3,3), (241,1,1)]) (by decide) (by rfl)
  exact (denseBand (by decide) (certified split_12_5_17 (kcons row_12_5_17_19 (knil _ _ _))))

set_option maxRecDepth 32768 in
theorem row_12_7_9 : Row 258048 11 32256 20485 := by
  apply split (b := 9) (L := 17) (xs := [(5,1,2), (17,1,1), (241,1,1)]) (by decide) (by rfl)
  exact (denseBand (by decide) (certified split_12_7_9 (kcons row_12_7_9_11 (kcons row_12_7_9_13 (knil _ _ _)))))

set_option maxRecDepth 32768 in
theorem row_12_7_11 : Row 315392 13 19712 12291 := by
  exact bound (b := 8) (xs := [(3,1,3), (17,1,1), (241,1,1)]) (by rfl)

set_option maxRecDepth 32768 in
theorem row_12_7_13 : Row 372736 15 6656 4097 := by
  apply split (b := 9) (L := 17) (xs := [(17,1,1), (241,1,1)]) (by decide) (by rfl)
  exact (denseBand (by decide) (certified split_12_7_13 (knil _ _ _)))

set_option maxRecDepth 32768 in
theorem row_12_9_11 : Row 405504 13 33792 20485 := by
  apply split (b := 10) (L := 18) (xs := [(5,1,2), (17,1,2), (241,1,1)]) (by decide) (by rfl)
  exact (denseBand (by decide) (certified split_12_9_11 (kcons row_12_9_11_13 (knil _ _ _))))

set_option maxRecDepth 32768 in
theorem row_12_9_13 : Row 479232 15 239616 143395 := by
  apply split (b := 11) (L := 18) (xs := [(5,1,2), (7,1,2), (17,1,2), (241,1,1)]) (by decide) (by rfl)
  exact (denseBand (by decide) (certified split_12_9_13 (kcons row_12_9_13_17 (knil _ _ _))))

set_option maxRecDepth 32768 in
theorem row_12_9_17 : Row 626688 19 2048 1205 := by
  exact bound (b := 11) (xs := [(5,1,2), (241,1,1)]) (by rfl)

set_option maxRecDepth 32768 in
theorem row_12_11_13 : Row 585728 15 146432 86037 := by
  exact bound (b := 10) (xs := [(3,1,3), (7,1,2), (17,1,1), (241,1,1)]) (by rfl)

set_option maxRecDepth 32768 in
theorem row_12_3 : Row 12288 5 6144 4097 := by
  apply split (b := 11) (L := 23) (xs := [(17,1,2), (241,1,1)]) (by decide) (by rfl)
  exact (denseBand (by decide) (certified split_12_3 (kcons row_12_3_5 (kcons row_12_3_7 (kcons row_12_3_11 (kcons row_12_3_13 (kcons row_12_3_19 (knil _ _ _))))))))

set_option maxRecDepth 32768 in
theorem row_12_5 : Row 20480 7 20480 12291 := by
  apply split (b := 12) (L := 19) (xs := [(3,1,3), (17,1,2), (241,1,1)]) (by decide) (by rfl)
  exact (denseBand (by decide) (certified split_12_5 (kcons row_12_5_7 (kcons row_12_5_9 (kcons row_12_5_11 (kcons row_12_5_13 (kcons row_12_5_17 (knil _ _ _))))))))

set_option maxRecDepth 32768 in
theorem row_12_7 : Row 28672 9 7168 4097 := by
  apply split (b := 10) (L := 16) (xs := [(17,1,1), (241,1,1)]) (by decide) (by rfl)
  exact (denseBand (by decide) (certified split_12_7 (kcons row_12_7_9 (kcons row_12_7_11 (kcons row_12_7_13 (knil _ _ _))))))

set_option maxRecDepth 32768 in
theorem row_12_9 : Row 36864 11 36864 20485 := by
  apply split (b := 12) (L := 18) (xs := [(5,1,2), (17,1,2), (241,1,1)]) (by decide) (by rfl)
  exact (denseBand (by decide) (certified split_12_9 (kcons row_12_9_11 (kcons row_12_9_13 (kcons row_12_9_17 (knil _ _ _))))))

set_option maxRecDepth 32768 in
theorem row_12_11 : Row 45056 13 22528 12291 := by
  apply split (b := 11) (L := 16) (xs := [(3,1,3), (17,1,1), (241,1,1)]) (by decide) (by rfl)
  exact (denseBand (by decide) (certified split_12_11 (kcons row_12_11_13 (knil _ _ _))))

set_option maxRecDepth 32768 in
theorem row_12_13 : Row 53248 15 53248 28679 := by
  apply split (b := 12) (L := 17) (xs := [(7,1,2), (17,1,1), (241,1,1)]) (by decide) (by rfl)
  exact (denseBand (by decide) (certified split_12_13 (knil _ _ _)))

set_option maxRecDepth 32768 in
theorem row_12 : Row 4096 3 8192 4097 := by
  apply split (b := 13) (L := 17) (xs := [(17,1,1), (241,1,1)]) (by decide) (by rfl)
  exact (denseBand (by decide) (certified split_12 (kcons row_12_3 (kcons row_12_5 (kcons row_12_7 (kcons row_12_9 (kcons row_12_11 (kcons row_12_13 (knil _ _ _)))))))))

set_option maxRecDepth 32768 in
theorem row_13_5_7_11_13_17_19 : Row 13243310080 21 739024 663633 := by
  exact bound (b := 4) (xs := [(3,5,5), (2731,1,1)]) (by rfl)

set_option maxRecDepth 32768 in
theorem row_13_5_7_11_13_17_23 : Row 16031375360 25 2236520 1990899 := by
  exact bound (b := 3) (xs := [(3,6,6), (2731,1,1)]) (by rfl)

set_option maxRecDepth 32768 in
theorem row_13_3_7_13_19_25 : Row 1062297600 27 3040 2731 := by
  apply split (b := 5) (L := 37) (xs := [(2731,1,1)]) (by decide) (by rfl)
  exact (denseBand (by decide) (certified split_13_3_7_13_19_25 (knil _ _ _)))

set_option maxRecDepth 32768 in
theorem row_13_3_7_13_25_31 : Row 1733222400 33 3100 2731 := by
  exact bound (b := 2) (xs := [(2731,1,1)]) (by rfl)

set_option maxRecDepth 32768 in
theorem row_13_3_7_13_25_37 : Row 2068684800 39 59200 51889 := by
  exact bound (b := 6) (xs := [(19,1,2), (2731,1,1)]) (by rfl)

set_option maxRecDepth 32768 in
theorem row_13_5_7_9_13_31 : Row 1039933440 33 3224 2731 := by
  exact bound (b := 3) (xs := [(2731,1,1)]) (by rfl)

set_option maxRecDepth 32768 in
theorem row_13_5_7_11_13_17 : Row 697016320 19 777920 663633 := by
  apply split (b := 6) (L := 26) (xs := [(3,5,5), (2731,1,1)]) (by decide) (by rfl)
  exact (denseBand (by decide) (certified split_13_5_7_11_13_17 (kcons row_13_5_7_11_13_17_19 (kcons row_13_5_7_11_13_17_23 (knil _ _ _)))))

set_option maxRecDepth 32768 in
theorem row_13_5_7_11_13_19 : Row 779018240 21 86944 73737 := by
  apply split (b := 5) (L := 23) (xs := [(3,3,3), (2731,1,1)]) (by decide) (by rfl)
  exact (denseBand (by decide) (certified split_13_5_7_11_13_19 (knil _ _ _)))

set_option maxRecDepth 32768 in
theorem row_13_5_7_11_13_23 : Row 943022080 25 263120 221211 := by
  exact bound (b := 4) (xs := [(3,4,4), (2731,1,1)]) (by rfl)

set_option maxRecDepth 32768 in
theorem row_13_5_7_11_17_19 : Row 1018716160 21 795872 663633 := by
  exact bound (b := 5) (xs := [(3,5,5), (2731,1,1)]) (by rfl)

set_option maxRecDepth 32768 in
theorem row_13_5_7_13_17_19 : Row 1203937280 21 268736 221211 := by
  apply split (b := 6) (L := 22) (xs := [(3,4,4), (2731,1,1)]) (by decide) (by rfl)
  exact (denseBand (by decide) (certified split_13_5_7_13_17_19 (knil _ _ _)))

set_option maxRecDepth 32768 in
theorem row_13_5_7_13_17_23 : Row 1457397760 25 813280 663633 := by
  exact bound (b := 5) (xs := [(3,5,5), (2731,1,1)]) (by rfl)

set_option maxRecDepth 32768 in
theorem row_13_5_11_13_17_19 : Row 1891901440 21 5912192 4645431 := by
  exact bound (b := 7) (xs := [(3,5,5), (7,1,2), (2731,1,1)]) (by rfl)

set_option maxRecDepth 32768 in
theorem row_13_7_9_11_13_19 : Row 1402232832 21 86944 68275 := by
  exact bound (b := 5) (xs := [(5,2,2), (2731,1,1)]) (by rfl)

set_option maxRecDepth 32768 in
theorem row_13_3_7_13_19 : Row 42491904 21 15808 13655 := by
  apply split (b := 6) (L := 29) (xs := [(5,1,3), (2731,1,1)]) (by decide) (by rfl)
  exact (denseBand (by decide) (certified split_13_3_7_13_19 (kcons row_13_3_7_13_19_25 (knil _ _ _))))

set_option maxRecDepth 32768 in
theorem row_13_3_7_13_25 : Row 55910400 27 3200 2731 := by
  apply split (b := 7) (L := 38) (xs := [(2731,1,1)]) (by decide) (by rfl)
  exact (denseBand (by decide) (certified split_13_3_7_13_25 (kcons row_13_3_7_13_25_31 (kcons row_13_3_7_13_25_37 (knil _ _ _)))))

set_option maxRecDepth 32768 in
theorem row_13_3_7_13_31 : Row 69328896 33 3224 2731 := by
  exact bound (b := 3) (xs := [(2731,1,1)]) (by rfl)

set_option maxRecDepth 32768 in
theorem row_13_3_7_19_25 : Row 81715200 27 42560 35503 := by
  exact bound (b := 6) (xs := [(13,1,2), (2731,1,1)]) (by rfl)

set_option maxRecDepth 32768 in
theorem row_13_3_13_19_25 : Row 151756800 27 24320 19117 := by
  exact bound (b := 8) (xs := [(7,1,2), (2731,1,1)]) (by rfl)

set_option maxRecDepth 32768 in
theorem row_13_5_7_9_13 : Row 33546240 15 3328 2731 := by
  apply split (b := 8) (L := 35) (xs := [(2731,1,1)]) (by decide) (by rfl)
  exact (denseBand (by decide) (certified split_13_5_7_9_13 (kcons row_13_5_7_9_13_31 (knil _ _ _))))

set_option maxRecDepth 32768 in
theorem row_13_5_7_11_13 : Row 41000960 15 91520 73737 := by
  apply split (b := 7) (L := 28) (xs := [(3,3,4), (2731,1,1)]) (by decide) (by rfl)
  exact (denseBand (by decide) (certified split_13_5_7_11_13 (kcons row_13_5_7_11_13_17 (kcons row_13_5_7_11_13_19 (kcons row_13_5_7_11_13_23 (knil _ _ _))))))

set_option maxRecDepth 32768 in
theorem row_13_5_7_11_17 : Row 53616640 19 837760 663633 := by
  apply split (b := 7) (L := 22) (xs := [(3,5,5), (2731,1,1)]) (by decide) (by rfl)
  exact (denseBand (by decide) (certified split_13_5_7_11_17 (kcons row_13_5_7_11_17_19 (knil _ _ _))))

set_option maxRecDepth 32768 in
theorem row_13_5_7_11_19 : Row 59924480 21 93632 73737 := by
  exact bound (b := 6) (xs := [(3,3,3), (2731,1,1)]) (by rfl)

set_option maxRecDepth 32768 in
theorem row_13_5_7_11_23 : Row 72540160 25 283360 221211 := by
  exact bound (b := 5) (xs := [(3,4,4), (2731,1,1)]) (by rfl)

set_option maxRecDepth 32768 in
theorem row_13_5_7_13_17 : Row 63365120 19 282880 221211 := by
  apply split (b := 8) (L := 26) (xs := [(3,4,4), (2731,1,1)]) (by decide) (by rfl)
  exact (denseBand (by decide) (certified split_13_5_7_13_17 (kcons row_13_5_7_13_17_19 (kcons row_13_5_7_13_17_23 (knil _ _ _)))))

set_option maxRecDepth 32768 in
theorem row_13_5_7_13_19 : Row 70819840 21 31616 24579 := by
  apply split (b := 7) (L := 23) (xs := [(3,2,3), (2731,1,1)]) (by decide) (by rfl)
  exact (denseBand (by decide) (certified split_13_5_7_13_19 (knil _ _ _)))

set_option maxRecDepth 32768 in
theorem row_13_5_7_13_23 : Row 85729280 25 95680 73737 := by
  exact bound (b := 6) (xs := [(3,3,3), (2731,1,1)]) (by rfl)

set_option maxRecDepth 32768 in
theorem row_13_5_7_17_19 : Row 92610560 21 289408 221211 := by
  exact bound (b := 7) (xs := [(3,4,4), (2731,1,1)]) (by rfl)

set_option maxRecDepth 32768 in
theorem row_13_5_11_13_17 : Row 99573760 19 6223360 4645431 := by
  apply split (b := 9) (L := 22) (xs := [(3,5,5), (7,1,2), (2731,1,1)]) (by decide) (by rfl)
  exact (denseBand (by decide) (certified split_13_5_11_13_17 (kcons row_13_5_11_13_17_19 (knil _ _ _))))

set_option maxRecDepth 32768 in
theorem row_13_5_11_13_19 : Row 111288320 21 695552 516159 := by
  exact bound (b := 8) (xs := [(3,3,3), (7,1,2), (2731,1,1)]) (by rfl)

set_option maxRecDepth 32768 in
theorem row_13_5_11_13_23 : Row 134717440 25 2104960 1548477 := by
  exact bound (b := 7) (xs := [(3,4,4), (7,1,2), (2731,1,1)]) (by rfl)

set_option maxRecDepth 32768 in
theorem row_13_5_11_17_19 : Row 145530880 21 909568 663633 := by
  exact bound (b := 8) (xs := [(3,5,5), (2731,1,1)]) (by rfl)

set_option maxRecDepth 32768 in
theorem row_13_5_13_17_19 : Row 171991040 21 2149888 1548477 := by
  exact bound (b := 9) (xs := [(3,4,4), (7,1,2), (2731,1,1)]) (by rfl)

set_option maxRecDepth 32768 in
theorem row_13_7_9_11_13 : Row 73801728 15 18304 13655 := by
  apply split (b := 7) (L := 20) (xs := [(5,1,2), (2731,1,1)]) (by decide) (by rfl)
  exact (denseBand (by decide) (certified split_13_7_9_11_13 (kcons row_13_7_9_11_13_19 (knil _ _ _))))

set_option maxRecDepth 32768 in
theorem row_13_7_9_13_19 : Row 127475712 21 94848 68275 := by
  exact bound (b := 7) (xs := [(5,2,2), (2731,1,1)]) (by rfl)

set_option maxRecDepth 32768 in
theorem row_13_3_7_13 : Row 2236416 15 3328 2731 := by
  apply split (b := 8) (L := 35) (xs := [(2731,1,1)]) (by decide) (by rfl)
  exact (denseBand (by decide) (certified split_13_3_7_13 (kcons row_13_3_7_13_19 (kcons row_13_3_7_13_25 (kcons row_13_3_7_13_31 (knil _ _ _))))))

set_option maxRecDepth 32768 in
theorem row_13_3_7_19 : Row 3268608 21 17024 13655 := by
  apply split (b := 7) (L := 26) (xs := [(5,1,3), (2731,1,1)]) (by decide) (by rfl)
  exact (denseBand (by decide) (certified split_13_3_7_19 (kcons row_13_3_7_19_25 (knil _ _ _))))

set_option maxRecDepth 32768 in
theorem row_13_3_7_25 : Row 4300800 27 44800 35503 := by
  exact bound (b := 8) (xs := [(13,1,2), (2731,1,1)]) (by rfl)

set_option maxRecDepth 32768 in
theorem row_13_3_13_19 : Row 6070272 21 126464 95585 := by
  apply split (b := 9) (L := 26) (xs := [(5,1,3), (7,1,2), (2731,1,1)]) (by decide) (by rfl)
  exact (denseBand (by decide) (certified split_13_3_13_19 (kcons row_13_3_13_19_25 (knil _ _ _))))

set_option maxRecDepth 32768 in
theorem row_13_3_13_25 : Row 7987200 27 25600 19117 := by
  apply split (b := 10) (L := 29) (xs := [(7,1,2), (2731,1,1)]) (by decide) (by rfl)
  exact (denseBand (by decide) (certified split_13_3_13_25 (knil _ _ _)))

set_option maxRecDepth 32768 in
theorem row_13_5_7_9 : Row 2580480 11 3584 2731 := by
  apply split (b := 9) (L := 29) (xs := [(2731,1,1)]) (by decide) (by rfl)
  exact (denseBand (by decide) (certified split_13_5_7_9 (kcons row_13_5_7_9_13 (knil _ _ _))))

set_option maxRecDepth 32768 in
theorem row_13_5_7_11 : Row 3153920 13 98560 73737 := by
  apply split (b := 8) (L := 24) (xs := [(3,3,3), (2731,1,1)]) (by decide) (by rfl)
  exact (denseBand (by decide) (certified split_13_5_7_11 (kcons row_13_5_7_11_13 (kcons row_13_5_7_11_17 (kcons row_13_5_7_11_19 (kcons row_13_5_7_11_23 (knil _ _ _)))))))

set_option maxRecDepth 32768 in
theorem row_13_5_7_13 : Row 3727360 15 33280 24579 := by
  apply split (b := 9) (L := 26) (xs := [(3,2,3), (2731,1,1)]) (by decide) (by rfl)
  exact (denseBand (by decide) (certified split_13_5_7_13 (kcons row_13_5_7_13_17 (kcons row_13_5_7_13_19 (kcons row_13_5_7_13_23 (knil _ _ _))))))

set_option maxRecDepth 32768 in
theorem row_13_5_7_17 : Row 4874240 19 304640 221211 := by
  apply split (b := 9) (L := 23) (xs := [(3,4,4), (2731,1,1)]) (by decide) (by rfl)
  exact (denseBand (by decide) (certified split_13_5_7_17 (kcons row_13_5_7_17_19 (knil _ _ _))))

set_option maxRecDepth 32768 in
theorem row_13_5_7_19 : Row 5447680 21 34048 24579 := by
  exact bound (b := 8) (xs := [(3,2,3), (2731,1,1)]) (by rfl)

set_option maxRecDepth 32768 in
theorem row_13_5_7_23 : Row 6594560 25 103040 73737 := by
  exact bound (b := 7) (xs := [(3,3,3), (2731,1,1)]) (by rfl)

set_option maxRecDepth 32768 in
theorem row_13_5_9_13 : Row 4792320 15 26624 19117 := by
  apply split (b := 11) (L := 29) (xs := [(7,1,2), (2731,1,1)]) (by decide) (by rfl)
  exact (denseBand (by decide) (certified split_13_5_9_13 (knil _ _ _)))

set_option maxRecDepth 32768 in
theorem row_13_5_11_13 : Row 5857280 15 732160 516159 := by
  apply split (b := 10) (L := 24) (xs := [(3,3,3), (7,1,2), (2731,1,1)]) (by decide) (by rfl)
  exact (denseBand (by decide) (certified split_13_5_11_13 (kcons row_13_5_11_13_17 (kcons row_13_5_11_13_19 (kcons row_13_5_11_13_23 (knil _ _ _))))))

set_option maxRecDepth 32768 in
theorem row_13_5_11_17 : Row 7659520 19 957440 663633 := by
  apply split (b := 10) (L := 22) (xs := [(3,5,5), (2731,1,1)]) (by decide) (by rfl)
  exact (denseBand (by decide) (certified split_13_5_11_17 (kcons row_13_5_11_17_19 (knil _ _ _))))

set_option maxRecDepth 32768 in
theorem row_13_5_11_19 : Row 8560640 21 107008 73737 := by
  exact bound (b := 9) (xs := [(3,3,3), (2731,1,1)]) (by rfl)

set_option maxRecDepth 32768 in
theorem row_13_5_13_17 : Row 9052160 19 2263040 1548477 := by
  apply split (b := 11) (L := 23) (xs := [(3,4,4), (7,1,2), (2731,1,1)]) (by decide) (by rfl)
  exact (denseBand (by decide) (certified split_13_5_13_17 (kcons row_13_5_13_17_19 (knil _ _ _))))

set_option maxRecDepth 32768 in
theorem row_13_5_13_19 : Row 10117120 21 252928 172053 := by
  exact bound (b := 10) (xs := [(3,2,3), (7,1,2), (2731,1,1)]) (by rfl)

set_option maxRecDepth 32768 in
theorem row_13_5_13_23 : Row 12247040 25 765440 516159 := by
  exact bound (b := 9) (xs := [(3,3,3), (7,1,2), (2731,1,1)]) (by rfl)

set_option maxRecDepth 32768 in
theorem row_13_5_17_19 : Row 13230080 21 330752 221211 := by
  exact bound (b := 10) (xs := [(3,4,4), (2731,1,1)]) (by rfl)

set_option maxRecDepth 32768 in
theorem row_13_7_9_11 : Row 5677056 13 19712 13655 := by
  apply split (b := 8) (L := 18) (xs := [(5,1,2), (2731,1,1)]) (by decide) (by rfl)
  exact (denseBand (by decide) (certified split_13_7_9_11 (kcons row_13_7_9_11_13 (knil _ _ _))))

set_option maxRecDepth 32768 in
theorem row_13_7_9_13 : Row 6709248 15 19968 13655 := by
  apply split (b := 9) (L := 21) (xs := [(5,1,2), (2731,1,1)]) (by decide) (by rfl)
  exact (denseBand (by decide) (certified split_13_7_9_13 (kcons row_13_7_9_13_19 (knil _ _ _))))

set_option maxRecDepth 32768 in
theorem row_13_7_11_13 : Row 8200192 15 36608 24579 := by
  apply split (b := 8) (L := 17) (xs := [(3,2,3), (2731,1,1)]) (by decide) (by rfl)
  exact (denseBand (by decide) (certified split_13_7_11_13 (knil _ _ _)))

set_option maxRecDepth 32768 in
theorem row_13_7_13_17 : Row 12673024 19 113152 73737 := by
  exact bound (b := 9) (xs := [(3,3,3), (2731,1,1)]) (by rfl)

set_option maxRecDepth 32768 in
theorem row_13_9_11_13 : Row 10543104 15 146432 95585 := by
  apply split (b := 10) (L := 19) (xs := [(5,1,2), (7,1,2), (2731,1,1)]) (by decide) (by rfl)
  exact (denseBand (by decide) (certified split_13_9_11_13 (knil _ _ _)))

set_option maxRecDepth 32768 in
theorem row_13_9_11_19 : Row 15409152 21 107008 68275 := by
  exact bound (b := 9) (xs := [(5,2,2), (2731,1,1)]) (by rfl)

set_option maxRecDepth 32768 in
theorem row_13_9_13_19 : Row 18210816 21 758784 477925 := by
  exact bound (b := 10) (xs := [(5,2,2), (7,1,2), (2731,1,1)]) (by rfl)

set_option maxRecDepth 32768 in
theorem row_13_3_7 : Row 172032 9 3584 2731 := by
  apply split (b := 9) (L := 29) (xs := [(2731,1,1)]) (by decide) (by rfl)
  exact (denseBand (by decide) (certified split_13_3_7 (kcons row_13_3_7_13 (kcons row_13_3_7_19 (kcons row_13_3_7_25 (knil _ _ _))))))

set_option maxRecDepth 32768 in
theorem row_13_3_13 : Row 319488 15 26624 19117 := by
  apply split (b := 11) (L := 29) (xs := [(7,1,2), (2731,1,1)]) (by decide) (by rfl)
  exact (denseBand (by decide) (certified split_13_3_13 (kcons row_13_3_13_19 (kcons row_13_3_13_25 (knil _ _ _)))))

set_option maxRecDepth 32768 in
theorem row_13_3_19 : Row 466944 21 19456 13655 := by
  apply split (b := 10) (L := 25) (xs := [(5,1,2), (2731,1,1)]) (by decide) (by rfl)
  exact (denseBand (by decide) (certified split_13_3_19 (knil _ _ _)))

set_option maxRecDepth 32768 in
theorem row_13_3_25 : Row 614400 27 51200 35503 := by
  exact bound (b := 11) (xs := [(13,1,2), (2731,1,1)]) (by rfl)

set_option maxRecDepth 32768 in
theorem row_13_5_7 : Row 286720 9 35840 24579 := by
  apply split (b := 10) (L := 24) (xs := [(3,2,3), (2731,1,1)]) (by decide) (by rfl)
  exact (denseBand (by decide) (certified split_13_5_7 (kcons row_13_5_7_9 (kcons row_13_5_7_11 (kcons row_13_5_7_13 (kcons row_13_5_7_17 (kcons row_13_5_7_19 (kcons row_13_5_7_23 (knil _ _ _)))))))))

set_option maxRecDepth 32768 in
theorem row_13_5_9 : Row 368640 11 4096 2731 := by
  apply split (b := 12) (L := 27) (xs := [(2731,1,1)]) (by decide) (by rfl)
  exact (denseBand (by decide) (certified split_13_5_9 (kcons row_13_5_9_13 (knil _ _ _))))

set_option maxRecDepth 32768 in
theorem row_13_5_11 : Row 450560 13 112640 73737 := by
  apply split (b := 11) (L := 23) (xs := [(3,3,3), (2731,1,1)]) (by decide) (by rfl)
  exact (denseBand (by decide) (certified split_13_5_11 (kcons row_13_5_11_13 (kcons row_13_5_11_17 (kcons row_13_5_11_19 (knil _ _ _))))))

set_option maxRecDepth 32768 in
theorem row_13_5_13 : Row 532480 15 266240 172053 := by
  apply split (b := 12) (L := 24) (xs := [(3,2,3), (7,1,2), (2731,1,1)]) (by decide) (by rfl)
  exact (denseBand (by decide) (certified split_13_5_13 (kcons row_13_5_13_17 (kcons row_13_5_13_19 (kcons row_13_5_13_23 (knil _ _ _))))))

set_option maxRecDepth 32768 in
theorem row_13_5_17 : Row 696320 19 348160 221211 := by
  apply split (b := 12) (L := 23) (xs := [(3,4,4), (2731,1,1)]) (by decide) (by rfl)
  exact (denseBand (by decide) (certified split_13_5_17 (kcons row_13_5_17_19 (knil _ _ _))))

set_option maxRecDepth 32768 in
theorem row_13_5_19 : Row 778240 21 38912 24579 := by
  exact bound (b := 11) (xs := [(3,2,3), (2731,1,1)]) (by rfl)

set_option maxRecDepth 32768 in
theorem row_13_7_9 : Row 516096 11 21504 13655 := by
  apply split (b := 10) (L := 19) (xs := [(5,1,2), (2731,1,1)]) (by decide) (by rfl)
  exact (denseBand (by decide) (certified split_13_7_9 (kcons row_13_7_9_11 (kcons row_13_7_9_13 (knil _ _ _)))))

set_option maxRecDepth 32768 in
theorem row_13_7_11 : Row 630784 13 39424 24579 := by
  apply split (b := 9) (L := 16) (xs := [(3,2,3), (2731,1,1)]) (by decide) (by rfl)
  exact (denseBand (by decide) (certified split_13_7_11 (kcons row_13_7_11_13 (knil _ _ _))))

set_option maxRecDepth 32768 in
theorem row_13_7_13 : Row 745472 15 13312 8193 := by
  apply split (b := 10) (L := 18) (xs := [(3,1,3), (2731,1,1)]) (by decide) (by rfl)
  exact (denseBand (by decide) (certified split_13_7_13 (kcons row_13_7_13_17 (knil _ _ _))))

set_option maxRecDepth 32768 in
theorem row_13_9_11 : Row 811008 13 22528 13655 := by
  apply split (b := 11) (L := 20) (xs := [(5,1,2), (2731,1,1)]) (by decide) (by rfl)
  exact (denseBand (by decide) (certified split_13_9_11 (kcons row_13_9_11_13 (kcons row_13_9_11_19 (knil _ _ _)))))

set_option maxRecDepth 32768 in
theorem row_13_9_13 : Row 958464 15 159744 95585 := by
  apply split (b := 12) (L := 20) (xs := [(5,1,2), (7,1,2), (2731,1,1)]) (by decide) (by rfl)
  exact (denseBand (by decide) (certified split_13_9_13 (kcons row_13_9_13_19 (knil _ _ _))))

set_option maxRecDepth 32768 in
theorem row_13_9_19 : Row 1400832 21 116736 68275 := by
  exact bound (b := 11) (xs := [(5,2,2), (2731,1,1)]) (by rfl)

set_option maxRecDepth 32768 in
theorem row_13_11_13 : Row 1171456 15 292864 172053 := by
  apply split (b := 11) (L := 17) (xs := [(3,2,3), (7,1,2), (2731,1,1)]) (by decide) (by rfl)
  exact (denseBand (by decide) (certified split_13_11_13 (knil _ _ _)))

set_option maxRecDepth 32768 in
theorem row_13_11_17 : Row 1531904 19 382976 221211 := by
  exact bound (b := 11) (xs := [(3,4,4), (2731,1,1)]) (by rfl)

set_option maxRecDepth 32768 in
theorem row_13_13_17 : Row 1810432 19 905216 516159 := by
  exact bound (b := 12) (xs := [(3,3,3), (7,1,2), (2731,1,1)]) (by rfl)

set_option maxRecDepth 32768 in
theorem row_13_3 : Row 24576 5 4096 2731 := by
  apply split (b := 12) (L := 27) (xs := [(2731,1,1)]) (by decide) (by rfl)
  exact (denseBand (by decide) (certified split_13_3 (kcons row_13_3_7 (kcons row_13_3_13 (kcons row_13_3_19 (kcons row_13_3_25 (knil _ _ _)))))))

set_option maxRecDepth 32768 in
theorem row_13_5 : Row 40960 7 40960 24579 := by
  apply split (b := 13) (L := 23) (xs := [(3,2,3), (2731,1,1)]) (by decide) (by rfl)
  exact (denseBand (by decide) (certified split_13_5 (kcons row_13_5_7 (kcons row_13_5_9 (kcons row_13_5_11 (kcons row_13_5_13 (kcons row_13_5_17 (kcons row_13_5_19 (knil _ _ _)))))))))

set_option maxRecDepth 32768 in
theorem row_13_7 : Row 57344 9 14336 8193 := by
  apply split (b := 11) (L := 17) (xs := [(3,1,3), (2731,1,1)]) (by decide) (by rfl)
  exact (denseBand (by decide) (certified split_13_7 (kcons row_13_7_9 (kcons row_13_7_11 (kcons row_13_7_13 (knil _ _ _))))))

set_option maxRecDepth 32768 in
theorem row_13_9 : Row 73728 11 24576 13655 := by
  apply split (b := 13) (L := 20) (xs := [(5,1,2), (2731,1,1)]) (by decide) (by rfl)
  exact (denseBand (by decide) (certified split_13_9 (kcons row_13_9_11 (kcons row_13_9_13 (kcons row_13_9_19 (knil _ _ _))))))

set_option maxRecDepth 32768 in
theorem row_13_11 : Row 90112 13 45056 24579 := by
  apply split (b := 12) (L := 18) (xs := [(3,2,3), (2731,1,1)]) (by decide) (by rfl)
  exact (denseBand (by decide) (certified split_13_11 (kcons row_13_11_13 (kcons row_13_11_17 (knil _ _ _)))))

set_option maxRecDepth 32768 in
theorem row_13_13 : Row 106496 15 106496 57351 := by
  apply split (b := 13) (L := 18) (xs := [(3,1,3), (7,1,2), (2731,1,1)]) (by decide) (by rfl)
  exact (denseBand (by decide) (certified split_13_13 (kcons row_13_13_17 (knil _ _ _))))

set_option maxRecDepth 32768 in
theorem row_13_17 : Row 139264 19 139264 73737 := by
  exact bound (b := 13) (xs := [(3,3,3), (2731,1,1)]) (by rfl)

set_option maxRecDepth 32768 in
theorem row_13 : Row 8192 3 16384 8193 := by
  apply split (b := 14) (L := 18) (xs := [(3,1,3), (2731,1,1)]) (by decide) (by rfl)
  exact (denseBand (by decide) (certified split_13 (kcons row_13_3 (kcons row_13_5 (kcons row_13_7 (kcons row_13_9 (kcons row_13_11 (kcons row_13_13 (kcons row_13_17 (knil _ _ _))))))))))

theorem classifyLayers (a : ℕ) (ha : a ∈ Finset.Icc 1 13) (S : Finset ℕ)
    (h : Residual S (2^(a+1)) (2^a+1)) (hlo : ∀ q ∈ S, 3 ≤ q)
    (hc : ∀ q ∈ S, (2^a).Coprime q) :
    2^a*(∏ q ∈ S, q) ∈ ({6,60,90,87360} : Finset ℕ) := by
  have ⟨hl,hh⟩ := Finset.mem_Icc.mp ha
  interval_cases a <;> first
    | exact row_1 S h hlo hc
    | exact row_2 S h hlo hc
    | exact row_3 S h hlo hc
    | exact row_4 S h hlo hc
    | exact row_5 S h hlo hc
    | exact row_6 S h hlo hc
    | exact row_7 S h hlo hc
    | exact row_8 S h hlo hc
    | exact row_9 S h hlo hc
    | exact row_10 S h hlo hc
    | exact row_11 S h hlo hc
    | exact row_12 S h hlo hc
    | exact row_13 S h hlo hc

end Codex1052Replay

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H2_R1_H1_R3_H2_R1.H1 := by
  intro n h hA
  simpa using Erdos1052Residual.classification_of_layers 13 _ Codex1052Replay.classifyLayers n h hA
