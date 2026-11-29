import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H2_R1_H3_R2_H2_R1_H2_R1

import Mathlib

/-!
# Excluding further two-adic layers for unitary perfect numbers

A residual records the balance of the remaining odd prime powers. An upper bound on their
product of abundancy ratios confines the least remaining component to a finite interval.
When the number of forced prime bases leaves just one free component, the prime divisors
of its successor are confined to the forced bases and the primes of the residual numerator.
The row proofs check the resulting cases with exact natural-number arithmetic.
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

def trialPrime (p : Nat) : Bool := 2 ≤ p && trial p 2 p

theorem trialPrime_sound {p : Nat} (h : trialPrime p = true) : p.Prime := by
  obtain ⟨h2,ht⟩ := Bool.and_eq_true_iff.mp h
  exact Nat.prime_def_le_sqrt.2 ⟨of_decide_eq_true h2,
    fun _ hm hs => trial_sound ht hm (Nat.le_sqrt.mp hs)⟩


structure PrimeBucket where
  values : List ℕ
  primes : ∀ p ∈ values, Nat.Prime p

def bucket (xs : List ℕ) (h : xs.all trialPrime = true) : PrimeBucket :=
  ⟨xs, fun p hp => trialPrime_sound (List.all_eq_true.mp h p hp)⟩

inductive PrimeIndex where
  | leaf (block : PrimeBucket)
  | fork (cut : ℕ) (l r : PrimeIndex)

def look (p : ℕ) : PrimeIndex → Bool
  | .leaf block => block.values.contains p
  | .fork cut l r => if Nat.blt p cut then look p l else look p r

theorem look_sound (p : ℕ) (t : PrimeIndex) (h : look p t = true) : p.Prime := by
  induction t with
  | leaf b => exact b.primes p (by simpa [look] using h)
  | fork cut l r hl hr =>
    simp only [look] at h
    split at h
    · exact hl h
    · exact hr h

set_option maxRecDepth 32768 in
def bucket0 : PrimeIndex := .leaf (bucket [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37] rfl)

set_option maxRecDepth 32768 in
def bucket12 : PrimeIndex := .leaf (bucket [41, 43, 47, 53, 59, 61] rfl)

set_option maxRecDepth 32768 in
def bucket18 : PrimeIndex := .leaf (bucket [67, 71, 73, 79, 83, 89, 97] rfl)

set_option maxRecDepth 32768 in
def bucket25 : PrimeIndex := .leaf (bucket [101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157] rfl)

set_option maxRecDepth 32768 in
def bucket37 : PrimeIndex := .leaf (bucket [163, 167, 173, 179, 181, 191] rfl)

set_option maxRecDepth 32768 in
def bucket43 : PrimeIndex := .leaf (bucket [193, 197, 199, 211, 223, 227, 229] rfl)

set_option maxRecDepth 32768 in
def bucket50 : PrimeIndex := .leaf (bucket [233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293] rfl)

set_option maxRecDepth 32768 in
def bucket62 : PrimeIndex := .leaf (bucket [307, 313, 331, 337, 353, 367] rfl)

set_option maxRecDepth 32768 in
def bucket68 : PrimeIndex := .leaf (bucket [373, 379, 383, 397, 401, 421, 431] rfl)

set_option maxRecDepth 32768 in
def bucket75 : PrimeIndex := .leaf (bucket [433, 439, 443, 449, 457, 461] rfl)

set_option maxRecDepth 32768 in
def bucket81 : PrimeIndex := .leaf (bucket [463, 467, 487, 491, 499, 503, 509] rfl)

set_option maxRecDepth 32768 in
def bucket88 : PrimeIndex := .leaf (bucket [521, 523, 541, 547, 557, 563] rfl)

set_option maxRecDepth 32768 in
def bucket94 : PrimeIndex := .leaf (bucket [571, 577, 587, 593, 599, 601, 607] rfl)

set_option maxRecDepth 32768 in
def bucket101 : PrimeIndex := .leaf (bucket [613, 617, 619, 641, 647, 653, 659, 661, 673, 677, 683, 691] rfl)

set_option maxRecDepth 32768 in
def bucket113 : PrimeIndex := .leaf (bucket [701, 709, 727, 733, 739, 743] rfl)

set_option maxRecDepth 32768 in
def bucket119 : PrimeIndex := .leaf (bucket [757, 761, 769, 787, 797, 809, 811] rfl)

set_option maxRecDepth 32768 in
def bucket126 : PrimeIndex := .leaf (bucket [823, 827, 829, 839, 857, 863, 877, 883, 887, 907, 911, 919] rfl)

set_option maxRecDepth 32768 in
def bucket138 : PrimeIndex := .leaf (bucket [929, 937, 941, 953, 967, 971] rfl)

set_option maxRecDepth 32768 in
def bucket144 : PrimeIndex := .leaf (bucket [977, 983, 997, 1009, 1013, 1031, 1033] rfl)

set_option maxRecDepth 32768 in
def bucket151 : PrimeIndex := .leaf (bucket [1051, 1061, 1069, 1091, 1093, 1103, 1117, 1123, 1151, 1153, 1163, 1171] rfl)

set_option maxRecDepth 32768 in
def bucket163 : PrimeIndex := .leaf (bucket [1181, 1187, 1193, 1201, 1213, 1237] rfl)

set_option maxRecDepth 32768 in
def bucket169 : PrimeIndex := .leaf (bucket [1277, 1279, 1283, 1289, 1297, 1307, 1321] rfl)

set_option maxRecDepth 32768 in
def bucket176 : PrimeIndex := .leaf (bucket [1327, 1361, 1367, 1373, 1381, 1399] rfl)

set_option maxRecDepth 32768 in
def bucket182 : PrimeIndex := .leaf (bucket [1423, 1429, 1451, 1453, 1459, 1481, 1483] rfl)

set_option maxRecDepth 32768 in
def bucket189 : PrimeIndex := .leaf (bucket [1489, 1531, 1597, 1609, 1621, 1627] rfl)

set_option maxRecDepth 32768 in
def bucket195 : PrimeIndex := .leaf (bucket [1657, 1663, 1693, 1697, 1723, 1733, 1741] rfl)

set_option maxRecDepth 32768 in
def bucket202 : PrimeIndex := .leaf (bucket [1753, 1759, 1787, 1801, 1823, 1861, 1867, 1873, 1901, 1933, 1993, 1999] rfl)

set_option maxRecDepth 32768 in
def bucket214 : PrimeIndex := .leaf (bucket [2011, 2017, 2027, 2029, 2053, 2063] rfl)

set_option maxRecDepth 32768 in
def bucket220 : PrimeIndex := .leaf (bucket [2081, 2087, 2089, 2131, 2137, 2143, 2179] rfl)

set_option maxRecDepth 32768 in
def bucket227 : PrimeIndex := .leaf (bucket [2207, 2221, 2243, 2281, 2293, 2311, 2341, 2377, 2381, 2411, 2437, 2467] rfl)

set_option maxRecDepth 32768 in
def bucket239 : PrimeIndex := .leaf (bucket [2473, 2521, 2539, 2551, 2557, 2593] rfl)

set_option maxRecDepth 32768 in
def bucket245 : PrimeIndex := .leaf (bucket [2617, 2647, 2677, 2707, 2713, 2719, 2749] rfl)

set_option maxRecDepth 32768 in
def bucket252 : PrimeIndex := .leaf (bucket [2767, 2791, 2797, 2833, 2851, 2857, 2917, 2953, 3019, 3037, 3049, 3061] rfl)

set_option maxRecDepth 32768 in
def bucket264 : PrimeIndex := .leaf (bucket [3067, 3109, 3121, 3163, 3169, 3181] rfl)

set_option maxRecDepth 32768 in
def bucket270 : PrimeIndex := .leaf (bucket [3187, 3217, 3253, 3301, 3313, 3319, 3331] rfl)

set_option maxRecDepth 32768 in
def bucket277 : PrimeIndex := .leaf (bucket [3361, 3391, 3433, 3499, 3517, 3529] rfl)

set_option maxRecDepth 32768 in
def bucket283 : PrimeIndex := .leaf (bucket [3607, 3613, 3637, 3697, 3709, 3733, 3739] rfl)

set_option maxRecDepth 32768 in
def bucket290 : PrimeIndex := .leaf (bucket [3769, 3877, 3967, 4021, 4027, 4051] rfl)

set_option maxRecDepth 32768 in
def bucket296 : PrimeIndex := .leaf (bucket [4057, 4111, 4153, 4159, 4177, 4231, 4261] rfl)

set_option maxRecDepth 32768 in
def bucket303 : PrimeIndex := .leaf (bucket [4273, 4339, 4357, 4441, 4447, 4507, 4561, 4567, 4591, 4621, 4639, 4657] rfl)

set_option maxRecDepth 32768 in
def bucket315 : PrimeIndex := .leaf (bucket [4801, 4813, 4831, 4861, 4909, 4951] rfl)

set_option maxRecDepth 32768 in
def bucket321 : PrimeIndex := .leaf (bucket [4987, 5101, 5167, 5179, 5227, 5419, 5431] rfl)

set_option maxRecDepth 32768 in
def bucket328 : PrimeIndex := .leaf (bucket [5479, 5557, 5581, 5659, 5749, 5839] rfl)

set_option maxRecDepth 32768 in
def bucket334 : PrimeIndex := .leaf (bucket [5851, 6037, 6079, 6121, 6151, 6211, 6217] rfl)

set_option maxRecDepth 32768 in
def bucket341 : PrimeIndex := .leaf (bucket [6229, 6271, 6277, 6301, 6361, 6379] rfl)

set_option maxRecDepth 32768 in
def bucket347 : PrimeIndex := .leaf (bucket [6421, 6427, 6547, 6553, 6691, 6709, 6841] rfl)

set_option maxRecDepth 32768 in
def bucket354 : PrimeIndex := .leaf (bucket [6961, 6967, 7219, 7297, 7321, 7369, 7411, 7507, 7537, 7561, 7621, 7639] rfl)

set_option maxRecDepth 32768 in
def bucket366 : PrimeIndex := .leaf (bucket [7681, 7687, 7867, 7951, 8017, 8167] rfl)

set_option maxRecDepth 32768 in
def bucket372 : PrimeIndex := .leaf (bucket [8191, 8209, 8287, 8317, 8329, 8461, 8521] rfl)

set_option maxRecDepth 32768 in
def bucket379 : PrimeIndex := .leaf (bucket [8527, 8539, 8581, 8629, 8647, 8689] rfl)

set_option maxRecDepth 32768 in
def bucket385 : PrimeIndex := .leaf (bucket [8761, 8941, 9007, 9049, 9067, 9091, 9109] rfl)

set_option maxRecDepth 32768 in
def bucket392 : PrimeIndex := .leaf (bucket [9127, 9151, 9157, 9199, 9241, 9277] rfl)

set_option maxRecDepth 32768 in
def bucket398 : PrimeIndex := .leaf (bucket [9319, 9397, 9619, 9661, 9721, 9739, 9859] rfl)

set_option maxRecDepth 32768 in
def bucket405 : PrimeIndex := .leaf (bucket [9901, 9907, 9931, 10177, 10267, 10321, 10429, 10501, 10531, 10597, 10639, 10657] rfl)

set_option maxRecDepth 32768 in
def bucket417 : PrimeIndex := .leaf (bucket [10789, 10831, 10837, 10909, 11047, 11251] rfl)

set_option maxRecDepth 32768 in
def bucket423 : PrimeIndex := .leaf (bucket [11287, 11311, 11497, 11527, 11587, 11779, 11839] rfl)

set_option maxRecDepth 32768 in
def bucket430 : PrimeIndex := .leaf (bucket [11887, 11959, 12049, 12211, 12241, 12391, 12421, 12517, 12577, 12619, 12781, 12829] rfl)

set_option maxRecDepth 32768 in
def bucket442 : PrimeIndex := .leaf (bucket [12967, 13009, 13147, 13159, 13219, 13249] rfl)

set_option maxRecDepth 32768 in
def bucket448 : PrimeIndex := .leaf (bucket [13411, 13417, 13441, 13477, 13537, 13627, 13669] rfl)

set_option maxRecDepth 32768 in
def bucket455 : PrimeIndex := .leaf (bucket [13681, 13729, 13999, 14029, 14149, 14197, 14407, 14419, 14461, 14551, 14737, 14821] rfl)

set_option maxRecDepth 32768 in
def bucket467 : PrimeIndex := .leaf (bucket [15091, 15121, 15259, 15277, 15289, 15319] rfl)

set_option maxRecDepth 32768 in
def bucket473 : PrimeIndex := .leaf (bucket [15331, 15349, 15391, 15427, 15541, 15619, 15661] rfl)

set_option maxRecDepth 32768 in
def bucket480 : PrimeIndex := .leaf (bucket [15667, 15679, 15739, 15787, 15937, 15991] rfl)

set_option maxRecDepth 32768 in
def bucket486 : PrimeIndex := .leaf (bucket [16087, 16189, 16249, 16267, 16381, 16417, 16519] rfl)

set_option maxRecDepth 32768 in
def bucket493 : PrimeIndex := .leaf (bucket [16651, 16729, 16747, 16879, 16981, 17029] rfl)

set_option maxRecDepth 32768 in
def bucket499 : PrimeIndex := .leaf (bucket [17107, 17137, 17191, 17257, 17449, 17491, 17659] rfl)

set_option maxRecDepth 32768 in
def bucket506 : PrimeIndex := .leaf (bucket [17761, 17839, 17989, 18049, 18121, 18217, 18229, 18397, 18439, 18451, 18457, 18637] rfl)

set_option maxRecDepth 32768 in
def bucket518 : PrimeIndex := .leaf (bucket [18661, 18679, 18787, 18859, 18979, 19141] rfl)

set_option maxRecDepth 32768 in
def bucket524 : PrimeIndex := .leaf (bucket [19231, 19417, 19477, 19489, 19609, 19687, 19699] rfl)

set_option maxRecDepth 32768 in
def bucket531 : PrimeIndex := .leaf (bucket [19801, 19867, 20047, 20089, 20107, 20347] rfl)

set_option maxRecDepth 32768 in
def bucket537 : PrimeIndex := .leaf (bucket [20407, 20509, 20611, 20641, 20707, 20809, 20947] rfl)

set_option maxRecDepth 32768 in
def bucket544 : PrimeIndex := .leaf (bucket [21031, 21169, 21187, 21397, 21481, 21559] rfl)

set_option maxRecDepth 32768 in
def bucket550 : PrimeIndex := .leaf (bucket [21589, 21601, 21661, 21787, 21799, 21817, 21859] rfl)

set_option maxRecDepth 32768 in
def bucket557 : PrimeIndex := .leaf (bucket [22027, 22051, 22111, 22129, 22147, 22447, 22531, 22669, 22717, 22741, 22777, 22807] rfl)

set_option maxRecDepth 32768 in
def bucket569 : PrimeIndex := .leaf (bucket [22921, 23011, 23071, 23131, 23431, 23497] rfl)

set_option maxRecDepth 32768 in
def bucket575 : PrimeIndex := .leaf (bucket [23509, 23581, 23677, 23761, 23767, 23827, 23857] rfl)

set_option maxRecDepth 32768 in
def bucket582 : PrimeIndex := .leaf (bucket [23869, 23899, 23929, 24061, 24097, 24169] rfl)

set_option maxRecDepth 32768 in
def bucket588 : PrimeIndex := .leaf (bucket [24337, 24379, 24391, 24517, 24631, 24697, 24709] rfl)

set_option maxRecDepth 32768 in
def bucket595 : PrimeIndex := .leaf (bucket [24799, 24841, 24979, 25111, 25171, 25189] rfl)

set_option maxRecDepth 32768 in
def bucket601 : PrimeIndex := .leaf (bucket [25411, 25447, 25537, 25579, 25609, 25621, 25741] rfl)

set_option maxRecDepth 32768 in
def bucket608 : PrimeIndex := .leaf (bucket [25759, 25819, 26029, 26041, 26119, 26161, 26227, 26251, 26407, 26431, 26479, 26539] rfl)

set_option maxRecDepth 32768 in
def bucket620 : PrimeIndex := .leaf (bucket [26557, 26641, 26701, 26959, 27061, 27067] rfl)

set_option maxRecDepth 32768 in
def bucket626 : PrimeIndex := .leaf (bucket [27091, 27109, 27211, 27259, 27271, 27337, 27361] rfl)

set_option maxRecDepth 32768 in
def bucket633 : PrimeIndex := .leaf (bucket [27487, 27529, 27691, 27751, 27817, 27919, 27961, 27967, 28027, 28051, 28057, 28099] rfl)

set_option maxRecDepth 32768 in
def bucket645 : PrimeIndex := .leaf (bucket [28201, 28219, 28351, 28387, 28411, 28429] rfl)

set_option maxRecDepth 32768 in
def bucket651 : PrimeIndex := .leaf (bucket [28447, 28537, 28549, 28597, 28621, 28687, 28729] rfl)

set_option maxRecDepth 32768 in
def bucket658 : PrimeIndex := .leaf (bucket [28927, 29077, 29209, 29221, 29269, 29287, 29347, 29527, 29599, 29611, 29641, 29671] rfl)

set_option maxRecDepth 32768 in
def bucket670 : PrimeIndex := .leaf (bucket [29917, 30109, 30169, 30187, 30319, 30367] rfl)

set_option maxRecDepth 32768 in
def bucket676 : PrimeIndex := .leaf (bucket [30469, 30529, 30577, 30631, 30649, 30781, 30829] rfl)

set_option maxRecDepth 32768 in
def bucket683 : PrimeIndex := .leaf (bucket [30841, 30859, 30931, 31069, 31237, 31249] rfl)

set_option maxRecDepth 32768 in
def bucket689 : PrimeIndex := .leaf (bucket [31267, 31327, 31387, 31657, 31699, 31771, 31849] rfl)

set_option maxRecDepth 32768 in
def bucket696 : PrimeIndex := .leaf (bucket [31891, 31957, 32077, 32119, 32191, 32257] rfl)

set_option maxRecDepth 32768 in
def bucket702 : PrimeIndex := .leaf (bucket [32359, 32587, 32647, 32707, 32719, 32749, 32779] rfl)

set_option maxRecDepth 32768 in
def bucket709 : PrimeIndex := .leaf (bucket [32839, 32941, 33151, 33181, 33301, 33349, 33427, 33487, 33529, 33577, 33637, 33739] rfl)

set_option maxRecDepth 32768 in
def bucket721 : PrimeIndex := .leaf (bucket [33769, 33871, 33889, 33967, 33997, 34057] rfl)

set_option maxRecDepth 32768 in
def bucket727 : PrimeIndex := .leaf (bucket [34141, 34261, 34369, 34501, 34537, 34729, 34747] rfl)

set_option maxRecDepth 32768 in
def bucket734 : PrimeIndex := .leaf (bucket [34849, 34939, 35059, 35089, 35149, 35251] rfl)

set_option maxRecDepth 32768 in
def bucket740 : PrimeIndex := .leaf (bucket [35311, 35461, 35491, 35617, 35671, 35677, 35797] rfl)

set_option maxRecDepth 32768 in
def bucket747 : PrimeIndex := .leaf (bucket [35911, 36037, 36241, 36307, 36451, 36469] rfl)

set_option maxRecDepth 32768 in
def bucket753 : PrimeIndex := .leaf (bucket [36571, 36709, 36721, 36739, 36781, 36847, 37039] rfl)

set_option maxRecDepth 32768 in
def bucket760 : PrimeIndex := .leaf (bucket [37159, 37189, 37357, 37507, 37567, 37591, 37861, 37897, 37957, 38167, 38281, 38299] rfl)

set_option maxRecDepth 32768 in
def bucket772 : PrimeIndex := .leaf (bucket [38377, 38569, 38821, 39079, 39097, 39139] rfl)

set_option maxRecDepth 32768 in
def bucket778 : PrimeIndex := .leaf (bucket [39439, 39451, 39667, 39679, 39769, 39829, 39847] rfl)

set_option maxRecDepth 32768 in
def bucket785 : PrimeIndex := .leaf (bucket [39901, 39937, 40039, 40087, 40111, 40237] rfl)

set_option maxRecDepth 32768 in
def bucket791 : PrimeIndex := .leaf (bucket [40351, 40357, 40459, 40507, 40591, 40759, 40819] rfl)

set_option maxRecDepth 32768 in
def bucket798 : PrimeIndex := .leaf (bucket [40927, 41011, 41077, 41131, 41281, 41491] rfl)

set_option maxRecDepth 32768 in
def bucket804 : PrimeIndex := .leaf (bucket [41539, 41611, 41617, 41719, 41761, 43691, 353641] rfl)

def primeIndex : PrimeIndex := (.fork 9901 (.fork 1753 (.fork 613 (.fork 233 (.fork 101 (.fork 41 bucket0 (.fork 67 bucket12 bucket18)) (.fork 163 bucket25 (.fork 193 bucket37 bucket43))) (.fork 433 (.fork 307 bucket50 (.fork 373 bucket62 bucket68)) (.fork 521 (.fork 463 bucket75 bucket81) (.fork 571 bucket88 bucket94)))) (.fork 1051 (.fork 823 (.fork 701 bucket101 (.fork 757 bucket113 bucket119)) (.fork 929 bucket126 (.fork 977 bucket138 bucket144))) (.fork 1327 (.fork 1181 bucket151 (.fork 1277 bucket163 bucket169)) (.fork 1489 (.fork 1423 bucket176 bucket182) (.fork 1657 bucket189 bucket195))))) (.fork 4273 (.fork 2767 (.fork 2207 (.fork 2011 bucket202 (.fork 2081 bucket214 bucket220)) (.fork 2473 bucket227 (.fork 2617 bucket239 bucket245))) (.fork 3361 (.fork 3067 bucket252 (.fork 3187 bucket264 bucket270)) (.fork 3769 (.fork 3607 bucket277 bucket283) (.fork 4057 bucket290 bucket296)))) (.fork 6961 (.fork 5479 (.fork 4801 bucket303 (.fork 4987 bucket315 bucket321)) (.fork 6229 (.fork 5851 bucket328 bucket334) (.fork 6421 bucket341 bucket347))) (.fork 8527 (.fork 7681 bucket354 (.fork 8191 bucket366 bucket372)) (.fork 9127 (.fork 8761 bucket379 bucket385) (.fork 9319 bucket392 bucket398)))))) (.fork 25759 (.fork 17761 (.fork 13681 (.fork 11887 (.fork 10789 bucket405 (.fork 11287 bucket417 bucket423)) (.fork 12967 bucket430 (.fork 13411 bucket442 bucket448))) (.fork 15667 (.fork 15091 bucket455 (.fork 15331 bucket467 bucket473)) (.fork 16651 (.fork 16087 bucket480 bucket486) (.fork 17107 bucket493 bucket499)))) (.fork 22027 (.fork 19801 (.fork 18661 bucket506 (.fork 19231 bucket518 bucket524)) (.fork 21031 (.fork 20407 bucket531 bucket537) (.fork 21589 bucket544 bucket550))) (.fork 23869 (.fork 22921 bucket557 (.fork 23509 bucket569 bucket575)) (.fork 24799 (.fork 24337 bucket582 bucket588) (.fork 25411 bucket595 bucket601))))) (.fork 32839 (.fork 28927 (.fork 27487 (.fork 26557 bucket608 (.fork 27091 bucket620 bucket626)) (.fork 28201 bucket633 (.fork 28447 bucket645 bucket651))) (.fork 30841 (.fork 29917 bucket658 (.fork 30469 bucket670 bucket676)) (.fork 31891 (.fork 31267 bucket683 bucket689) (.fork 32359 bucket696 bucket702)))) (.fork 37159 (.fork 34849 (.fork 33769 bucket709 (.fork 34141 bucket721 bucket727)) (.fork 35911 (.fork 35311 bucket734 bucket740) (.fork 36571 bucket747 bucket753))) (.fork 39901 (.fork 38377 bucket760 (.fork 39439 bucket772 bucket778)) (.fork 40927 (.fork 40351 bucket785 bucket791) (.fork 41539 bucket798 bucket804)))))))

def isPrimeB (p : Nat) : Bool := look p primeIndex

theorem isPrimeB_sound {p : Nat} (h : isPrimeB p = true) : p.Prime := look_sound p primeIndex h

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
  ps.flatMap (fun p => ((List.range 31).map (fun i => p^(i+1))).filter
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
  L ≤ 2^32 && decide ps.Nodup && u % (2^(ps.length+1)) != 0 &&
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
  have hj32 : j < 32 := by
    by_contra! hj'
    have ha : 2^32 ≤ p^32 := Nat.pow_le_pow_left (hps p hp).1.two_le 32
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


namespace Codex1052Replay
open Erdos1052Residual Codex1052Coverage Claude1052Veto

def boundedPowers (p B : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k+1, z => if Nat.blt B z then [] else z :: boundedPowers p B k (p*z)

def products (B : ℕ) : List ℕ → List ℕ
  | [] => [1]
  | p :: ps => (products B ps).flatMap (boundedPowers p B 32)

theorem mem_boundedPowers {p B j k z : ℕ} (hp : 0 < p) (hj : j < k)
    (hle : p^j*z ≤ B) : p^j*z ∈ boundedPowers p B k z := by
  induction j generalizing k z with
  | zero =>
    cases k with
    | zero => omega
    | succ k => simp_all [boundedPowers, Nat.blt_eq]
  | succ j ih =>
    cases k with
    | zero => omega
    | succ k =>
      have hz : z ≤ B := le_trans (Nat.le_mul_of_pos_left _ (Nat.pow_pos hp)) hle
      have eqn : p^(j+1)*z = p^j*(p*z) := by rw [pow_succ, Nat.mul_assoc]
      simp only [boundedPowers, Nat.blt_eq, Nat.not_lt.mpr hz, ↓reduceIte,
        List.mem_cons, eqn]
      exact Or.inr (ih (by omega) (eqn ▸ hle))

theorem mem_products {B n : ℕ} {ps : List ℕ} (hB : B < 2^32) (hn : 0 < n) (hnB : n ≤ B)
    (hps : ∀ p ∈ ps, Nat.Prime p) (hs : ∀ p, Nat.Prime p → p ∣ n → p ∈ ps) :
    n ∈ products B ps := by
  induction ps generalizing n with
  | nil =>
    have he : n = 1 := by
      by_contra he
      obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd he
      exact List.not_mem_nil (hs p hp hd)
    simp [products, he]
  | cons p ps ih =>
    have hp := hps p (List.mem_cons_self ..)
    let z := n / p ^ n.factorization p
    have hnz : p ^ n.factorization p * z = n := Nat.ordProj_mul_ordCompl_eq_self n p
    have hz := Nat.ordCompl_pos p hn.ne'
    have hmem : z ∈ products B ps := ih hz ((Nat.ordCompl_le n p).trans hnB)
      (fun r hr => hps r (List.mem_cons_of_mem _ hr)) (by
        intro r hr hd
        have hm := hs r hr (hd.trans (Nat.ordCompl_dvd n p))
        rcases List.mem_cons.mp hm with he | he
        · subst r
          exact (Nat.not_dvd_ordCompl hp hn.ne' hd).elim
        · exact he)
    have hj : n.factorization p < 32 := by
      by_contra! h
      have h₁ := Nat.pow_le_pow_left hp.two_le 32
      have h₂ := Nat.pow_le_pow_right hp.pos h
      have h₃ := Nat.ordProj_le p hn.ne'
      change p ^ n.factorization p ≤ n at h₃
      omega
    apply List.mem_flatMap.mpr
    exact ⟨z,hmem,hnz ▸ mem_boundedPowers hp.pos hj (hnz.symm ▸ hnB)⟩

def oneslot (lo L : ℕ) (ps up : List ℕ) :=
  saturated lo L ps ++ (((products L (up ++ ps)).map (fun n => n-1)).filter
    (fun q => lo ≤ q && Nat.blt q L))

def oneOk (u v L : ℕ) (ps up : List ℕ) :=
  Nat.blt L (2^32) && decide ps.Nodup && u % 2^(ps.length+2) != 0 &&
    ps.all (fun p => isPrimeB p && v % p == 0) && up.all isPrimeB &&
    up.prod^32 % u == 0

theorem prime_list_prod {p : ℕ} (hp : p.Prime) {xs : List ℕ}
    (hs : ∀ r ∈ xs, Nat.Prime r) (hd : p ∣ xs.prod) : p ∈ xs := by
  induction xs with
  | nil => exact (hp.not_dvd_one hd).elim
  | cons r rs ih =>
    rcases hp.dvd_mul.mp (show p ∣ r*rs.prod from hd) with h | h
    · exact List.mem_cons.mpr (.inl ((Nat.prime_dvd_prime_iff_eq hp (hs r (by simp))).mp h))
    · exact List.mem_cons_of_mem _ (ih (fun t ht => hs t (List.mem_cons_of_mem _ ht)) h)

theorem oneBand {M u v lo L : ℕ} {ps up : List ℕ} (hok : oneOk u v L ps up = true)
    (c : Cover M u v (oneslot lo L ps up)) : Band M u v lo L := by
  simp only [oneOk, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, beq_iff_eq,
    Nat.blt_eq, List.all_eq_true] at hok
  obtain ⟨⟨⟨⟨⟨hL,hnd⟩,hb⟩,hps⟩,hup⟩,hupm⟩ := hok
  intro S h hc q hq hlo hlt
  apply c S h hc q hq
  apply List.mem_append.mpr
  by_cases hf : ∃ p ∈ ps, p ∣ q
  · left
    obtain ⟨p,hp,hd⟩ := hf
    have hprime := isPrimeB_sound (hps p hp).1
    obtain ⟨r,j,hr,hj,he⟩ := (isPrimePow_nat_iff q).mp (h.hpp q hq)
    have eqp := (Nat.prime_dvd_prime_iff_eq hprime hr).mp (hprime.dvd_of_dvd_pow (he ▸ hd))
    subst r
    have hj32 : j < 32 := by
      by_contra! hge
      have := Nat.pow_le_pow_left hprime.two_le 32
      have := Nat.pow_le_pow_right hprime.pos hge
      omega
    apply List.mem_flatMap.mpr
    refine ⟨p,hp,List.mem_filter.mpr ⟨List.mem_map.mpr ⟨j-1,List.mem_range.mpr (by omega),?_⟩,?_⟩⟩
    · simpa [Nat.sub_add_cancel hj] using he
    · simp [hlo,hlt]
  · right
    apply List.mem_filter.mpr
    refine ⟨List.mem_map.mpr ⟨q+1,?_,by simp⟩, by simp [hlo,hlt,Nat.blt_eq]⟩
    apply mem_products hL (by omega) (by omega)
    · intro p hp
      cases List.mem_append.mp hp with
      | inl hr => exact isPrimeB_sound (hup p hr)
      | inr hr => exact isPrimeB_sound (hps p hr).1
    · intro p hp hd
      by_cases hpu : p ∣ u
      · exact List.mem_append_left _ (prime_list_prod hp (fun r hr => isPrimeB_sound (hup r hr))
          (hp.dvd_of_dvd_pow (hpu.trans (Nat.dvd_of_mod_eq_zero hupm))))
      by_contra hn
      have hnp : p ∉ ps := fun hz => hn (List.mem_append_right _ hz)
      have hcard := h.card_le_of_not_dvd (b := ps.length+1) (fun hd => hb (Nat.mod_eq_zero_of_dvd hd))
      have hdprod : p ∣ ∏ r ∈ S, r := by
        have h1 : p ∣ u*(∏ r ∈ S, r) := by
          rw [h.huv]
          exact (hd.trans (Finset.dvd_prod_of_mem (fun r => r+1) hq)).mul_left _
        exact (hp.dvd_mul.mp h1).resolve_left hpu
      obtain ⟨r,hr,hpr⟩ := (Prime.dvd_finsetProd_iff hp.prime _).mp hdprod
      have hprq : r ≠ q := by
        rintro rfl
        exact hp.not_dvd_one ((Nat.dvd_add_iff_right hpr).mpr hd)
      have hc' := length_le_card h (S.erase q) (Finset.erase_subset _ _) (p::ps)
        (List.nodup_cons.mpr ⟨hnp,hnd⟩) (by
          intro t ht
          rcases List.mem_cons.mp ht with rfl | ht
          · exact ⟨hp,r,Finset.mem_erase.mpr ⟨hprq,hr⟩,hpr⟩
          · have hpt := isPrimeB_sound (hps t ht).1
            have hdvd : t^1 ∣ v := by simpa using Nat.dvd_of_mod_eq_zero (hps t ht).2
            obtain ⟨w,hw,j,hj,he⟩ := h.forced_component hpt (by decide : 1 ≤ 1) hdvd
            have htw : t ∣ w := he ▸ dvd_pow_self t (by omega)
            exact ⟨hpt,w,Finset.mem_erase.mpr ⟨fun eq => hf ⟨t,ht,eq ▸ htw⟩,hw⟩,htw⟩)
      have := Finset.card_erase_lt_of_mem hq
      simp only [List.length_cons] at hc'
      omega

end Codex1052Replay

namespace Codex1052Replay
open Erdos1052Residual Codex1052Coverage Claude1052Veto

def coarseFactors : List ℕ := [111546435, 14422893781144475428099, 9823972789433423]

def quick (M u v q : ℕ) : Bool :=
  let x := u*q
  let y := v*(q+1)
  let g := x.gcd y
  M.gcd q == 1 && u % ((M*M).gcd (q+1)) == 0 &&
    (x == y || ((x/g) % 2 == 0 && (M*q).gcd (y/g) == 1)) &&
    coarseFactors.all (fun w => !(veto M u v q (.composite (w.gcd q))))

theorem quick_sound {S : Finset ℕ} {M u v q : ℕ} (h : Residual S u v) (hq : q ∈ S)
    (hc : ∀ r ∈ S, M.Coprime r) : quick M u v q = true := by
  simp only [quick, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, List.all_eq_true,
    Bool.not_eq_true']
  have hq1 : q+1 ∣ u * ∏ r ∈ S, r := by
    rw [h.huv]
    exact (Finset.dvd_prod_of_mem (fun r => r+1) hq).mul_left _
  have hgcd : (M*M).gcd (q+1) ∣ u :=
    ((Nat.Coprime.prod_right (fun r hr => (hc r hr).mul_left (hc r hr))).coprime_dvd_left
      (Nat.gcd_dvd_left _ _)).dvd_of_dvd_mul_right ((Nat.gcd_dvd_right _ _).trans hq1)
  refine ⟨⟨⟨hc q hq, Nat.mod_eq_zero_of_dvd hgcd⟩, ?_⟩, ?_⟩
  · by_cases he : u*q = v*(q+1)
    · exact Or.inl he
    · right
      have h' := residual_erase h hq
      have hcop := coprime_mul_erase h hq hc
      have hnon : (S.erase q).Nonempty := by
        by_contra! hempty
        exact he (by simpa [hempty] using erase_eq h hq)
      have htwo := h'.two_pow_card_dvd
      have dvd2 : 2 ∣ (u*q) / (u*q).gcd (v*(q+1)) :=
        (dvd_pow_self 2 (Finset.card_pos.mpr hnon).ne').trans htwo
      exact ⟨Nat.mod_eq_zero_of_dvd dvd2,
        (Nat.Coprime.prod_right hcop).coprime_dvd_right h'.dvd_prod⟩
  · intro x _
    exact Bool.eq_false_iff.mpr (veto_sound h hq hc _)

theorem filtered {M u v : ℕ} {qs : List ℕ} (c : Cover M u v (qs.filter (quick M u v))) :
    Cover M u v qs := by
  intro S h hc q hq hmem
  exact c S h hc q hq (List.mem_filter.mpr ⟨hmem,quick_sound h hq hc⟩)

def residues : List ℕ := [1, 31, 37, 43, 61, 67, 73, 103, 121, 127, 151, 157, 163, 187, 193]

def offsets (lo L : ℕ) := residues.flatMap (fun r =>
  ((List.range (L/210+1-lo/210)).map (fun k => r+210*(k+lo/210))).filter
    (fun q => Nat.ble lo q && Nat.blt q L))

theorem offsetsBand {M u v lo L : ℕ} (hd : 210 ∣ M) (hu : Nat.Coprime 105 u)
    (c : Cover M u v (offsets lo L)) : Band M u v lo L := by
  intro S h hc q hq hlo hlt
  apply c S h hc q hq
  have hdiv : 105 ∣ M := dvd_trans (by decide : 105 ∣ 210) hd
  have hcp := (hc q hq).coprime_dvd_left hdiv
  have hq1 : q+1 ∣ u * ∏ r ∈ S, r := by
    rw [h.huv]
    exact (Finset.dvd_prod_of_mem (fun r => r+1) hq).mul_left _
  have hg : Nat.gcd 105 (q+1) ∣ u :=
    ((Nat.Coprime.prod_right (fun r hr => (hc r hr).coprime_dvd_left hdiv)).coprime_dvd_left
      (Nat.gcd_dvd_left 105 (q+1))).dvd_of_dvd_mul_right ((Nat.gcd_dvd_right _ _).trans hq1)
  have hh := Nat.dvd_gcd (Nat.gcd_dvd_left 105 (q+1)) hg
  rw [show Nat.gcd 105 u = 1 from hu] at hh
  have h1 : Nat.Coprime 105 (q+1) := Nat.dvd_one.mp hh
  have hcprod := (hcp.mul_right h1).symm
  have hm := (Nat.mod_modEq q 210).of_dvd (by decide : 105 ∣ 210)
  have hgcd := (hm.mul (hm.add (Nat.ModEq.refl 1))).gcd_eq
  have hg1 : (q%210*((q%210)+1)).gcd 105 = 1 := hgcd.trans hcprod
  have hodd : q%210%2 = 1 := by have := Nat.odd_iff.mp (h.hodd q hq); omega
  have table : ((List.range 210).filter (fun r => r%2 == 1 && (r*(r+1)).gcd 105 == 1)) =
      residues := by rfl
  have hr : q%210 ∈ residues := by
    rw [← table]
    exact List.mem_filter.mpr ⟨List.mem_range.mpr (Nat.mod_lt q (by decide)), by simp [hodd,hg1]⟩
  apply List.mem_flatMap.mpr
  refine ⟨q%210,hr,List.mem_filter.mpr ⟨List.mem_map.mpr ⟨q/210-lo/210,
    List.mem_range.mpr (by omega), by omega⟩, by simp [Nat.ble_eq,Nat.blt_eq,hlo,hlt]⟩⟩

inductive Window where
  | odds | wheel | powers | smooth (up : List ℕ)

def Window.ok (w : Window) (ps : List ℕ) (M u v lo L : ℕ) : Bool :=
  match w with
  | .wheel => M % 210 == 0 && Nat.gcd 105 u == 1
  | .odds => lo % 2 == 1
  | .powers => satOk u v L ps
  | .smooth up => oneOk u v L ps up

def Window.values (w : Window) (ps : List ℕ) (lo L : ℕ) : List ℕ :=
  match w with
  | .wheel => offsets lo L
  | .odds => dense lo L
  | .powers => saturated lo L ps
  | .smooth up => oneslot lo L ps up

def hintReject (M u v q : ℕ) (ds : List ℕ) : Bool :=
  match ds with
  | [] => false
  | [r] => veto M u v q (.composite r)
  | _::_::_ =>
    let x := u*q
    let y := v*(q+1)
    let g := x.gcd y
    (x/g) % 2^ds.length != 0 && decide (ds.Pairwise Nat.Coprime) &&
      ds.all (fun d => Nat.blt 1 d && (y/g) % d == 0)

theorem hintReject_sound {M u v q : ℕ} {S : Finset ℕ} (h : Residual S u v)
    (hq : q ∈ S) (hc : ∀ r ∈ S, M.Coprime r) (ds : List ℕ)
    (ht : hintReject M u v q ds = true) : False := by
  match ds with
  | [] => simp [hintReject] at ht
  | [r] => exact veto_sound h hq hc (.composite r) ht
  | a::b::rs =>
    let ds := a::b::rs
    have h' := residual_erase h hq
    have hh : ((u*q / (u*q).gcd (v*(q+1))) % 2^ds.length ≠ 0 ∧ ds.Pairwise Nat.Coprime) ∧
        ∀ d ∈ ds, 1 < d ∧ v*(q+1) / (u*q).gcd (v*(q+1)) % d = 0 := by
      simpa only [hintReject, ds, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
        Nat.blt_eq, beq_iff_eq, bne_iff_ne] using ht
    have nodup : (ds.map Nat.minFac).Nodup := List.pairwise_map.mpr (hh.1.2.imp_of_mem (by
      intro i j hi hj hij he
      have hp := Nat.minFac_prime (show i ≠ 1 by have := (hh.2 i hi).1; omega)
      apply hp.not_dvd_one
      have hg := Nat.dvd_gcd (Nat.minFac_dvd i) (he ▸ Nat.minFac_dvd j)
      simpa [show i.gcd j = 1 from hij] using hg))
    have hlen := length_le_card h' _ (Finset.Subset.refl _) (ds.map Nat.minFac) nodup (by
      intro p hp
      obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hp
      have hpd := Nat.minFac_prime (show d ≠ 1 by have := (hh.2 d hd).1; omega)
      have hdvd := (Nat.minFac_dvd d).trans (Nat.dvd_of_mod_eq_zero (hh.2 d hd).2)
      exact ⟨hpd, (Prime.dvd_finsetProd_iff hpd.prime _).mp (hdvd.trans h'.dvd_prod)⟩)
    rw [List.length_map] at hlen
    exact hh.1.1 (Nat.mod_eq_zero_of_dvd ((pow_dvd_pow 2 hlen).trans h'.two_pow_card_dvd))

def hinted (M u v : ℕ) : List ℕ → List (List ℕ) → List ℕ
  | [], _ => []
  | qs, [] => qs
  | q::qs, d::ds =>
    if hintReject M u v q d then hinted M u v qs ds else q :: hinted M u v qs ds

def checkedValues (M u v : ℕ) (qs : List ℕ) (hints : List (List ℕ)) :=
  hinted M u v (qs.filter (quick M u v)) hints

theorem hintedCover {M u v : ℕ} {qs xs : List ℕ} {ds : List (List ℕ)}
    (eqn : checkedValues M u v qs ds = xs) (kids : Kids M u v xs) : Cover M u v qs := by
  apply filtered
  intro S h hc q hq hmem
  apply kids q
  rw [← eqn]
  clear eqn kids
  unfold checkedValues
  generalize qs.filter (quick M u v) = vs at hmem ⊢
  induction vs generalizing ds with
  | nil => simp at hmem
  | cons v' vs ih =>
    cases ds with
    | nil => exact hmem
    | cons r rs =>
      simp only [hinted]
      rcases List.mem_cons.mp hmem with rfl | hm
      · have hf := Bool.eq_false_iff.mpr (hintReject_sound h hq hc r)
        simp [hf]
      · split
        · exact ih hm
        · exact List.mem_cons_of_mem _ (ih hm)

theorem windowBand {M u v l r : ℕ} (ps : List ℕ) (w : Window) (hints : List (List ℕ))
    (hw : w.ok ps M u v l r = true) {xs : List ℕ}
    (eqn : checkedValues M u v (w.values ps l r) hints = xs) (kids : Kids M u v xs) :
    Band M u v l r := by
  have cover := hintedCover eqn kids
  cases w with
  | wheel =>
    simp only [Window.ok, Bool.and_eq_true, beq_iff_eq] at hw
    exact offsetsBand (Nat.dvd_of_mod_eq_zero hw.1) hw.2 cover
  | odds => exact denseBand (Nat.odd_iff.mpr (by simpa [Window.ok] using hw)) cover
  | powers => exact satBand hw cover
  | smooth up => exact oneBand hw cover

def lowerOk (lo low u v : ℕ) : Bool := low ≤ lo || low % 2 == 1 && Nat.blt ((low-2)*(u-v)) v

theorem lowerOk_sound {lo low u v : ℕ} (h : lowerOk lo low u v = true) :
    low ≤ lo ∨ Odd low ∧ (low-2)*(u-v)<v := by
  simpa only [lowerOk, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    Nat.odd_iff, beq_iff_eq, Nat.blt_eq] using h

def factorExponent (p v : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, f, _ => f
  | k+1, f, n => if v % (p*n) == 0 then factorExponent p v k (f+1) (p*n) else f

def reachExponent (p L : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, j, _ => j
  | k+1, j, n => if Nat.blt n L then reachExponent p L k (j+1) (p*n) else j

def makeFacts (v L : ℕ) (ps : List ℕ) : List Fact := ps.map (fun p =>
  let f := factorExponent p v 31 1 p
  (p,f,reachExponent p L 31 f (p^f)))

theorem splitChecked {M lo u v : ℕ} (L b low : ℕ) (ps : List ℕ)
    (hu : Nat.blt v u = true) (hg : gate u v L b (makeFacts v L ps) = true)
    (hl : lowerOk lo low u v = true) (h : Band M u v low L) : Row M lo u v :=
  split (Nat.blt_eq.mp hu) hg (narrow (lowerOk_sound hl) h)

theorem branch {M lo u v : ℕ} (L b low : ℕ) (ps : List ℕ) (w : Window)
    (hints : List (List ℕ)) {xs : List ℕ}
    (hu : Nat.blt v u = true) (hg : gate u v L b (makeFacts v L ps) = true)
    (hl : lowerOk lo low u v = true) (hw : w.ok ps M u v low L = true)
    (eqn : checkedValues M u v (w.values ps low L) hints = xs)
    (kids : Kids M u v xs) : Row M lo u v :=
  splitChecked L b low ps hu hg hl (windowBand _ w hints hw eqn kids)

theorem emptyBand {M u v l r : ℕ} (he : Nat.ble r l = true) : Band M u v l r := by
  intro _ _ _ q _ hl hr
  have := Nat.ble_eq.mp he
  omega

theorem close {M lo u v : ℕ} (b : ℕ) (ps : List ℕ) (hg : gate u v lo b (makeFacts v lo ps) = true) :
    Row M lo u v := bound hg

end Codex1052Replay
namespace Codex1052Replay.Layer14
open Erdos1052Residual Codex1052Coverage
theorem noKids {M u v : ℕ} : Kids M u v [] := knil M u v
theorem r2 : Row 148979691731597475840 22719 1385599811491792 1385584708774249 := branch 94250 4 91745 [29,37,113,307] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r4 : Row 233421409860577935360 35595 166996773309136 166992293891359 := branch 50654 4 37281 [29,37,113,307] .powers [[19,29,31,43]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r5 : Row 63078936604406661120 8763 45128589031312 45124708410637 := branch 12770 4 11629 [29,37,113,337] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r8 : Row 58098354406998097920 25539 18632733735824 18632609445701 := branch 177242 4 149913 [37,113,421,829] .powers [[17,37,113,401]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r11 : Row 18147529571441786880 6555 200693016784 200692837417 := branch 1442898 4 1118895 [37,113,421,1009] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r17 : Row 22250292826066206720 6555 246065359696 246042655981 := branch 12770 4 10839 [37,113,421,1237] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r19 : Row 22682162642342461440 6555 19295491984 19293563161 := branch 12770 4 10003 [37,97,113,421] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r20 : Row 24842038956827688960 7179 612853446224 612784054733 := branch 9410 4 8831 [37,97,113,421] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r22 : Row 24085739545240289280 6555 20489501008 20486979439 := branch 10610 4 8125 [37,103,113,421] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r23 : Row 28011204192625704960 7623 691036796624 690936979133 := branch 10610 4 7623 [37,103,113,421] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r24 : Row 25489316448138117120 6555 21683510032 21680395717 := branch 11882 4 6963 [37,109,113,421] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r26 : Row 54877794894935900160 22803 44767665808 44765009551 := branch 24390 4 22803 [29,37,113,439] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r27 : Row 52926299804705832960 25539 37865083994896 37865023959817 := branch 707282 4 630715 [29,37,113,661] .powers [[37,113,661,353641]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r29 : Row 17035760068186030080 6555 12187900689808 12187394280829 := branch 24390 4 24067 [29,37,113,829] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r30 : Row 13010011107970007040 4935 9307757489104 9307756963111 := branch 20511150 4 17695591 [29,37,113,2467] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r31 : Row 13073307330672476160 4959 9353041531216 9353031824707 := branch 1442898 4 963585 [29,37,67,113] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r49 : Row 16396359022552104960 6219 11730453742096 11729962058497 := branch 24390 4 23857 [29,37,113,3109] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r50 : Row 16459655245254574080 6243 11775737784208 11775236920093 := branch 24390 4 23511 [29,37,113,3121] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r51 : Row 16554599579308277760 6279 162241970512 162234920719 := branch 24390 4 23013 [29,37,43,113] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r52 : Row 16712840136064450560 6339 11956873952656 11956336366477 := branch 24390 4 22241 [29,37,113,3169] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r53 : Row 16776136358766919680 6363 12002157994768 12001611228073 := branch 24390 4 21951 [29,37,113,3181] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r54 : Row 16807784470118154240 6375 12024800015824 12024248658871 := branch 24390 4 21809 [29,37,113,3187] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r55 : Row 17282506140386672640 6555 12364430331664 12363810120841 := branch 35319 4 19935 [29,37,113] (.smooth [2,31,41,73,6553]) [[]] (xs:=[25537]) rfl rfl rfl rfl rfl (kcons (splitChecked 50654 3 90877 [29,37,113] rfl rfl rfl (emptyBand rfl)) noKids)
theorem r56 : Row 17504042919845314560 6639 12522924479056 12522272136427 := branch 24390 4 19197 [29,37,113,3319] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r57 : Row 17567339142547783680 6663 12568208521168 12567546998023 := branch 24390 4 18999 [29,37,113,3331] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r58 : Row 17883820256060129280 6783 12794628731728 12793921306003 := branch 24390 4 18087 [29,37,113,3391] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r59 : Row 18358541926328647680 6963 13134259047568 13133482767973 := branch 24390 4 16919 [29,37,59,113] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r60 : Row 18453486260382351360 6999 13202185110736 13201395060367 := branch 24390 4 16711 [29,37,113,3499] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r61 : Row 18611726817138524160 7059 13315395216016 13314582214357 := branch 24390 4 16379 [29,37,113,3529] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r71 : Row 20763798389022474240 7875 479195246704 479158951891 := branch 16130 4 13203 [29,37,113,127] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r73 : Row 21238520059290992640 8055 15194682963664 15193488970591 := branch 12770 4 12725 [29,37,113,4027] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r74 : Row 21365112504695930880 8103 15285251047888 15284038693783 := branch 12770 4 12607 [29,37,113,4051] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r75 : Row 21681593618208276480 8223 15511671258448 15510413001763 := branch 12770 4 12327 [29,37,113,4111] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r76 : Row 21934778509018152960 8319 15692807426896 15691512448147 := branch 12770 4 12119 [29,37,113,4159] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r77 : Row 22029722843071856640 8355 15760733490064 15759424740541 := branch 12770 4 12043 [29,37,113,4177] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r78 : Row 22314555845232967680 8463 15964511679568 15963161617723 := branch 12770 4 11825 [29,37,113,4231] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r79 : Row 22330379900908584960 8469 109423511576 109414248857 := branch 12770 3 11813 [29,37,113] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r80 : Row 22472796401989140480 8523 16077721784848 16076348771713 := branch 12770 4 11709 [29,37,113,4261] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r81 : Row 22789277515501486080 8643 16304141995408 16302723079693 := branch 12770 4 11491 [29,37,113,149] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r82 : Row 22884221849555189760 8679 16372068058576 16370635372087 := branch 12770 4 11427 [29,37,113,4339] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r83 : Row 22979166183608893440 8715 16439994121744 16438547664481 := branch 12770 4 11365 [29,37,113,4357] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r84 : Row 23453887853877411840 8895 16779624437584 16778109126451 := branch 12770 4 11073 [29,37,113,4447] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r85 : Row 23770368967389757440 9015 17006044648144 17004483434431 := branch 12770 4 10893 [29,37,113,4507] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r86 : Row 24086850080902103040 9135 17232464858704 17230857742411 := branch 12770 4 10723 [29,37,113,4567] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r87 : Row 24213442526307041280 9183 17323032942928 17321407465603 := branch 12770 4 10657 [29,37,113,4591] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r88 : Row 24371683083063214080 9243 17436243048208 17434594619593 := branch 12770 4 10577 [29,37,113,4621] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r89 : Row 24466627417116917760 9279 17504169111376 17502506911987 := branch 12770 4 10531 [29,37,113,4639] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r90 : Row 24783108530629263360 9399 17730589321936 17728881219967 := branch 16130 4 10381 [29,37,113,127] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r91 : Row 25321126423600250880 9603 18115503679888 18113717543533 := branch 12770 4 10143 [29,37,113,4801] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r92 : Row 25479366980356423680 9663 18228713785168 18226904697523 := branch 12770 4 10077 [29,37,113,4831] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r93 : Row 25637607537112596480 9723 18341923890448 18340091851513 := branch 12770 4 10011 [29,37,113,4861] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r94 : Row 25669255648463831040 9735 592405351984 592346105881 := branch 24390 4 9999 [29,37,113,157] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r95 : Row 25795848093868769280 9783 252810054736 252784643911 := branch 12770 4 9949 [29,37,67,113] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r96 : Row 25890792427922472960 9819 18523060058896 18521191297897 := branch 12770 4 9911 [29,37,113,4909] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r97 : Row 26112329207381114880 9903 18681554206288 18679653313483 := branch 12770 4 9903 [29,37,113,4951] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r98 : Row 26302217875488522240 9975 18817406332624 18815477898271 := branch 12770 4 9975 [29,37,113,4987] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r99 : Row 26903531991161978880 10203 19247604732688 19245589083433 := branch 12770 4 10203 [29,37,113,5101] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r100 : Row 27251661216025559040 10335 19496666964304 19494600822211 := branch 12770 4 10335 [29,37,113,5167] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r101 : Row 27314957438728028160 10359 19541951006416 19539875683807 := branch 12770 4 10359 [29,37,113,5179] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r102 : Row 27568142329537904640 10455 19723087174864 19720975130191 := branch 12770 4 10455 [29,37,113,5227] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r103 : Row 28580881892777410560 10839 20447631848656 20445372915727 := branch 12770 4 10839 [29,37,113,5419] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r104 : Row 28644178115479879680 10863 20492915890768 20490647777323 := branch 12770 4 10863 [29,37,113,5431] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r105 : Row 28897363006289756160 10959 20674052059216 20671747223707 := branch 12770 4 10959 [29,37,113,5479] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r106 : Row 29308788453855805440 11115 20968398332944 20966033824081 := branch 12770 4 11115 [29,37,113,5557] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r107 : Row 29435380899260743680 11163 21058966417168 21056583547273 := branch 12770 4 11163 [29,37,113,5581] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r108 : Row 29467029010611978240 11175 21081608438224 21079220978071 := branch 12770 4 11175 [29,37,113,151] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r109 : Row 29846806346826792960 11319 21353312690896 21350870147647 := branch 12770 4 11319 [29,37,113,5659] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r110 : Row 30321528017095311360 11499 21692943006736 21690431609617 := branch 12770 4 11499 [29,37,113,5749] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r111 : Row 30638009130607656960 11619 21919363217296 21916805917597 := branch 12770 4 11619 [29,37,113,157] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r112 : Row 30796249687363829760 11679 22032573322576 22029993071587 := branch 12770 4 11679 [29,37,113,5839] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r113 : Row 30859545910066298880 11703 22077857364688 22075267933183 := branch 12770 4 11703 [29,37,113,5851] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r114 : Row 31571628415469076480 11973 3773354968 3772905133 := branch 12770 3 11973 [29,37,113] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r115 : Row 31840637361954570240 12075 22779760017424 22777028287921 := branch 12770 4 12075 [29,37,113,6037] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r116 : Row 32062174141413212160 12159 22938254164816 22935490303507 := branch 12770 4 12159 [29,37,113,6079] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r117 : Row 32283710920871854080 12243 23096748312208 23093952319093 := branch 12770 4 12243 [29,37,113,6121] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r118 : Row 32441951477628026880 12303 23209958417488 23207139473083 := branch 12770 4 12303 [29,37,113,6151] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r119 : Row 32758432591140372480 12423 23436378628048 23433513781063 := branch 12770 4 12423 [29,37,113,6211] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r120 : Row 32790080702491607040 12435 23459020649104 23456151211861 := branch 12770 4 12435 [29,37,113,6217] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r121 : Row 32853376925194076160 12459 23504304691216 23501426073457 := branch 12770 4 12459 [29,37,113,6229] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r122 : Row 33074913704652718080 12543 23662798838608 23659888089043 := branch 12770 4 12543 [29,37,113,6271] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r123 : Row 33106561816003952640 12555 23685440859664 23682525519841 := branch 12770 4 12555 [29,37,113,6277] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r124 : Row 33233154261408890880 12603 23776008943888 23773075243033 := branch 12770 4 12603 [29,37,113,6301] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r125 : Row 33549635374921236480 12723 24002429154448 23999449551013 := branch 12770 4 12723 [29,37,113,6361] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r126 : Row 33644579708974940160 12759 24070355217616 24067361843407 := branch 12770 4 12759 [29,37,113,6379] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r139 : Row 19256474717991813120 6555 13776667466512 13775136840937 := branch 12770 4 9001 [29,37,113,937] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r140 : Row 19873339898493419520 6555 14217991571152 14216176440967 := branch 12770 4 7833 [29,37,113,967] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r141 : Row 14326372974458388480 4275 4796220304 4795761697 := branch 12770 4 10459 [29,37,113,1069] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r146 : Row 11443702586931363840 3183 264102346864 264089900671 := branch 24390 4 21219 [29,37,43,113] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r147 : Row 11573213210360954880 3219 267091244848 267077718529 := branch 24390 4 19747 [29,37,113,1609] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r148 : Row 11702723833790545920 3255 270080142832 270065536387 := branch 24390 4 18491 [29,37,113,1627] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r149 : Row 11918574872839864320 3315 275061639472 275045232817 := branch 24390 4 16765 [29,37,113,1657] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r150 : Row 12091255704079319040 3363 279046836784 279028989961 := branch 24390 4 15635 [29,37,41,113] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r153 : Row 13300021522755502080 3699 306943217968 306915289969 := branch 12770 4 10991 [29,37,43,113] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r154 : Row 13386361938375229440 3723 308935816624 308907168541 := branch 12770 4 10783 [29,37,113,1861] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r155 : Row 13429532146185093120 3735 309932115952 309903107827 := branch 12770 4 10685 [29,37,113,1867] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r156 : Row 14465617133621821440 4023 333843299824 333805650691 := branch 12770 4 8867 [29,37,113,2011] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r157 : Row 14595127757051412480 4059 336832197808 336793468549 := branch 12770 4 8697 [29,37,113,2029] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r158 : Row 14940489419530321920 4155 11122664272 11121322027 := branch 12770 4 8287 [29,37,67,113] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r159 : Row 15026829835150049280 4179 346795191088 346752861409 := branch 12770 4 8193 [29,37,113,2089] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r160 : Row 15329021289819095040 4263 353769286384 353724436411 := branch 12770 4 7887 [29,37,113,2131] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r161 : Row 15372191497628958720 4275 354765585712 354720375697 := branch 12770 4 7847 [29,37,113,2137] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r162 : Row 15674382952298004480 4359 361739681008 361691950699 := branch 12770 4 7579 [29,37,113,2179] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r163 : Row 15976574406967050240 4443 368713776304 368663525701 := branch 12770 4 7337 [29,37,113,2221] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r167 : Row 17314850849072824320 4815 399599055472 399537643567 := branch 6890 4 6507 [29,37,83,113] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r174 : Row 18696297498988462080 5199 431480633968 431407700719 := branch 12168 4 5917 [23,29,37,113] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r180 : Row 21070658928530964480 5859 486277097008 486184361449 := branch 10202 4 5859 [29,37,101,113] .powers [[29,37,113,5101]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r191 : Row 23574530981503057920 6555 544062458032 543948840037 := branch 12770 4 6555 [29,37,113] (.smooth [2,31,73,2293,6553]) [[29,37,113]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r198 : Row 25819381787615969280 7179 595870023088 595737682909 := branch 9410 4 7179 [29,37,97,113] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r220 : Row 12534197474311618560 3363 8967345949456 8966634299017 := branch 12770 4 12601 [29,37,41,113] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r221 : Row 17929925725250273280 6555 166758981819664 166744358116207 := branch 12770 4 11403 [29,37,113,499] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r223 : Row 9751243613132636160 3183 6976336147216 6976101590917 := branch 50654 4 29743 [29,37,43,113] .powers [[19,29,31,43]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r224 : Row 10303027281904680960 3363 4384948816 4384727587 := branch 24390 4 19821 [29,37,43,113] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r226 : Row 10635085457507696640 3363 58841537872 58836925993 := branch 12770 4 12759 [29,37,113,577] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r227 : Row 11077829691645050880 3363 61291142224 61284215809 := branch 12770 4 8849 [29,37,113,601] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r228 : Row 11188515750179389440 3363 61903543312 61896038263 := branch 12770 4 8249 [29,37,113,607] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r231 : Row 11409887867248066560 3363 63128345488 63119683171 := branch 12770 4 7287 [29,37,113,619] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r233 : Row 9008780896781352960 2379 2043585968528 2043385025951 := branch 12770 4 10169 [29,37,113,691] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r235 : Row 11357195902459330560 2379 198177640016 198128504687 := branch 4490 4 4033 [29,37,67,113] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r242 : Row 4457173188517969920 6243 524738781424 524681849617 := branch 12770 4 9217 [29,61,113,3121] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r244 : Row 3245534520570101760 3723 38064820816 38060719777 := branch 12770 4 9281 [29,79,113,1861] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r246 : Row 1762472951179100160 2379 4875683384 4875287933 := branch 12770 3 12329 [29,61,113] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r249 : Row 1542774221066158080 6555 118584451024 118566306889 := branch 12770 4 6555 [29,61,113,181] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r251 : Row 461535182770421760 1683 35475635728 35471922547 := branch 12770 4 9553 [29,61,113,211] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r252 : Row 501001374171217920 1683 38509181776 38497963333 := branch 3722 4 3433 [29,61,113,229] .powers [[29,113,229,1861]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r255 : Row 433870501707202560 1155 57797584 57770233 := branch 3722 4 2113 [17,29,61,113] .powers [[17,29,113,1861]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r262 : Row 527077390381301760 963 107462864 107372261 := branch 1370 4 1187 [37,61,113,421] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r272 : Row 356550954227220480 1683 21121886032 21118898491 := branch 9410 4 7069 [29,79,97,113] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r273 : Row 435454556233482240 2055 1984314832 1983820429 := branch 6242 4 4013 [29,79,97,113] .powers [[29,97,113,3121]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r274 : Row 534720378112327680 2523 2436657424 2435830147 := branch 6242 4 2945 [29,79,97,113] .powers [[29,97,113,3121]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r275 : Row 239931706945781760 843 182775632 182708909 := branch 6242 4 2739 [79,97,113,211] .powers [[97,113,211,3121]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r279 : Row 3215916449600225280 1343919 29909937217264 29909896980869 := branch 1419858 4 1343919 [17,29,47,113] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r286 : Row 77168728303779840 30639 717715106992 717714589811 := branch 1442898 4 1387745 [17,29,113,15319] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r287 : Row 77229179701739520 30663 718277340976 718276805039 := branch 1442898 4 1340227 [17,29,113,15331] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r288 : Row 77319856798679040 30699 719120691952 719120127881 := branch 1442898 4 1274877 [17,29,113,15349] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r289 : Row 77531436691537920 30783 721088510896 721087881179 := branch 1419858 4 1145099 [17,29,113,15391] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r290 : Row 77712790885416960 30855 722775212848 722774526863 := branch 1419858 4 1053631 [17,29,113,15427] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r291 : Row 78287079166033920 31083 728116435696 728115571529 := branch 1419858 4 842565 [17,29,113,15541] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r292 : Row 78680013252771840 31239 731770956592 731769970511 := branch 1419858 4 742101 [17,29,113,15619] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r293 : Row 78891593145630720 31323 733738775536 733737723809 := branch 1419858 4 697651 [17,29,113,15661] .powers [[17,113,15661,353641]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r294 : Row 78921818844610560 31335 734019892528 734018831423 := branch 1419858 4 691751 [17,29,113,15667] .powers [[17,113,15667,353641]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r295 : Row 78982270242570240 31359 734582126512 734581046651 := branch 707282 4 680257 [17,29,113,15679] .powers [[17,113,15679,353641]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r296 : Row 79284527232368640 31479 737393296432 737392122791 := branch 707282 4 628295 [17,29,113,15739] .powers [[17,113,15739,353641]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r297 : Row 79526332824207360 31575 739642232368 739640983703 := branch 707282 4 592347 [17,29,113,15787] .powers [[17,113,15787,353641]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r298 : Row 80281975298703360 31875 746670157168 746668674053 := branch 707282 4 503447 [17,29,113,15937] .powers [[17,113,15937,353641]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r300 : Row 80554006589521920 31983 749200210096 749198642579 := branch 707282 4 477953 [17,29,113,15991] .powers [[17,113,15991,353641]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r301 : Row 81037617773199360 32175 753698081968 753696364403 := branch 707282 4 438817 [17,29,113,16087] .powers [[17,113,16087,353641]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r302 : Row 81249197666058240 32259 755665900912 755664117701 := branch 707282 4 423767 [17,29,113,127] .powers [[17,113,127,353641]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r303 : Row 81551454655856640 32379 758477070832 758475193841 := branch 707282 4 404093 [17,29,113,16189] .powers [[17,113,16189,353641]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r304 : Row 81611906053816320 32403 759039304816 759037409069 := branch 908210 4 400391 [17,29,113,953] .powers [[17,113,953,353641]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r305 : Row 81853711645655040 32499 761288240752 761286269981 := branch 707282 4 386289 [17,29,113,16249] .powers [[17,113,16249,353641]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r306 : Row 81944388742594560 32535 762131591728 762129592823 := branch 707282 4 381275 [17,29,113,16267] .powers [[17,113,16267,353641]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r307 : Row 82246645732392960 32655 764942761648 764940668963 := branch 707282 4 365531 [17,29,113,563] .powers [[17,113,563,353641]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r310 : Row 83153416701788160 33015 773376271408 773373897383 := branch 707282 4 325765 [17,29,113,971] .powers [[17,113,971,353641]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r327 : Row 88805622411018240 35259 825945148912 825941021201 := branch 226982 4 200097 [17,29,61,113] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r429 : Row 118033873324523520 46863 1097785280176 1097772083939 := branch 83522 4 83189 [17,29,113,23431] .powers [[29,113,23431,41761]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r430 : Row 118366356013301760 46995 1100877567088 1100864267693 := branch 83522 4 82777 [17,29,113,23497] .powers [[29,113,23497,41761]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r431 : Row 118426807411261440 47019 1101439801072 1101426482921 := branch 83522 4 82703 [17,29,113,23509] .powers [[29,113,23509,41761]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r432 : Row 118789515799019520 47163 1104813204976 1104799774289 := branch 83522 4 82261 [17,29,113,23581] .powers [[29,113,23581,41761]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r433 : Row 119121998487797760 47295 85223499376 85222458311 := branch 83522 4 81861 [17,29,107,113] .powers [[29,107,113,41761]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r434 : Row 119273126982696960 47355 1109311076848 1109297496113 := branch 83522 4 81683 [17,29,113,23677] .powers [[29,113,23677,41761]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r435 : Row 119696286768414720 47523 1113246714736 1113233002709 := branch 83522 4 81187 [17,29,113,23761] .powers [[29,113,23761,41761]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r436 : Row 119726512467394560 47535 1113527831728 1113514110323 := branch 83522 4 81153 [17,29,113,23767] .powers [[29,113,23767,41761]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r437 : Row 120028769457192960 47655 1116339001648 1116325186463 := branch 83522 4 80805 [17,29,113,23827] .powers [[29,113,23827,41761]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r438 : Row 120179897952092160 47715 1117744586608 1117730724533 := branch 83522 4 80633 [17,29,113,23857] .powers [[29,113,23857,41761]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r439 : Row 120240349350051840 47739 1118306820592 1118292939761 := branch 83522 4 80565 [17,29,113,23869] .powers [[29,113,23869,41761]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r440 : Row 120391477844951040 47799 1119712405552 1119698477831 := branch 83522 4 80395 [17,29,113,23899] .powers [[29,113,23899,41761]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r441 : Row 120542606339850240 47859 1121117990512 1121104015901 := branch 83522 4 80225 [17,29,113,23929] .powers [[29,113,23929,41761]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r442 : Row 121086668921487360 48075 86629084336 86627996381 := branch 83522 4 79625 [17,29,43,113] .powers [[29,43,113,41761]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r443 : Row 121207571717406720 48123 1127302564336 1127288383409 := branch 83522 4 79495 [17,29,113,24061] .powers [[29,113,24061,41761]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r444 : Row 121388925911285760 48195 1128989266288 1128975029093 := branch 83522 4 79299 [17,29,113,24097] .powers [[29,113,24097,41761]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r445 : Row 121751634299043840 48339 1132362670192 1132348320461 := branch 83522 4 78911 [17,29,113,24169] .powers [[29,113,24169,41761]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r446 : Row 122265471181701120 48543 87472435312 87471319223 := branch 83522 4 78375 [17,29,113,1867] .powers [[29,113,1867,41761]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r447 : Row 122567728171499520 48663 1139952828976 1139938226039 := branch 83522 4 78063 [17,29,113,839] .powers [[29,113,839,41761]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r448 : Row 122597953870479360 48675 1140233945968 1140219333653 := branch 83522 4 78033 [17,29,113,24337] .powers [[29,113,24337,41761]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r449 : Row 122809533763338240 48759 1142201764912 1142187086951 := branch 83522 4 77817 [17,29,113,24379] .powers [[29,113,24379,41761]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r450 : Row 122869985161297920 48783 1142763998896 1142749302179 := branch 83522 4 77757 [17,29,113,24391] .powers [[29,113,24391,41761]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r451 : Row 123504724839874560 49035 1148667455728 1148652562073 := branch 83522 4 77125 [17,29,113,24517] .powers [[29,113,24517,41761]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r452 : Row 123716304732733440 49119 28064274992 28063910131 := branch 83522 4 76917 [17,29,113,599] .powers [[29,113,599,41761]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r453 : Row 123867433227632640 49179 17194639696 17194415723 := branch 83522 4 76771 [17,29,113,367] .powers [[29,113,367,41761]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r454 : Row 124079013120491520 49263 1154008678576 1153993606739 := branch 83522 4 76567 [17,29,113,24631] .powers [[29,113,24631,41761]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r455 : Row 124169690217431040 49299 1154852029552 1154836929581 := branch 83522 4 76481 [17,29,113,157] .powers [[29,113,157,41761]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r456 : Row 124260367314370560 49335 1155695380528 1155680252423 := branch 83522 4 76393 [17,29,113,1451] .powers [[29,113,1451,41761]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r457 : Row 124411495809269760 49395 1157100965488 1157085790493 := branch 83522 4 76251 [17,29,113,24697] .powers [[29,113,24697,41761]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r458 : Row 124471947207229440 49419 1157663199472 1157648005721 := branch 83522 4 76193 [17,29,113,24709] .powers [[29,113,24709,41761]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r459 : Row 124925332691927040 49599 1161879954352 1161864619931 := branch 83522 4 75769 [17,29,113,24799] .powers [[29,113,24799,41761]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r460 : Row 125136912584785920 49683 1163847773296 1163832373229 := branch 83522 4 75575 [17,29,113,24841] .powers [[29,113,24841,41761]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r461 : Row 125832103661322240 49959 1170313464112 1170297848351 := branch 83522 4 74945 [17,29,113,24979] .powers [[29,113,24979,41761]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r462 : Row 126073909253160960 50055 1172562400048 1172546709263 := branch 83522 4 74729 [17,29,113,863] .powers [[29,113,863,41761]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r463 : Row 126194812049080320 50103 2202039152 2202009643 := branch 83522 4 74623 [17,29,47,113] .powers [[29,47,113,41761]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r464 : Row 126497069038878720 50223 1176498037936 1176482215859 := branch 83522 4 74359 [17,29,113,25111] .powers [[29,113,25111,41761]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r465 : Row 126799326028677120 50343 1179309207856 1179293291999 := branch 83522 4 74097 [17,29,113,25171] .powers [[29,113,25171,41761]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r466 : Row 126890003125616640 50379 1180152558832 1180136614841 := branch 83522 4 74019 [17,29,113,25189] .powers [[29,113,25189,41761]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r467 : Row 127434065707253760 50595 28907625968 28907232973 := branch 83522 4 73557 [17,29,113,617] .powers [[29,113,617,41761]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r468 : Row 128008353987870720 50823 1190553887536 1190537596559 := branch 83522 4 73081 [17,29,113,25411] .powers [[29,113,25411,41761]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r469 : Row 128189708181749760 50895 1192240589488 1192224242243 := branch 83522 4 72933 [17,29,113,25447] .powers [[29,113,25447,41761]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r470 : Row 128854673559306240 51159 1198425163312 1198408609751 := branch 83522 4 72397 [17,29,113,25579] .powers [[29,113,25579,41761]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r471 : Row 129005802054205440 51219 1199830748272 1199814147821 := branch 83522 4 72277 [17,29,113,25609] .powers [[29,113,25609,41761]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r472 : Row 129066253452165120 51243 1200392982256 1200376363049 := branch 83522 4 72229 [17,29,113,25621] .powers [[29,113,25621,41761]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r473 : Row 129670767431761920 51483 1206015322096 1205998515329 := branch 83522 4 71757 [17,29,113,25741] .powers [[29,113,25741,41761]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r474 : Row 129761444528701440 51519 1206858673072 1206841838171 := branch 83522 4 71687 [17,29,113,25759] .powers [[29,113,25759,41761]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r475 : Row 129912573023600640 51579 29469859952 29469448201 := branch 83522 4 71573 [17,29,37,113] .powers [[29,37,113,41761]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r476 : Row 130063701518499840 51639 1209669842992 1209652914311 := branch 83522 4 71457 [17,29,113,25819] .powers [[29,113,25819,41761]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r477 : Row 130517087003197440 51819 93375892144 93374579117 := branch 83522 4 71115 [17,29,113,1993] .powers [[29,113,1993,41761]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r478 : Row 130910021089935360 51975 93657009136 93655686731 := branch 83522 4 70823 [17,29,113,1999] .powers [[29,113,1999,41761]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r483 : Row 132088823350149120 52443 94500360112 94499009573 := branch 83522 4 69973 [17,29,113,2017] .powers [[29,113,2017,41761]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r486 : Row 132391080339947520 52563 30032093936 30031663429 := branch 83522 4 69759 [17,29,113,641] .powers [[29,113,641,41761]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r488 : Row 133086271416483840 52839 1237781542192 1237763675711 := branch 83522 4 69279 [17,29,113,911] .powers [[29,113,911,41761]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r493 : Row 133993042385879040 53199 18600224656 18599953793 := branch 83522 4 68671 [17,29,113,397] .powers [[29,113,397,41761]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r497 : Row 135715907227729920 53883 1262238720496 1262220038129 := branch 83522 4 67563 [17,29,113,929] .powers [[29,113,929,41761]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r499 : Row 136018164217528320 54003 1452410896 1452389339 := branch 83522 4 67375 [17,29,31,113] .powers [[29,31,113,41761]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r501 : Row 136108841314467840 54039 30875444912 30874986271 := branch 83522 4 67319 [17,29,113,659] .powers [[29,113,659,41761]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r509 : Row 137468997768560640 54579 1278543506032 1278524279741 := branch 83522 4 66499 [17,29,113,941] .powers [[29,113,941,41761]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r541 : Row 146294901870673920 58083 1360629667696 1360607703029 := branch 66050 4 61947 [17,29,113,257] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r564 : Row 153125909840117760 60795 1424162107888 1424138023793 := branch 72362 4 60795 [17,29,113,269] .powers [[17,29,97,113]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r603 : Row 164369869860618240 65259 22816979536 22816568003 := branch 83522 4 65259 [17,29,113,487] .powers [[29,113,487,41761]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r670 : Row 183865445702615040 72999 1710058088752 1710024467231 := branch 83522 4 72999 [17,19,29,113] .powers [[19,29,113,41761]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r716 : Row 200942965626224640 79779 1868889189232 1868850269141 := branch 83522 4 79779 [17,29,113,353] .powers [[29,113,353,41761]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r752 : Row 49933359675064320 19143 533191696 533190839 := branch 707282 4 622161 [17,29,113,563] .powers [[17,113,563,353641]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r753 : Row 50183796043530240 19239 535865872 535864871 := branch 707282 4 535331 [17,29,113,9619] .powers [[17,113,9619,353641]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r754 : Row 50402927865937920 19323 538205776 538204649 := branch 707282 4 477557 [17,29,113,9661] .powers [[17,113,9661,353641]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r755 : Row 50715973326520320 19443 541548496 541547189 := branch 707282 4 414345 [17,29,113,9721] .powers [[17,113,9721,353641]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r756 : Row 50809886964695040 19479 542551312 542549951 := branch 707282 4 398641 [17,29,113,9739] .powers [[17,113,9739,353641]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r761 : Row 52469027905781760 20115 560267728 560265413 := branch 704970 4 242017 [17,29,89,113] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r762 : Row 52594246090014720 20163 561604816 561602429 := branch 351650 4 235277 [17,29,113,593] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r791 : Row 62392569006243840 23919 666231952 666223931 := branch 83522 4 83061 [17,29,113,11959] .powers [[29,113,11959,41761]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r792 : Row 62862137197117440 24099 671246032 671237741 := branch 83522 4 80961 [17,29,113,12049] .powers [[29,113,12049,41761]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r793 : Row 63081269019525120 24183 673585936 673577519 := branch 83522 4 80027 [17,29,107,113] .powers [[29,107,113,41761]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r794 : Row 63707359940689920 24423 680271376 680262599 := branch 83522 4 77507 [17,29,113,12211] .powers [[29,113,12211,41761]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r795 : Row 63863882670981120 24483 681942736 681933869 := branch 83522 4 76907 [17,29,113,12241] .powers [[29,113,12241,41761]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r796 : Row 64646496322437120 24783 690299536 690290219 := branch 83522 4 74091 [17,29,113,12391] .powers [[29,113,12391,41761]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r797 : Row 64803019052728320 24843 691970896 691961489 := branch 83522 4 73559 [17,29,113,12421] .powers [[29,113,12421,41761]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r798 : Row 65303891789660160 25035 697319248 697309553 := branch 83522 4 71925 [17,29,113,12517] .powers [[29,113,12517,41761]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r801 : Row 65898678164766720 25263 703670416 703660379 := branch 83522 4 70107 [17,29,113,743] .powers [[29,113,743,41761]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r802 : Row 66618682724106240 25539 711358672 711348221 := branch 84172 4 68067 [17,29,113] (.smooth [2,1741,25537]) [[]] (xs:=[83521]) rfl rfl rfl rfl rfl (kcons (close 3 [29,113,41761] rfl) noKids)
theorem r805 : Row 67025641822863360 25695 715704208 715693523 := branch 83522 4 66983 [17,29,113,443] .powers [[29,113,443,41761]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r806 : Row 67495210013736960 25875 720718288 720707333 := branch 83522 4 65789 [17,29,113,761] .powers [[29,113,761,41761]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r809 : Row 67933473658552320 26043 725398096 725386889 := branch 83522 4 64727 [17,29,113,449] .powers [[29,113,449,41761]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r814 : Row 69749137329930240 26739 744785872 744773621 := branch 83522 4 60793 [17,29,113,461] .powers [[29,113,461,41761]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r891 : Row 95168428729221120 36483 1016214736 1016187869 := branch 50654 4 37823 [17,29,37,113] .powers [[17,19,29,31]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r996 : Row 59891226093404160 22803 42848004016 42847407461 := branch 83522 4 71825 [17,29,113,877] .powers [[29,113,877,41761]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r998 : Row 22986294947266560 6555 213786225328 213775878203 := branch 24390 4 20661 [17,29,113,1171] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r999 : Row 23339779192504320 6555 217073839216 217061929277 := branch 24390 4 18227 [17,29,41,113] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1002 : Row 24753716173455360 6555 17709561136 17708164121 := branch 12770 4 12677 [17,29,97,113] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1003 : Row 19589976459755520 5115 71254768 71251811 := branch 24390 4 24097 [17,29,113,1279] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1004 : Row 25107200418693120 6555 233511908656 233492184647 := branch 12770 4 11839 [17,29,113,1279] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1005 : Row 25460684663930880 6555 236799522544 236778235721 := branch 12770 4 11125 [17,29,113,1297] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1006 : Row 26285481236152320 6555 18805432432 18803514479 := branch 12770 4 9805 [17,29,103,113] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1007 : Row 27463762053611520 6555 255429334576 255399191807 := branch 12770 4 8473 [17,29,113,1399] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1008 : Row 27817246298849280 6555 19901303728 19898864837 := branch 12770 4 8159 [17,29,109,113] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1009 : Row 28052902462341120 6555 260908691056 260875943597 := branch 12770 4 7967 [17,29,113,1429] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1010 : Row 32412541486940160 6555 23188917616 23184915911 := branch 12770 4 6555 [17,29,113,127] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1011 : Row 30128424433336320 5859 280212280816 280165741937 := branch 10202 4 6021 [17,29,101,113] .powers [[17,29,113,5101]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1012 : Row 33708650386145280 6555 313510513264 313452760781 := branch 10202 4 6555 [17,29,101,113] .powers [[17,29,113,5101]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1013 : Row 35711727775825920 6555 332140325296 332073716867 := branch 11450 4 6555 [17,29,107,113] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1014 : Row 47258879786926080 6555 439535712304 439418051951 := branch 6890 4 6555 [17,29,83,113] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1016 : Row 9044149521039360 9603 168231947936 168231653761 := branch 1419858 5 571877 [17,29,37,113,4801] .powers [[17,37,113,4801,353641]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1017 : Row 9100669568040960 9663 169283288096 169282882591 := branch 707282 5 417463 [17,29,37,113,4831] .powers [[17,37,113,4831,353641]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1018 : Row 9134581596241920 9699 13070314784 13070278453 := branch 707282 5 359757 [17,29,37,113,373] .powers [[17,37,113,373,353641]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1019 : Row 9157189615042560 9723 170334628256 170334111421 := branch 707282 5 329573 [17,29,37,113,4861] .powers [[17,37,113,4861,353641]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1020 : Row 9213709662044160 9783 2347752992 2347744387 := branch 300764 5 272835 [17,29,37,67,113] .powers [[17,29,37,113]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1025 : Row 9722390085058560 10323 13911386912 13911261517 := branch 157610 5 110941 [17,29,37,113,397] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1029 : Row 10208462489272320 10839 189889555232 189886967659 := branch 83522 5 73385 [17,29,37,113,5419] .powers [[29,37,113,5419,41761]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1030 : Row 10231070508072960 10863 190310091296 190307459191 := branch 83522 5 72303 [17,29,37,113,5431] .powers [[29,37,113,5431,41761]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1031 : Row 10321502583275520 10959 191992235552 191989425319 := branch 83522 5 68319 [17,29,37,113,5479] .powers [[29,37,113,5479,41761]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1035 : Row 10604102818283520 11259 15172995104 15172736113 := branch 83522 5 58585 [17,29,37,113,433] .powers [[29,37,113,433,41761]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1038 : Row 10943223100293120 11619 203556977312 203552942449 := branch 50654 5 50449 [17,29,37,113,157] .powers [[17,19,29,31,43]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1039 : Row 10999743147294720 11679 204608317472 204604171279 := branch 50654 5 49349 [17,29,37,113,5839] .powers [[17,19,29,31,43]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1040 : Row 11022351166095360 11703 205028853536 205024662811 := branch 50654 5 48925 [17,29,37,113,5851] .powers [[17,19,29,31,43]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1041 : Row 11191911307100160 11883 16014067232 16013719177 := branch 50654 5 46011 [17,29,37,113,457] .powers [[17,19,29,31,43]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1042 : Row 11338863429304320 12039 16224335264 16223964943 := branch 50654 5 43811 [17,29,37,113,463] .powers [[17,19,29,31,43]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1043 : Row 11372775457505280 12075 211547162528 211542281557 := branch 50654 5 43341 [17,29,37,113,6037] .powers [[17,19,29,31,43]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1044 : Row 11451903523307520 12159 213019038752 213014001919 := branch 50654 5 42293 [17,29,37,113,6079] .powers [[17,19,29,31,43]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1045 : Row 11531031589109760 12243 214490914976 214485722281 := branch 50654 5 41307 [17,29,37,113,6121] .powers [[17,19,29,31,43]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1046 : Row 11587551636111360 12303 215542255136 215536951111 := branch 50654 5 40637 [17,29,37,113,6151] .powers [[17,19,29,31,43]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1047 : Row 11700591730114560 12423 217644935456 217639408771 := branch 50654 5 39381 [17,29,37,113,6211] .powers [[17,19,29,31,43]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1048 : Row 11711895739514880 12435 217855203488 217849654537 := branch 50654 5 39261 [17,29,37,113,6217] .powers [[17,19,29,31,43]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1049 : Row 11734503758315520 12459 218275739552 218270146069 := branch 50654 5 39023 [17,29,37,113,6229] .powers [[17,19,29,31,43]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1050 : Row 11813631824117760 12543 219747615776 219741866431 := branch 50654 5 38221 [17,29,37,113,6271] .powers [[17,19,29,31,43]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1051 : Row 11824935833518080 12555 219957883808 219952112197 := branch 50654 5 38111 [17,29,37,113,6277] .powers [[17,19,29,31,43]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1052 : Row 11870151871119360 12603 220798955936 220793095261 := branch 50654 5 37675 [17,29,37,113,6301] .powers [[17,19,29,31,43]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1053 : Row 11983191965122560 12723 222901636256 222895552921 := branch 50654 5 36641 [17,29,37,113,6361] .powers [[17,19,29,31,43]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1054 : Row 12017103993323520 12759 223532440352 223526290219 := branch 50654 5 36345 [17,29,37,113,6379] .powers [[17,19,29,31,43]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1055 : Row 12096232059125760 12843 225004316576 224998010581 := branch 50654 5 35681 [17,29,37,113,6421] .powers [[17,19,29,31,43]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1056 : Row 12107536068526080 12855 225214584608 225208256347 := branch 50654 5 35589 [17,29,37,113,6427] .powers [[17,19,29,31,43]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1057 : Row 12220576162529280 12975 17485943456 17485439539 := branch 50654 5 34701 [17,29,37,113,499] .powers [[17,19,29,31,43]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1058 : Row 12333616256532480 13095 229419945248 229413171667 := branch 50654 5 33869 [17,29,37,113,6547] .powers [[17,19,29,31,43]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1059 : Row 12604912482140160 13383 234466378016 234459070051 := branch 50654 5 32083 [17,29,37,113,6691] .powers [[17,19,29,31,43]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1060 : Row 12638824510341120 13419 235097182112 235089807349 := branch 50654 5 31879 [17,29,37,113,6709] .powers [[17,19,29,31,43]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1061 : Row 12729256585543680 13515 236779326368 236771773477 := branch 54290 5 31349 [17,29,37,113,233] .powers [[17,19,29,31,43]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1062 : Row 12808384651345920 13599 18327015584 18326422603 := branch 50654 5 30907 [17,29,37,113,523] .powers [[17,19,29,31,43]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1063 : Row 12842296679546880 13635 238882006688 238874231137 := branch 50654 5 30723 [17,29,37,113,401] .powers [[17,19,29,31,43]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1064 : Row 12887512717148160 13683 239723078816 239715214201 := branch 50654 5 30481 [17,29,37,113,6841] .powers [[17,19,29,31,43]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1067 : Row 13396193140162560 14223 19168087712 19167405667 := branch 50654 5 28103 [17,29,37,113,547] .powers [[17,19,29,31,43]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1068 : Row 13452713187164160 14283 250236480416 250227502501 := branch 37250 5 27873 [17,29,37,113,193] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1070 : Row 13712705403371520 14559 255072645152 255063155119 := branch 50654 5 26877 [17,29,37,113,251] .powers [[17,19,29,31,43]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1073 : Row 13803137478574080 14655 256754789408 256745121247 := branch 50654 5 26557 [17,29,37,113,431] .powers [[17,19,29,31,43]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1084 : Row 14696154221199360 15603 273365963936 273354536761 := branch 50654 5 23923 [17,29,37,113,269] .powers [[17,19,29,31,43]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1085 : Row 14820498324602880 15735 275678912288 275667240187 := branch 24390 5 23619 [17,29,37,113,7867] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1086 : Row 14956146437406720 15879 278202128672 278190189379 := branch 24390 5 23301 [17,29,37,113,467] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1087 : Row 14978754456207360 15903 278622664736 278610680911 := branch 24390 5 23249 [17,29,37,113,7951] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1088 : Row 14990058465607680 15915 3819629216 3819464749 := branch 24390 5 23225 [17,29,37,109,113] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1089 : Row 15012666484408320 15939 21481036064 21480109093 := branch 24390 5 23173 [17,29,37,113,613] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1090 : Row 15103098559610880 16035 280935613088 280923384337 := branch 24390 5 22973 [17,29,37,113,8017] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1091 : Row 15385698794618880 16335 286192313888 286179528487 := branch 24390 5 22385 [17,29,37,113,8167] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1092 : Row 15430914832220160 16383 287033386016 287020511551 := branch 24390 5 22295 [17,29,37,113,8191] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1093 : Row 15464826860421120 16419 287664190112 287651248849 := branch 24390 5 22229 [17,29,37,113,8209] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1094 : Row 15611778982625280 16575 290397674528 290384443807 := branch 24390 5 21949 [17,29,37,113,8287] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1095 : Row 15668299029626880 16635 291449014688 291435672637 := branch 24390 5 21845 [17,29,37,113,8317] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1096 : Row 15690907048427520 16659 291869550752 291856164169 := branch 24390 5 21803 [17,29,37,113,8329] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1097 : Row 15724819076628480 16695 292500354848 292486901467 := branch 24390 5 21741 [17,29,37,113,491] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1098 : Row 15939595255234560 16923 296495447456 296481571021 := branch 24390 5 21367 [17,29,37,113,8461] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1099 : Row 16007419311636480 16995 297757055648 297743045617 := branch 24390 5 21253 [17,29,37,113,293] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1100 : Row 16052635349237760 17043 298598127776 298584028681 := branch 24390 5 21179 [17,29,37,113,8521] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1101 : Row 16063939358638080 17055 298808395808 298794274447 := branch 24390 5 21161 [17,29,37,113,8527] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1102 : Row 16086547377438720 17079 299228931872 299214765979 := branch 24390 5 21123 [17,29,37,113,8539] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1103 : Row 16165675443240960 17163 300700808096 300686486341 := branch 24390 5 20997 [17,29,37,113,8581] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1104 : Row 16256107518443520 17259 302382952352 302368452469 := branch 24390 5 20855 [17,29,37,113,8629] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1105 : Row 16290019546644480 17295 303013756448 302999189767 := branch 24390 5 20801 [17,29,37,113,8647] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1106 : Row 16335235584245760 17343 23373448352 23372320987 := branch 24390 5 20733 [17,23,29,37,113] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1107 : Row 16369147612446720 17379 304485632672 304470910129 := branch 24390 5 20681 [17,29,37,113,8689] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1108 : Row 16482187706449920 17499 23583716384 23582566753 := branch 24390 5 20515 [17,29,37,113,673] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1109 : Row 16685659875655680 17715 310373137568 310357791577 := branch 24390 5 20225 [17,29,37,113,521] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1110 : Row 16843916007260160 17883 313316890016 313301232301 := branch 24390 5 20011 [17,29,37,113,8941] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1111 : Row 16968260110663680 18015 315629838368 315613935727 := branch 24390 5 19847 [17,29,37,113,9007] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1112 : Row 17047388176465920 18099 317101714592 317085656089 := branch 24390 5 19747 [17,29,37,113,9049] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1113 : Row 17069996195266560 18123 24424788512 24423549817 := branch 24390 5 19719 [17,29,37,41,113] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1114 : Row 17081300204666880 18135 317732518688 317716393387 := branch 24390 5 19703 [17,29,37,113,9067] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1115 : Row 17126516242268160 18183 318573590816 318557376451 := branch 24390 5 19647 [17,29,37,113,9091] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1116 : Row 17160428270469120 18219 319204394912 319188113749 := branch 24390 5 19605 [17,29,37,113,9109] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1117 : Row 17194340298670080 18255 319835199008 319818851047 := branch 24390 5 19565 [17,29,37,113,9127] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1118 : Row 17239556336271360 18303 320676271136 320659834111 := branch 24390 5 19509 [17,29,37,113,9151] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1119 : Row 17250860345671680 18315 320886539168 320870079877 := branch 24390 5 19495 [17,29,37,113,9157] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1120 : Row 17329988411473920 18399 322358415392 322341800239 := branch 24390 5 19401 [17,29,37,113,9199] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1121 : Row 17363900439674880 18435 24845324576 24844041349 := branch 24390 5 19361 [17,29,37,113,709] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1122 : Row 17409116477276160 18483 323830291616 323813520601 := branch 24390 5 19309 [17,29,37,113,9241] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1123 : Row 17465636524277760 18543 4450433312 4450202047 := branch 24390 5 19243 [17,29,37,113,127] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1124 : Row 17476940533678080 18555 325091899808 325074995197 := branch 24390 5 19231 [17,29,37,113,9277] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1125 : Row 17556068599480320 18639 326563776032 326546715559 := branch 24390 5 19141 [17,29,37,113,9319] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1126 : Row 17669108693483520 18759 328666456352 328649173219 := branch 24390 5 19017 [17,29,37,83,113] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1127 : Row 17703020721684480 18795 329297260448 329279910517 := branch 24390 5 18979 [17,29,37,113,9397] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1128 : Row 18030836994293760 19143 335395033376 335377037731 := branch 24390 5 19143 [17,29,37,113,563] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1129 : Row 18098661050695680 19215 25896664736 25895270179 := branch 24390 5 19215 [17,29,37,113,739] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1130 : Row 18121269069496320 19239 337077177632 337059003859 := branch 24390 5 19239 [17,29,37,113,9619] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1131 : Row 18200397135298560 19323 338549053856 338530724221 := branch 24390 5 19323 [17,29,37,113,9661] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1132 : Row 18313437229301760 19443 340651734176 340633181881 := branch 24390 5 19443 [17,29,37,113,9721] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1133 : Row 18347349257502720 19479 341282538272 341263919179 := branch 24390 5 19479 [17,29,37,113,9739] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1134 : Row 18539517417308160 19683 26527468832 26526007477 := branch 24390 5 19683 [17,29,37,113,757] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1135 : Row 18573429445509120 19719 345487898912 345468834499 := branch 24390 5 19719 [17,29,37,113,9859] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1136 : Row 18652557511311360 19803 346959775136 346940554861 := branch 24390 5 19803 [17,29,37,113,9901] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1137 : Row 18663861520711680 19815 347170043168 347150800627 := branch 24390 5 19815 [17,29,37,113,9907] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1138 : Row 18709077558312960 19863 348011115296 347991783691 := branch 24390 5 19863 [17,29,37,113,9931] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1139 : Row 18833421661716480 19995 26948004896 26946499009 := branch 24390 5 19995 [17,29,37,113,769] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1140 : Row 18946461755719680 20115 352426743968 352406944777 := branch 24390 5 20115 [17,29,37,89,113] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1141 : Row 18991677793320960 20163 353267816096 353247927841 := branch 24390 5 20163 [17,29,37,113,593] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1142 : Row 19172541943726080 20355 356632104608 356611860097 := branch 24390 5 20355 [17,29,37,113,10177] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1143 : Row 19342102084730880 20535 359786125088 359765546587 := branch 24390 5 20535 [17,29,37,113,10267] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1144 : Row 19443838169333760 20643 361678537376 361657758481 := branch 24390 5 20643 [17,29,37,113,10321] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1145 : Row 19568182272737280 20775 27999345056 27997727839 := branch 24390 5 20775 [17,29,37,47,113] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1146 : Row 19647310338539520 20859 365463361952 365442182269 := branch 24390 5 20859 [17,29,37,113,10429] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1147 : Row 19782958451343360 21003 367986578336 367965131461 := branch 24390 5 21003 [17,29,37,113,10501] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1148 : Row 19839478498344960 21063 369037918496 369016360291 := branch 24390 5 21063 [17,29,37,113,10531] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1149 : Row 19963822601748480 21195 371350866848 371329063717 := branch 24390 5 21195 [17,29,37,113,10597] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1150 : Row 20042950667550720 21279 372822743072 372800784079 := branch 24390 5 21279 [17,29,37,113,10639] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1151 : Row 20076862695751680 21315 373453547168 373431521377 := branch 24390 5 21315 [17,29,37,113,10657] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1152 : Row 20155990761553920 21399 28840417184 28838710903 := branch 24390 5 21399 [17,29,37,113,823] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1153 : Row 20325550902558720 21579 378079443872 378056928229 := branch 24390 5 21579 [17,29,37,113,10789] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1154 : Row 20404678968360960 21663 379551320096 379528648591 := branch 24390 5 21663 [17,29,37,113,10831] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1155 : Row 20415982977761280 21675 379761588128 379738894357 := branch 24390 5 21675 [17,29,37,113,10837] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1156 : Row 20551631090565120 21819 382284804512 382261843549 := branch 24390 5 21819 [17,29,37,113,10909] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1157 : Row 20721191231569920 21999 385438824992 385415530039 := branch 24390 5 21999 [17,29,37,113,647] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1158 : Row 20811623306772480 22095 387120969248 387097496167 := branch 24390 5 22095 [17,29,37,113,11047] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1159 : Row 20913359391375360 22203 389013381536 388989708061 := branch 24390 5 22203 [17,29,37,113,653] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1160 : Row 21195959626383360 22503 394270082336 394245852211 := branch 24390 5 22503 [17,29,37,113,11251] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1161 : Row 21263783682785280 22575 395531690528 395507326807 := branch 24390 5 22575 [17,29,37,113,11287] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1162 : Row 21308999720386560 22623 396372762656 396348309871 := branch 24390 5 22623 [17,29,37,113,11311] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1163 : Row 21399431795589120 22719 398054906912 398030275999 := branch 24390 5 22719 [17,29,37,113,307] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1164 : Row 21478559861391360 22803 30732829472 30730922797 := branch 24390 5 22803 [17,29,37,113,877] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1165 : Row 21591599955394560 22923 5501773472 5501430877 := branch 24650 5 22923 [17,29,37,113,157] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1166 : Row 21659424011796480 22995 402891071648 402865928617 := branch 24390 5 22995 [17,29,37,113,11497] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1167 : Row 21682032030597120 23019 403311607712 403286420149 := branch 24390 5 23019 [17,29,37,113,677] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1168 : Row 21715944058798080 23055 403942411808 403917157447 := branch 24390 5 23055 [17,29,37,113,11527] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1169 : Row 21828984152801280 23175 406045092128 406019615107 := branch 24390 5 23175 [17,29,37,113,11587] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1170 : Row 22190712453611520 23559 412773669152 412747479619 := branch 24390 5 23559 [17,29,37,113,11779] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1171 : Row 22213320472412160 23583 31784169632 31782151627 := branch 24390 5 23583 [17,29,37,113,907] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1172 : Row 22303752547614720 23679 414876349472 414849937279 := branch 24390 5 23679 [17,29,37,113,11839] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1173 : Row 22382880613416960 23763 416348225696 416321657641 := branch 24390 5 23763 [17,29,37,109,113] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1174 : Row 22394184622817280 23775 416558493728 416531903407 := branch 24390 5 23775 [17,29,37,113,11887] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1175 : Row 22450704669818880 23835 417609833888 417583132237 := branch 24390 5 23835 [17,29,37,113,701] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1176 : Row 22507224716820480 23895 32204705696 32202643159 := branch 24390 5 23895 [17,29,37,113,919] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1177 : Row 22529832735621120 23919 419081710112 419054852599 := branch 24390 5 23919 [17,29,37,113,11959] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1178 : Row 22699392876625920 24099 422235730592 422208539089 := branch 24390 5 24099 [17,29,37,113,12049] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1179 : Row 22778520942428160 24183 423707606816 423680259451 := branch 24390 5 24183 [17,29,37,107,113] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1188 : Row 24055874004664320 25539 447467894432 447438031009 := branch 30378 5 25539 [17,29,37,113] (.smooth [2,13,73,577,25537]) [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1212 : Row 4960835705978880 4959 92277449888 92276915197 := branch 300764 5 172581 [29,37,67,113,307] .powers [[17,29,37,113]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1215 : Row 5104947132579840 5103 94958093984 94957003093 := branch 94250 5 87047 [29,37,113,307,2551] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1216 : Row 5116956418129920 5115 95181480992 95180343751 := branch 94250 5 83695 [29,37,113,307,2557] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1217 : Row 5201021416980480 5199 96745190048 96743728357 := branch 94250 5 66187 [23,29,37,113,307] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1219 : Row 5417188556881920 5415 100766156192 100763860201 := branch 50654 5 43887 [29,37,113,307,2707] .powers [[19,29,31,43,113]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1220 : Row 5441207127982080 5439 101212930208 101210541517 := branch 50654 5 42371 [29,37,113,307,2719] .powers [[19,29,31,43,113]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1221 : Row 5585318554583040 5583 103893574304 103890629413 := branch 50654 5 35279 [29,37,113,307,2791] .powers [[19,29,31,43,113]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1222 : Row 5705411410083840 5703 106127444384 106124035993 := branch 50654 5 31137 [29,37,113,307,2851] .powers [[19,29,31,43,113]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1224 : Row 5957606406635520 5955 8524505504 8524168447 := branch 50654 5 25291 [29,37,113,229,307] .powers [[19,29,31,43,113]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1225 : Row 6041671405486080 6039 112382280608 112377574417 := branch 24390 5 23879 [29,37,113,307,3019] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1226 : Row 6077699262136320 6075 113052441632 113047596391 := branch 24390 5 23333 [29,37,113,307,3037] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1227 : Row 6125736404336640 6123 113945989664 113940959023 := branch 24390 5 22651 [29,37,113,307,3061] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1228 : Row 6137745689886720 6135 114169376672 114164299681 := branch 24390 5 22487 [29,37,113,307,3067] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1229 : Row 6221810688737280 6219 115733085728 115727684287 := branch 24390 5 21427 [29,37,113,307,3109] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1230 : Row 6245829259837440 6243 116179859744 116174365603 := branch 24390 5 21147 [29,37,113,307,3121] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1231 : Row 6281857116487680 6279 1600685216 1600608049 := branch 24390 5 20743 [29,37,43,113,307] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1232 : Row 6341903544238080 6339 117966955808 117961090867 := branch 24390 5 20113 [29,37,113,307,3169] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1233 : Row 6365922115338240 6363 118413729824 118407772183 := branch 24390 5 19875 [29,37,113,307,3181] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1234 : Row 6377931400888320 6375 118637116832 118631112841 := branch 24390 5 19759 [29,37,113,307,3187] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1235 : Row 6558070684139520 6555 121987921952 121981222711 := branch 44524 5 18209 [29,37,113,307] (.smooth [2,13,73,613,6553]) [[29,37],[],[],[149],[]] (xs:=[35593,25537,22717]) rfl rfl rfl rfl rfl (kcons r4 (kcons (splitChecked 50654 4 63449 [29,37,113,307] rfl rfl rfl (emptyBand rfl)) (kcons r2 noKids)))
theorem r1236 : Row 6642135682990080 6639 123551631008 123544607317 := branch 24390 5 17591 [29,37,113,307,3319] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1237 : Row 6666154254090240 6663 123998405024 123991288633 := branch 24390 5 17425 [29,37,113,307,3331] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1238 : Row 6786247109591040 6783 126232275104 126224695213 := branch 24390 5 16653 [29,37,113,307,3391] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1239 : Row 6966386392842240 6963 129583080224 129574805083 := branch 24390 5 15659 [29,37,59,113,307] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1240 : Row 7002414249492480 6999 130253241248 130244827057 := branch 24390 5 15481 [29,37,113,307,3499] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1241 : Row 7062460677242880 7059 131370176288 131361530347 := branch 24390 5 15195 [29,37,113,307,3529] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1242 : Row 7182553532743680 7179 133604046368 133594936927 := branch 24390 5 14667 [29,37,97,113,307] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1243 : Row 7218581389393920 7215 134274207392 134264958901 := branch 24390 5 14519 [29,37,113,307,3607] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1249 : Row 7758999239147520 7755 144326622752 144315288511 := branch 12770 5 12733 [29,37,113,307,3877] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1250 : Row 7939138522398720 7935 147677427872 147665398381 := branch 12770 5 12277 [29,37,113,307,3967] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1251 : Row 8059231377899520 8055 149911297952 149898804961 := branch 12770 5 11999 [29,37,113,307,4027] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1252 : Row 8107268520099840 8103 150804845984 150792167593 := branch 12770 5 11895 [29,37,113,307,4051] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1253 : Row 8227361375600640 8223 153038716064 153025574173 := branch 12770 5 11645 [29,37,113,307,4111] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1254 : Row 8299417088901120 8295 11875310624 11874278317 := branch 14642 5 11503 [11,29,37,113,307] .powers [[29,37,113,307,7321]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1255 : Row 8323435660001280 8319 154825812128 154812299437 := branch 12770 5 11457 [29,37,113,307,4159] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1256 : Row 8359463516651520 8355 155495973152 155482321411 := branch 12770 5 11391 [29,37,113,307,4177] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1257 : Row 8467547086602240 8463 157506456224 157492387333 := branch 12770 5 11195 [29,37,113,307,4231] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1258 : Row 8473551729377280 8469 1079576368 1079479847 := branch 12770 4 11185 [29,37,113,307] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1259 : Row 8527593514352640 8523 158623391264 158609090623 := branch 12770 5 11093 [29,37,113,307,4261] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1260 : Row 8647686369853440 8643 160857261344 160842497203 := branch 22202 5 10895 [29,37,113,149,307] .powers [[17,29,37,113,307]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1261 : Row 8683714226503680 8679 161527422368 161512519177 := branch 12770 5 10839 [29,37,113,307,4339] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1262 : Row 8719742083153920 8715 162197583392 162182541151 := branch 12770 5 10783 [29,37,113,307,4357] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1263 : Row 8767779225354240 8763 12545471648 12544300291 := branch 12770 5 10711 [29,37,113,307,337] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1264 : Row 8899881366405120 8895 165548388512 165532651021 := branch 12770 5 10519 [29,37,113,307,4447] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1265 : Row 9019974221905920 9015 167782258592 167766057601 := branch 12770 5 10357 [29,37,113,307,4507] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1266 : Row 9140067077406720 9135 170016128672 169999464181 := branch 12770 5 10203 [29,37,113,307,4567] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1267 : Row 9188104219607040 9183 170909676704 170892826813 := branch 12770 5 10143 [29,37,113,307,4591] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1268 : Row 9248150647357440 9243 172026611744 172009530103 := branch 12770 5 10071 [29,37,113,307,4621] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1269 : Row 9284178504007680 9279 172696772768 172679552077 := branch 12770 5 10029 [29,37,113,307,4639] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1270 : Row 9404271359508480 9399 174930642848 174912958657 := branch 16130 5 9891 [29,37,113,127,307] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1271 : Row 9608429213859840 9603 178728221984 178709749843 := branch 12770 5 9675 [29,37,113,307,4801] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1272 : Row 9668475641610240 9663 179845157024 179826453133 := branch 12770 5 9663 [29,37,113,307,4831] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1273 : Row 9704503498260480 9699 13885793696 13884344239 := branch 12770 5 9699 [29,37,113,307,373] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1274 : Row 9728522069360640 9723 180962092064 180943156423 := branch 12770 5 9723 [29,37,113,307,4861] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1275 : Row 9788568497111040 9783 2494233248 2493970681 := branch 12770 5 9783 [29,37,67,113,307] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1276 : Row 9824596353761280 9819 182749188128 182729881687 := branch 12770 5 9819 [29,37,113,307,4909] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1277 : Row 9908661352611840 9903 184312897184 184293266293 := branch 12770 5 9903 [29,37,113,307,4951] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1278 : Row 9980717065912320 9975 185653219232 185633310241 := branch 12770 5 9975 [29,37,113,307,4987] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1279 : Row 10208893491363840 10203 189897572384 189876782743 := branch 12770 5 10203 [29,37,113,307,5101] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1280 : Row 10328986346864640 10323 14779341728 14777706871 := branch 12770 5 10323 [29,37,113,307,397] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1281 : Row 10340995632414720 10335 192354829472 192333529981 := branch 12770 5 10335 [29,37,113,307,5167] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1282 : Row 10365014203514880 10359 192801603488 192780211297 := branch 12770 5 10359 [29,37,113,307,5179] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1283 : Row 10461088487915520 10455 194588699552 194566936561 := branch 12770 5 10455 [29,37,113,307,5227] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1284 : Row 10845385625518080 10839 201737083808 201713837617 := branch 12770 5 10839 [29,37,113,307,5419] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1285 : Row 10869404196618240 10863 202183857824 202160518933 := branch 12770 5 10863 [29,37,113,307,5431] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1286 : Row 10965478481018880 10959 203970953888 203947244197 := branch 12770 5 10959 [29,37,113,307,5479] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1287 : Row 11121599193169920 11115 206874984992 206850672751 := branch 12770 5 11115 [29,37,113,307,5557] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1288 : Row 11169636335370240 11163 207768533024 207744035383 := branch 12770 5 11163 [29,37,113,307,5581] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1289 : Row 11181645620920320 11175 207991920032 207967376041 := branch 12770 5 11175 [29,37,113,151,307] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1290 : Row 11265710619770880 11259 16119663776 16117750819 := branch 12770 5 11259 [29,37,113,307,433] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1291 : Row 11325757047521280 11319 210672564128 210647463937 := branch 12770 5 11319 [29,37,113,307,5659] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1292 : Row 11505896330772480 11499 214023369248 213997573807 := branch 12770 5 11499 [29,37,113,307,5749] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1293 : Row 11625989186273280 11619 216257239328 216230980387 := branch 12770 5 11619 [29,37,113,157,307] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1294 : Row 11686035614023680 11679 217374174368 217347683677 := branch 12770 5 11679 [29,37,113,307,5839] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1295 : Row 11710054185123840 11703 217820948384 217794364993 := branch 12770 5 11703 [29,37,113,307,5851] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1296 : Row 11890193468375040 11883 17013211808 17011113451 := branch 12770 5 11883 [29,37,113,307,457] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1297 : Row 12046314180526080 12039 17236598816 17234454109 := branch 12770 5 12039 [29,37,113,307,463] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1298 : Row 12082342037176320 12075 224745945632 224717925391 := branch 12770 5 12075 [29,37,113,307,6037] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1299 : Row 12166407036026880 12159 226309654688 226281309997 := branch 12770 5 12159 [29,37,113,307,6079] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1300 : Row 12250472034877440 12243 227873363744 227844694603 := branch 12770 5 12243 [29,37,113,307,6121] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1301 : Row 12310518462627840 12303 228990298784 228961397893 := branch 12770 5 12303 [29,37,113,307,6151] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1302 : Row 12430611318128640 12423 231224168864 231194804473 := branch 12770 5 12423 [29,37,113,307,6211] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1303 : Row 12442620603678720 12435 231447555872 231418145131 := branch 12770 5 12435 [29,37,113,307,6217] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1304 : Row 12466639174778880 12459 231894329888 231864826447 := branch 12770 5 12459 [29,37,113,307,6229] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1305 : Row 12550704173629440 12543 233458038944 233428211053 := branch 12770 5 12543 [29,37,113,307,6271] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1306 : Row 12562713459179520 12555 233681425952 233651551711 := branch 12770 5 12555 [29,37,113,307,6277] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1307 : Row 12610750601379840 12603 234574973984 234544914343 := branch 12770 5 12603 [29,37,113,307,6301] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1308 : Row 12730843456880640 12723 236808844064 236778320923 := branch 12770 5 12723 [29,37,113,307,6361] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1309 : Row 12766871313530880 12759 237479005088 237448342897 := branch 12770 5 12759 [29,37,113,307,6379] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1328 : Row 3432737381498880 3183 63853001888 63852269629 := branch 109562 5 87201 [29,37,43,113,331] .powers [[29,37,43,113,1889]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1331 : Row 3562233918996480 3303 5097060896 5096944213 := branch 50654 5 43683 [29,37,113,127,331] .powers [[19,29,31,43,113]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1332 : Row 3575183572746240 3315 66502670624 66501075283 := branch 50654 5 41685 [29,37,113,331,1657] .powers [[19,29,31,43,113]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1333 : Row 3626982187745280 3363 67466186528 67464277339 := branch 50654 5 35337 [29,37,41,113,331] .powers [[19,29,31,41,43]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1335 : Row 3795327686492160 3519 70597613216 70594684021 := branch 24390 5 24101 [29,37,113,331,1759] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1336 : Row 3898924916490240 3615 5578818848 5578545241 := branch 24390 5 20389 [29,37,113,139,331] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1337 : Row 3989572492738560 3699 74210797856 74206691731 := branch 24390 5 18073 [29,37,43,113,331] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1338 : Row 4015471800238080 3723 74692555808 74688292759 := branch 24390 5 17521 [29,37,113,331,1861] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1339 : Row 4028421453987840 3735 74933434784 74929093273 := branch 24390 5 17259 [29,37,113,331,1867] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1341 : Row 4378062105231360 4059 81437167136 81430707151 := branch 12770 5 12607 [29,37,113,331,2029] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1342 : Row 4507558642728960 4179 83845956896 83838712291 := branch 12770 5 11573 [29,37,113,331,2089] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1343 : Row 4598206218977280 4263 85532109728 85524315889 := branch 12770 5 10975 [29,37,113,331,2131] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1344 : Row 4611155872727040 4275 85772988704 85765116403 := branch 12770 5 10895 [29,37,113,331,2137] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1345 : Row 4701803448975360 4359 87459141536 87450720001 := branch 12770 5 10385 [29,37,113,331,2179] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1346 : Row 4792451025223680 4443 89145294368 89136323599 := branch 12770 5 9937 [29,37,113,331,2221] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1347 : Row 4870148947722240 4515 90590568224 90581126683 := branch 12770 5 9595 [29,37,61,113,331] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1348 : Row 4921947562721280 4563 91554084128 91544328739 := branch 12770 5 9385 [29,37,113,331,2281] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1349 : Row 4986695831470080 4623 92758479008 92748331309 := branch 12770 5 9141 [29,37,113,331,2311] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1350 : Row 5193890291466240 4815 96612542624 96601139533 := branch 12770 5 8473 [29,37,83,113,331] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1351 : Row 5323386828963840 4935 99021332384 99009144673 := branch 12770 5 8125 [29,37,113,331,2467] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1352 : Row 5349286136463360 4959 99503090336 99490745701 := branch 12770 5 8061 [29,37,67,113,331] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1353 : Row 5439933712711680 5043 101189243168 101176349299 := branch 12770 5 7847 [29,37,113,331,2521] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1354 : Row 5478782673960960 5079 101911880096 101898750841 := branch 12770 5 7763 [29,37,113,331,2539] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1355 : Row 5504681981460480 5103 102393638048 102380351869 := branch 12770 5 7707 [29,37,113,331,2551] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1356 : Row 5517631635210240 5115 102634517024 102621152383 := branch 12770 5 7679 [29,37,113,331,2557] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1357 : Row 5608279211458560 5199 104320669856 104306755981 := branch 12770 5 7497 [23,29,37,113,331] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1358 : Row 5647128172707840 5235 105043306784 105029157523 := branch 12770 5 7423 [29,37,113,331,2617] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1359 : Row 5841372978954240 5415 108656491424 108641165233 := branch 12770 5 7089 [29,37,113,331,2707] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1360 : Row 5867272286453760 5439 109138249376 109122766261 := branch 12770 5 7049 [29,37,113,331,2719] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1361 : Row 6022668131450880 5583 112028797088 112012372429 := branch 12770 5 6821 [29,37,113,331,2791] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1363 : Row 6320510167695360 5859 117569013536 117550784251 := branch 10202 5 6449 [29,37,101,113,331] .powers [[29,37,113,331,5101]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1364 : Row 6424107397693440 5955 9192003488 9190552951 := branch 12770 5 6337 [29,37,113,229,331] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1375 : Row 7071590085181440 6555 131539994144 131517214063 := branch 12770 5 6555 [29,37,113,331] (.smooth [2,13,73,661,6553]) [[29,37,113],[29,37,113,331]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1382 : Row 7744972080168960 7179 144065700896 144038840791 := branch 9410 5 7179 [29,37,97,113,331] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1388 : Row 8224109268910080 7623 152978223008 152948459809 := branch 10610 5 7623 [29,37,103,113,331] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1394 : Row 8949289878896640 8295 12805188128 12802560661 := branch 12770 5 8295 [11,29,37,113,331] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1431 : Row 3139068229140480 2859 58390406048 58390244677 := branch 707282 5 361839 [29,37,113,337,1429] .powers [[37,113,337,1429,353641]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1432 : Row 3204991958138880 2919 59616665888 59616072067 := branch 113570 5 100395 [29,37,113,337,1459] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1433 : Row 3363208907735040 3063 62559689504 62558057803 := branch 50654 5 38341 [29,37,113,337,1531] .powers [[19,29,31,43,113]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1434 : Row 3495056365731840 3183 65012209184 65009712583 := branch 50654 5 26041 [29,37,43,113,337] .powers [[19,29,31,43,113]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1435 : Row 3534610603130880 3219 65747965088 65745209017 := branch 24390 5 23855 [29,37,113,337,1609] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1436 : Row 3574164840529920 3255 66483720992 66480705451 := branch 24390 5 22047 [29,37,113,337,1627] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1437 : Row 3626903823728640 3303 5189594528 5189335951 := branch 24390 5 20069 [29,37,113,127,337] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1438 : Row 3640088569528320 3315 67709980832 67706532841 := branch 24390 5 19637 [29,37,113,337,1657] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1439 : Row 3692827552727040 3363 68690988704 68687194753 := branch 24390 5 18105 [29,37,41,113,337] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1440 : Row 3824675010723840 3483 71143508384 71138849533 := branch 24390 5 15271 [29,37,113,337,1741] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1441 : Row 3864229248122880 3519 71879264288 71874345967 := branch 24390 5 14615 [29,37,113,337,1759] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1442 : Row 3969707214520320 3615 5680098464 5679666907 := branch 19322 5 13161 [29,37,113,139,337] .powers [[29,37,113,337,9661]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1443 : Row 4062000435118080 3699 75558043808 75551828137 := branch 24390 5 12157 [29,37,43,113,337] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1444 : Row 4088369926717440 3723 76048547744 76042159093 := branch 12770 5 11903 [29,37,113,337,1861] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1445 : Row 4101554672517120 3735 76293799712 76287324571 := branch 12770 5 11783 [29,37,113,337,1867] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1446 : Row 4417988571709440 4023 82179846944 82171296043 := branch 12770 5 9611 [29,37,113,337,2011] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1447 : Row 4457542809108480 4059 82915602848 82906792477 := branch 12770 5 9411 [29,37,113,337,2029] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1448 : Row 4589390267105280 4179 85368122528 85358447257 := branch 12770 5 8823 [29,37,113,337,2089] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1449 : Row 4681683487703040 4263 87084886304 87074605603 := branch 12770 5 8471 [29,37,113,337,2131] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1450 : Row 4694868233502720 4275 87330138272 87319771081 := branch 12770 5 8423 [29,37,113,337,2137] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1451 : Row 4787161454100480 4359 89046902048 89035929427 := branch 12770 5 8115 [29,37,113,337,2179] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1452 : Row 4879454674698240 4443 90763665824 90752087773 := branch 12770 5 7839 [29,37,113,337,2221] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1453 : Row 4958563149496320 4515 92235177632 92223080641 := branch 12770 5 7625 [29,37,61,113,337] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1454 : Row 5011302132695040 4563 93216185504 93203742553 := branch 12770 5 7491 [29,37,113,337,2281] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1455 : Row 5077225861693440 4623 94442445344 94429569943 := branch 12770 5 7335 [29,37,113,337,2311] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1456 : Row 5288181794488320 4815 98366476832 98352217591 := branch 12770 5 6899 [29,37,83,113,337] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1458 : Row 5446398744084480 4959 101309500448 101294203327 := branch 12770 5 6623 [29,37,67,113,337] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1463 : Row 5710093660078080 5199 106214539808 106197512887 := branch 12168 5 6239 [23,29,37,113,337] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1469 : Row 6435254679060480 5859 119703398048 119681614177 := branch 10202 5 5859 [29,37,101,113,337] .powers [[29,37,113,337,5101]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1481 : Row 7199969935441920 6555 133928012192 133901211901 := branch 12770 5 6555 [29,37,113,337] (.smooth [2,13,73,673,6553]) [[29,37,113],[29,37,113,337],[]] (xs:=[8761]) rfl rfl rfl rfl rfl (kcons r5 noKids)
theorem r1488 : Row 7885576717025280 7179 146681114528 146649816757 := branch 9410 5 7179 [29,37,97,113,337] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1494 : Row 8373412311613440 7623 155755437344 155720939443 := branch 10610 5 7623 [29,37,103,113,337] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1509 : Row 9625963162583040 8763 13773413408 13770127681 := branch 11022 5 8763 [29,37,113,337] (.smooth [2,73,673,8761]) [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1522 : Row 2743996039249920 2295 51041592992 51039645301 := branch 29792 5 26207 [29,31,37,113,367] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1523 : Row 2801436863447040 2343 52110060704 52107606493 := branch 24390 5 21233 [29,37,113,367,1171] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1524 : Row 2844517481594880 2379 52911411488 52908577387 := branch 24390 5 18669 [29,37,41,113,367] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1527 : Row 3059920572334080 2559 56918165408 56913431857 := branch 12770 5 12025 [29,37,113,367,1279] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1528 : Row 3103001190481920 2595 57719516192 57714402751 := branch 12770 5 11287 [29,37,113,367,1297] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1529 : Row 3203522632826880 2679 4583794976 4583333449 := branch 12770 5 9931 [29,37,103,113,367] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1530 : Row 3347124693319680 2799 62260503968 62253237817 := branch 12770 5 8569 [29,37,113,367,1399] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1531 : Row 3390205311467520 2835 4850911904 4850323747 := branch 12770 5 8247 [29,37,109,113,367] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1532 : Row 3418925723566080 2859 63596088608 63588189307 := branch 12770 5 8051 [29,37,113,367,1429] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1533 : Row 3490726753812480 2919 64931673248 64923140797 := branch 12770 5 7609 [29,37,113,367,1459] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1538 : Row 3950253347389440 3303 5652262688 5651294641 := branch 12770 5 5839 [29,37,113,127,367] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1543 : Row 4323618704670720 3615 6186496544 6185275237 := branch 12770 5 5065 [29,37,113,139,367] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1557 : Row 5759639309598720 4815 107136147872 107107607881 := branch 6890 5 4815 [29,37,83,113,367] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1576 : Row 2492741410897920 2019 46367957792 46366951339 := branch 50654 5 46071 [29,37,113,379,1009] .powers [[19,29,31,43,113]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1577 : Row 2537232581345280 2055 3630426656 3630316309 := branch 50654 5 32901 [29,37,79,113,379] .powers [[19,29,31,43,79]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1578 : Row 2641045312389120 2139 49126586912 49124153599 := branch 24390 5 20189 [29,37,113,379,1069] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1579 : Row 2833840384327680 2295 52712804768 52708516537 := branch 24390 5 12293 [29,31,37,113,379] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1580 : Row 2893161944924160 2343 53816256416 53811397441 := branch 12770 5 11075 [29,37,113,379,1171] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1581 : Row 2937653115371520 2379 54643845152 54638558119 := branch 12770 5 10335 [29,37,41,113,379] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1582 : Row 3056296236564480 2475 56850748448 56844319927 := branch 12770 5 8843 [29,37,113,379,1237] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1583 : Row 3115617797160960 2523 4458015392 4457476987 := branch 12770 5 8281 [29,37,97,113,379] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1584 : Row 3160108967608320 2559 58781788832 58774361509 := branch 12770 5 7915 [29,37,113,379,1279] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1585 : Row 3204600138055680 2595 59609377568 59601522187 := branch 12770 5 7589 [29,37,113,379,1297] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1586 : Row 3308412869099520 2679 4733878304 4733197213 := branch 12770 5 6951 [29,37,103,113,379] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1588 : Row 3501207941038080 2835 5009741216 5008917439 := branch 11882 5 6081 [29,37,109,113,379] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1623 : Row 2192685591183360 1599 1406433184 1406400599 := branch 83522 5 43161 [17,37,47,113,421] .powers [[37,47,113,421,41761],[17,19,31,43,47]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1624 : Row 2225637660180480 1623 1427569312 1427523011 := branch 50654 5 30833 [37,113,421,811] (.smooth [2,13,29,73,1621]) [[19,31,43,113,421],[37,113],[],[37,113,421],[]] (xs:=[35593,31153]) rfl rfl rfl rfl rfl (kcons (splitChecked 177242 4 230471 [37,113,421,811] rfl rfl rfl (emptyBand rfl)) (kcons (splitChecked 1874162 4 2986365 [37,113,421,811] rfl rfl rfl (emptyBand rfl)) noKids))
theorem r1626 : Row 2275065763676160 1659 1459273504 1459206629 := branch 50654 5 21821 [37,113,421,829] (.smooth [2,13,29,73,1657]) [[19,31,43,113,421],[37,113],[],[],[37,113,421],[]] (xs:=[35593,25537,31153]) rfl rfl rfl rfl rfl (kcons (splitChecked 50654 4 56391 [37,113,421,829] rfl rfl rfl (emptyBand rfl)) (kcons r8 (kcons (splitChecked 50654 4 72837 [37,113,421,829] rfl rfl rfl (emptyBand rfl)) noKids)))
theorem r1628 : Row 2390398005166080 1743 117942304 117933467 := branch 21965 5 13347 [37,67,113,421] (.smooth [2,29,73,1741]) [[37,67]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1629 : Row 2406874039664640 1755 1543818016 1543696277 := branch 19424 5 12681 [37,113,421,877] (.smooth [2,13,29,73,1753]) [[37,113]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1630 : Row 2472778177658880 1803 1586090272 1585941101 := branch 12770 5 10633 [17,37,53,113,421] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1632 : Row 2571634384650240 1875 1649498656 1649308337 := branch 12770 5 8667 [37,113,421,937] (.smooth [2,13,29,73,1873]) [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1633 : Row 2654014557143040 1935 1702338976 1702114367 := branch 12770 5 7579 [37,113,421,967] (.smooth [2,13,29,73,1933]) [[37,113,421],[37,113,421,967]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1634 : Row 2736394729635840 1995 1755179296 1754920397 := branch 12770 5 6779 [37,113,421,997] (.smooth [2,13,29,73,1993]) [[37,113,421],[37,113,421,997]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1636 : Row 2769346798632960 2019 1776315424 1776042809 := branch 12770 5 6515 [37,113,421,1009] (.smooth [2,13,29,73,2017]) [[37,113,421],[37,113,421,1009],[]] (xs:=[6553]) rfl rfl rfl rfl rfl (kcons r11 noKids)
theorem r1637 : Row 2818774902128640 2055 139078432 139055879 := branch 12770 5 6167 [37,79,113,421] (.smooth [2,29,73,2053]) [[],[37,79,113,421],[]] (xs:=[6241,6553]) rfl rfl rfl rfl rfl (kcons (splitChecked 177242 4 511365 [37,113,421,3121] rfl rfl rfl (emptyBand rfl)) (kcons (splitChecked 50654 4 104349 [37,79,113,421] rfl rfl rfl (emptyBand rfl)) noKids))
theorem r1640 : Row 2934107143618560 2139 1881996064 1881654869 := branch 12770 5 5515 [37,113,421,1069] (.smooth [2,13,29,73,2137]) [[37,113,421],[37,113,421,1069],[]] (xs:=[6553]) rfl rfl rfl rfl rfl (kcons (splitChecked 12770 4 34819 [37,113,421,1069] rfl rfl rfl (emptyBand rfl)) noKids)
theorem r1641 : Row 2967059212615680 2163 1903132192 1902777281 := branch 12168 5 5363 [23,37,47,113,421] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1642 : Row 3024725333360640 2205 33450352 33443819 := branch 6860 4 5121 [19,37,113,421] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1643 : Row 3049439385108480 2223 1955972512 1955583311 := branch 10202 5 5025 [11,37,101,113,421] .powers [[11,37,113,421,5101]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1645 : Row 3148295592099840 2295 2019380896 2018950547 := branch 12770 5 4693 [31,37,113,421] (.smooth [2,13,29,73,2293]) [[31,37,113],[31,37,113,421],[31,37,113],[]] (xs:=[6553]) rfl rfl rfl rfl rfl (kcons (splitChecked 12770 4 16517 [31,37,113,421] rfl rfl rfl (emptyBand rfl)) noKids)
theorem r1646 : Row 3214199730094080 2343 2061653152 2061195371 := branch 8500 5 4503 [37,113,421,1171] (.smooth [2,13,29,73,2341]) [[37,113,421],[37,113,421,1171],[]] (xs:=[6553]) rfl rfl rfl rfl rfl (kcons (splitChecked 12770 4 14393 [37,113,421,1171] rfl rfl rfl (emptyBand rfl)) noKids)
theorem r1649 : Row 3263627833589760 2379 72184736 72168241 := branch 9064 5 4377 [37,41,113,421] (.smooth [2,13,73,2377]) [[37,41,113],[37,41],[37,41,113,421]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1652 : Row 3395436109578240 2475 2177901856 2177368637 := branch 7117 5 4085 [37,113,421,1237] (.smooth [2,13,29,73,2473]) [[]] (xs:=[6553]) rfl rfl rfl rfl rfl (kcons r17 noKids)
theorem r1653 : Row 3461340247572480 2523 170782624 170739497 := branch 9410 5 3959 [37,97,113,421] (.smooth [2,29,73,2521]) [[37,97,113,421],[],[],[]] (xs:=[5041,7177,6553]) rfl rfl rfl rfl rfl (kcons (splitChecked 12770 4 18449 [37,97,113,421] rfl rfl rfl (emptyBand rfl)) (kcons r20 (kcons r19 noKids)))
theorem r1654 : Row 3510768351068160 2559 2251878304 2251297079 := branch 6501 5 3875 [37,113,421,1279] (.smooth [2,13,29,73,2557]) [[]] (xs:=[5113]) rfl rfl rfl rfl rfl (kcons (splitChecked 12770 4 15981 [37,113,421,1279] rfl rfl rfl (emptyBand rfl)) noKids)
theorem r1655 : Row 3560196454563840 2595 2283582496 2282980697 := branch 6278 5 3795 [37,113,421,1297] (.smooth [2,13,29,73,2593]) [[37,113,421]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1656 : Row 3675528696053760 2679 181350688 181300703 := branch 10610 5 3629 [37,103,113,421] (.smooth [2,29,73,2677]) [[37,103,113,421],[],[]] (xs:=[7621,6553]) rfl rfl rfl rfl rfl (kcons r23 (kcons r22 noKids))
theorem r1660 : Row 3840289041039360 2799 2463239584 2462521199 := branch 5334 5 3429 [37,113,421,1399] (.smooth [2,13,29,73,2797]) [[37,113,421]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1662 : Row 3889717144535040 2835 191918752 191861909 := branch 9228 5 3377 [37,109,113,421] (.smooth [2,29,73,2833]) [[37,109,113,421],[]] (xs:=[6553]) rfl rfl rfl rfl rfl (kcons r24 noKids)
theorem r1663 : Row 3922669213532160 2859 2516079904 2515327229 := branch 5128 5 3343 [37,113,421,1429] (.smooth [2,13,29,73,2857]) [[37,113,421]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1664 : Row 4005049386024960 2919 2568920224 2568133259 := branch 4945 5 3265 [37,113,421,1459] (.smooth [2,13,29,73,2917]) [[37,113,421]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1666 : Row 4120381627514880 3003 2642896672 2642061701 := branch 6242 5 3165 [19,37,79,113,421] .powers [[19,37,113,421,3121]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1667 : Row 4202761800007680 3063 2695736992 2694867731 := branch 4579 5 3101 [37,113,421,1531] (.smooth [2,13,29,73,3061]) [[37,113,421]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1668 : Row 4210999817256960 3069 103885424 103851859 := branch 3482 4 3095 [37,59,113,421] .powers [[37,113,421,1741]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1669 : Row 4367522144993280 3183 2801417632 2800479791 := branch 4575 5 3183 [37,43,113,421] (.smooth [2,13,29,73,3181]) [[37,43,113],[]] (xs:=[3697]) rfl rfl rfl rfl rfl (kcons (splitChecked 12770 4 15535 [37,43,113,421] rfl rfl rfl (emptyBand rfl)) noKids)
theorem r1671 : Row 4416950248488960 3219 2833121824 2832163409 := branch 4269 5 3219 [37,113,421,1609] (.smooth [2,13,29,73,3217]) [[37,113,421]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1672 : Row 4466378351984640 3255 2864826016 2863847027 := branch 4207 5 3255 [37,113,421,1627] (.smooth [2,13,29,73,3253]) [[37,113,421]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1673 : Row 4532282489978880 3303 223622944 223545527 := branch 5538 5 3303 [37,113,127,421] (.smooth [2,29,73,3301]) [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1675 : Row 4548758524477440 3315 2917666336 2916653057 := branch 4110 5 3315 [37,113,421,1657] (.smooth [2,13,29,73,3313]) [[37,113,421]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1676 : Row 4614662662471680 3363 2959938592 2958897881 := branch 4283 5 3363 [37,41,113,421] (.smooth [2,13,29,73,3361]) [[37,41,113]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1677 : Row 4713518869463040 3435 3023346976 3022265117 := branch 4914 5 3435 [17,37,101,113,421] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1678 : Row 4779423007457280 3483 3065619232 3064509941 := branch 3878 5 3483 [37,113,421,1741] (.smooth [2,13,29,59,73]) [[37,113,421]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1679 : Row 4828851110952960 3519 3097323424 3096193559 := branch 3834 5 3519 [37,113,421,1759] (.smooth [2,13,29,73,3517]) [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1681 : Row 4960659386941440 3615 244759072 244667939 := branch 4609 5 3615 [37,113,139,421] (.smooth [2,29,73,3613]) [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1682 : Row 4993611455938560 3639 3203004064 3201805619 := branch 4914 5 3639 [17,37,107,113,421] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1686 : Row 5075991628431360 3699 3255844384 3254611649 := branch 3811 5 3699 [37,43,113,421] .odds [[37,43,113,421,1861],[37,43],[37,43,113,421,1867],[53]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1714 : Row 6608262836797440 4815 146161184 146096683 := branch 5193 5 4815 [37,83,113,421] (.smooth [2,13,73,4813]) [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1734 : Row 2320908713410560 1623 43171665056 43168160221 := branch 12770 5 12317 [29,37,113,439,811] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1735 : Row 2372452645355520 1659 44130443552 44126269819 := branch 12770 5 10573 [29,37,113,439,829] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1736 : Row 2406815266652160 1683 44769629216 44765009551 := branch 24390 5 9691 [29,37,113,439] (.smooth [2,13,41,73,877]) [[29,37,113,439],[],[29,37],[101]] (xs:=[22801]) rfl rfl rfl rfl rfl (kcons r26 noKids)
theorem r1737 : Row 2492721819893760 1743 3566737952 3566296837 := branch 12770 5 8085 [29,37,67,113,439] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1738 : Row 2509903130542080 1755 53235104 53228311 := branch 16397 5 7837 [29,37,113,439] (.smooth [2,13,73,1753]) [[29,37,113,439],[101]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1743 : Row 2939435896750080 2055 4205923616 4205036569 := branch 6242 5 4741 [29,37,79,113,439] .powers [[29,37,113,439,3121]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1766 : Row 2423281505648640 1683 1733689264 1733496953 := branch 12770 4 9015 [17,29,37,113] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1767 : Row 2489146461634560 1683 23150543728 23147282843 := branch 12770 4 7099 [29,37,113,227] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1768 : Row 2034880052674560 1299 2911630112 2911552237 := branch 50654 5 37389 [11,29,37,59,113] .powers [[11,19,29,43,59]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1769 : Row 2072533962670080 1323 2965507616 2965386793 := branch 50654 5 24545 [29,37,113,661] (.smooth [2,31,73,1321]) [[19,29,43,113,661],[29,37],[]] (xs:=[25537]) rfl rfl rfl rfl rfl (kcons r27 noKids)
theorem r1770 : Row 2166668737658880 1383 3100201376 3099973183 := branch 24390 5 13585 [29,37,113,691] (.smooth [2,31,73,1381]) [[29,37],[29,37,113,691]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1771 : Row 2279630467645440 1455 3261833888 3261476851 := branch 21675 5 9135 [29,37,113,727] (.smooth [2,31,73,1453]) [[29,37],[29,37,113,727]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1772 : Row 2402005675130880 1533 1718467888 1718219579 := branch 12770 4 6921 [29,37,113,383] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1774 : Row 2543207837614080 1623 3638976416 3638318743 := branch 12770 5 5533 [29,37,113,811] (.smooth [2,31,73,1621]) [[29,37,113],[29,37,113,811],[]] (xs:=[6553]) rfl rfl rfl rfl rfl (kcons (splitChecked 24390 4 35517 [29,37,113,811] rfl rfl rfl (emptyBand rfl)) noKids)
theorem r1775 : Row 2552621315112960 1629 1826222896 1825888691 := branch 12770 4 5465 [11,29,37,113] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1776 : Row 2599688702607360 1659 3719792672 3719070577 := branch 12770 5 5151 [29,37,113,829] (.smooth [2,31,73,1657]) [[29,37,113],[29,37,113,829],[]] (xs:=[6553]) rfl rfl rfl rfl rfl (kcons r29 noKids)
theorem band_r1777_4933 : Band 2637342612602880 3773670176 3772905133 4933 7333 := windowBand [] .wheel [[],[17,29,37,113,173],[29,37,113,1523],[23,29,37,113,137],[19,29,37,113,139],[289],[],[],[],[],[],[29,37,113,1637],[],[67],[29,37,113,1481],[],[],[19,29,37,89],[],[11,29,37,113,251],[29,37,113],[],[29,37,53,113],[],[19,23],[29,37,113,1277],[29,37,113],[19,29,37,113,151],[],[17,29,37],[],[11,29,37,113],[29,37],[23,29,37,67],[],[29,37,43,79,113],[],[],[29,37,113],[29,37,113,1811],[29,37,113],[],[29,37,113,1553],[11,29,37,113,311],[],[17,19],[29,37,113],[],[29,37,113,1607],[],[],[],[],[29,37,113,1613],[],[29,37,113],[29,37,43,113],[],[29,37,47,113],[],[11,29,37],[],[11,29,37,113,227],[],[19,29,37],[29,37,113,1511],[29,37,47,71,113],[29,37,113,1721],[29,37,113,1307],[],[29,37],[],[],[],[11,29,37,113],[],[29,37,113,1361],[11,29,37,113,257],[],[29,37]] (xs:=[5041,5701,6121,6961,5077,6337,7177,6133,6553,5101,6361,6781,6997,5113,6373,7213,4933,5581,4957,6217,6637,7057,5821,6241,6661,5197,6037,7297,5413,5437,5857,6067,6277,5233,6073]) rfl rfl (kcons (splitChecked 50654 4 227341 [29,37,113,2521] rfl rfl rfl (emptyBand rfl)) (kcons (splitChecked 24390 4 36551 [29,37,113,2851] rfl rfl rfl (emptyBand rfl)) (kcons (splitChecked 24390 4 25385 [29,37,113,3061] rfl rfl rfl (emptyBand rfl)) (kcons r59 (kcons (splitChecked 50654 4 172265 [29,37,113,2539] rfl rfl rfl (emptyBand rfl)) (kcons r52 (kcons (splitChecked 12770 4 15767 [29,37,97,113] rfl rfl rfl (emptyBand rfl)) (kcons (splitChecked 24390 4 25181 [29,37,113,3067] rfl rfl rfl (emptyBand rfl)) (kcons r55 (kcons (splitChecked 50654 4 148553 [29,37,113,2551] rfl rfl rfl (emptyBand rfl)) (kcons r53 (kcons r58 (kcons r60 (kcons (splitChecked 50654 4 139051 [29,37,113,2557] rfl rfl rfl (emptyBand rfl)) (kcons r54 (kcons (splitChecked 12770 4 15595 [29,37,113,3607] rfl rfl rfl (emptyBand rfl)) (kcons r30 (kcons (splitChecked 24390 4 42393 [29,37,113,2791] rfl rfl rfl (emptyBand rfl)) (kcons r31 (kcons r49 (kcons r56 (kcons r61 (kcons (splitChecked 24390 4 32285 [29,37,71,113] rfl rfl rfl (emptyBand rfl)) (kcons r50 (kcons r57 (kcons (splitChecked 50654 4 96599 [23,29,37,113] rfl rfl rfl (emptyBand rfl)) (kcons (splitChecked 24390 4 26939 [29,37,113,3019] rfl rfl rfl (emptyBand rfl)) (kcons (splitChecked 12770 4 15217 [29,37,89,113] rfl rfl rfl (emptyBand rfl)) (kcons (splitChecked 50654 4 55467 [29,37,113,2707] rfl rfl rfl (emptyBand rfl)) (kcons (splitChecked 50654 4 53067 [29,37,113,2719] rfl rfl rfl (emptyBand rfl)) (kcons (splitChecked 12770 4 31221 [29,37,101,113] rfl rfl rfl (emptyBand rfl)) (kcons (splitChecked 24390 3 26359 [29,37,113] rfl rfl rfl (emptyBand rfl)) (kcons r51 (kcons (splitChecked 50654 4 85649 [29,37,113,2617] rfl rfl rfl (emptyBand rfl)) (kcons (splitChecked 24390 4 26245 [29,37,113,3037] rfl rfl rfl (emptyBand rfl)) noKids)))))))))))))))))))))))))))))))))))
theorem band_r1777_7333 : Band 2637342612602880 3773670176 3772905133 7333 9733 := windowBand [] .wheel [[29,37,113],[19,29,37,113,199],[11,29,37,113,401],[],[],[29,37,113,2003],[],[17,29],[],[83],[19,29,37,113,211],[23,29,37],[29,37,113,2267],[],[],[29,37,113,1901],[23,29,37,113,179],[29,37,113,2111],[11,29,37,113],[17,29,37,109],[],[],[83],[29,37,113,2273],[29,37,113],[],[],[],[],[11,29,37],[],[29,37,113],[],[29,37],[89],[],[],[23,29,37,97],[],[23,29,37,113,167],[],[29,37,113],[],[29,37,59,113],[17,29,37,113,263],[],[29,37,113],[],[17,29,37,113,257],[19,29,37,113,241],[17,29,37,113,233],[29,37,113,2243],[],[29,37],[],[29,37,113,1877],[17,29,37,113,227],[29,37,113],[29,37,113,2297],[],[29,37,113,1931],[],[],[29,37,113,2141],[29,37,113,2351],[11,19,23,29,37],[],[29,37,113],[29,37,59,71,113],[29,37],[19,29,37,113,193],[],[11,29,37,113],[29,37,71,113],[],[29,37,53,89,113],[29,37,113,2411]] (xs:=[9241,9661,8221,8641,9277,7393,7621,8461,9721,7417,8467,8677,8053,8893,7873,8713,9133,8101,8521,7477,8317,9181,9601,9397,7933,8353,7537,7753,9013]) rfl rfl (kcons r88 (kcons r92 (kcons r75 (kcons r81 (kcons r89 (kcons (splitChecked 12770 4 14815 [29,37,113,3697] rfl rfl rfl (emptyBand rfl)) (kcons (splitChecked 12770 4 13977 [29,37,103,113] rfl rfl rfl (emptyBand rfl)) (kcons r78 (kcons r93 (kcons (splitChecked 12770 4 14721 [29,37,113,3709] rfl rfl rfl (emptyBand rfl)) (kcons r79 (kcons r82 (kcons r73 (kcons r84 (kcons r71 (kcons r83 (kcons r86 (kcons r74 (kcons r80 (kcons (splitChecked 12770 4 14489 [29,37,113,3739] rfl rfl rfl (emptyBand rfl)) (kcons r76 (kcons r87 (kcons r91 (kcons r90 (kcons (splitChecked 12770 4 13037 [29,37,113,3967] rfl rfl rfl (emptyBand rfl)) (kcons r77 (kcons (splitChecked 12770 4 14269 [29,37,113,3769] rfl rfl rfl (emptyBand rfl)) (kcons (splitChecked 12770 4 13555 [29,37,113,3877] rfl rfl rfl (emptyBand rfl)) (kcons r85 noKids)))))))))))))))))))))))))))))
theorem band_r1777_9733 : Band 2637342612602880 3773670176 3772905133 9733 12133 := windowBand [] .wheel [[29,37],[29,37,59,89,113],[11,23,29,37],[],[],[29,37,113,2633],[],[29,37,113,2477],[],[29,37,113,2897],[19,29,37],[],[19,29,37,113,283],[],[29,37,113],[11,17,29,37,113],[11,29,37,113,461],[29,37,113,2693],[23,29,37,113,257],[],[29,37,113],[29,37,67,113],[11,29,37,113,509],[],[29,37,113,2957],[],[97],[23,29,37,113,239],[29,37,61,97,113],[29,37,113,3011],[],[29,37,113,2861],[29,37,113],[],[],[97],[],[29,37],[29,37,97,113],[107],[29,37,113,2447],[29,37,113,2657],[],[29,37,113],[29,37,47,61],[],[29,37],[23,29,37,113,263],[11,29,37,113],[29,37,113,2663],[],[],[],[17,29,37],[],[],[29,37,43],[17,29,37,113],[29,37],[11,29,37,113],[89],[17,29,37,113],[],[11,29,37],[11,29,37,113,467],[29,37,47],[],[29,37,43,113,139]] (xs:=[11971,9901,11161,10957,10333,11173,10357,11617,9733,9973,12073,9781,10201,10837,11677,10861,11701,9817,11497,10453,11317,11113]) rfl rfl (kcons r114 (kcons r97 (kcons r107 (kcons r105 (kcons r100 (kcons r108 (kcons r101 (kcons r111 (kcons r94 (kcons r98 (kcons r115 (kcons r95 (kcons r99 (kcons r103 (kcons r112 (kcons r104 (kcons r113 (kcons r96 (kcons r110 (kcons r102 (kcons r109 (kcons r106 noKids))))))))))))))))))))))
theorem band_r1777_12133 : Band 2637342612602880 3773670176 3772905133 12133 14153 := windowBand [] .wheel [[29,37,113],[],[29,37,113],[29,37,43,71],[],[],[],[29,37,71,89,113],[29,37,107,113],[23,29,37,113,293],[29,37,59],[29,37,113,3527],[],[],[23,29,37],[],[11,29],[],[11,29,37,113],[29,37,113,3323],[29,37],[],[],[29,37,61,109,113],[11,29,37,113,557],[],[],[29,37,47,113],[],[29,37,113,3491],[],[],[11,29,37,113,569],[19,29,37,113],[],[29,37,89,113],[],[29,37,113],[],[29,37,113,3137],[],[29,37,113],[11,29,37,113,599],[29,37],[29,37,113],[],[29,37,113,3191],[],[19,29,37,113,331],[],[29,37,113,3407],[29,37,113,3041],[23,29,37,113,269],[29,37,113,3251],[17,29,37,113,401]] (xs:=[12601,12421,12841,13681,12433,12853,13693,12241,13921,12457,13093,13513,13933,12301,12721,12541,13381,14011,12757,12553,12157,13417]) rfl rfl (kcons r124 (kcons r119 (kcons (close 4 [29,37,113,6421] rfl) (kcons (close 4 [29,37,113,6841] rfl) (kcons r120 (kcons (close 4 [29,37,113,6427] rfl) (kcons (close 4 [29,37,113,167] rfl) (kcons r117 (kcons (close 4 [29,37,113,6961] rfl) (kcons r121 (kcons (close 4 [29,37,113,6547] rfl) (kcons (close 4 [29,37,113,233] rfl) (kcons (close 4 [29,37,113,6967] rfl) (kcons r118 (kcons r125 (kcons r122 (kcons (close 4 [29,37,113,6691] rfl) (kcons (close 3 [29,37,113] rfl) (kcons r126 (kcons r123 (kcons r116 (kcons (close 4 [29,37,113,6709] rfl) noKids))))))))))))))))))))))
theorem r1777 : Row 2637342612602880 1683 3773670176 3772905133 := splitChecked 14153 5 4933 [29,37,113] rfl rfl rfl (join (join band_r1777_4933 band_r1777_7333) (join band_r1777_9733 band_r1777_12133))
theorem r1779 : Row 2750304342589440 1755 3935302688 3934408801 := branch 11519 5 4403 [29,37,113,877] (.smooth [2,31,73,1753]) [[29,37,113],[29,37,113,877],[]] (xs:=[6553]) rfl rfl rfl rfl rfl (kcons (splitChecked 12770 4 13409 [29,37,113,877] rfl rfl rfl (emptyBand rfl)) noKids)
theorem r1780 : Row 2825612162580480 1803 4043057696 4042077913 := branch 4914 5 4127 [17,29,37,53,113] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1782 : Row 2938573892567040 1875 4204690208 4203581581 := branch 8097 5 3793 [29,37,113,937] (.smooth [2,31,73,1873]) [[29,37,113],[]] (xs:=[6553]) rfl rfl rfl rfl rfl (kcons r139 noKids)
theorem r1783 : Row 3032708667555840 1935 4339383968 4338167971 := branch 7136 5 3569 [29,37,113,967] (.smooth [2,31,73,1933]) [[]] (xs:=[6553]) rfl rfl rfl rfl rfl (kcons r140 noKids)
theorem r1784 : Row 3126843442544640 1995 4474077728 4472754361 := branch 6420 5 3381 [29,37,113,997] (.smooth [2,31,73,1993]) [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1786 : Row 3164497352540160 2019 4527955232 4526588917 := branch 6182 5 3313 [29,37,113,1009] (.smooth [2,31,73,2017]) [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1788 : Row 3352766902517760 2139 4797342752 4795761697 := branch 5272 5 3035 [29,37,113,1069] (.smooth [2,31,73,2137]) [[]] (xs:=[4273]) rfl rfl rfl rfl rfl (kcons r141 noKids)
theorem band_r1793_2767 : Band 3597517317488640 166049888 165989881 2767 5167 := windowBand [] .wheel [[],[19,29,37,47],[11,29,37,113,191],[],[],[29,37,113,743],[],[],[23,29,37],[],[29,37,113,1163],[29,37],[29,37,113,797],[43],[11,29,37],[19,29,37,53],[17,29,37,113,137],[],[47],[29,37],[29,37,113,1061],[11,29,37],[29,37,113],[19,29,37,79,113],[29,37],[29,37,113,1013],[],[],[],[],[17,29,37,107,113],[],[29,37,113,1277],[29,37,113,701],[17,29,37,101,113],[29,37,113,911],[29,37,41,47,113],[],[19,29,37,59],[29,37,113],[],[],[29,37,113],[11,29,37,113,167],[23,29,37,89,113],[],[29,37,113,1181],[],[23,29,37,113],[],[29,37,113],[],[29,37],[29,37,113],[],[],[29,37,113,977],[29,37,113],[],[43],[29,37,113],[],[29,37,113,983],[],[19,29,37],[29,37,113,827],[],[29,37],[],[29,37,113],[29,37,43,113],[],[],[17,29,37],[],[29,37,113,1091],[11,29,37,113,227],[],[53],[47],[29,37,113,887],[],[11,19,29,37,113],[11],[11,19],[11],[53],[29,37,113,1151],[]] (xs:=[3361,4621,5041,3181,4021,4441,5077,4261,5101,2797,3217,4057,4273,5113,3253,4513,4933,3061,3481,2857,3697,4957,3721,4561,3517,4357,3313,3733,4153,2917,4177,4813]) rfl rfl (kcons r150 (kcons (close 4 [29,37,113,2311] rfl) (kcons (close 4 [29,37,113,2521] rfl) (kcons r146 (kcons r156 (kcons r163 (kcons (close 4 [29,37,113,2539] rfl) (kcons r160 (kcons (close 4 [29,37,113,2551] rfl) (kcons (splitChecked 50654 4 251091 [29,37,113,1399] rfl rfl rfl (emptyBand rfl)) (kcons r147 (kcons r157 (kcons r161 (kcons (close 4 [29,37,113,2557] rfl) (kcons r148 (kcons (close 4 [29,37,61,113] rfl) (kcons (close 4 [29,37,113,2467] rfl) (kcons (splitChecked 24390 4 28731 [29,37,113,1531] rfl rfl rfl (emptyBand rfl)) (kcons (splitChecked 12770 4 13475 [29,37,113,1741] rfl rfl rfl (emptyBand rfl)) (kcons (splitChecked 50654 4 87045 [29,37,113,1429] rfl rfl rfl (emptyBand rfl)) (kcons r153 (kcons (close 4 [29,37,67,113] rfl) (kcons r154 (kcons (close 4 [29,37,113,2281] rfl) (kcons (splitChecked 12770 4 12961 [29,37,113,1759] rfl rfl rfl (emptyBand rfl)) (kcons r162 (kcons r149 (kcons r155 (kcons r158 (kcons (splitChecked 50654 4 53519 [29,37,113,1459] rfl rfl rfl (emptyBand rfl)) (kcons r159 (kcons r167 noKids))))))))))))))))))))))))))))))))
theorem band_r1793_5167 : Band 3597517317488640 166049888 165989881 5167 7567 := windowBand [] .wheel [[17,29,37,113,173],[29,37,113,1523],[23,29,37,113,137],[29,37,113],[19,29,37,113,199],[19,29,37,113,139],[289],[],[],[],[],[29,37,113,1637],[],[83],[67],[29,37,113,1481],[],[],[19,29,37,89],[],[11,29,37,113,251],[29,37,113],[],[29,37,53,113],[],[19,23],[17,29,37,109],[29,37,113],[19,29,37,113,151],[],[17,29,37],[],[11,29,37,113],[29,37],[23,29,37,67],[],[29,37,43,79,113],[],[29,37,113],[29,37,113,1811],[],[29,37,113,1553],[11,29,37,113,311],[17,19],[29,37,113],[],[29,37,113,1607],[],[],[],[29,37,41,71,113],[],[29,37,113,1613],[],[29,37,113],[],[29,37,47,113],[],[11,29,37],[29,37,41,89,113],[29,37,113,1877],[],[19,29,37],[29,37,113,1511],[29,37,47,71,113],[29,37,113,1721],[29,37,113,1307],[],[29,37],[],[29,37,41,113],[],[11,29,37,113],[],[],[29,37,113,1361],[11,29,37,113,257],[],[29,37],[19,29,37,113,193]] (xs:=[5701,6121,6961,6337,7177,6133,6553,7393,6361,6781,6997,7417,6373,7213,5581,6217,6637,7057,7477,6241,6661,5197,6037,5413,5437,5857,6277,7537,5233,6073]) rfl rfl (kcons (close 4 [29,37,113,2851] rfl) (kcons (close 4 [29,37,113,3061] rfl) (kcons (close 4 [29,37,59,113] rfl) (kcons (close 4 [29,37,113,3169] rfl) (kcons r198 (kcons (close 4 [29,37,113,3067] rfl) (kcons r191 (kcons (close 4 [29,37,113,3697] rfl) (kcons (close 4 [29,37,113,3181] rfl) (kcons (close 4 [29,37,113,3391] rfl) (kcons (close 4 [29,37,113,3499] rfl) (kcons (close 4 [29,37,113,3709] rfl) (kcons (close 4 [29,37,113,3187] rfl) (kcons (close 4 [29,37,113,3607] rfl) (kcons (close 4 [29,37,113,2791] rfl) (kcons (close 4 [29,37,113,3109] rfl) (kcons (close 4 [29,37,113,3319] rfl) (kcons (close 4 [29,37,113,3529] rfl) (kcons (close 4 [29,37,113,3739] rfl) (kcons (close 4 [29,37,113,3121] rfl) (kcons (close 4 [29,37,113,3331] rfl) (kcons r174 (kcons (close 4 [29,37,113,3019] rfl) (kcons (close 4 [29,37,113,2707] rfl) (kcons (close 4 [29,37,113,2719] rfl) (kcons r180 (kcons (close 4 [29,37,43,113] rfl) (kcons (close 4 [29,37,113,3769] rfl) (kcons (close 4 [29,37,113,2617] rfl) (kcons (close 4 [29,37,113,3037] rfl) noKids))))))))))))))))))))))))))))))
theorem band_r1793_7567 : Band 3597517317488640 166049888 165989881 7567 8993 := windowBand [] .wheel [[11,29,37,113,401],[29,37,113,2003],[],[17,29],[],[19,29,37,113,211],[23,29,37],[29,37,113,1901],[23,29,37,113,179],[29,37,113,2111],[],[],[83],[],[],[11,29,37],[],[29,37,113],[],[],[],[23,29,37,97],[23,29,37,113,167],[],[29,37,113],[],[29,37,59,113],[17,29,37,113,263],[],[17,29,37,113,257],[17,29,37,113,233],[29,37,113,2243],[17,29,37,113,227],[29,37,113],[29,37,113,1931],[],[],[29,37,113,2141],[29,37,113],[29,37,59,71,113],[],[11,29,37,113],[29,37,71,113]] (xs:=[8221,8641,7621,8461,8467,8677,8053,8893,7873,8713,8101,8521,8317,7933,8353,7753]) rfl rfl (kcons (close 4 [29,37,113,4111] rfl) (kcons (close 4 [29,37,113,149] rfl) (kcons (close 4 [29,37,103,113] rfl) (kcons (close 4 [29,37,113,4231] rfl) (kcons (close 3 [29,37,113] rfl) (kcons (close 4 [29,37,113,4339] rfl) (kcons (close 4 [29,37,113,4027] rfl) (kcons (close 4 [29,37,113,4447] rfl) (kcons (close 4 [29,37,113,127] rfl) (kcons (close 4 [29,37,113,4357] rfl) (kcons (close 4 [29,37,113,4051] rfl) (kcons (close 4 [29,37,113,4261] rfl) (kcons (close 4 [29,37,113,4159] rfl) (kcons (close 4 [29,37,113,3967] rfl) (kcons (close 4 [29,37,113,4177] rfl) (kcons (close 4 [29,37,113,3877] rfl) noKids))))))))))))))))
theorem r1793 : Row 3597517317488640 2295 166049888 165989881 := splitChecked 8993 5 2767 [29,37,113] rfl rfl rfl (join band_r1793_2767 (join band_r1793_5167 band_r1793_7567))
theorem r1794 : Row 3672825137479680 2343 5255301536 5253355423 := branch 4337 5 2701 [29,37,113,1171] (.smooth [2,31,73,2341]) [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1797 : Row 3729306002472960 2379 5336117792 5334107257 := branch 4479 5 2655 [29,37,41,113] (.smooth [2,31,73,2377]) [[]] (xs:=[3361]) rfl rfl rfl rfl rfl (kcons r220 noKids)
theorem r1798 : Row 3823440777461760 2439 5470811552 5468693647 := branch 2810 5 2583 [23,29,37,53,113] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1800 : Row 3879921642455040 2475 5551627808 5549445481 := branch 3945 5 2543 [29,37,113,1237] (.smooth [2,31,73,2473]) [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1801 : Row 4011710327439360 2559 5740199072 5737866427 := branch 3748 5 2559 [29,37,113,1279] (.smooth [2,31,73,2557]) [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1802 : Row 4068191192432640 2595 5821015328 5818618261 := branch 3673 5 2595 [29,37,113,1297] (.smooth [2,31,73,2593]) [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1804 : Row 4256460742410240 2715 6090402848 6087791041 := branch 3482 5 2715 [23,29,37,59,113] .powers [[23,29,37,113,1741]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1806 : Row 4388249427394560 2799 6278974112 6276211987 := branch 3329 5 2799 [29,37,113,1399] (.smooth [2,31,73,2797]) [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1809 : Row 4482384202383360 2859 6413667872 6410798377 := branch 3247 5 2859 [29,37,113,1429] (.smooth [2,31,73,2857]) [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1810 : Row 4576518977372160 2919 6548361632 6545384767 := branch 3173 5 2919 [29,37,113,1459] (.smooth [2,31,73,2917]) [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1838 : Row 6515695342141440 4155 300743648 300576271 := branch 4490 5 4155 [29,37,67,113] (.smooth [2,31,73,4153]) [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1850 : Row 2013447494123520 1239 37452520352 37451512369 := branch 50654 5 37155 [29,37,113,499,619] .powers [[19,29,31,43,113]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1852 : Row 2247834267893760 1383 41812393376 41807746441 := branch 12770 5 8997 [29,37,113,499,691] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1856 : Row 2736140046581760 1683 50895462176 50883234091 := branch 10286 5 4163 [29,37,113,499] (.smooth [2,13,41,73,997]) [[29,37],[29,37,113],[29,37,113],[29,37,113,499],[29,37,113,499],[]] (xs:=[6553]) rfl rfl rfl rfl rfl (kcons r221 noKids)
theorem r1857 : Row 2833801202319360 1743 4054775072 4053717817 := branch 4490 5 3835 [29,37,67,113,499] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1861 : Row 3243978056417280 1995 60523424 60503251 := branch 5255 5 3001 [29,37,113,499] (.smooth [2,13,73,1993]) [[29,37,113]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1877 : Row 1993190395822080 1119 2851978016 2851897729 := branch 50654 5 35523 [29,37,43,113,547] .powers [[19,29,31,43,113]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1878 : Row 2057429298462720 1155 38270634272 38268488131 := branch 24390 5 17833 [29,37,113,547,577] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1879 : Row 2143081168650240 1203 39863861024 39860245003 := branch 12770 5 11025 [29,37,113,547,601] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1880 : Row 2164494136197120 1215 40262167712 40258184221 := branch 12770 5 10107 [29,37,113,547,607] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1881 : Row 2207320071290880 1239 41058781088 41054062657 := branch 12770 5 8701 [29,37,113,547,619] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1887 : Row 2999599870525440 1683 55796128544 55777813723 := branch 5379 5 3047 [29,37,113,547] (.smooth [2,13,41,73,1093]) [[],[29,37,113]] (xs:=[3361]) rfl rfl rfl rfl rfl (kcons (splitChecked 24390 4 32455 [29,37,113,547] rfl rfl rfl (emptyBand rfl)) noKids)
theorem r1888 : Row 3106664708259840 1743 4445204768 4443654601 := branch 4490 5 2867 [29,37,67,113,547] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1902 : Row 2102606154055680 1155 3008536736 3008308939 := branch 24390 5 13207 [29,37,43,113,577] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1903 : Row 2190138760642560 1203 3133783712 3133437907 := branch 12770 5 9063 [29,37,43,113,601] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1904 : Row 2212021912289280 1215 3165095456 3164720149 := branch 12770 5 8433 [29,37,43,113,607] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1905 : Row 2255788215582720 1239 3227718944 3227284633 := branch 12770 5 7431 [29,37,43,113,619] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1911 : Row 3065464826511360 1683 4386253472 4384727587 := branch 5094 5 2875 [29,37,43,113] (.smooth [2,41,73,1117]) [[],[29,37,43,113],[],[]] (xs:=[3361,3181,3697]) rfl rfl rfl rfl rfl (kcons r224 (kcons r223 (kcons (splitChecked 12770 4 12905 [29,37,43,113] rfl rfl rfl (emptyBand rfl)) noKids)))
theorem r1922 : Row 2260725148631040 1203 42052179104 42046364473 := branch 12770 5 7233 [29,37,113,577,601] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1930 : Row 3164262260490240 1683 58859045024 58836925993 := branch 4277 5 2661 [29,37,113,577] (.smooth [2,13,41,73,1153]) [[],[29,37,113]] (xs:=[3361]) rfl rfl rfl rfl rfl (kcons r226 noKids)
theorem r1949 : Row 3295992172462080 1683 61309378208 61284215809 := branch 3722 5 2437 [29,37,113,601] (.smooth [2,13,41,73,1201]) [[]] (xs:=[3361]) rfl rfl rfl rfl rfl (kcons r227 noKids)
theorem r1965 : Row 3328924650455040 1683 61921961504 61896038263 := branch 3611 5 2389 [29,37,113,607] (.smooth [2,13,41,73,1213]) [[]] (xs:=[3361]) rfl rfl rfl rfl rfl (kcons r228 noKids)
theorem r1980 : Row 3394789606440960 1683 63147128096 63119683171 := branch 3412 5 2301 [29,37,113,619] (.smooth [2,13,41,73,1237]) [[],[],[]] (xs:=[3361,2473,2377]) rfl rfl rfl rfl rfl (kcons r231 (kcons (splitChecked 24390 4 32865 [29,37,113,619] rfl rfl rfl (emptyBand rfl)) (kcons (splitChecked 50654 4 70905 [29,37,113,619] rfl rfl rfl (emptyBand rfl)) noKids)))
theorem r1989 : Row 3559451996405760 1683 66210044576 66178795441 := branch 3482 5 2119 [11,29,37,59,113] .powers [[11,29,37,113,1741]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r1994 : Row 3625316952391680 1683 67435211168 67402440349 := branch 2901 5 2057 [29,37,113,661] (.smooth [2,13,41,73,1321]) [[29,37,113,661],[]] (xs:=[2377]) rfl rfl rfl rfl rfl (kcons (splitChecked 12770 4 15275 [29,37,113,661] rfl rfl rfl (emptyBand rfl)) noKids)
theorem r2005 : Row 3789979342356480 1683 70498127648 70461552619 := branch 2647 5 1927 [29,37,113,691] (.smooth [2,13,41,73,1381]) [[29,37,113,691],[]] (xs:=[2377]) rfl rfl rfl rfl rfl (kcons r233 noKids)
theorem r2015 : Row 3987574210314240 1683 74173627424 74132487343 := branch 2416 5 1803 [29,37,113,727] (.smooth [2,13,41,73,1453]) [[29,37,113,727],[]] (xs:=[2377]) rfl rfl rfl rfl rfl (kcons (close 4 [29,37,113,727] rfl) noKids)
theorem r2020 : Row 4382763946229760 1683 81524626976 81474356791 := branch 2210 5 1683 [17,29,37,47,113] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r2022 : Row 4448628902215680 1683 82749793568 82698001699 := branch 2060 5 1683 [29,37,113,811] (.smooth [2,13,41,73,1621]) [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r2025 : Row 4547426336194560 1683 84587543456 84533469061 := branch 2004 5 1683 [29,37,113,829] (.smooth [2,13,41,73,1657]) [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r2029 : Row 4777953682145280 1743 6836586656 6832017403 := branch 3260 5 1743 [29,37,67,113] (.smooth [2,41,73,1741]) [[]] (xs:=[2377]) rfl rfl rfl rfl rfl (kcons r235 noKids)
theorem r2030 : Row 4810886160138240 1755 89488209824 89428048693 := branch 1879 5 1755 [29,37,113,877] .odds [[29,37,113],[17,29,37,53,113],[29,37,113],[29,37,113,467],[29,37,113,877,937]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r2031 : Row 4942616072110080 1803 91938543008 91875338509 := branch 2810 5 1803 [17,29,37,53,113] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r2038 : Row 5634198109962240 2055 8061753248 8055662311 := branch 2190 5 2055 [29,37,79,113] .odds [[31],[29,37,79,113],[29,37,79,113,1069],[23,29,37,47,79]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r2050 : Row 6523375015772160 2379 2959574176 2957141861 := branch 2767 5 2379 [29,37,113] .wheel [[],[29,37,113,683],[11,29,37],[],[29,37],[],[23,29,37,53,113],[29,37,113],[29,37],[29,37,113,617],[],[],[11,29,37,61],[29,37,113,677],[29,37,113],[23,29,37,59,113]] (xs:=[2521,2557,2593,2677,2473]) rfl rfl rfl rfl rfl (kcons (close 4 [29,37,97,113] rfl) (kcons (close 4 [29,37,113,1279] rfl) (kcons (close 4 [29,37,113,1297] rfl) (kcons (close 4 [29,37,103,113] rfl) (kcons (close 4 [29,37,113,1237] rfl) noKids)))))
theorem r2072 : Row 551032975933440 1299 931806304 931719917 := branch 12770 5 10787 [29,59,61,79,113] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r2073 : Row 561229422673920 1323 10439535392 10438421443 := branch 12770 5 9371 [29,61,79,113,661] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r2075 : Row 617309879746560 1455 11482698656 11480684401 := branch 6242 5 5701 [29,61,79,113,727] .powers [[29,61,113,727,3121]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r2076 : Row 688685006929920 1623 12810360992 12807200893 := branch 6242 5 4053 [29,61,79,113,811] .powers [[29,61,113,811,3121]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r2077 : Row 703979677040640 1659 13094860064 13091454427 := branch 6242 5 3845 [29,61,79,113,829] .powers [[29,61,113,829,3121]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r2078 : Row 714176123781120 1683 13284526112 13280956783 := branch 6994 5 3721 [29,61,79,113] (.smooth [2,11,13,41,157]) [[],[],[29,61,79,113],[29,61,79],[]] (xs:=[3721,6241,6553]) rfl rfl rfl rfl rfl (kcons (splitChecked 38950082 4 95718887 [29,79,113,1861] rfl rfl rfl (emptyBand rfl)) (kcons r242 (kcons (close 4 [29,61,79,113] rfl) noKids)))
theorem r2079 : Row 739667240632320 1743 1058360864 1058054821 := branch 4490 5 3459 [29,61,67,79,113] .powers [[29,67,79,113,1861]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r2080 : Row 744765464002560 1755 13853524256 13849463851 := branch 3722 5 3411 [29,61,79,113,877] .powers [[29,79,113,877,1861]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r2081 : Row 795747697704960 1875 14801854496 14796975631 := branch 3722 5 3033 [29,61,79,113,937] .powers [[29,79,113,937,1861]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r2082 : Row 821238814556160 1935 15276019616 15270731521 := branch 3722 5 2889 [29,61,79,113,967] .powers [[29,79,113,967,1861]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r2083 : Row 846729931407360 1995 15750184736 15744487411 := branch 3722 5 2765 [29,61,79,113,997] .powers [[29,79,113,997,1861]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r2084 : Row 856926378147840 2019 15939850784 15933989767 := branch 3722 5 2719 [29,61,79,113,1009] .powers [[29,79,113,1009,1861]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r2085 : Row 872221048258560 2055 1248026912 1247557177 := branch 6242 5 2657 [29,61,79,113] (.smooth [2,11,157,2053]) [[],[],[29,61,79,113]] (xs:=[3721,6241]) rfl rfl rfl rfl rfl (kcons r244 (kcons (close 4 [29,61,113,3121] rfl) noKids))
theorem r2086 : Row 907908611850240 2139 16888181024 16881501547 := branch 3722 5 2529 [29,61,79,113,1069] .powers [[29,79,113,1069,1861]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r2087 : Row 943596175441920 2223 1595637472 1594978163 := branch 3722 5 2421 [29,61,79,101,113] .powers [[29,79,101,113,1861]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r2088 : Row 994578409144320 2343 18500342432 18492271573 := branch 3722 5 2343 [29,61,79,113,1171] .powers [[29,79,113,1171,1861]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r2089 : Row 1009873079255040 2379 18784841504 18776525107 := branch 3722 5 2379 [29,41,61,79,113] .powers [[29,41,79,113,1861]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r2090 : Row 1050658866216960 2475 19543505696 19534534531 := branch 3722 5 2475 [29,61,79,113,1237] .powers [[29,79,113,1237,1861]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r2091 : Row 1071051759697920 2523 1532525984 1531810711 := branch 3722 5 2523 [29,61,79,97,113] .powers [[29,79,97,113,1861]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r2092 : Row 1086346429808640 2559 20207336864 20197792777 := branch 3722 5 2559 [29,61,79,113,1279] .powers [[29,79,113,1279,1861]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r2093 : Row 1101641099919360 2595 20491835936 20482046311 := branch 3722 5 2595 [29,61,79,113,1297] .powers [[29,79,113,1297,1861]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r2094 : Row 1137328663511040 2679 1627359008 1626561889 := branch 3722 5 2679 [29,61,79,103,113] .powers [[29,79,103,113,1861]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r2095 : Row 1139877775196160 2685 963776528 963303643 := branch 3722 4 2685 [29,61,79,113] .powers [[29,79,113,1861]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r2096 : Row 1188310897213440 2799 22103997344 22092816337 := branch 3722 5 2799 [29,61,79,113,1399] .powers [[29,79,113,1399,1861]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r2097 : Row 1203605567324160 2835 1722192032 1721313067 := branch 3722 5 2835 [29,61,79,109,113] .powers [[29,79,109,113,1861]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r2098 : Row 1213802014064640 2859 22578162464 22566572227 := branch 3722 5 2859 [29,61,79,113,1429] .powers [[29,79,113,1429,1861]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r2099 : Row 1239293130915840 2919 23052327584 23040328117 := branch 3722 5 2919 [29,61,79,113,1459] .powers [[29,79,113,1459,1861]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r2100 : Row 1274980694507520 3003 23716158752 23703586363 := branch 3722 5 3003 [19,29,61,79,113] .powers [[19,29,79,113,1861]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r2101 : Row 1300471811358720 3063 24190323872 24177342253 := branch 3722 5 3063 [29,61,79,113,1531] .powers [[29,79,113,1531,1861]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r2104 : Row 1402436278763520 3303 2006691104 2005566601 := branch 3722 5 3303 [29,61,79,113,127] .powers [[29,79,113,127,1861]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r2109 : Row 1534990086389760 3615 2196357152 2195068957 := branch 3722 5 3615 [29,61,79,113,139] .powers [[29,79,113,139,1861]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r2113 : Row 741469478830080 1683 168197744 168113377 := branch 3722 4 1993 [29,61,113] (.smooth [2,11,13,41,163]) [[],[29,61],[29,61,113],[29,61],[],[29,61,113]] (xs:=[3721,2377]) rfl rfl rfl rfl rfl (kcons (close 3 [29,113,1861] rfl) (kcons r246 noKids))
theorem r2114 : Row 282548193607680 543 5255732768 5254692439 := branch 9410 5 5051 [29,61,97,113,271] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r2115 : Row 298216300462080 573 19395728 19390009 := branch 3722 4 3391 [29,61,97,113] .powers [[29,97,113,1861]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r2116 : Row 301349921832960 579 5605467296 5603712601 := branch 4914 5 3195 [17,29,61,97,113] .powers [[17,29,97,113,1861]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r2117 : Row 320151650058240 615 5955201824 5952732763 := branch 3722 5 2411 [29,61,97,113,307] .powers [[29,97,113,307,1861]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r2122 : Row 439229262151680 843 281730592 281489441 := branch 2516 5 1169 [61,97,113,421] (.smooth [2,11,13,29,193]) [[61,97],[61,97,113]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r2124 : Row 501901689569280 963 718151456 717430333 := branch 1370 5 995 [29,37,61,97,113] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r2133 : Row 240382314332160 423 10595728 10594541 := branch 12770 4 8927 [29,53,61,113] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r2136 : Row 235430218383360 363 36192416 36181357 := branch 6607 5 3273 [29,61,113,181] (.smooth [2,13,19,241]) [[],[29,61,113],[]] (xs:=[3721,6553]) rfl rfl rfl rfl rfl (kcons (splitChecked 24390 4 27101 [29,113,181,1861] rfl rfl rfl (emptyBand rfl)) (kcons r249 noKids))
theorem r2137 : Row 258908024094720 399 39801632 39779503 := branch 3722 5 1799 [29,61,113,199] (.smooth [2,13,241,397]) [[],[41]] (xs:=[3721]) rfl rfl rfl rfl rfl (kcons (close 4 [29,113,199,1861] rfl) noKids)
theorem r2138 : Row 274559894568960 423 42207776 42178267 := branch 3461 5 1431 [29,61,113,211] (.smooth [2,13,241,421]) [[41],[]] (xs:=[1681]) rfl rfl rfl rfl rfl (kcons r251 noKids)
theorem r2139 : Row 298037700280320 459 45816992 45776413 := branch 2088 5 1129 [29,61,113,229] (.smooth [2,13,241,457]) [[41],[],[29,61,113]] (xs:=[1681]) rfl rfl rfl rfl rfl (kcons r252 noKids)
theorem r2142 : Row 352819246940160 543 54238496 54172087 := branch 1214 5 817 [29,61,113,271] (.smooth [2,13,241,541]) [[]] (xs:=[841]) rfl rfl rfl rfl rfl (kcons (splitChecked 12770 4 27185 [61,113,271,421] rfl rfl rfl (emptyBand rfl)) noKids)
theorem r2143 : Row 356732214558720 549 27420016 27385889 := branch 842 4 803 [29,61,113,137] .powers [[61,113,137,421]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r2144 : Row 376297052651520 579 57847712 57770233 := branch 1336 5 747 [17,29,61,113] (.smooth [2,13,241,577]) [[],[],[17,29,61,113]] (xs:=[841,1153]) rfl rfl rfl rfl rfl (kcons (splitChecked 4914 4 6583 [17,61,113,421] rfl rfl rfl (emptyBand rfl)) (kcons r255 noKids))
theorem r2145 : Row 399774858362880 615 61456928 61368379 := branch 959 5 695 [29,61,113,307] (.smooth [2,13,241,613]) [[]] (xs:=[841]) rfl rfl rfl rfl rfl (kcons (splitChecked 3722 4 3945 [61,113,307,421] rfl rfl rfl (emptyBand rfl)) noKids)
theorem r2146 : Row 431078599311360 663 66269216 66165907 := branch 860 5 663 [29,61,113,331] .odds [[29,61,113,331,337],[29,61,113,173],[29,61,113,331,367],[29,47],[29,61,113,331,379],[29,61,113,197],[29,61,103],[]] (xs:=[841]) rfl rfl rfl rfl rfl (kcons (close 4 [61,113,331,421] rfl) noKids)
theorem r2147 : Row 438904534548480 675 67472288 67365289 := branch 842 5 675 [29,61,113,337] .odds [[29,61,113,173],[29,61,113,337,367],[29,47],[29,61,113,337,379],[29,61,113,197],[29,61,103],[]] (xs:=[841]) rfl rfl rfl rfl rfl (kcons (close 4 [61,113,337,421] rfl) noKids)
theorem r2149 : Row 478034210734080 735 73487648 73362199 := branch 842 5 735 [29,61,113,367] .odds [[29,47],[29,61,113,367,379],[29,61,113,197],[29,61,103],[]] (xs:=[841]) rfl rfl rfl rfl rfl (kcons (close 4 [61,113,367,421] rfl) noKids)
theorem r2150 : Row 493686081208320 759 75893792 75760963 := branch 842 5 759 [29,61,113,379] .odds [[29,61,113,197],[29,61,103],[]] (xs:=[841]) rfl rfl rfl rfl rfl (kcons (close 4 [61,113,379,421] rfl) noKids)
theorem r2152 : Row 548467627868160 843 2907424 2901953 := branch 1306 5 843 [61,113,421] .wheel [[61,113,263,421],[17,19,61,113],[],[17,61,113,421],[],[61,113,163],[61,113,227,421],[],[61,113,281,421],[],[],[61,113,293,421],[],[],[],[]] (xs:=[877,1093,1117,1153,961,1201,997,1213,1237]) rfl rfl rfl rfl rfl (kcons (close 4 [61,113,421,439] rfl) (kcons (close 4 [61,113,421,547] rfl) (kcons (close 4 [43,61,113,421] rfl) (kcons (close 4 [61,113,421,577] rfl) (kcons r262 (kcons (close 4 [61,113,421,601] rfl) (kcons (close 4 [61,113,421,499] rfl) (kcons (close 4 [61,113,421,607] rfl) (kcons (close 4 [61,113,421,619] rfl) noKids)))))))))
theorem r2156 : Row 626726980239360 963 7411232 7396189 := branch 1095 5 963 [29,37,61,113] .odds [[29,37,61,113,499],[29,37,61,113],[29,37,61,113,547]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r2161 : Row 234618399375360 315 4364181536 4362352231 := branch 3722 5 2385 [29,61,113,139,157] .powers [[29,113,139,157,1861]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r2165 : Row 315572990853120 423 5870033312 5862779113 := branch 842 5 809 [29,61,113,139,211] .powers [[]] (xs:=[841]) rfl rfl rfl rfl rfl (kcons (splitChecked 19322 4 20743 [61,113,139,211] rfl rfl rfl (emptyBand rfl)) noKids)
theorem r2166 : Row 342557854679040 459 6371983904 6362921407 := branch 842 5 703 [29,61,113,139,229] .powers [[61,113,139,229,421]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r2176 : Row 305766217236480 363 5687615648 5680473049 := branch 842 5 797 [29,61,113,157,181] .powers [[61,113,157,181,421]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r2177 : Row 315930191216640 375 534243424 533525093 := branch 842 5 743 [17,29,61,113,157] .powers [[17,61,113,157,421]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r2178 : Row 336258139176960 399 6254801696 6245381971 := branch 842 5 665 [29,61,113,157,199] .powers [[61,113,157,199,421]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r2189 : Row 364379549614080 375 616172128 615083069 := branch 842 5 565 [17,29,61,113,181] .powers [[17,61,113,181,421]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r2204 : Row 582401662402560 579 984851296 982093961 := branch 842 5 579 [17,29,61,113] (.smooth [2,11,13,373,577]) [[]] (xs:=[841]) rfl rfl rfl rfl rfl (kcons (close 4 [17,61,113,421] rfl) noKids)
theorem r2221 : Row 187710826168320 279 3491644832 3490519489 := branch 6242 5 3103 [29,79,97,113,139] .powers [[29,97,113,139,3121]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r2222 : Row 212106457006080 315 25130144 25111651 := branch 2854 5 1359 [29,79,97,113] (.smooth [2,13,193,313]) [[29,79,97],[29,79,97],[],[],[]] (xs:=[1681,2053,2521]) rfl rfl rfl rfl rfl (kcons r272 (kcons r273 (kcons r274 noKids)))
theorem r2224 : Row 269029595627520 399 5004270752 4997218549 := branch 842 5 709 [29,79,97,113,199] .powers [[79,97,113,199,421]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r2225 : Row 285293349519360 423 5306795936 5298558361 := branch 842 5 645 [29,79,97,113,211] .powers [[]] (xs:=[841]) rfl rfl rfl rfl rfl (kcons r275 noKids)
theorem r2235 : Row 234395383971840 279 4360033184 4354153177 := branch 842 5 741 [11,29,79,113,139] .powers [[11,79,113,139,421]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r2236 : Row 264858321960960 315 31380128 31324843 := branch 1332 5 567 [11,29,79,113] (.smooth [2,13,241,313]) [[],[11,29,79,113],[11,29,79],[11,29,79]] (xs:=[841]) rfl rfl rfl rfl rfl (kcons (splitChecked 1332 4 1739 [11,79,113,421] rfl rfl rfl (emptyBand rfl)) noKids)
theorem r2237 : Row 305475572613120 363 5682209312 5669796583 := branch 842 5 457 [11,29,79,113,181] .powers [[11,79,113,181,421]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r2238 : Row 315629885276160 375 5871091616 5857745641 := branch 842 5 439 [11,17,29,79,113] .powers [[11,17,79,113,421]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r2248 : Row 304422220677120 315 36067616 35984737 := branch 842 5 435 [29,79,113,139] (.smooth [2,13,277,313]) [[],[29,79],[29,79,113]] (xs:=[841]) rfl rfl rfl rfl rfl (kcons (close 4 [79,113,139,421] rfl) noKids)
theorem r2254 : Row 396737984348160 363 47005088 46857823 := branch 595 5 363 [29,79,113,181] (.smooth [2,13,19,313]) [[29,79]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r2256 : Row 436301883064320 399 51692576 51517717 := branch 516 5 399 [29,79,113,199] .odds [[29,79,113,199,211],[29,79,113,199,229],[29,79],[29,61,79]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r2257 : Row 462677815541760 423 54817568 54624313 := branch 480 5 423 [29,79,113,211] .odds [[29,79,113,211,229],[29,79]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r2283 : Row 2392942755840 1599 44511584 44511491 := branch 1419858 5 478619 [17,29,47,113] (.smooth [2,13,67,1597]) [[],[233],[167],[17,29],[163],[241],[199],[17,29],[17,29],[163],[17,29,47],[17,29,47,113],[],[353],[17,29,47,113],[179],[241],[17,29,47,113]] (xs:=[707281,1343917]) rfl rfl rfl rfl rfl (kcons (splitChecked 1442898 4 1480425 [17,47,113,353641] rfl rfl rfl (emptyBand rfl)) (kcons r279 noKids))
theorem r2284 : Row 2428904325120 1623 45180512 45179999 := branch 142391 5 88071 [17,29,113,811] (.smooth [2,13,67,1621]) [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r2285 : Row 2482846679040 1659 46183904 46182761 := branch 83522 5 40405 [17,29,113,829] (.smooth [2,13,67,1657]) [[],[17,29]] (xs:=[83521]) rfl rfl rfl rfl rfl (kcons (close 4 [29,113,829,41761] rfl) noKids)
theorem band_r2286_29977 : Band 2518808248320 46852832 46851269 29977 32377 := windowBand [] .wheel [[],[],[17,29,113],[],[137],[17,29,103,113,157],[],[17,29,113,7883],[17,29,59,113,269],[17,29,113,8093],[],[],[17,29,79,113,193],[17,19],[17,29,31,113],[],[17,29,113],[17,29,61,113],[],[17,29,113,7523],[157],[11,17,19,29],[],[17,29,101,113,149],[17,29,113,7577],[],[17,23,29],[17,29,31,113,499],[17,29,113,599],[],[17,29],[17,29,53],[17,23,29,113,659],[131],[17,29,37,113,421],[],[17,29,83,97],[17,19,29,61,113],[],[17,29,113,7691],[17,29],[11,17,29,113,1427],[17,29,71,113,227],[],[139],[17,29,37,113,433],[11,17,29,113],[],[139],[17,29,113,7907],[],[],[17,29,113],[151],[17,29,113,7547],[127],[17,19,29,113,811],[],[11,17,29,113,1439],[17,29,43,113,373],[11,17,29,113],[1331],[17,29,59,113,263],[157],[17,29],[],[17,29,113,617],[17,29,113,7607],[],[17,29,113,7817],[],[17,29,113],[167],[17,29,43,113,349],[17,29],[17,29,47,113],[],[11,17,29],[17,29,113,8081]] (xs:=[30241,30661,31081,31321,30697,31957,31333,32173,31981,30517,31357,31573,30553,30781,30577,32257,30181,31237,31873,30637,31477,30853]) rfl rfl (kcons (splitChecked 1442898 4 3410757 [17,29,113,15121] rfl rfl rfl (emptyBand rfl)) (kcons r287 (kcons r291 (kcons r293 (kcons r288 (kcons (splitChecked 130322 4 483379 [17,19,29,113] rfl rfl rfl (emptyBand rfl)) (kcons r294 (kcons r301 (kcons r300 (kcons (splitChecked 1442898 4 1688479 [17,29,113,15259] rfl rfl rfl (emptyBand rfl)) (kcons r295 (kcons r297 (kcons (splitChecked 1442898 4 1585143 [17,29,113,15277] rfl rfl rfl (emptyBand rfl)) (kcons r289 (kcons (splitChecked 1442898 4 1523119 [17,29,113,15289] rfl rfl rfl (emptyBand rfl)) (kcons r302 (kcons (splitChecked 1442898 4 4396505 [17,29,113,15091] rfl rfl rfl (emptyBand rfl)) (kcons r292 (kcons r298 (kcons r286 (kcons r296 (kcons r290 noKids))))))))))))))))))))))
theorem band_r2286_32377 : Band 2518808248320 46852832 46851269 32377 34777 := windowBand [] .wheel [[],[17,29,113,8243],[17,29,47,113,353],[17,29],[17,29,53,113,317],[17,29,79,107],[11,17,29],[17,29,113,8663],[121],[17,19,23,29],[17,29,37,113,463],[17,29,31],[],[17,29,113,8147],[17,23,29,31,113],[17,29,61,113],[11,17,29,113,139],[],[17,29,113,659],[17,29,59,113],[],[17,29,113],[],[17,29,37,113],[11,17,19,29,83],[],[17,29,31,113],[17,29],[173],[],[],[],[131],[11,17,29,113,1559],[149],[17,19,29,113,853],[],[173],[151],[],[17,29,113,8111],[],[17,23,29,113,719],[],[11,17,29],[17,19,29,113],[17,29],[131],[17,29,113,8273],[],[],[17,29,113,499],[17,29,43,113,397],[17,19],[17,29,113,8117],[17,29,113],[121],[17,29,71,113,239],[17,29,113,8537],[17,29,113,8123],[11,17],[17,29,113,641],[17,29,113],[],[17,29,113,8543],[],[],[17,29,37,113],[17,29,109,113,151],[157],[17,29,113,8387],[],[11,17],[137],[17,29,113],[11,17,29,113,1487],[17,29,113],[163],[17,29,113,211],[17,29,103,113,163],[17,29,89,113,191],[127],[],[137],[]] (xs:=[32761,32377,34057,33013,34273,32401,34501,33037,33457,32833,34513,32653,33493,33301,33721,33961,34381,32497,33757,32533,34213]) rfl rfl (kcons (splitChecked 83522 4 352523 [17,29,113,16381] rfl rfl rfl (emptyBand rfl)) (kcons r303 (kcons (splitChecked 83522 4 250111 [17,29,113,17029] rfl rfl rfl (emptyBand rfl)) (kcons r310 (kcons (splitChecked 83522 4 239047 [17,29,113,17137] rfl rfl rfl (emptyBand rfl)) (kcons r304 (kcons (splitChecked 83522 4 228515 [17,29,113,1327] rfl rfl rfl (emptyBand rfl)) (kcons (splitChecked 83522 4 323447 [17,29,113,16519] rfl rfl rfl (emptyBand rfl)) (kcons (splitChecked 83522 4 288047 [17,29,113,16729] rfl rfl rfl (emptyBand rfl)) (kcons (splitChecked 83522 4 344397 [17,29,113,16417] rfl rfl rfl (emptyBand rfl)) (kcons (splitChecked 83522 4 227991 [17,29,113,17257] rfl rfl rfl (emptyBand rfl)) (kcons r307 (kcons (splitChecked 83522 4 285405 [17,29,113,16747] rfl rfl rfl (emptyBand rfl)) (kcons (splitChecked 83522 4 300151 [17,29,113,16651] rfl rfl rfl (emptyBand rfl)) (kcons (splitChecked 83522 4 269857 [17,29,113,1297] rfl rfl rfl (emptyBand rfl)) (kcons (splitChecked 83522 4 255413 [17,29,113,16981] rfl rfl rfl (emptyBand rfl)) (kcons (splitChecked 83522 4 233923 [17,29,113,17191] rfl rfl rfl (emptyBand rfl)) (kcons r305 (kcons (splitChecked 83522 4 267575 [17,29,113,16879] rfl rfl rfl (emptyBand rfl)) (kcons r306 (kcons (splitChecked 83522 4 242007 [17,29,113,17107] rfl rfl rfl (emptyBand rfl)) noKids)))))))))))))))))))))
theorem band_r2286_34777 : Band 2518808248320 46852832 46851269 34777 37177 := windowBand [] .wheel [[17,23,29,59,113],[17,19,29,113],[11,17,29,113,151],[17,29,113,9293],[17,29],[],[17,29,113,8933],[127],[17,29,113],[17,29,113,223],[17,29,53,113,347],[],[17,29,113,131],[],[17,29,113],[17,29,113,541],[],[17,29,113,8831],[17,29,109,113,163],[157],[],[17,29,113],[],[11,17,29,113],[151],[131],[17,29,107,113,173],[961],[],[17,29,83,109],[181],[11,17,29,113,1607],[17,29],[17,29,113,8741],[],[17,29,113,8951],[11,17,29,113,1637],[],[17,29,113,9161],[137],[],[17,29,31,113,571],[149],[],[17,29,113,701],[11,17,29],[17,29],[11,17,29,113,1619],[17,29,37,113,487],[],[],[157],[11,17,29,113,1601],[17,29,113,8963],[17,19,29,73,113],[],[17,29,113,9173],[],[17,19,29],[17,29,113,8807],[],[17,29,71,113],[11,17,29,97,113],[17,29,59,113,311],[],[11,17],[17,29,113],[],[17,29,71,113,257],[],[17,29,113,9281],[],[],[],[17,29,113,313],[121],[17,29,31,113],[],[],[17,23,29,113],[17,29]] (xs:=[35521,34897,35317,36997,36373,36793,35977,35593,36433,34981,36241,36457,36877,36481,36901,35437,37117,36073,36913,35257,35677,36097,35053,36313]) rfl rfl (kcons (splitChecked 83522 4 191999 [17,29,113,17761] rfl rfl rfl (emptyBand rfl)) (kcons (splitChecked 83522 4 212541 [17,29,113,17449] rfl rfl rfl (emptyBand rfl)) (kcons (splitChecked 83522 4 198187 [17,29,113,17659] rfl rfl rfl (emptyBand rfl)) (kcons (splitChecked 83522 4 157941 [17,29,113,1423] rfl rfl rfl (emptyBand rfl)) (kcons (splitChecked 83522 4 170423 [17,29,113,1399] rfl rfl rfl (emptyBand rfl)) (kcons (splitChecked 83522 4 161771 [17,29,113,18397] rfl rfl rfl (emptyBand rfl)) (kcons (splitChecked 83522 4 179689 [17,29,113,17989] rfl rfl rfl (emptyBand rfl)) (kcons (splitChecked 83522 4 189923 [17,29,37,113] rfl rfl rfl (emptyBand rfl)) (kcons (splitChecked 83522 4 169117 [17,29,113,18217] rfl rfl rfl (emptyBand rfl)) (kcons (splitChecked 83522 4 209477 [17,29,113,17491] rfl rfl rfl (emptyBand rfl)) (kcons (splitChecked 83522 4 173381 [17,29,113,18121] rfl rfl rfl (emptyBand rfl)) (kcons (splitChecked 83522 4 168603 [17,29,113,18229] rfl rfl rfl (emptyBand rfl)) (kcons (splitChecked 83522 4 160167 [17,29,113,18439] rfl rfl rfl (emptyBand rfl)) (kcons (splitChecked 83522 4 168091 [17,29,37,113] rfl rfl rfl (emptyBand rfl)) (kcons (splitChecked 83522 4 159715 [17,29,113,18451] rfl rfl rfl (emptyBand rfl)) (kcons (splitChecked 103824 4 194491 [17,29,47,113] rfl rfl rfl (emptyBand rfl)) (kcons (splitChecked 83522 4 155791 [17,29,113,277] rfl rfl rfl (emptyBand rfl)) (kcons (splitChecked 83522 4 177333 [17,29,113,1061] rfl rfl rfl (emptyBand rfl)) (kcons (splitChecked 83522 4 159491 [17,29,113,18457] rfl rfl rfl (emptyBand rfl)) (kcons r327 (kcons (splitChecked 83522 4 187567 [17,29,113,17839] rfl rfl rfl (emptyBand rfl)) (kcons (splitChecked 83522 4 176755 [17,29,113,18049] rfl rfl rfl (emptyBand rfl)) (kcons (splitChecked 83522 4 206933 [17,29,113,1031] rfl rfl rfl (emptyBand rfl)) (kcons (splitChecked 83522 4 171753 [17,29,113,271] rfl rfl rfl (emptyBand rfl)) noKids))))))))))))))))))))))))
theorem band_r2286_37177 : Band 2518808248320 46852832 46851269 37177 39577 := windowBand [] .wheel [[17,29,37],[17,29,43,113],[11,17,29,113],[173],[11,17,19,29,89],[17,29,113],[],[17,29],[17,29,43,113,457],[11,17,29],[191],[157],[17,29,83,113,233],[],[17,29],[17,29,31,113,607],[17,29,53,113,359],[11,17,29,113,1787],[17,29,97,113,193],[11,17,29,113,1721],[],[],[17,29,31],[17,19,29,113,991],[17,29],[137],[17,29,113,9677],[11,17,29,61,113],[139],[17,29,113,9311],[121],[17,29,113,9521],[149],[139],[],[17,29,37,113],[],[17,29],[],[17,29,113,9371],[17,29,47,113,401],[17,19,29,59,113],[],[17,29,113,9791],[],[],[17,29,113,9743],[11,17,29,113,137],[17,29,113,9377],[],[],[17,29],[],[149],[],[],[17,29,53,113],[17,29,113],[163],[],[17,29,113,9437],[],[17,29,113],[17,29,31,113,619],[],[17,29,113,9491],[131],[17,23,29,113,839],[17,29,89,109],[],[17,29,113,9497],[17,29,71,113,269],[193],[17,29,113,9341],[],[17,29,113],[11,17,29,113,157],[],[17,29,43,113]] (xs:=[38461,39097,38281,39541,38713,39133,37273,38953,39373,37501,37717,38557,38977,39397,37321,37537,37957,39217,37357,37573,38833]) rfl rfl (kcons (splitChecked 83522 4 135865 [17,29,113,19231] rfl rfl rfl (emptyBand rfl)) (kcons (splitChecked 83522 4 128481 [17,29,113,173] rfl rfl rfl (emptyBand rfl)) (kcons (splitChecked 83522 4 138159 [17,29,113,19141] rfl rfl rfl (emptyBand rfl)) (kcons (splitChecked 83522 4 123909 [17,29,113,1163] rfl rfl rfl (emptyBand rfl)) (kcons (splitChecked 83522 4 132811 [17,29,113,1489] rfl rfl rfl (emptyBand rfl)) (kcons (splitChecked 83522 4 128095 [17,29,113,1151] rfl rfl rfl (emptyBand rfl)) (kcons (splitChecked 83522 4 153101 [17,29,113,18637] rfl rfl rfl (emptyBand rfl)) (kcons (splitChecked 83522 4 130061 [17,29,113,19477] rfl rfl rfl (emptyBand rfl)) (kcons (splitChecked 83522 4 125589 [17,29,113,19687] rfl rfl rfl (emptyBand rfl)) (kcons (splitChecked 83522 4 149371 [17,29,113,1103] rfl rfl rfl (emptyBand rfl)) (kcons (splitChecked 83522 4 146041 [17,29,113,18859] rfl rfl rfl (emptyBand rfl)) (kcons (splitChecked 83522 4 134679 [17,29,113,1483] rfl rfl rfl (emptyBand rfl)) (kcons (splitChecked 83522 4 129795 [17,29,113,19489] rfl rfl rfl (emptyBand rfl)) (kcons (splitChecked 83522 4 125345 [17,29,113,19699] rfl rfl rfl (emptyBand rfl)) (kcons (splitChecked 83522 4 152297 [17,29,113,18661] rfl rfl rfl (emptyBand rfl)) (kcons (splitChecked 83522 4 148803 [17,29,113,137] rfl rfl rfl (emptyBand rfl)) (kcons (splitChecked 83522 4 142551 [17,29,113,18979] rfl rfl rfl (emptyBand rfl)) (kcons (splitChecked 83522 4 127203 [17,29,113,19609] rfl rfl rfl (emptyBand rfl)) (kcons (splitChecked 83522 4 151701 [17,29,113,18679] rfl rfl rfl (emptyBand rfl)) (kcons (splitChecked 83522 4 148241 [17,29,113,18787] rfl rfl rfl (emptyBand rfl)) (kcons (splitChecked 83522 4 131417 [17,29,113,19417] rfl rfl rfl (emptyBand rfl)) noKids)))))))))))))))))))))
theorem band_r2286_39577 : Band 2518808248320 46852832 46851269 39577 41977 := windowBand [] .wheel [[17,29,71,113,281],[17,23],[17,29,113,10133],[131],[11,17,29,113,1871],[137],[17,29,113,10193],[17,29,101,103],[17,29],[17,19,29,113,1051],[],[121],[],[151],[],[],[181],[17,29,103,113,199],[17,29,113,10301],[],[127],[289],[17,29],[17,23,29,113,887],[17,29,113,10253],[],[17,29,47,113,443],[17,29,113,10463],[],[17,23,29,113],[17,29,53,113,383],[],[11,17,29,113],[17,19],[],[17,29,53,113,389],[17,29,113,797],[17,29,113],[],[17,29,31],[179],[17,29],[],[],[17,29,47],[],[11,17,23,29],[17,29,113],[11,17,29,31,59],[17,29,113,601],[17,19,23,29,47],[179],[167],[17,29],[11,17,29,113,1811],[121],[17,29,113],[],[],[17,29,113],[131],[],[17,29,113,10487],[17,29,113,349],[],[17,29,113],[17,29,61,113,337],[961],[11,17,29,113,1907],[17,29,47,113],[17,29,113,127,157],[17,29,113],[17,19,29,113],[173],[],[193],[17,29,97,113,211],[17,29,37]] (xs:=[40357,41617,39733,40153,41413,41221,40177,41017,40813,40213,41893,39601,41281,41521,41941,41737,40693,40093]) rfl rfl (kcons (splitChecked 83522 4 116527 [17,29,113,1187] rfl rfl rfl (emptyBand rfl)) (kcons (splitChecked 83522 4 107159 [17,29,113,20809] rfl rfl rfl (emptyBand rfl)) (kcons (splitChecked 83522 4 122061 [17,29,113,19867] rfl rfl rfl (emptyBand rfl)) (kcons (splitChecked 83522 4 118261 [17,29,113,1181] rfl rfl rfl (emptyBand rfl)) (kcons (splitChecked 83522 4 108535 [17,29,113,20707] rfl rfl rfl (emptyBand rfl)) (kcons (splitChecked 83522 4 109877 [17,29,113,20611] rfl rfl rfl (emptyBand rfl)) (kcons (splitChecked 83522 4 118053 [17,29,113,20089] rfl rfl rfl (emptyBand rfl)) (kcons (splitChecked 83522 4 111353 [17,29,113,20509] rfl rfl rfl (emptyBand rfl)) (kcons (splitChecked 83522 4 112885 [17,29,113,20407] rfl rfl rfl (emptyBand rfl)) (kcons (splitChecked 83522 4 117743 [17,29,113,20107] rfl rfl rfl (emptyBand rfl)) (kcons (splitChecked 83522 4 105371 [17,29,113,20947] rfl rfl rfl (emptyBand rfl)) (kcons (splitChecked 83522 4 123323 [17,29,113,19801] rfl rfl rfl (emptyBand rfl)) (kcons (splitChecked 83522 4 109453 [17,29,113,20641] rfl rfl rfl (emptyBand rfl)) (kcons (splitChecked 83522 4 107801 [17,29,113,1597] rfl rfl rfl (emptyBand rfl)) (kcons (splitChecked 97970 4 105069 [17,29,113,313] rfl rfl rfl (emptyBand rfl)) (kcons (splitChecked 83522 4 106371 [17,29,113,509] rfl rfl rfl (emptyBand rfl)) (kcons (splitChecked 83522 4 113813 [17,29,113,20347] rfl rfl rfl (emptyBand rfl)) (kcons (splitChecked 83522 4 118785 [17,29,113,20047] rfl rfl rfl (emptyBand rfl)) noKids))))))))))))))))))
theorem band_r2286_41977 : Band 2518808248320 46852832 46851269 41977 44377 := windowBand [] .wheel [[17,29,31,113,691],[17,29,47,113],[17,29,97,113,223],[121],[17,29,113,10973],[],[17,29,113,10613],[17,29,79,113],[167],[11,17,29,59],[127],[17,23,29,71,113],[17,29,113,10667],[139],[],[17,23,29,113],[139],[],[11,17,29,113,1997],[],[17,19,29,113,1129],[],[17,29],[17,29,113,11093],[17,29,47],[17,29,37,113,577],[],[17,29,109,113,193],[11,17,29,31],[17,29],[17,29,113],[17,29,113,131,167],[17,29,113,379],[163],[151],[],[17,29,113],[17,29,43,113],[17,19,29,113],[],[17,29,113],[11,17,29,113,181],[],[],[157],[17,29,113],[],[],[],[17,29,113,367],[179],[],[17,29,113,10853],[181],[17,19,29,61,113],[17,29,107,113,197],[17,29,61,113,349],[17,19,29,113],[11,17,29],[17,29,113,839],[],[],[],[17,29,113,827],[],[],[11,17,29],[17,29,53,113],[],[137],[],[149],[11,17,29,113],[],[17,29,113,10601],[]] (xs:=[44101,43717,43093,42061,43321,43117,43573,42961,44221,42337,43177,43597,44017,43201,44257,42373,42793,43633,44053,42397,43237,42193,44293]) rfl rfl (kcons (splitChecked 83522 4 93587 [17,29,113,22051] rfl rfl rfl (emptyBand rfl)) (kcons (splitChecked 83522 4 95363 [17,29,113,21859] rfl rfl rfl (emptyBand rfl)) (kcons (splitChecked 83522 4 98475 [17,29,113,743] rfl rfl rfl (emptyBand rfl)) (kcons (splitChecked 83522 4 104323 [17,29,113,21031] rfl rfl rfl (emptyBand rfl)) (kcons (splitChecked 83522 4 97305 [17,29,113,21661] rfl rfl rfl (emptyBand rfl)) (kcons (splitChecked 83522 4 98349 [17,29,113,21559] rfl rfl rfl (emptyBand rfl)) (kcons (splitChecked 83522 4 96057 [17,29,113,21787] rfl rfl rfl (emptyBand rfl)) (kcons (splitChecked 83522 4 99171 [17,29,113,21481] rfl rfl rfl (emptyBand rfl)) (kcons (splitChecked 83522 4 93051 [17,29,113,22111] rfl rfl rfl (emptyBand rfl)) (kcons (splitChecked 83522 4 102663 [17,29,113,21169] rfl rfl rfl (emptyBand rfl)) (kcons (splitChecked 83522 4 98039 [17,29,113,21589] rfl rfl rfl (emptyBand rfl)) (kcons (splitChecked 83522 4 95939 [17,29,113,21799] rfl rfl rfl (emptyBand rfl)) (kcons (splitChecked 83522 4 93967 [17,29,113,1693] rfl rfl rfl (emptyBand rfl)) (kcons (splitChecked 83522 4 97915 [17,29,113,21601] rfl rfl rfl (emptyBand rfl)) (kcons (splitChecked 83522 4 92891 [17,29,113,22129] rfl rfl rfl (emptyBand rfl)) (kcons (splitChecked 83522 4 102453 [17,29,113,21187] rfl rfl rfl (emptyBand rfl)) (kcons (splitChecked 83522 4 100077 [17,29,113,21397] rfl rfl rfl (emptyBand rfl)) (kcons (splitChecked 83522 4 95767 [17,29,113,21817] rfl rfl rfl (emptyBand rfl)) (kcons (splitChecked 83522 4 93803 [17,29,113,22027] rfl rfl rfl (emptyBand rfl)) (kcons (splitChecked 83522 4 102313 [17,29,43,113] rfl rfl rfl (emptyBand rfl)) (kcons (splitChecked 83522 4 97731 [17,29,113,1663] rfl rfl rfl (emptyBand rfl)) (kcons (splitChecked 83522 4 103521 [17,29,73,113] rfl rfl rfl (emptyBand rfl)) (kcons (splitChecked 83522 4 92733 [17,29,113,22147] rfl rfl rfl (emptyBand rfl)) noKids)))))))))))))))))))))))
theorem band_r2286_44377 : Band 2518808248320 46852832 46851269 44377 46777 := windowBand [] .wheel [[],[17,29,37,113,613],[199],[17,29,113,283],[17,29,113,11243],[],[],[11,17,29,113,2111],[17,29,31,113,739],[17,29,37,113],[17,29,61,113,379],[17,29],[17,29,113,857],[17,29,61,113,367],[17,29,113],[17,29,113,11351],[],[131],[17,19,29],[],[17,29,113,397],[],[17,29,37],[],[199],[17,29,71,113],[],[17,29],[17,29,113,277],[361],[],[17,29,71,113,317],[],[17,29,101,113,227],[],[17,29],[],[17,19,29,113,1213],[193],[17,29,113,11681],[157],[],[17,29,113,11213],[],[],[17,29,113,11423],[197],[17,29,113],[17,29,73,113,313],[17,29,113],[173],[17,29,31,113],[173],[],[17,29],[11,17,29,113],[17,29,31],[17,29,47,113],[17,29,83,113],[151],[17,29,113],[17,29,113,11171],[],[17,19,29,113],[17,29,113],[17,29,47,113,491],[11,17,29,73,113],[17,19,29,113,1171],[17,29,37,113,607],[17,29,113],[],[17,29,113,137,167],[191],[167],[121],[],[17,29,113,673],[17,23,29]] (xs:=[44521,45181,46021,45613,45841,46261,46681,44797,46477,45433,46273,45673,44641,45061,45481,46141,44893,45337,45553]) rfl rfl (kcons (splitChecked 83522 4 91749 [17,29,113,197] rfl rfl rfl (emptyBand rfl)) (kcons (splitChecked 83522 4 89069 [17,19,29,113] rfl rfl rfl (emptyBand rfl)) (kcons (splitChecked 83522 4 85975 [17,29,113,23011] rfl rfl rfl (emptyBand rfl)) (kcons (splitChecked 83522 4 87437 [17,29,113,22807] rfl rfl rfl (emptyBand rfl)) (kcons (splitChecked 83522 4 86611 [17,29,113,22921] rfl rfl rfl (emptyBand rfl)) (kcons (splitChecked 83522 4 85149 [17,29,113,23131] rfl rfl rfl (emptyBand rfl)) (kcons (splitChecked 83522 4 83763 [17,29,113,1373] rfl rfl rfl (emptyBand rfl)) (kcons (splitChecked 83522 4 90599 [17,29,113,1723] rfl rfl rfl (emptyBand rfl)) (kcons (splitChecked 83522 4 84427 [17,29,113,1367] rfl rfl rfl (emptyBand rfl)) (kcons (splitChecked 83522 4 88105 [17,29,113,22717] rfl rfl rfl (emptyBand rfl)) (kcons (splitChecked 83522 4 85109 [17,29,113,1361] rfl rfl rfl (emptyBand rfl)) (kcons (splitChecked 83522 4 87217 [17,29,113,557] rfl rfl rfl (emptyBand rfl)) (kcons (splitChecked 83522 4 91245 [17,29,101,113] rfl rfl rfl (emptyBand rfl)) (kcons (splitChecked 83522 4 89539 [17,29,113,22531] rfl rfl rfl (emptyBand rfl)) (kcons (splitChecked 83522 4 87925 [17,29,113,22741] rfl rfl rfl (emptyBand rfl)) (kcons (splitChecked 83522 4 85559 [17,29,113,23071] rfl rfl rfl (emptyBand rfl)) (kcons (splitChecked 83522 4 90209 [17,29,113,22447] rfl rfl rfl (emptyBand rfl)) (kcons (splitChecked 83522 4 88469 [17,29,113,22669] rfl rfl rfl (emptyBand rfl)) (kcons (splitChecked 83522 4 87657 [17,29,113,22777] rfl rfl rfl (emptyBand rfl)) noKids)))))))))))))))))))
theorem band_r2286_46777 : Band 2518808248320 46852832 46851269 46777 49177 := windowBand [] .wheel [[17,29],[17,29,43,113,547],[17,29,113,11813],[17,29,89,113,269],[11,17,29,113],[167],[157],[],[17,29,31,113],[17,23,29,61,113],[17,29,53],[],[],[11,17],[17,19,29,113],[17,29,113,11717],[179],[17,23,29],[11,17,29,113,127],[17,19,29,97,113],[],[],[197],[],[],[127],[17,29,47,113,521],[121],[],[191],[179],[137],[17,29,113,12143],[],[289],[17,29,59,113,401],[17,29,113],[],[17,29,113,11987],[11,17,29,113,199],[17,29,113,12197],[],[17,29,113,12041],[17,29,113,12251],[17,29,31,113,757],[17,29,71],[],[11,17,23,29],[],[173],[17,29,113],[],[],[127],[17,29,37,113,643],[17,29],[181],[17,29,53,113,443],[],[17,29],[17,19,29,113,1291],[],[17,29,113],[11,17,23,29,97],[17,29],[121],[17,29,37],[],[17,29,113],[17,29],[],[11,17,29,101],[17,29,113],[],[],[11,17,19],[17,29,113,12227],[],[149],[],[],[17,29,113,12281]] (xs:=[46861,48121,48541,48337,48757,47293,47713,47521,48781,47737,47533,47353,48193,49033,47161,47797,48661,46993,48673,47017,47857,49117,47653,48073]) rfl rfl (kcons r429 (kcons r443 (kcons r446 (kcons r445 (kcons r449 (kcons r433 (kcons r438 (kcons r435 (kcons r450 (kcons r439 (kcons r436 (kcons r434 (kcons r444 (kcons r451 (kcons r432 (kcons r440 (kcons r447 (kcons r430 (kcons r448 (kcons r431 (kcons r441 (kcons r452 (kcons r437 (kcons r442 noKids))))))))))))))))))))))))
theorem band_r2286_49177 : Band 2518808248320 46852832 46851269 49177 51577 := windowBand [] .wheel [[151],[],[17,29,113],[],[17,29,37,113,673],[],[211],[11,17,29,113,211],[],[],[],[11,17],[17,29,113,433],[17,29,113],[17,29,59,113,431],[223],[],[17,29,113,12401],[191],[17,19,29,31,43],[17,29,113,12821],[17,29,73,113,337],[11,17,29,113],[17,29,113],[163],[17,23,29,113,1097],[17,29],[17,29,47],[17,29,113],[],[17,19,29,113],[151],[17,29,101,113],[],[17,23,29,83,113],[17,29,113,733],[],[17,29,61],[17,29,113,12671],[],[17,29,59],[17,29,113,439],[17,29,37,113,691],[17,29],[],[],[17,29,113,12473],[],[17,19,29],[121],[17,23],[17,29,61,113,421],[11,17,29,113,173],[],[17,29],[17,29,109,113,229],[17,29,83,113],[],[17,29,71],[17,29,113,12743],[],[17,29,79],[181],[17,19],[17,29,53,113,479],[11,17,29,113,179],[17,29,31,47,113],[17,29,113,12437],[],[],[17,29,113,12647],[],[17,23,29,43],[],[131],[17,29],[],[139],[181]] (xs:=[50821,51241,50221,51481,49177,49597,49393,49417,51517,50053,50893,49261,49681,50101,51157,50341,49297,49957,50377,51217,49333,50593]) rfl rfl (kcons r468 (kcons r472 (kcons r464 (kcons r473 (kcons r453 (kcons r459 (kcons r457 (kcons r458 (kcons r474 (kcons r462 (kcons r469 (kcons r454 (kcons r460 (kcons r463 (kcons r470 (kcons r465 (kcons r455 (kcons r461 (kcons r466 (kcons r471 (kcons r456 (kcons r467 noKids))))))))))))))))))))))
theorem band_r2286_51577 : Band 2518808248320 46852832 46851269 51577 53977 := windowBand [] .wheel [[],[17,29,113,769],[],[11,17,29],[17,29],[17,29,113,12923],[],[131],[17,29,113],[17,19,29,113,1399],[17,19,29,113],[17,29,113,13187],[],[],[149],[17,29,101,113,257],[17,29,113,13241],[11,17,29,113,2417],[17,29,113,127,211],[173],[11,17,29,113,2351],[],[17,29,59,113,449],[],[17,29,113,1031],[167],[17,29,113,13037],[17,29,113],[],[17,19,29,83,113],[127],[17,29,89,113,293],[17,19,29,53],[17,29],[197],[17,29,113],[],[11,17,29],[121],[],[17,29,43,113,619],[17,29,113,139,193],[17,29,97],[17,29,43,113,607],[193],[191],[],[],[11,17,29,107],[17,29,59,113],[],[17,19,29],[127],[197],[17,19,29,37,113],[],[],[],[149],[17,29,113],[],[17,29,113,13007],[],[],[],[17,29,113,131,197],[],[137],[17,29,61,113],[],[139],[],[17,29,73,113],[17,29,113],[11,17,29,113,2357],[17,29,113],[],[17,29,113,13331],[223],[163]] (xs:=[52081,52501,52321,52957,53377,52561,53401,53197,51973,52813,53881,51577,52837,52441,52861,53281,51817,52237,53077,53917,52453,51637,52057,53113]) rfl rfl (kcons (close 4 [17,29,113,26041] rfl) (kcons (close 4 [17,29,113,26251] rfl) (kcons (close 4 [17,29,113,26161] rfl) (kcons (close 4 [17,29,113,26479] rfl) (kcons (close 4 [17,29,113,2053] rfl) (kcons r486 (kcons (close 4 [17,29,113,26701] rfl) (kcons r493 (kcons r478 (kcons (close 4 [17,29,113,26407] rfl) (kcons r497 (kcons r475 (kcons r488 (kcons r483 (kcons (close 4 [17,29,113,26431] rfl) (kcons (close 4 [17,29,113,26641] rfl) (kcons r477 (kcons (close 4 [17,29,113,26119] rfl) (kcons (close 4 [17,29,113,26539] rfl) (kcons (close 4 [17,29,113,26959] rfl) (kcons (close 4 [17,29,113,26227] rfl) (kcons r476 (kcons (close 4 [17,29,113,26029] rfl) (kcons (close 4 [17,29,113,26557] rfl) noKids))))))))))))))))))))))))
theorem band_r2286_53977 : Band 2518808248320 46852832 46851269 53977 56377 := windowBand [] .wheel [[],[17,23,29,113,1187],[11,17,29,61,113],[17,19,29,113,1459],[],[],[17,29,113],[173],[17,29,113,13763],[11,17,29,113,2531],[],[17,29,113],[],[],[233],[17,19,29,113,1471],[199],[],[],[151],[17,23,29,113],[],[],[17,29,113,14033],[],[17,29,79,113],[17,23,29,113,1193],[121],[],[17,29,113],[11],[227],[],[],[11,17,29,113,2477],[199],[17,29,73,113,379],[127],[191],[17,29,113,13523],[361],[],[163],[11,17,29],[],[17,29,113],[137],[17,29,113,811],[197],[181],[289],[17,29,113,13997],[],[],[17,29,47,113],[],[17,29,113,1061],[],[17,29,113,1049],[],[],[139],[17,29,113,13901],[11,17,29,43,59],[121],[],[17,29,113,13697],[17,29,103],[151],[],[11,17,29,113],[17,29,113],[157],[17,19,29,113,1453],[],[17,23,29,113],[],[17,29,113]] (xs:=[54181,54001,54421,56101,54217,55057,54013,56113,55501,55921,54037,55717,54673,55933,54721,54517,56197,54121,54541,55381,54133,54973,54577,55837,55633,56053]) rfl rfl (kcons (close 4 [17,29,113,27091] rfl) (kcons r499 (kcons (close 4 [17,29,113,27211] rfl) (kcons (close 4 [17,29,113,28051] rfl) (kcons (close 4 [17,29,113,27109] rfl) (kcons (close 4 [17,29,113,27529] rfl) (kcons (splitChecked 57122 4 67357 [17,29,113,239] rfl rfl rfl (emptyBand rfl)) (kcons (close 4 [17,29,113,28057] rfl) (kcons (close 4 [17,29,113,27751] rfl) (kcons (close 4 [17,29,113,27961] rfl) (kcons r501 (kcons (close 4 [17,29,113,2143] rfl) (kcons (close 4 [17,29,113,27337] rfl) (kcons (close 4 [17,29,113,27967] rfl) (kcons (close 4 [17,29,113,27361] rfl) (kcons (close 4 [17,29,113,27259] rfl) (kcons (close 4 [17,29,113,28099] rfl) (kcons (close 4 [17,29,113,27061] rfl) (kcons (close 4 [17,29,113,27271] rfl) (kcons (close 4 [17,29,113,27691] rfl) (kcons (close 4 [17,29,113,27067] rfl) (kcons (close 4 [17,29,113,27487] rfl) (kcons r509 (kcons (close 4 [17,29,113,27919] rfl) (kcons (close 4 [17,29,113,27817] rfl) (kcons (close 4 [17,29,113,28027] rfl) noKids))))))))))))))))))))))))))
theorem band_r2286_56377 : Band 2518808248320 46852832 46851269 56377 58777 := windowBand [] .wheel [[],[17,29],[11,17,29,113],[17,29,113],[149],[17,29,113,14543],[17,29,113,1091],[17,29,71,113,401],[17,29,37,113],[17,29,113,167,173],[11,17,29],[17,29,113,859],[961],[17,29],[11,17,29,113,2579],[17,29,71],[17,29,113,14447],[],[17,23,29,113,1229],[179],[17,29,31,113],[],[11,17,29,37,71],[211],[17,29,83,113,347],[17,29,113],[],[227],[11,17,29,113,2609],[17,29,89,113],[17,29,37,113,787],[211],[17,29,113,139,211],[],[17,29,113],[],[137],[131],[17,29,113,14561],[11,17,29,113,2657],[17,23,29],[],[233],[],[],[17,29,113,14153],[],[],[],[17,29,113],[17,29,113,14207],[17,19,29,79,113],[],[17,29,113,1109],[17,29],[139],[17,29,113],[],[11,17,29,113,241],[17,23,29,113,1277],[],[],[149],[17,29],[],[],[17,29,103,113],[181],[],[17,29,113,14321],[17,19,29,89,113],[17,29],[17,19,29,113],[361],[163],[],[17,29,113,14537],[17,29,113],[11,17,29,113,151],[],[17,29,113],[],[17,29,113,14591],[]] (xs:=[56701,58417,57373,58441,56773,57193,57853,58693,56401,56821,57241,58081,57457,57901,56437,56857,57697,58537,57073,57097,56893,58153,58573]) rfl rfl (kcons (close 4 [17,29,113,28351] rfl) (kcons (close 4 [17,29,113,29209] rfl) (kcons (close 4 [17,29,113,28687] rfl) (kcons (close 4 [17,29,113,29221] rfl) (kcons (close 4 [17,29,113,28387] rfl) (kcons (close 4 [17,29,113,28597] rfl) (kcons (close 4 [17,29,113,28927] rfl) (kcons (close 4 [17,29,113,29347] rfl) (kcons (close 4 [17,29,113,28201] rfl) (kcons (close 4 [17,29,113,28411] rfl) (kcons (close 4 [17,29,113,28621] rfl) (kcons r541 (kcons (close 4 [17,29,113,28729] rfl) (kcons (close 4 [17,29,113,131] rfl) (kcons (close 4 [17,29,113,28219] rfl) (kcons (close 4 [17,29,113,28429] rfl) (kcons (close 4 [17,29,113,1697] rfl) (kcons (close 4 [17,29,113,29269] rfl) (kcons (close 4 [17,29,113,28537] rfl) (kcons (close 4 [17,29,113,28549] rfl) (kcons (close 4 [17,29,113,28447] rfl) (kcons (close 4 [17,29,113,29077] rfl) (kcons (close 4 [17,29,113,29287] rfl) noKids)))))))))))))))))))))))
theorem band_r2286_58777 : Band 2518808248320 46852832 46851269 58777 61177 := windowBand [] .wheel [[127],[17,29,113,14753],[],[17,29],[137],[17,29,37,113,823],[17,29],[193],[17,29,113],[233],[17,29,83,113],[17,19,29,113,1609],[137],[17,29,113,14867],[17,19],[17,29,113],[],[361],[],[17,29,113,131,227],[11,17,29],[],[17,29],[],[],[227],[181],[17,29,113,15083],[11,17,29,113,163],[1369],[17,29,109,113,271],[17,29,71,113,419],[11,17,23,29],[],[191],[],[17,29,113,14771],[157],[211],[17,29,107,113,281],[17,19,29],[11,17,29,113],[11,17,29,113,2687],[167],[],[],[],[],[11,17,29,47],[131],[17,29,113,157,193],[17,23,29,113],[139],[121],[17,29,97,113,307],[139],[17,23,29,101,113],[11,17,19,29],[167],[],[17,29],[11,17,29],[17,29,113,15263],[11,17,29,113,2699],[],[],[17,29,113,15107],[],[],[17,29,113,14741],[17,29,37,113,811],[223],[227],[],[17,29],[],[11,17,29,113,2729],[17,19,29,37,43],[],[199]] (xs:=[59221,60937,59053,60733,61153,59281,60337,60757,60373,60793,58921,59341,59581,59797,60217,60637,61057,59197,59617,59833]) rfl rfl (kcons (close 4 [17,29,113,29611] rfl) (kcons (close 4 [17,29,113,30469] rfl) (kcons (close 4 [17,29,113,29527] rfl) (kcons (close 4 [17,29,113,30367] rfl) (kcons (close 4 [17,29,113,30577] rfl) (kcons (close 4 [17,29,113,29641] rfl) (kcons (close 4 [17,29,113,30169] rfl) (kcons (close 4 [17,29,113,1787] rfl) (kcons (close 4 [17,29,113,30187] rfl) (kcons r564 (kcons (close 4 [17,29,113,1733] rfl) (kcons (close 4 [17,29,113,29671] rfl) (kcons (close 4 [17,29,31,113] rfl) (kcons (close 4 [17,29,113,1031] rfl) (kcons (close 4 [17,29,113,30109] rfl) (kcons (close 4 [17,29,113,30319] rfl) (kcons (close 4 [17,29,113,30529] rfl) (kcons (close 4 [17,29,113,29599] rfl) (kcons (close 4 [17,29,113,2293] rfl) (kcons (close 4 [17,29,113,29917] rfl) noKids))))))))))))))))))))
theorem band_r2286_61177 : Band 2518808248320 46852832 46851269 61177 63577 := windowBand [] .wheel [[],[17,29,47],[],[17,29,113,15803],[17,19,29,113,1669],[],[223],[],[],[17,29,113],[17,29,103,113,307],[11,17,29,113,2789],[163],[17,29,113,15497],[17,29,113,131,239],[17,29,113,139],[17,29],[17,23,29,113],[17,29,113],[17,29,47,113,653],[17,29,37,113],[17,19,29,113],[11,17,29,113,2819],[239],[17,29,113,15767],[],[17,29,113,15401],[17,29,31,113,997],[],[],[11,17,29,47,61],[121],[17,29,53,113,599],[239],[17,29,113,15461],[17,19,23,29,71],[],[17,29,113,15671],[],[139],[17,29],[17,29,31,113,991],[17,29,113,15413],[],[17,29,113],[17,29,107,113,293],[17,29,71,113],[],[],[199],[],[17,29,113],[11,17,29,113,2879],[],[],[17,29,113],[17,29,113,15683],[],[151],[197],[11,17,29],[173],[137],[17,29,89],[17,19,29,113],[179],[17,29,113,15581],[],[11,17,23],[127],[],[17,29,113,15377],[],[17,29,113],[],[11,17,29,109],[179],[],[137],[17,29,113,1187],[17,29,113,173,179],[17,29,113,15641],[],[17,29,113]] (xs:=[62581,63001,61561,61981,62401,63277,62233,62653,62473,63313,61861,63541,61657,62497,61261,61681,63361,62533,61297,61717,62137,63397,62773]) rfl rfl (kcons (close 4 [17,29,83,113] rfl) (kcons (close 4 [17,29,109,113] rfl) (kcons (close 4 [17,29,113,30781] rfl) (kcons (close 4 [17,29,113,1823] rfl) (kcons (close 4 [17,29,113,761] rfl) (kcons (close 4 [17,29,113,1091] rfl) (kcons (close 4 [17,29,37,113] rfl) (kcons (close 4 [17,29,113,31327] rfl) (kcons (close 4 [17,29,113,31237] rfl) (kcons (close 4 [17,29,113,31657] rfl) (kcons (close 4 [17,29,113,30931] rfl) (kcons (close 4 [17,29,113,31771] rfl) (kcons (close 4 [17,29,113,30829] rfl) (kcons (close 4 [17,29,113,31249] rfl) (kcons (close 4 [17,29,113,30631] rfl) (kcons (close 4 [17,29,113,30841] rfl) (kcons (close 4 [17,29,113,2437] rfl) (kcons (close 4 [17,29,113,31267] rfl) (kcons (close 4 [17,29,113,30649] rfl) (kcons (close 4 [17,29,113,30859] rfl) (kcons (close 4 [17,29,113,31069] rfl) (kcons (close 4 [17,29,113,31699] rfl) (kcons (close 4 [17,29,113,31387] rfl) noKids)))))))))))))))))))))))
theorem band_r2286_63577 : Band 2518808248320 46852832 46851269 63577 65977 := windowBand [] .wheel [[17,29,113,137,233],[179],[17,29,113,16223],[17,29,43,113,757],[],[17,29,113,16433],[],[239],[163],[11,17,29,113,227],[361],[17,29],[17,29,113,131,251],[11,17,29,113],[251],[],[],[193],[17,29],[],[],[17,29,37,113],[17,29,113,15923],[17,29,89,113,359],[131],[17,23,29],[17,29,59,113],[11,17,29,113,271],[],[17,29,113,1229],[11,17,29],[17,29,113,16187],[17,29],[17,19,29,113],[17,29,113],[],[17,23,29,113],[17,19,29,113,1693],[167],[],[151],[],[17,29],[17,29,113,16301],[],[137],[167],[17,29,61,113],[],[11,17],[17,29,113,16253],[17,29,101,113],[229],[],[11,17],[],[17,29,79,113,409],[193],[121],[],[17,29,83,113,383],[227],[11,17,29,113,2909],[17,29,107,113],[],[],[17,29,113,167,191],[157],[],[11,17,29,113,2957],[233],[131],[17,29,113],[],[17,29,113],[],[17,29,113,16427],[17,29],[17,29,101,113,317],[],[17,29,59],[],[11,17,29,103,113]] (xs:=[65521,64081,64717,65557,64513,65353,63697,63913,65173,64153,65413,64381,65437,63781,65881,65257,65677,64633,64237,65497,64453,65293]) rfl rfl (kcons (close 4 [17,29,113,181] rfl) (kcons (close 4 [17,29,113,179] rfl) (kcons (close 4 [17,29,113,32359] rfl) (kcons (close 4 [17,29,113,32779] rfl) (kcons (close 4 [17,29,113,32257] rfl) (kcons (close 4 [17,29,113,797] rfl) (kcons (close 4 [17,29,113,31849] rfl) (kcons (close 4 [17,29,113,31957] rfl) (kcons (close 4 [17,29,113,32587] rfl) (kcons (close 4 [17,29,113,32077] rfl) (kcons (close 4 [17,29,113,32707] rfl) (kcons (close 4 [17,29,113,32191] rfl) (kcons (close 4 [17,29,113,32719] rfl) (kcons (close 4 [17,29,113,31891] rfl) (kcons (close 4 [17,29,113,32941] rfl) (kcons r603 (kcons (close 4 [17,29,113,32839] rfl) (kcons (close 4 [17,29,113,1901] rfl) (kcons (close 4 [17,29,113,32119] rfl) (kcons (close 4 [17,29,113,32749] rfl) (kcons (close 4 [17,29,37,113] rfl) (kcons (close 4 [17,29,113,32647] rfl) noKids))))))))))))))))))))))
theorem band_r2286_65977 : Band 2518808248320 46852832 46851269 65977 68377 := windowBand [] .wheel [[],[11,17,29,89],[17,19,29,113],[],[131],[289],[],[17,23,29,31,47],[17,29,113,1301],[17,29,113],[],[121],[17,29,113],[17,19,29,47],[17,29,113,1277],[11,17,29,113,277],[],[127],[17,19,29,113,1759],[11,17,29,113],[17,29,113],[149],[181],[],[137],[],[251],[17,29,113,16661],[],[199],[],[139],[],[211],[17,23,29,113],[181],[17,29,113,16931],[],[149],[17,29,113,16883],[],[17,29,113,173,197],[17,29,113,17093],[17,29,83,113],[191],[],[],[11,17,29,113,3089],[],[227],[17,29,73,113,457],[17,29,113,577],[17,29,59,113,569],[157],[157],[193],[17,29],[],[17,23,29,113],[17,29,113],[17,29,113,16631],[17,29,61,113,547],[],[17,29,37],[],[241],[],[241],[167],[17,29,37,113],[17,29,113],[17,29,107,113,311],[17,29,113,16691],[],[529],[11,17,29]] (xs:=[66361,68041,66601,68281,67453,67057,67477,66853,67273,68113,67933,67741,66697,67537,66301,67777,67153,67993,66337,66973]) rfl rfl (kcons (close 4 [17,29,113,33181] rfl) (kcons (close 4 [17,29,113,2617] rfl) (kcons (close 4 [17,29,113,33301] rfl) (kcons (close 4 [17,29,113,34141] rfl) (kcons (close 4 [17,29,113,1163] rfl) (kcons (close 4 [17,29,113,33529] rfl) (kcons (close 4 [17,29,113,33739] rfl) (kcons (close 4 [17,29,113,33427] rfl) (kcons (close 4 [17,29,113,33637] rfl) (kcons (close 4 [17,29,113,34057] rfl) (kcons (close 4 [17,29,113,33967] rfl) (kcons (close 4 [17,29,113,33871] rfl) (kcons (close 4 [17,29,113,33349] rfl) (kcons (close 4 [17,29,113,33769] rfl) (kcons (close 4 [17,29,113,33151] rfl) (kcons (close 4 [17,29,113,33889] rfl) (kcons (close 4 [17,29,113,33577] rfl) (kcons (close 4 [17,29,113,33997] rfl) (kcons (close 4 [17,29,113,809] rfl) (kcons (close 4 [17,29,113,33487] rfl) noKids))))))))))))))))))))
theorem band_r2286_68377 : Band 2518808248320 46852832 46851269 68377 70777 := windowBand [] .wheel [[223],[11,17,29,31,101],[121],[17,29,113,17483],[],[17,29],[17,29,113,17123],[137],[197],[],[127],[],[17,29,113],[17,29,37,113,937],[31],[],[227],[17,29,43,47,113],[157],[257],[17,29,107,113],[167],[17,29,31],[17,29,61,113,577],[],[139],[17,29,113],[11,17,29,113,3191],[],[],[11,17,29,113],[17,29,31,113,1129],[17,29,113,17657],[17,29,113],[17,29,113,17291],[173],[149],[11,17,29,37],[17,29,113],[],[17,29,113,17351],[11,17,29],[17,29,53,113,647],[17,29,113],[],[211],[17,29,83,113],[151],[17,29,113,1021],[17,29,113],[17,29,113,1009],[],[17,29,113],[199],[17,29,61,113,571],[],[],[],[],[17,29,113,17627],[17,19,29,113,1861],[37],[163],[17,19,29],[361],[197],[17,19,29,113,1801],[17,29,31,113],[],[],[17,29,59],[],[263],[17,29,71,113],[],[],[151],[17,29,47,113],[]] (xs:=[70141,70381,68917,70177,68521,70621,68737,69193,69001,68821,70501,69457,69877,70297,69697,70117,70537,69073,69493,70753]) rfl rfl (kcons (close 4 [17,29,113,2063] rfl) (kcons (close 4 [17,29,113,2707] rfl) (kcons (close 4 [17,29,113,2027] rfl) (kcons (close 4 [17,29,113,35089] rfl) (kcons (close 4 [17,29,113,34261] rfl) (kcons (close 4 [17,29,113,35311] rfl) (kcons (close 4 [17,29,113,34369] rfl) (kcons (close 4 [17,29,113,1193] rfl) (kcons (close 4 [17,29,113,34501] rfl) (kcons (close 4 [17,29,113,2647] rfl) (kcons (close 4 [17,29,113,35251] rfl) (kcons (close 4 [17,29,113,34729] rfl) (kcons (close 4 [17,29,113,34939] rfl) (kcons (close 4 [17,29,113,35149] rfl) (kcons (close 4 [17,29,113,34849] rfl) (kcons (close 4 [17,29,113,35059] rfl) (kcons (close 4 [17,29,113,2713] rfl) (kcons (close 4 [17,29,113,34537] rfl) (kcons (close 4 [17,29,113,34747] rfl) (kcons (close 4 [17,29,113,2081] rfl) noKids))))))))))))))))))))
theorem band_r2286_70777 : Band 2518808248320 46852832 46851269 70777 73177 := windowBand [] .wheel [[],[11,17,29],[],[17,29,47,113,773],[17,29,113],[17,29,113,433],[17,29],[],[157],[],[17,23,29,113,1553],[181],[17,29,71,113,509],[173],[139],[11,17,29,113],[11],[17,23],[],[17,29,53,113],[],[],[193],[17,29,31],[17,29,113,127,283],[17,29,113,269],[121],[17,29,113,18233],[],[11,17,29,79,113],[229],[17,29],[17,29,113,18077],[127],[17,29,113],[],[193],[17,29,89,113],[],[17,29,113],[11,17,19,29,113],[],[191],[17,29,43,113,829],[17,29],[17,23,29,113,1559],[17,29,113,18191],[11,17,29,31,107],[17,29,37,113],[],[17,29,97,113,373],[211],[17,29,113],[17,29,113,17987],[17,29],[11,17,29,113,3299],[],[],[],[17,29,53,113,677],[17,19,29,113],[17,29,113,17837],[163],[167],[17,23,29,113,1583],[17,29,113],[],[17,29,113,17891],[11,17],[],[17,29,113],[199],[],[137],[257],[],[11,17,29,113],[17,29,113]] (xs:=[70981,71821,72481,72901,71233,72073,72493,73141,72937,71473,72733,71941,72997,70921,71341,71353,72613,70957,71593]) rfl rfl (kcons (close 4 [17,29,113,35491] rfl) (kcons (close 4 [17,29,113,35911] rfl) (kcons (close 4 [17,29,113,36241] rfl) (kcons (close 4 [17,29,113,36451] rfl) (kcons (close 4 [17,29,113,35617] rfl) (kcons (close 4 [17,29,113,36037] rfl) (kcons (close 4 [17,29,113,541] rfl) (kcons (close 4 [17,29,113,36571] rfl) (kcons (close 4 [17,29,113,36469] rfl) (kcons (close 4 [17,29,113,2749] rfl) (kcons (close 4 [17,29,113,887] rfl) (kcons (close 4 [17,29,113,2767] rfl) (kcons r670 (kcons (close 4 [17,29,113,35461] rfl) (kcons (close 4 [17,29,113,35671] rfl) (kcons (close 4 [17,29,113,35677] rfl) (kcons (close 4 [17,29,113,36307] rfl) (kcons (close 4 [17,29,113,2087] rfl) (kcons (close 4 [17,29,113,35797] rfl) noKids)))))))))))))))))))
theorem band_r2286_73177 : Band 2518808248320 46852832 46851269 73177 75577 := windowBand [] .wheel [[17,29,73,113],[17,29,43,113],[17,29,113],[],[],[529],[11,17,29,113,3371],[179],[17,29,113,18803],[199],[17,29],[151],[17,29,73],[],[17,29,113,643],[17,29,113,149,251],[11,17,29,113,263],[251],[131],[121],[17,29],[],[17,29,113],[241],[17,29,53],[],[17,29,113,18443],[167],[17,23,29,113],[11,17,19,29,113],[197],[241],[17,23,29,113,1613],[17,29,113,1439],[],[17,29,113,18341],[17,23,29],[17,29,113,1427],[],[17,29,113,191,197],[223],[17,29,113,163,229],[257],[17,29,113],[],[17,29,107,113,347],[11,17,23],[17,29,113,281],[],[17,29,113,18413],[233],[17,29,47],[163],[17,29,107,113,353],[11,17,29,113,3329],[121],[17,29,59,113],[],[17,29],[17,19,29,113],[17,29,113,139,271],[17,29,113,18311],[17,19,29,113,1933],[11,17,29,113,307],[],[17,29,113,18731],[],[17,29,37,113,1021],[],[11,17,29,113,3359],[],[149],[17,29,113],[17,29,113,18371],[],[263],[17,29,113,1093]] (xs:=[74761,75181,74377,75013,73561,75037,74413,73417,73441,74077,74713,75133,73477,74317,73693]) rfl rfl (kcons (close 4 [17,29,113,1289] rfl) (kcons (close 4 [17,29,113,37591] rfl) (kcons (close 4 [17,29,113,37189] rfl) (kcons (close 4 [17,29,113,37507] rfl) (kcons (close 4 [17,29,113,36781] rfl) (kcons (close 4 [17,29,113,2207] rfl) (kcons (close 4 [17,29,113,1283] rfl) (kcons (close 4 [17,29,113,36709] rfl) (kcons (close 4 [17,29,113,36721] rfl) (kcons (close 4 [17,29,113,37039] rfl) (kcons (close 4 [17,29,113,37357] rfl) (kcons (close 4 [17,29,113,37567] rfl) (kcons (close 4 [17,29,113,36739] rfl) (kcons (close 4 [17,29,113,37159] rfl) (kcons (close 4 [17,29,113,36847] rfl) noKids)))))))))))))))
theorem band_r2286_75577 : Band 2518808248320 46852832 46851269 75577 77977 := windowBand [] .wheel [[17,29,113],[17,29,37,113,1033],[17,29,113,19163],[17,29,113,19373],[149],[],[11,17,29],[17,19,29,113,2029],[17,29,83,113,467],[17,29,113,19433],[131],[],[11,17,29],[17,23,29,97,113],[271],[17,29,113,1487],[17,29],[137],[17,29,109,113,349],[137],[17,29],[17,29,59,113,659],[17,29,31,113],[17,29,89,113,431],[],[17,29,61,113],[17,19,29,113,157],[17,29,61,113],[17,19],[17,29,113,19391],[17,29,37,113,1051],[17,29,113],[],[17,29,113,19031],[],[],[17,29,71,113],[229],[17,29,113],[121],[],[17,29,113,463],[],[17,29,113,1129],[17,29,113],[17,29,113,19403],[17,29,43,113,883],[17,29,113,19037],[],[167],[],[223],[361],[191],[11,17,29,113,3491],[31],[17,29,113],[],[127],[],[17,29,97,113,397],[211],[17,23],[239],[11,17,29,113],[17,29,113],[17,23,29,31,53],[17,29,113,18947],[17,29,37,79,113],[11,17],[17,29,103,113,373],[17,29,113],[173],[],[17,29,113,19001],[17,29,53,113,719],[17,29,113],[197],[11,17],[131],[]] (xs:=[76261,77317,77137,75913,76333,76753,75721,76561,76777,77617,77641,76597,75793,77893]) rfl rfl (kcons (close 4 [17,29,113,2243] rfl) (kcons (close 4 [17,29,113,577] rfl) (kcons (close 4 [17,29,113,38569] rfl) (kcons (close 4 [17,29,113,37957] rfl) (kcons (close 4 [17,29,113,38167] rfl) (kcons (close 4 [17,29,113,38377] rfl) (kcons (close 4 [17,29,113,37861] rfl) (kcons (close 4 [17,29,113,38281] rfl) (kcons (close 4 [17,29,113,2953] rfl) (kcons (close 4 [17,29,113,197] rfl) (kcons (close 4 [17,29,113,38821] rfl) (kcons (close 4 [17,29,113,38299] rfl) (kcons (close 4 [17,29,113,37897] rfl) (kcons (close 4 [17,29,79,113] rfl) noKids))))))))))))))
theorem band_r2286_77977 : Band 2518808248320 46852832 46851269 77977 80377 := windowBand [] .wheel [[11,17,29,53,113],[17,29,113,173,227],[],[163],[],[],[17,29,113,1511],[11,17,29,113,3581],[],[17,29,113,19853],[],[17,29,113,20063],[],[17,29,101,113,389],[17,29,113,19697],[197],[17,29,113,1171],[17,29,113,19541],[181],[11,17,19],[199],[],[17,29,113,19961],[289],[17,29,79],[277],[17,29,73,113,547],[17,29,113],[17,29,113,127,307],[17,29],[269],[],[17,29,113,487],[],[],[127],[17,29,59],[],[17,29,113,19661],[17,29,89,113,443],[17,29,113],[],[],[17,29],[17,19,29,71,113],[229],[227],[],[],[17,29],[179],[11,17,29,113],[257],[127],[17,29,53,113],[251],[17,29,103,113],[],[11,17,29],[17,29,59,113],[179],[],[17,29,113],[17,19,29,109,113],[],[11,17,29],[17,29,113,19571],[211],[],[173],[],[17,29,113,19577],[11,17,29,43,83],[193],[17,29,47,113],[],[251],[],[17,29,113,19997],[17,19,29,113,2083],[167],[139]] (xs:=[78961,79801,80221,79201,79621,78157,79633,79657,80077,78193,79873,79273,79693,80341,78877,78901,78277,79537,79333,80173,79357,79777]) rfl rfl (kcons (close 4 [17,29,113,3037] rfl) (kcons (close 4 [17,29,113,39901] rfl) (kcons (close 4 [17,29,113,40111] rfl) (kcons (close 4 [17,29,113,199] rfl) (kcons (close 4 [17,29,113,971] rfl) (kcons (close 4 [17,29,113,39079] rfl) (kcons (close 4 [17,29,113,1373] rfl) (kcons (close 4 [17,29,113,39829] rfl) (kcons (close 4 [17,29,113,40039] rfl) (kcons (close 4 [17,29,113,39097] rfl) (kcons (close 4 [17,29,113,39937] rfl) (kcons (close 4 [17,29,113,3049] rfl) (kcons (close 4 [17,29,113,39847] rfl) (kcons (close 4 [17,29,113,139] rfl) (kcons (close 4 [17,29,113,39439] rfl) (kcons (close 4 [17,29,113,39451] rfl) (kcons (close 4 [17,29,113,39139] rfl) (kcons (close 4 [17,29,113,39769] rfl) (kcons (close 4 [17,29,113,39667] rfl) (kcons (close 4 [17,29,113,40087] rfl) (kcons (close 4 [17,29,113,39679] rfl) (kcons r716 noKids))))))))))))))))))))))
theorem band_r2286_80377 : Band 2518808248320 46852832 46851269 80377 82777 := windowBand [] .wheel [[233],[151],[17,29,31,113,1321],[191],[17,29,47,113],[17,29,113,20483],[],[17,29],[],[],[17,23,29,43,113],[17,29,113,20327],[],[17,29,53,113,773],[17,29,113],[],[17,23,29,113],[31],[37],[17,29,113],[],[17,29,113,20123],[],[17,29],[17,29,113,20333],[17,29,113,20543],[],[163],[17,19,29,37],[17,29],[17,29,43,113],[151],[361],[],[17,29,113,20231],[11,17,29,113,337],[],[17,29,113],[],[],[17,29,103,113],[17,23,29,61,113],[263],[17,19,29,83],[17,29,79,113,523],[11,17,29,113,3671],[],[199],[],[17,19,29],[17,29,113,20663],[17,29,47,113,857],[11,17,29,113,3719],[],[17,29,37,113,1117],[173],[17,29,101,113,401],[11,17,29,113,3701],[223],[17,29,73,113],[],[241],[],[17,29,113],[17,29,113,131],[17,29,113,20201],[],[11,17,29],[121],[],[137],[17,29,113,1213],[17,19,23],[131],[17,29,113,1201],[17,29,113,20627],[181],[],[17,29,113,20261],[193],[17,29,113],[11,17,29,113],[17,29,113,20681]] (xs:=[82141,82561,80677,81517,80473,82153,80701,80917,80713,81973,82393,80953,81181,82021,82237,82261,81637,81013,81853,80833]) rfl rfl (kcons (close 4 [17,29,113,613] rfl) (kcons (close 4 [17,29,113,41281] rfl) (kcons (close 4 [17,29,107,113] rfl) (kcons (close 4 [17,29,113,40759] rfl) (kcons (close 4 [17,29,113,40237] rfl) (kcons (close 4 [17,29,113,41077] rfl) (kcons (close 4 [17,29,113,40351] rfl) (kcons (close 4 [17,29,113,40459] rfl) (kcons (close 4 [17,29,113,40357] rfl) (kcons (close 4 [17,29,113,2411] rfl) (kcons (close 4 [17,29,113,3169] rfl) (kcons (close 4 [17,29,113,2381] rfl) (kcons (close 4 [17,29,113,40591] rfl) (kcons (close 4 [17,29,113,41011] rfl) (kcons (close 4 [17,29,113,3163] rfl) (kcons (close 4 [17,29,113,41131] rfl) (kcons (close 4 [17,29,113,40819] rfl) (kcons (close 4 [17,29,113,40507] rfl) (kcons (close 4 [17,29,113,40927] rfl) (kcons (close 4 [17,29,113,3109] rfl) noKids))))))))))))))))))))
theorem band_r2286_82777 : Band 2518808248320 46852832 46851269 82777 83522 := windowBand [] .wheel [[263],[],[11,17,29,113,223],[271],[17,29],[149],[11,17,29,31],[],[17,29,113],[17,29,113,20807],[],[17,29,47,113,881],[17,29],[],[17,23,29,113],[529],[173],[],[17,29,83,113,503],[17,23,29,53],[17,29,37,113,1123],[17,29],[],[17,29,43],[11,17,29,113,3779],[239]] (xs:=[82981,83221,83437,83233,83077,83521]) rfl rfl (kcons (close 4 [17,29,113,41491] rfl) (kcons (close 4 [17,29,113,41611] rfl) (kcons (close 4 [17,29,113,41719] rfl) (kcons (close 4 [17,29,113,41617] rfl) (kcons (close 4 [17,29,113,41539] rfl) (kcons (close 4 [29,113,41761] rfl) noKids))))))
theorem r2286 : Row 2518808248320 1683 46852832 46851269 := splitChecked 83522 5 29977 [17,29,113] rfl rfl rfl (join (join (join (join band_r2286_29977 band_r2286_32377) (join band_r2286_34777 (join band_r2286_37177 band_r2286_39577))) (join (join band_r2286_41977 (join band_r2286_44377 band_r2286_46777)) (join band_r2286_49177 (join band_r2286_51577 band_r2286_53977)))) (join (join (join band_r2286_56377 (join band_r2286_58777 band_r2286_61177)) (join band_r2286_63577 (join band_r2286_65977 band_r2286_68377))) (join (join band_r2286_70777 (join band_r2286_73177 band_r2286_75577)) (join band_r2286_77977 (join band_r2286_80377 band_r2286_82777)))))
theorem r2287 : Row 2581740994560 1725 24011728 24010579 := branch 24390 4 20897 [17,29,113,431] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem band_r2288_18571 : Band 2608712171520 55712 55709 18571 20971 := windowBand [] .wheel [[17,29,113,4673],[],[17,19,29,113],[],[],[17,29,113,5153],[11,17,29,31,113],[17,29,113],[137],[11,17,29,113,881],[],[17,29,113,5003],[17,29],[],[],[127],[17,29,37,113],[17,29,41,113,239],[],[17,29,53,113,179],[11,17],[],[17,29,113],[17,19,29,113],[17,23,29],[],[11,17,29,41],[],[],[127],[],[17,29,113,4967],[17,29,31,113],[11,17,29,113],[17,29],[17,29,113,4973],[17,19,23,29,113],[17,29,31,113,331],[17,29,71,73],[],[17,29,113,4817],[],[17,23,29],[11,17,29,113],[17,29,113,5237],[17,23,29,113,419],[17,29,113,4871],[],[17,29,113,5081],[],[17,29,113],[17,29],[17,29,113,4877],[],[17,29,47],[17,29,113,5087],[121],[17,29],[],[17,29,53,97]] (xs:=[19321,20161,19141,19801,20641,18757,20857,19813,18793,19441,19861,19237,18637,19477,20113,20533,19717,20353]) rfl rfl (kcons r754 (kcons r762 (kcons r752 (kcons (splitChecked 83522 4 298633 [17,29,113,9901] rfl rfl rfl (emptyBand rfl)) (kcons (splitChecked 83522 4 185059 [17,29,113,10321] rfl rfl rfl (emptyBand rfl)) (kcons (splitChecked 1442898 4 1859413 [17,29,83,113] rfl rfl rfl (emptyBand rfl)) (kcons (splitChecked 83522 4 169337 [17,29,113,10429] rfl rfl rfl (emptyBand rfl)) (kcons (splitChecked 83522 4 295931 [17,29,113,9907] rfl rfl rfl (emptyBand rfl)) (kcons (splitChecked 1442898 4 1562681 [17,29,113,9397] rfl rfl rfl (emptyBand rfl)) (kcons r755 (kcons (splitChecked 83522 4 285621 [17,29,113,9931] rfl rfl rfl (emptyBand rfl)) (kcons r753 (kcons (splitChecked 1442898 4 5140121 [17,29,113,9319] rfl rfl rfl (emptyBand rfl)) (kcons r756 (kcons r761 (kcons (splitChecked 83522 4 194217 [17,29,113,10267] rfl rfl rfl (emptyBand rfl)) (kcons (splitChecked 83522 4 319139 [17,29,113,9859] rfl rfl rfl (emptyBand rfl)) (kcons (splitChecked 83522 4 211945 [17,29,113,10177] rfl rfl rfl (emptyBand rfl)) noKids))))))))))))))))))
theorem band_r2288_20971 : Band 2608712171520 55712 55709 20971 23371 := windowBand [] .wheel [[],[17,29,113,5303],[17,29,37,113],[17,29],[11,17,29],[],[17,29],[17,29,113,5573],[],[17,29,73,113,157],[17,29,113,5783],[131],[17,29,37,113,307],[],[],[11,17,29],[121],[],[17,23,29,113,467],[121],[17,29,43,113],[17,29,83,113,137],[17,23,29,113],[],[17,29],[17,29,113,313],[11,17,29,113,977],[17,29,113,5531],[17,29],[17,29,113,5741],[],[],[17,29,113,5381],[11,17,19,29,53],[],[],[17,29,113,5801],[17,29,59,113,179],[17,29,113],[17,29,79,113,139],[17,23,29,113],[17,19,29,31,113],[11,17,29,113],[11,17,23,29,43],[17,29,113],[],[17,29,113,5807],[17,29,113],[],[],[17,29,41,113,281],[17,29,113,5813],[17,29,71,113,149],[],[],[1331],[17,29,113,5501],[],[17,29,113,5297],[],[17,29,113,5507],[17,23],[139],[17,29,43],[],[17,29,101,107,113],[17,29,103,109,113],[131],[17,19,29,113,613]] (xs:=[21001,21661,22501,21673,22093,21061,21277,23173,21313,22573,22993,23017,22201,22621,21577,21997,23053,21817,21193]) rfl rfl (kcons (splitChecked 83522 4 160407 [17,29,113,10501] rfl rfl rfl (emptyBand rfl)) (kcons (splitChecked 83522 4 130125 [17,29,113,10831] rfl rfl rfl (emptyBand rfl)) (kcons (splitChecked 83522 4 106289 [17,29,113,11251] rfl rfl rfl (emptyBand rfl)) (kcons (splitChecked 83522 4 129693 [17,29,113,10837] rfl rfl rfl (emptyBand rfl)) (kcons (splitChecked 83522 4 116447 [17,29,113,11047] rfl rfl rfl (emptyBand rfl)) (kcons (splitChecked 83522 4 156991 [17,29,113,10531] rfl rfl rfl (emptyBand rfl)) (kcons (splitChecked 83522 4 145947 [17,29,113,10639] rfl rfl rfl (emptyBand rfl)) (kcons (splitChecked 83522 4 93485 [17,29,113,11587] rfl rfl rfl (emptyBand rfl)) (kcons (splitChecked 83522 4 144275 [17,29,113,10657] rfl rfl rfl (emptyBand rfl)) (kcons (splitChecked 83522 4 104711 [17,29,113,11287] rfl rfl rfl (emptyBand rfl)) (kcons (splitChecked 83522 4 96533 [17,29,113,11497] rfl rfl rfl (emptyBand rfl)) (kcons (splitChecked 83522 4 96111 [17,29,113,677] rfl rfl rfl (emptyBand rfl)) (kcons (splitChecked 83522 4 113537 [17,29,113,653] rfl rfl rfl (emptyBand rfl)) (kcons (splitChecked 83522 4 103691 [17,29,113,11311] rfl rfl rfl (emptyBand rfl)) (kcons (splitChecked 83522 4 133241 [17,29,113,10789] rfl rfl rfl (emptyBand rfl)) (kcons (splitChecked 83522 4 119189 [17,29,113,647] rfl rfl rfl (emptyBand rfl)) (kcons (splitChecked 83522 4 95489 [17,29,113,11527] rfl rfl rfl (emptyBand rfl)) (kcons (splitChecked 83522 4 124765 [17,29,113,10909] rfl rfl rfl (emptyBand rfl)) (kcons (splitChecked 83522 4 150025 [17,29,113,10597] rfl rfl rfl (emptyBand rfl)) noKids)))))))))))))))))))
theorem band_r2288_23371 : Band 2608712171520 55712 55709 23371 25771 := windowBand [] .wheel [[17,29,113],[17,29,113,6143],[],[17,29,113,6353],[17,23,29,113,557],[],[],[17,29,113],[131],[],[17,29,113],[17,19,29,113,631],[],[17,29,113],[],[17,29,43,113],[],[151],[],[17,29,113,6311],[17,29,113,5843],[11,17,29,113,1091],[],[17,29,113],[],[],[17,29,113],[17,29],[17,29,47,113,251],[127],[],[17,29,113],[],[17,29,113,6011],[149],[17,29,113],[17,29,101],[17,29,53,113,227],[],[17,29,113,6173],[17,29,43],[11,17,29,113,1151],[17,29,61,113,211],[17,29,79,113,151],[17,29,53,113,233],[17,19,29,113,661],[],[17,29,41,113],[11,17,29],[17,19,29,113],[],[],[17,29],[],[17,29,113,6287],[17,29,31,113,409],[11,17,29,97,113],[17,23,29],[137],[17,29,83,113,149],[17,29],[],[17,29,31,113,379],[151],[],[17,29,43,113,283],[17,19,29,113],[17,29,113],[11,17,29,113,1097],[17,29,41,113],[17,29,37,113]] (xs:=[24781,23761,24181,23557,25237,25657,23773,25033,24421,24841,25261,25693,23833,24481,25537,25561,23677,24097,25153,23917]) rfl rfl (kcons r796 (kcons (splitChecked 83522 4 84999 [17,29,109,113] rfl rfl rfl (emptyBand rfl)) (kcons r793 (kcons (splitChecked 83522 4 87717 [17,29,113,11779] rfl rfl rfl (emptyBand rfl)) (kcons (close 4 [17,29,113,12619] rfl) (kcons (close 4 [17,29,113,12829] rfl) (kcons (splitChecked 83522 4 84845 [17,29,113,11887] rfl rfl rfl (emptyBand rfl)) (kcons r798 (kcons r794 (kcons r797 (kcons r801 (kcons r805 (kcons (splitChecked 83522 4 84091 [17,29,113,701] rfl rfl rfl (emptyBand rfl)) (kcons r795 (kcons r802 (kcons (close 4 [17,29,113,12781] rfl) (kcons (splitChecked 83522 4 86091 [17,29,113,11839] rfl rfl rfl (emptyBand rfl)) (kcons r792 (kcons (close 4 [17,29,113,12577] rfl) (kcons r791 noKids))))))))))))))))))))
theorem band_r2288_25771 : Band 2608712171520 55712 55709 25771 28171 := windowBand [] .wheel [[],[17,29,113,6563],[149],[],[841],[151],[17,29,47,113,293],[17,29,113],[11,17,29,31,41],[17,29,113,223],[],[17,29,113],[],[],[17,29,113,6521],[],[17,19,29,37,113],[11,17,29,113],[17,29,41,113],[],[17,29,61,107],[],[],[17,29,113,6737],[11,17,29],[],[17,29],[11,17,29,113,1187],[],[],[121],[17,29],[17,29,103,113,127],[17,19,29,113],[17,29,113,6803],[11,17],[17,29,113,7013],[137],[127],[17,29,113,6857],[17,29,59],[],[17,29,113,379],[11,17,29,113,1181],[],[17,29,31],[17,29,53,113,257],[139],[17,19,29,113,739],[149],[17,29,113],[139],[],[17,29,113],[17,29,113,6551],[],[17,29,113,6761],[],[17,29,101,113,137],[17,29,113,6971],[131],[],[17,29,79,83],[],[17,29,113],[17,23,29,113,593],[11,17,29,113,1259],[17,23],[],[17,19,29,113],[17,29,79,89]] (xs:=[26041,26881,26497,27337,25873,26293,27361,26317,26737,27997,26953,25933,28057,26821,27457,26833,27253,26017,26437,27073]) rfl rfl (kcons r809 (kcons (close 4 [17,29,113,13441] rfl) (kcons (close 4 [17,29,113,13249] rfl) (kcons (close 4 [17,29,113,13669] rfl) (kcons r806 (kcons (close 4 [17,29,113,13147] rfl) (kcons (close 4 [17,29,113,13681] rfl) (kcons (close 4 [17,29,113,13159] rfl) (kcons r814 (kcons (close 4 [17,29,113,13999] rfl) (kcons (close 4 [17,29,113,13477] rfl) (kcons (close 4 [17,29,113,12967] rfl) (kcons (close 4 [17,29,113,14029] rfl) (kcons (close 4 [17,29,113,13411] rfl) (kcons (close 4 [17,29,113,13729] rfl) (kcons (close 4 [17,29,113,13417] rfl) (kcons (close 4 [17,29,113,13627] rfl) (kcons (close 4 [17,29,113,13009] rfl) (kcons (close 4 [17,29,113,13219] rfl) (kcons (close 4 [17,29,113,13537] rfl) noKids))))))))))))))))))))
theorem band_r2288_28171 : Band 2608712171520 55712 55709 28171 30571 := windowBand [] .wheel [[17,29,113,7193],[17,29,41],[17,29,61,113,241],[11,17,29,113],[],[17,29],[17,19,29,113,769],[],[17,29,113,439],[17,29,47,113],[17,29,79,113,181],[11,17,29,113,1319],[17,29,41,113,359],[],[17,29,113,7151],[],[17,29,113,433],[17,29,113],[17,29,79,113,193],[17,29,59,113,239],[17,29,113,7103],[11,17,29,113,1301],[17,29,71,103],[17,29,113],[17,29,113,7523],[157],[17,29,113,421],[],[17,29,101,113,149],[17,29,113,7577],[],[17,29,113,7211],[],[17,29,41,113],[167],[17,29,53],[17,23,29,113,659],[17,29,113],[127],[],[167],[],[],[11,17],[17,29,113],[131],[17,29,113,7487],[17,29,37],[],[17,29,113,7283],[17,23,29,113,647],[],[17,29,113],[],[],[11,17,23,29],[17,29,113,7547],[17,29,53,113,269],[17,29,43,113],[17,23,29,37,113],[151],[11,17,29,113],[17,19,29,113,751],[17,29],[17,29,113,7607],[11,17,29,113,1307],[],[17,29,113],[17,29,113,7451],[17,29,43,113,349],[17,29]] (xs:=[30241,29641,28393,28813,28837,30517,29473,30553,29101,28477,28921,30181,28297,29137,29173]) rfl rfl (kcons (close 4 [17,29,113,15121] rfl) (kcons (close 4 [17,29,113,14821] rfl) (kcons (close 4 [17,29,113,14197] rfl) (kcons (close 4 [17,29,113,14407] rfl) (kcons (close 4 [17,29,113,14419] rfl) (kcons (close 4 [17,29,113,15259] rfl) (kcons (close 4 [17,29,113,14737] rfl) (kcons (close 4 [17,29,113,15277] rfl) (kcons (close 4 [17,29,113,14551] rfl) (kcons (close 4 [17,29,113,491] rfl) (kcons (close 4 [17,29,113,14461] rfl) (kcons (close 4 [17,29,113,15091] rfl) (kcons (close 4 [17,29,113,14149] rfl) (kcons (close 4 [17,29,113,857] rfl) (kcons (close 4 [17,29,113,503] rfl) noKids)))))))))))))))
theorem band_r2288_30571 : Band 2608712171520 55712 55709 30571 32971 := windowBand [] .wheel [[],[17,29,113],[],[137],[17,29,103,113,157],[],[],[17,29,113,7883],[17,29,59,113,269],[17,29,113,8093],[121],[],[841],[],[],[17,29,113,8147],[17,23,29,31,113],[17,19],[17,29,31,113],[],[17,29,113],[17,29,61,113],[],[17,29,59,113],[11,17,19,29],[],[],[17,29,31,113],[17,23,29],[17,29,31,113,499],[],[17,29],[17,29,37,113,421],[],[17,29,83,97],[17,19,29,113,853],[],[17,29,113,7691],[17,29],[11,17,29,113,1427],[17,29,71,113,227],[17,29,113,8111],[],[],[139],[17,29,37,113,433],[11,17,29,113],[131],[],[139],[17,29,113,7907],[],[17,29,113,8117],[17,29,113],[151],[17,29,113,8123],[11,17],[127],[17,19,29,113,811],[],[11,17,29,113,1439],[17,29,43,113,373],[],[17,29,109,113,151],[1331],[17,29,59,113,263],[157],[17,29],[],[17,29,113],[11,17,29,113,1487],[],[17,29,113,7817],[],[17,29,113],[167],[17,29,47,113],[],[11,17,29],[17,29,113,8081],[],[137]] (xs:=[30661,31081,32761,31321,30697,31957,32377,31333,32173,31981,32401,31357,31573,32833,32653,30781,30577,32257,31237,32497,31873,30637,31477,30853,32533]) rfl rfl (kcons (close 4 [17,29,113,15331] rfl) (kcons (close 4 [17,29,113,15541] rfl) (kcons (close 4 [17,29,113,16381] rfl) (kcons (close 4 [17,29,113,15661] rfl) (kcons (close 4 [17,29,113,15349] rfl) (kcons (close 4 [17,19,29,113] rfl) (kcons (close 4 [17,29,113,16189] rfl) (kcons (close 4 [17,29,113,15667] rfl) (kcons (close 4 [17,29,113,16087] rfl) (kcons (close 4 [17,29,113,15991] rfl) (kcons (close 4 [17,29,113,953] rfl) (kcons (close 4 [17,29,113,15679] rfl) (kcons (close 4 [17,29,113,15787] rfl) (kcons (close 4 [17,29,113,16417] rfl) (kcons (close 4 [17,29,113,563] rfl) (kcons (close 4 [17,29,113,15391] rfl) (kcons (close 4 [17,29,113,15289] rfl) (kcons (close 4 [17,29,113,127] rfl) (kcons (close 4 [17,29,113,15619] rfl) (kcons (close 4 [17,29,113,16249] rfl) (kcons (close 4 [17,29,113,15937] rfl) (kcons (close 4 [17,29,113,15319] rfl) (kcons (close 4 [17,29,113,15739] rfl) (kcons (close 4 [17,29,113,15427] rfl) (kcons (close 4 [17,29,113,16267] rfl) noKids)))))))))))))))))))))))))
theorem band_r2288_32971 : Band 2608712171520 55712 55709 32971 35371 := windowBand [] .wheel [[17,29,113,8243],[17,29,47,113,353],[17,29],[17,29,53,113,317],[17,29,79,107],[11,17,29],[17,29,113,8663],[17,19,23,29],[17,29,37,113,463],[17,29,31],[17,29],[17,29,61,113],[11,17,29,113,139],[],[],[],[],[17,29,113],[],[17,29,37,113],[11,17,19,29,83],[17,29,113,8831],[17,29],[173],[],[],[131],[11,17,29,113,1559],[149],[173],[151],[],[181],[11,17,29,113,1607],[17,23,29,113,719],[],[11,17,29],[17,19,29,113],[17,29],[17,29,113,8741],[17,29,113,8273],[],[17,29,113,499],[17,29,43,113,397],[17,19],[],[121],[17,29,71,113,239],[17,29,113,8537],[17,29,113],[],[17,29,113,8543],[],[157],[11,17,29,113,1601],[157],[17,29,113,8387],[],[11,17],[137],[17,19,29],[17,29,113,8807],[17,29,113],[163],[17,29,41,113],[11,17],[17,29,103,113,163],[17,29,89,113,191],[127],[],[],[17,29,31,113],[]] (xs:=[34057,34897,35317,33013,34273,33037,33457,34513,33493,33301,34981,33961,34381,33757,35257,34213,35053]) rfl rfl (kcons (close 4 [17,29,113,17029] rfl) (kcons (close 4 [17,29,113,17449] rfl) (kcons (close 4 [17,29,113,17659] rfl) (kcons (close 4 [17,29,113,971] rfl) (kcons (close 4 [17,29,113,17137] rfl) (kcons (close 4 [17,29,113,16519] rfl) (kcons (close 4 [17,29,113,16729] rfl) (kcons (close 4 [17,29,113,17257] rfl) (kcons (close 4 [17,29,113,16747] rfl) (kcons (close 4 [17,29,113,16651] rfl) (kcons (close 4 [17,29,113,17491] rfl) (kcons (close 4 [17,29,113,16981] rfl) (kcons (close 4 [17,29,113,17191] rfl) (kcons (close 4 [17,29,113,16879] rfl) (kcons (close 4 [17,29,61,113] rfl) (kcons (close 4 [17,29,113,17107] rfl) (kcons (close 4 [17,29,113,1031] rfl) noKids)))))))))))))))))
theorem band_r2288_35371 : Band 2608712171520 55712 55709 35371 37771 := windowBand [] .wheel [[17,19,29,113],[11,17,29,113,151],[17,29,113,9293],[17,29,37],[],[17,29,113,8933],[127],[17,29,113],[17,29,41,113],[17,29,53,113,347],[11,17,19,29,89],[17,29,113],[17,29,113,541],[191],[17,29,109,113,163],[157],[841],[17,29,113],[],[11,17,29,113],[17,29],[17,29,31,113,607],[151],[131],[17,29,107,113,173],[17,29,97,113,193],[961],[],[17,29,83,109],[17,29,31],[17,19,29,113,991],[17,29,113,9311],[17,29,113,8951],[11,17,29,113,1637],[],[17,29,113,9161],[137],[],[17,29,113,9371],[17,29,47,113,401],[17,29,31,113,571],[149],[],[11,17,29],[],[17,29],[11,17,29,113,1619],[17,29,37,113,487],[],[],[17,29,113,9377],[],[17,29,113,8963],[],[17,29,113,9173],[],[],[17,29,71,113],[11,17,29,97,113],[17,29,59,113,311],[163],[],[17,29,113,9437],[17,29,113],[],[17,29,71,113,257],[],[17,29,113,9281],[],[],[17,29,113,313],[121],[],[17,23,29,113],[17,29],[17,29,113,9341],[]] (xs:=[35521,36793,35977,36433,37273,36241,37501,36457,36877,37717,36481,36901,37321,37537,36073,36913,35677,36097,37357,37573]) rfl rfl (kcons (close 4 [17,29,113,17761] rfl) (kcons (close 4 [17,29,113,18397] rfl) (kcons (close 4 [17,29,113,17989] rfl) (kcons (close 4 [17,29,113,18217] rfl) (kcons (close 4 [17,29,113,18637] rfl) (kcons (close 4 [17,29,113,18121] rfl) (kcons (close 4 [17,29,113,1103] rfl) (kcons (close 4 [17,29,113,18229] rfl) (kcons (close 4 [17,29,113,18439] rfl) (kcons (close 4 [17,29,113,18859] rfl) (kcons r891 (kcons (close 4 [17,29,113,18451] rfl) (kcons (close 4 [17,29,113,18661] rfl) (kcons (close 4 [17,29,113,137] rfl) (kcons (close 4 [17,29,113,1061] rfl) (kcons (close 4 [17,29,113,18457] rfl) (kcons (close 4 [17,29,113,17839] rfl) (kcons (close 4 [17,29,113,18049] rfl) (kcons (close 4 [17,29,113,18679] rfl) (kcons (close 4 [17,29,113,18787] rfl) noKids))))))))))))))))))))
theorem band_r2288_37771 : Band 2608712171520 55712 55709 37771 40171 := windowBand [] .wheel [[11,17,29,113],[173],[17,29,71,113,281],[17,23],[17,29,113],[],[17,29],[17,29,43,113,457],[11,17,29],[137],[157],[17,29,83,113,233],[],[17,19,29,113,1051],[17,29,53,113,359],[11,17,29,113,1787],[],[],[11,17,29,113,1721],[],[],[127],[17,29],[137],[17,29,113,9677],[11,17,29,61,113],[121],[17,29,113,9521],[149],[139],[17,29,37,113],[],[17,29],[17,19,29,59,113],[],[17,29,113,9791],[],[17,29,113,9743],[],[17,29],[],[149],[],[17,29,113],[17,29,53,113],[17,29],[11,17,29,113,1811],[121],[],[17,29,31,113,619],[],[17,29,113],[17,29,113,9491],[131],[17,23,29,113,839],[17,29,89,109],[17,29,113,9497],[17,29,71,113,269],[193],[17,29,47,113],[17,29,113,127,157],[17,29,113],[17,29,113],[11,17,29,113,157],[],[17,29,43,113],[]] (xs:=[38461,39097,39733,40153,38281,39541,39133,38953,39373,39601,38977,39397,37957,39217,38833,40093]) rfl rfl (kcons (close 4 [17,29,113,19231] rfl) (kcons (close 4 [17,29,113,173] rfl) (kcons (close 4 [17,29,113,19867] rfl) (kcons (close 4 [17,29,113,1181] rfl) (kcons (close 4 [17,29,113,19141] rfl) (kcons (close 4 [17,29,113,1163] rfl) (kcons (close 4 [17,29,113,1151] rfl) (kcons (close 4 [17,29,113,19477] rfl) (kcons (close 4 [17,29,113,19687] rfl) (kcons (close 4 [17,29,113,19801] rfl) (kcons (close 4 [17,29,113,19489] rfl) (kcons (close 4 [17,29,113,19699] rfl) (kcons (close 4 [17,29,113,18979] rfl) (kcons (close 4 [17,29,113,19609] rfl) (kcons (close 4 [17,29,113,19417] rfl) (kcons (close 4 [17,29,113,20047] rfl) noKids))))))))))))))))
theorem band_r2288_40171 : Band 2608712171520 55712 55709 40171 42571 := windowBand [] .wheel [[17,29,113,10133],[11,17,29,113,1871],[17,29,113,10193],[17,29,101,103],[17,29,113,10613],[],[121],[],[151],[127],[181],[17,29,103,113,199],[17,29,113,10301],[],[17,23,29,113],[29],[289],[17,29],[17,23,29,113,887],[17,29,113,10253],[],[17,29,47,113,443],[17,29,113,10463],[],[],[17,23,29,113],[17,29,53,113,383],[],[11,17,29,113],[17,19],[17,29,47],[],[17,29,53,113,389],[17,29,113],[17,29,109,113,193],[11,17,29,31],[],[17,29,31],[179],[17,29],[],[17,29,47],[],[11,17,23,29],[17,19,29,113],[11,17,29,31,59],[17,29,113,601],[17,19,23,29,47],[179],[167],[],[157],[17,29,113],[131],[17,29,41,113,509],[17,29,113,10487],[17,29,107,113,197],[17,29,113,349],[],[17,29,113],[17,29,61,113,337],[961],[11,17,29,113,1907],[],[173],[17,29,53,113],[],[193],[17,29,97,113,211],[17,29,37],[],[17,29,113,10601]] (xs:=[40357,41617,41413,41221,42061,40177,41017,40813,40213,41893,41281,42337,40693,42373,42397,42193]) rfl rfl (kcons (close 4 [17,29,113,1187] rfl) (kcons (close 4 [17,29,113,20809] rfl) (kcons (close 4 [17,29,113,20707] rfl) (kcons (close 4 [17,29,113,20611] rfl) (kcons (close 4 [17,29,113,21031] rfl) (kcons (close 4 [17,29,113,20089] rfl) (kcons (close 4 [17,29,113,20509] rfl) (kcons (close 4 [17,29,113,20407] rfl) (kcons (close 4 [17,29,113,20107] rfl) (kcons (close 4 [17,29,113,20947] rfl) (kcons (close 4 [17,29,113,20641] rfl) (kcons (close 4 [17,29,113,21169] rfl) (kcons (close 4 [17,29,113,20347] rfl) (kcons (close 4 [17,29,113,21187] rfl) (kcons (close 4 [17,29,43,113] rfl) (kcons (close 4 [17,29,73,113] rfl) noKids))))))))))))))))
theorem band_r2288_42571 : Band 2608712171520 55712 55709 42571 44971 := windowBand [] .wheel [[17,29,31,113,691],[17,29,47,113],[17,29,97,113,223],[121],[17,29,113,10973],[],[],[17,29,79,113],[167],[11,17,29,59],[17,29,113,10667],[139],[],[139],[],[11,17,29,113,1997],[17,29,61,113,367],[17,19,29,113,1129],[],[17,29,113,11093],[17,29,37,113,577],[],[199],[17,29,71,113],[17,29],[17,29,113],[17,29,113,131,167],[17,29,113,379],[151],[],[29],[17,29,43,113],[17,29],[],[17,29,113],[11,17,29,113,181],[],[157],[17,29,113,11213],[17,29,41],[],[],[17,29,113],[17,29,113,367],[179],[],[17,29,113,10853],[181],[17,19,29,61,113],[173],[17,29,61,113,349],[17,19,29,113],[11,17,29],[],[17,29,31],[],[],[],[11,17,29],[17,29,113,11171],[],[137],[149],[11,17,29,113],[17,19,29,113,1171],[17,29,37,113,607],[],[191],[167]] (xs:=[44101,44521,43717,43093,43321,43117,43573,42961,44221,43177,43597,43201,44257,42793,43633,44053,44893,44293]) rfl rfl (kcons (close 4 [17,29,113,22051] rfl) (kcons (close 4 [17,29,113,197] rfl) (kcons (close 4 [17,29,113,21859] rfl) (kcons (close 4 [17,29,113,743] rfl) (kcons (close 4 [17,29,113,21661] rfl) (kcons (close 4 [17,29,113,21559] rfl) (kcons (close 4 [17,29,113,21787] rfl) (kcons (close 4 [17,29,113,21481] rfl) (kcons (close 4 [17,29,113,22111] rfl) (kcons (close 4 [17,29,113,21589] rfl) (kcons (close 4 [17,29,113,21799] rfl) (kcons (close 4 [17,29,113,21601] rfl) (kcons (close 4 [17,29,113,22129] rfl) (kcons (close 4 [17,29,113,21397] rfl) (kcons (close 4 [17,29,113,21817] rfl) (kcons (close 4 [17,29,113,22027] rfl) (kcons (close 4 [17,29,113,22447] rfl) (kcons (close 4 [17,29,113,22147] rfl) noKids))))))))))))))))))
theorem band_r2288_44971 : Band 2608712171520 55712 55709 44971 47371 := windowBand [] .wheel [[17,29,37,113,613],[199],[17,29,41,113],[17,29],[17,29,43,113,547],[17,29,113,11813],[17,29,113,11243],[17,19,29,41,113],[],[11,17,29,113,2111],[],[17,29,31,113,739],[17,29,37,113],[17,29,61,113,379],[17,29],[17,29,113,11717],[179],[17,23,29],[17,29,113],[17,29,113,11351],[],[131],[17,19,29],[197],[],[17,29,113,397],[],[17,29,37],[],[121],[17,29],[17,29,41,113],[361],[],[289],[17,29,59,113,401],[17,29,71,113,317],[],[17,29,101,113,227],[],[17,29,41,113,557],[17,19,29,113,1213],[17,29,113,11681],[17,29,31,113,757],[17,29,71],[],[],[],[17,29,113,11423],[197],[],[17,29,73,113,313],[17,29,113],[173],[17,29,53,113,443],[],[17,29],[11,17,29,113],[17,29,47,113],[17,29,83,113],[17,29,113],[17,19,29,113],[17,29,113],[17,29,47,113,491],[11,17,29,73,113],[],[17,29,113],[],[17,29,113,137,167],[17,29,113],[],[121],[],[17,29,113,673],[17,23,29],[149]] (xs:=[46021,46861,45613,45841,46261,46681,46477,45433,46273,47353,45061,45481,47161,46141,46993,45337,47017,45553]) rfl rfl (kcons (close 4 [17,29,113,23011] rfl) (kcons (close 4 [17,29,113,23431] rfl) (kcons (close 4 [17,29,113,22807] rfl) (kcons (close 4 [17,29,113,22921] rfl) (kcons (close 4 [17,29,113,23131] rfl) (kcons (close 4 [17,29,113,1373] rfl) (kcons (close 4 [17,29,113,1367] rfl) (kcons (close 4 [17,29,113,22717] rfl) (kcons (close 4 [17,29,113,1361] rfl) (kcons (close 4 [17,29,113,23677] rfl) (kcons (close 4 [17,29,113,22531] rfl) (kcons (close 4 [17,29,113,22741] rfl) (kcons (close 4 [17,29,113,23581] rfl) (kcons (close 4 [17,29,113,23071] rfl) (kcons (close 4 [17,29,113,23497] rfl) (kcons (close 4 [17,29,113,22669] rfl) (kcons (close 4 [17,29,113,23509] rfl) (kcons (close 4 [17,29,113,22777] rfl) noKids))))))))))))))))))
theorem band_r2288_47371 : Band 2608712171520 55712 55709 47371 49771 := windowBand [] .wheel [[17,29,89,113,269],[11,17,29,113],[157],[17,29,31,113],[17,23,29,61,113],[17,29,53],[],[11,17],[17,19,29,113],[11,17,29,113,127],[],[],[],[],[127],[17,29,47,113,521],[],[17,29,113,12401],[],[191],[137],[17,29,113,12143],[],[17,29,73,113,337],[11,17,29,113],[],[17,29,113,11987],[11,17,29,113,199],[17,29,113,12197],[17,29,113],[],[17,19,29,113],[],[17,29,113,12041],[17,29,113,12251],[11,17,23,29],[],[173],[17,29,113],[],[17,29,37,113,643],[17,29],[181],[],[],[],[17,29],[17,19,29,113,1291],[],[17,29,41],[11,17,23,29,97],[17,29],[121],[17,29,37],[],[17,29,113],[],[11,17,29,101],[],[11,17,19],[17,29,113,12227],[17,29,41,113,599],[17,29,31,47,113],[17,29,113,12437],[],[17,29,113,12281],[]] (xs:=[48121,48337,48757,49597,47713,49393,47521,48781,47737,49417,47533,48193,49033,49261,49681,47797,48661,49297,48673,47857,47653,49333]) rfl rfl (kcons (close 4 [17,29,113,24061] rfl) (kcons (close 4 [17,29,113,24169] rfl) (kcons (close 4 [17,29,113,24379] rfl) (kcons (close 4 [17,29,113,24799] rfl) (kcons (close 4 [17,29,113,23857] rfl) (kcons (close 4 [17,29,113,24697] rfl) (kcons (close 4 [17,29,113,23761] rfl) (kcons (close 4 [17,29,113,24391] rfl) (kcons (close 4 [17,29,113,23869] rfl) (kcons (close 4 [17,29,113,24709] rfl) (kcons (close 4 [17,29,113,23767] rfl) (kcons (close 4 [17,29,113,24097] rfl) (kcons (close 4 [17,29,113,24517] rfl) (kcons (close 4 [17,29,113,24631] rfl) (kcons (close 4 [17,29,113,24841] rfl) (kcons (close 4 [17,29,113,23899] rfl) (kcons (close 4 [17,29,113,839] rfl) (kcons (close 4 [17,29,113,157] rfl) (kcons (close 4 [17,29,113,24337] rfl) (kcons (close 4 [17,29,113,23929] rfl) (kcons (close 4 [17,29,113,23827] rfl) (kcons (close 4 [17,29,113,1451] rfl) noKids))))))))))))))))))))))
theorem band_r2288_49771 : Band 2608712171520 55712 55709 49771 50289 := windowBand [] .wheel [[17,29,37,113,673],[],[11,17],[17,29,113,433],[191],[17,29,113],[163],[17,29,113,733],[],[17,29,61],[17,29,113,12473],[17,29,109,113,229],[17,29,83,113],[17,29,79],[181],[],[131]] (xs:=[50221,50053,49957]) rfl rfl (kcons (close 4 [17,29,113,25111] rfl) (kcons (close 4 [17,29,113,863] rfl) (kcons (close 4 [17,29,113,24979] rfl) noKids)))
theorem r2288 : Row 2608712171520 1743 55712 55709 := splitChecked 50289 5 18571 [17,29,113] rfl rfl rfl (join (join (join band_r2288_18571 (join band_r2288_20971 band_r2288_23371)) (join (join band_r2288_25771 band_r2288_28171) (join band_r2288_30571 band_r2288_32971))) (join (join band_r2288_35371 (join band_r2288_37771 band_r2288_40171)) (join (join band_r2288_42571 band_r2288_44971) (join band_r2288_47371 band_r2288_49771))))
theorem r2289 : Row 2626692956160 1755 48859616 48856793 := branch 24390 5 17307 [17,29,113,877] (.smooth [2,13,67,1753]) [[17,29],[]] (xs:=[22801]) rfl rfl rfl rfl rfl (kcons r996 noKids)
theorem r2290 : Row 2698616094720 1803 50197472 50193809 := branch 24390 5 13703 [17,29,53,113] (.smooth [2,13,67,1801]) [[17,29,53],[17,29],[121]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r2291 : Row 2797510410240 1869 26018512 26016103 := branch 12770 4 10801 [17,29,113,467] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r2292 : Row 2806500802560 1875 52204256 52199333 := branch 24390 5 10605 [17,29,113,937] (.smooth [2,13,67,1873]) [[17,29,113],[17,29],[121]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r2293 : Row 2896404725760 1935 53876576 53870603 := branch 17815 5 9021 [17,29,113,967] (.smooth [2,13,67,1933]) [[121]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r2294 : Row 2986308648960 1995 55548896 55541873 := branch 13935 5 7909 [17,29,113,997] (.smooth [2,13,67,1993]) [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r2295 : Row 3013279825920 2013 28025296 28021627 := branch 12770 4 7639 [17,29,113,503] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r2296 : Row 3022270218240 2019 56217824 56210381 := branch 12861 5 7553 [17,29,113,1009] (.smooth [2,13,67,2017]) [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r2297 : Row 3076212572160 2055 4401632 4401011 := branch 12770 5 7087 [17,29,79,113] (.smooth [2,67,2053]) [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r2300 : Row 3202078064640 2139 59562464 59552921 := branch 12770 5 6241 [17,29,113,1069] (.smooth [2,13,67,2137]) [[17,29,113],[]] (xs:=[6553]) rfl rfl rfl rfl rfl (kcons (splitChecked 83522 4 130873 [17,29,113,1069] rfl rfl rfl (emptyBand rfl)) noKids)
theorem r2301 : Row 3238039633920 2163 60231392 60221429 := branch 12168 5 6045 [17,23,29,47,113] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r2302 : Row 3300972380160 2205 30701008 30695659 := branch 6860 4 5739 [17,19,29,113] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r2303 : Row 3327943557120 2223 61903712 61892699 := branch 12770 5 5621 [11,17,29,101,113] .powers [[11,17,29,113,5101]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r2307 : Row 3507751403520 2343 65248352 65235239 := branch 12770 5 4975 [17,29,113,1171] (.smooth [2,13,67,2341]) [[17,29,113],[]] (xs:=[6553]) rfl rfl rfl rfl rfl (kcons r998 noKids)
theorem r2309 : Row 3552703365120 2373 33042256 33035437 := branch 4914 4 4845 [17,29,113,593] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r2310 : Row 3561693757440 2379 66251744 66238001 := branch 12770 5 4821 [17,29,41,113] (.smooth [2,13,67,2377]) [[17,29,41],[17,29],[17,29,41,113],[17,29,41],[]] (xs:=[6553]) rfl rfl rfl rfl rfl (kcons r999 noKids)
theorem r2311 : Row 3651597680640 2439 67924064 67909271 := branch 12168 5 4591 [17,23,29,53,113] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r2312 : Row 3696549642240 2469 34380112 34372453 := branch 4914 4 4489 [17,29,113,617] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r2313 : Row 3705540034560 2475 68927456 68912033 := branch 10888 5 4469 [17,29,113,1237] (.smooth [2,13,67,2473]) [[17,29,113],[]] (xs:=[6553]) rfl rfl rfl rfl rfl (kcons (splitChecked 12770 4 14047 [17,29,113,1237] rfl rfl rfl (emptyBand rfl)) noKids)
theorem r2314 : Row 3777463173120 2523 5405024 5403773 := branch 10091 5 4321 [17,29,97,113] (.smooth [2,67,2521]) [[],[]] (xs:=[5041,6553]) rfl rfl rfl rfl rfl (kcons (splitChecked 24390 4 30189 [17,29,97,113] rfl rfl rfl (emptyBand rfl)) (kcons r1002 noKids))
theorem r2315 : Row 3831405527040 2559 71268704 71251811 := branch 9509 5 4219 [17,29,113,1279] (.smooth [2,13,67,2557]) [[17,29,113],[],[]] (xs:=[5113,6553]) rfl rfl rfl rfl rfl (kcons r1003 (kcons r1004 noKids))
theorem r2316 : Row 3885347880960 2595 72272096 72254573 := branch 9041 5 4125 [17,29,113,1297] (.smooth [2,13,67,2593]) [[17,29,113],[]] (xs:=[6553]) rfl rfl rfl rfl rfl (kcons r1005 noKids)
theorem r2317 : Row 4011213373440 2679 5739488 5738027 := branch 10610 5 3929 [17,29,103,113] (.smooth [2,67,2677]) [[17,29,103],[]] (xs:=[6553]) rfl rfl rfl rfl rfl (kcons r1006 noKids)
theorem r2318 : Row 4056165335040 2709 37724752 37714993 := branch 4914 4 3865 [17,29,113,677] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r2319 : Row 4065155727360 2715 75616736 75597113 := branch 4914 5 3853 [17,23,29,59,113] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r2320 : Row 4092126904320 2733 38059216 38049247 := branch 4914 4 3817 [17,29,113,683] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r2321 : Row 4191021219840 2799 77957984 77936891 := branch 7204 5 3695 [17,29,113,1399] (.smooth [2,13,67,2797]) [[17,29,113],[17,29,113],[]] (xs:=[6553]) rfl rfl rfl rfl rfl (kcons r1007 noKids)
theorem r2322 : Row 4200011612160 2805 39062608 39052009 := branch 4914 4 3685 [17,29,113,701] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r2323 : Row 4244963573760 2835 6073952 6072281 := branch 11882 5 3635 [17,29,109,113] (.smooth [2,67,2833]) [[17,29,109],[17,29,109,113],[]] (xs:=[6553]) rfl rfl rfl rfl rfl (kcons r1008 noKids)
theorem r2324 : Row 4280925143040 2859 79630304 79608161 := branch 6834 5 3597 [17,29,113,1429] (.smooth [2,13,67,2857]) [[17,29,113],[]] (xs:=[6553]) rfl rfl rfl rfl rfl (kcons r1009 noKids)
theorem r2325 : Row 4370829066240 2919 81302624 81279431 := branch 6512 5 3505 [17,29,113,1459] (.smooth [2,13,67,2917]) [[17,29,113]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r2326 : Row 4451742597120 2973 41403856 41391787 := branch 4914 4 3431 [17,29,113,743] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r2327 : Row 4496694558720 3003 83643872 83619209 := branch 6242 5 3391 [17,19,29,79,113] .powers [[17,19,29,113,3121]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r2328 : Row 4586598481920 3063 85316192 85290479 := branch 5892 5 3319 [17,29,113,1531] (.smooth [2,13,67,3061]) [[17,29,113]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r2329 : Row 4595588874240 3069 3287824 3286831 := branch 4914 4 3311 [17,29,59,113] .powers [[17,29,113,1741]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r2330 : Row 4766406328320 3183 88660832 88633019 := branch 4914 5 3187 [17,29,37,43,113] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r2331 : Row 4775396720640 3189 44414032 44400073 := branch 4914 4 3189 [17,29,113,797] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r2332 : Row 4820348682240 3219 89664224 89635781 := branch 5388 5 3219 [17,29,113,1609] (.smooth [2,13,67,3217]) [[17,29,113]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r2333 : Row 4874291036160 3255 90667616 90638543 := branch 5290 5 3255 [17,29,113,1627] (.smooth [2,13,67,3253]) [[17,29,113]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r2334 : Row 4946214174720 3303 7077344 7075043 := branch 7582 5 3303 [17,29,113,127] (.smooth [2,67,3301]) [[17,29,113],[]] (xs:=[6553]) rfl rfl rfl rfl rfl (kcons r1010 noKids)
theorem r2336 : Row 4964194959360 3315 92339936 92309813 := branch 5138 5 3315 [17,29,113,1657] (.smooth [2,13,67,3313]) [[17,29,113]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r2337 : Row 5036118097920 3363 93677792 93646829 := branch 5412 5 3363 [17,29,41,113] (.smooth [2,13,67,3361]) [[17,29,41]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r2338 : Row 5144002805760 3435 95684576 95652353 := branch 9302 5 3435 [17,29,101,113] (.smooth [2,13,67,3433]) [[17,29,101],[17,29,101],[],[]] (xs:=[5857,6553]) rfl rfl rfl rfl rfl (kcons r1011 (kcons r1012 noKids))
theorem r2339 : Row 5215925944320 3483 97022432 96989369 := branch 4914 5 3483 [17,29,113,1741] (.smooth [2,13,59,67]) [[17,29,113]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r2340 : Row 5269868298240 3519 98025824 97992131 := branch 4914 5 3519 [17,29,113,1759] (.smooth [2,13,67,3517]) [[17,29,113]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r2342 : Row 5413714575360 3615 7746272 7743551 := branch 5942 5 3615 [17,29,113,139] (.smooth [2,67,3613]) [[17,29,113]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r2343 : Row 5449676144640 3639 101370464 101334671 := branch 7433 5 3639 [17,29,107,113] (.smooth [2,13,67,3637]) [[17,29,107],[17,29,107],[17,29,107,113],[]] (xs:=[6553]) rfl rfl rfl rfl rfl (kcons r1013 noKids)
theorem r2345 : Row 5503618498560 3675 102373856 102337433 := branch 4914 5 3675 [11,17,29,113,167] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r2346 : Row 5530589675520 3693 3956752 3955339 := branch 4914 4 3693 [17,29,71,113] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r2347 : Row 5539580067840 3699 103042784 103005941 := branch 4914 5 3699 [17,29,43,113] (.smooth [2,13,67,3697]) [[17,29,43]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r2348 : Row 5575541637120 3723 103711712 103674449 := branch 4914 5 3723 [17,29,113,1861] (.smooth [2,13,61,67]) [[17,29,113]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r2349 : Row 5593522421760 3735 104046176 104008703 := branch 4914 5 3735 [17,29,113,1867] (.smooth [2,13,67,3733]) [[17,29,113]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r2354 : Row 6025061253120 4023 112073312 112030799 := branch 4914 5 4023 [17,29,113,2011] (.smooth [2,13,67,4021]) [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r2356 : Row 6079003607040 4059 113076704 113033561 := branch 4914 5 4059 [17,29,113,2029] (.smooth [2,13,67,4057]) [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r2357 : Row 6132945960960 4095 114080096 114036323 := branch 4914 5 4095 [17,23,29,89,113] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r2358 : Row 6222849884160 4155 1727648 1726979 := branch 4914 5 4155 [17,29,31,113] (.smooth [2,13,4153]) [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r2359 : Row 6258811453440 4179 116421344 116376101 := branch 4914 5 4179 [17,29,113,2089] (.smooth [2,13,67,4177]) [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r2360 : Row 6294773022720 4203 117090272 117044609 := branch 4914 5 4203 [11,17,29,113,191] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r2362 : Row 6384676945920 4263 118762592 118715879 := branch 4914 5 4263 [17,29,113,2131] (.smooth [2,13,67,4261]) [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r2363 : Row 6402657730560 4275 119097056 119050133 := branch 4914 5 4275 [17,29,113,2137] (.smooth [2,13,67,4273]) [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r2364 : Row 6528523223040 4359 121438304 121389911 := branch 4914 5 4359 [17,29,113,2179] (.smooth [2,13,67,4357]) [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r2366 : Row 6654388715520 4443 123779552 123729689 := branch 4914 5 4443 [17,29,113,2221] (.smooth [2,13,67,4441]) [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r2368 : Row 6834196561920 4563 127124192 127072229 := branch 4914 5 4563 [17,29,113,2281] (.smooth [2,13,67,4561]) [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r2369 : Row 6888138915840 4599 128127584 128074991 := branch 4914 5 4599 [11,17,19,29,113] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r2371 : Row 6924100485120 4623 128796512 128743499 := branch 4914 5 4623 [17,29,113,2311] (.smooth [2,13,67,4621]) [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r2373 : Row 6978042839040 4659 129799904 129746261 := branch 4914 5 4659 [17,29,113,137] (.smooth [2,13,67,4657]) [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r2375 : Row 7211793039360 4815 134147936 134091563 := branch 6890 5 4815 [17,29,83,113] (.smooth [2,13,67,4813]) [[]] (xs:=[6553]) rfl rfl rfl rfl rfl (kcons r1014 noKids)
theorem r2376 : Row 7283716177920 4863 10421984 10417583 := branch 4914 5 4863 [11,17,29,113] .odds [[11,17,29]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r2406 : Row 893023272960 549 16611296 16611113 := branch 125199 5 90773 [29,37,113,137] (.smooth [2,13,73,547]) [[29,37,113,137],[271]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r2407 : Row 932205281280 573 1333856 1333739 := branch 24390 5 11401 [11,29,37,113] (.smooth [2,73,571]) [[],[11,29]] (xs:=[14641]) rfl rfl rfl rfl rfl (kcons (splitChecked 50654 4 51493 [29,37,113,7321] rfl rfl rfl (emptyBand rfl)) noKids)
theorem band_r2408_9443 : Band 942000783360 35044672 35040961 9443 11843 := windowBand [] .wheel [[],[17,29,37],[17,29,37,59,89,113],[17,29,37,103],[11,17,23,29,37],[17,19],[],[],[17,29,37,113,2633],[],[],[17,29,37,113,2477],[],[17,29,37,113,2897],[],[17,19,29,37,113,283],[],[17,29,37,113],[11,17,29,31,37,113],[17,29,37,41],[],[17,29,37,113,191],[11,17,29,37,113,461],[17,29,37,113,2693],[17,23,29,37,113,257],[],[17,29,37,113],[17,29,37,41,67],[11,17,29,37,113,509],[],[17,29,37,113,2957],[89],[17,29,31,37,113,157],[97],[17,23,29,37,113,239],[101],[17,29,37,61,97,113],[],[17,29,37,113,2861],[],[97],[],[17,29,37],[17,29,37,97,113],[17,29,37,113,2447],[17,29,37,113,2657],[],[17,29,37,113],[],[17,29,37,47,61],[],[],[11,17,29,37,113],[17,29,37,113,2663],[],[],[],[11,17,19,29,37],[17,29,37,83],[],[11,17,19,23,29,37],[17,29,37,113,197],[],[17,29,31,37],[17,29,37,113,163],[17,29,37],[89],[17,29,37,113,151],[],[11,17,29,37],[17,29,37,113,2411],[11,17,29,37,113,467],[17,29,37,47],[],[17,29]] (xs:=[9661,9901,10321,11161,9697,10957,10333,11173,9721,10357,11617,9973,9781,10201,10837,11257,11677,9601,10861,11701,9817,11497,10453,11317,11113]) rfl rfl (kcons r1017 (kcons (splitChecked 83522 5 203907 [17,29,37,113,4951] rfl rfl rfl (emptyBand rfl)) (kcons r1025 (kcons (splitChecked 50654 5 61331 [17,29,37,113,5581] rfl rfl rfl (emptyBand rfl)) (kcons r1018 (kcons r1031 (kcons (splitChecked 83522 5 109573 [17,29,37,113,5167] rfl rfl rfl (emptyBand rfl)) (kcons (splitChecked 50654 5 60971 [17,29,37,113,151] rfl rfl rfl (emptyBand rfl)) (kcons r1019 (kcons (splitChecked 83522 5 106945 [17,29,37,113,5179] rfl rfl rfl (emptyBand rfl)) (kcons r1038 (kcons (splitChecked 83522 5 177515 [17,29,37,113,4987] rfl rfl rfl (emptyBand rfl)) (kcons r1020 (kcons (splitChecked 83522 5 126997 [17,29,37,113,5101] rfl rfl rfl (emptyBand rfl)) (kcons r1029 (kcons r1035 (kcons r1039 (kcons r1016 (kcons r1030 (kcons r1040 (kcons (splitChecked 83522 5 247519 [17,29,37,113,4909] rfl rfl rfl (emptyBand rfl)) (kcons (splitChecked 50654 5 52845 [17,29,37,113,5749] rfl rfl rfl (emptyBand rfl)) (kcons (splitChecked 83522 5 97683 [17,29,37,113,5227] rfl rfl rfl (emptyBand rfl)) (kcons (splitChecked 50654 5 57013 [17,29,37,113,5659] rfl rfl rfl (emptyBand rfl)) (kcons (splitChecked 50654 5 62821 [17,29,37,113,5557] rfl rfl rfl (emptyBand rfl)) noKids)))))))))))))))))))))))))
theorem band_r2408_11843 : Band 942000783360 35044672 35040961 11843 14243 := windowBand [] .wheel [[17,29,37,41,113],[17,29,37,113],[],[11,17,29,37,47,113],[17,29,37,113],[17,29,37,43,71],[],[],[],[17,19,29,37],[17,29,37,71,89,113],[17,29,31,37,107],[17,23,29,37,113,293],[17,29,37,59],[17,29,37,113,3527],[],[],[17,23,29,37],[17,29,37,41,113,167],[11,17,29],[],[11,17,29,37,113],[17,29,37,113,3323],[17,29,37],[],[],[],[17,29,37,61,109,113],[17,29,37,113,3011],[11,17,29,37,113,557],[],[],[17,29,37,47,113],[],[17,29,37,113],[],[17,29],[17,29,37,113,3491],[17,19,29,37,113,373],[],[107],[],[17,23],[],[17,29,37],[17,23,29,37,113,263],[11,17,29,37,113,569],[17,19,29,37,113],[17,29,31,37,113,229],[],[17,29,37,89,113],[],[17,29,37,113],[17,29,31,37,113],[],[17,29,37,113,3137],[],[17,29,37,113],[11,17,29,37,113,599],[],[17,29,37],[11,17,29,37,113],[17,29,37,113],[],[17,29,37,113,3191],[],[],[17,19,29,37,113,331],[],[17,29,37,113,3407],[17,29,37,43,113,139],[17,29,37,113,3041],[17,23,29,37,113,269],[11,17,29,37],[17,29,37,113,3251],[]] (xs:=[12601,12421,12841,13681,12433,12853,12241,13921,12037,12457,13093,13513,13933,12073,11881,12301,12721,12541,13381,14221,12757,13597,12553,12973,12157,13417,13633]) rfl rfl (kcons r1052 (kcons r1047 (kcons r1055 (kcons r1064 (kcons r1048 (kcons r1056 (kcons r1045 (kcons (splitChecked 24390 5 29353 [17,29,37,113,6961] rfl rfl rfl (emptyBand rfl)) (kcons r1042 (kcons r1049 (kcons r1058 (kcons r1061 (kcons (splitChecked 24390 5 29301 [17,29,37,113,6967] rfl rfl rfl (emptyBand rfl)) (kcons r1043 (kcons r1041 (kcons r1046 (kcons r1053 (kcons r1050 (kcons r1059 (kcons r1067 (kcons r1054 (kcons r1062 (kcons r1051 (kcons r1057 (kcons r1044 (kcons r1060 (kcons r1063 noKids)))))))))))))))))))))))))))
theorem band_r2408_14243 : Band 942000783360 35044672 35040961 14243 16643 := windowBand [] .wheel [[],[],[17,29,37,113,3833],[17,19,29,37,113,409],[],[17,29,37,113,127],[],[17,29,37,113],[11,17,29,37,113],[],[17,29,37,101,113],[121],[17,29,37,113,3947],[],[17,29,37,113,3581],[],[17,29],[],[17,29,37,71,101,113],[17,29,37,107],[17,29],[],[17,29,37,113],[17,29,37,113,211],[],[17,29,37],[17,29,37,113,3797],[17,29,37,113],[11,17,29,37,113,719],[11,17,29,37,113],[17,29,37,113],[17,29,37,71,107,113],[17,23,29],[],[17,19,29,37,113,433],[],[],[17,29,37,113,3911],[17,29,37,79,103,113],[17,19,29,37,113,379],[],[17,29,37,113],[],[17,29,37,113,3863],[17,29,37,41,113,191],[17,29,37,113],[11,17,29,37,113],[17,29,37,113,3917],[],[17,29,37,113],[11,17],[],[17,29,37,47,79],[],[17,23,29,37],[],[17,19,29],[],[],[17,29,37,41,97],[],[],[17,29,37,61,113,127],[],[],[17,29,37,113],[17,29,37,43,89],[17,29,37],[],[17,19,29,37],[17,29,37,113,3671],[17,19,29,31,37,113],[],[17,29,37,113,4091],[]] (xs:=[14281,15121,16381,15361,14737,16417,15373,16633,15601,14557,16033,14593,15013,14821,15241,15877,14641,15061,15901,14437,15277,14653,15073,15913,16333,15937,15733,16573]) rfl rfl (kcons r1068 (kcons (splitChecked 24390 5 25147 [17,29,37,113,7561] rfl rfl rfl (emptyBand rfl)) (kcons r1092 (kcons (splitChecked 24390 5 24509 [17,29,37,113,7681] rfl rfl rfl (emptyBand rfl)) (kcons (splitChecked 24390 5 26285 [17,29,37,113,7369] rfl rfl rfl (emptyBand rfl)) (kcons r1093 (kcons (splitChecked 24390 5 24479 [17,29,37,113,7687] rfl rfl rfl (emptyBand rfl)) (kcons r1095 (kcons r1084 (kcons r1070 (kcons r1090 (kcons (splitChecked 24390 5 26757 [17,29,37,113,7297] rfl rfl rfl (emptyBand rfl)) (kcons (splitChecked 24390 5 25451 [17,29,37,113,7507] rfl rfl rfl (emptyBand rfl)) (kcons (splitChecked 24390 5 26023 [17,29,37,113,7411] rfl rfl rfl (emptyBand rfl)) (kcons (splitChecked 24390 5 24821 [17,29,37,113,7621] rfl rfl rfl (emptyBand rfl)) (kcons r1086 (kcons (splitChecked 24390 5 26597 [17,29,37,113,7321] rfl rfl rfl (emptyBand rfl)) (kcons (splitChecked 24390 5 25315 [17,29,37,113,443] rfl rfl rfl (emptyBand rfl)) (kcons r1087 (kcons (splitChecked 24390 5 27297 [17,29,37,113,7219] rfl rfl rfl (emptyBand rfl)) (kcons (splitChecked 24390 5 24727 [17,29,37,113,7639] rfl rfl rfl (emptyBand rfl)) (kcons r1073 (kcons (splitChecked 24390 5 25281 [17,29,37,113,7537] rfl rfl rfl (emptyBand rfl)) (kcons r1088 (kcons r1091 (kcons r1089 (kcons r1085 (kcons r1094 noKids))))))))))))))))))))))))))))
theorem band_r2408_16643 : Band 942000783360 35044672 35040961 16643 19043 := windowBand [] .wheel [[17,29,37,113,4253],[17,29,37,113],[17,29,37,113,4463],[11,17,29,37,113,821],[121],[],[17,29,37,113,4673],[],[],[],[17,29,37,113],[],[11,17,29,37,113],[],[17,23,29,37,113],[17,29,37,47,113,197],[17,29,37,113,4211],[],[17,29,37,113,4421],[],[11,17,29,37,113],[17,23,29,37,113],[17,29,37,113,4373],[17,29,37,113],[],[],[],[],[],[17,19,29,37,113],[11,17,29],[],[],[],[17,29,37,113,4481],[],[],[17,29,37,53,113,179],[],[17,29,37,113],[17,23,29,37],[],[],[],[17,29,37],[17,29,37,83,107,113],[17,29,37,113,4493],[],[17,23],[11,17,19,29,37,41],[17,29,37,89,101,113],[],[11,17,29,37,113,761],[],[17,29,37,59,113,149],[17,29,37,113,157],[17,29,37,53,79],[17,29,37],[],[],[17,29,37,113,271],[],[17,29,37,113,4241],[17,29,37,41],[],[17,29,37],[],[17,29,31,37,113],[17,29,37,113,4457],[11,17,29,37,113,839],[],[11,17,23,29,37],[17,29,37,113],[17,29,37,113,347],[]] (xs:=[18481,17041,17881,18301,17257,18097,17053,18313,18121,18541,16657,17077,17497,18757,17293,17713,18133,18553,16693,18793,16921,17341,18181,18397,17161,17377,18217,18637,18013,18433,16993,18253]) rfl rfl (kcons r1122 (kcons r1100 (kcons r1110 (kcons r1118 (kcons r1104 (kcons r1112 (kcons r1101 (kcons r1119 (kcons r1113 (kcons r1123 (kcons r1096 (kcons r1102 (kcons r1108 (kcons r1126 (kcons r1105 (kcons r1109 (kcons r1114 (kcons r1124 (kcons r1097 (kcons r1127 (kcons r1098 (kcons r1106 (kcons r1115 (kcons r1120 (kcons r1103 (kcons r1107 (kcons r1116 (kcons r1125 (kcons r1111 (kcons r1121 (kcons r1099 (kcons r1117 noKids))))))))))))))))))))))))))))))))
theorem band_r2408_19043 : Band 942000783360 35044672 35040961 19043 21443 := windowBand [] .wheel [[],[17,19,29,37,113],[],[],[17,29,37,113,5303],[],[17,29,37,113,5153],[11,17,29,37],[11,17,29,31,37,113],[17,29,37,113],[],[137],[11,17,29,37,113,881],[],[17,29,37,113,5003],[17,29,37],[],[],[127],[17,29,37,113,131],[17,29,37,41,113,239],[],[17,23,29,37,113],[],[11,17,29],[],[17,29,37,113],[17,29,37,67,113,151],[17,19,29,37,113],[17,29,37,113,313],[],[17,29],[11,17,29,37,41],[],[17,29],[],[],[17,29,37,113],[127],[17,29,37,59,113,179],[],[11,17,29,37],[17,29,37,113,4967],[17,29,31,37,113],[11,17,29,37,113],[17,29,37],[],[17,29,37,113,4973],[17,19,23,29,37,113],[17,29,31,37,113,331],[17,29,37,71,113],[17,29,37,113,4817],[],[17,23,29,37],[11,17,29,37,113],[17,29,37,113,5237],[17,29,37,71,113,149],[17,23,29,37,113,419],[17,29,37,113,4871],[],[17,29,37,113,5081],[],[17,29,37,113],[11,17,29,37,113],[17,29,37],[17,29,37,113,4877],[],[17,29,37,47],[17,29,37,113,5087],[17,29,37,113,5297],[],[121],[17,29,37],[],[17,29,37,53,97],[],[17,29,37,43],[]] (xs:=[19321,20161,21001,19141,19993,19801,20641,21061,20857,21277,19813,19213,21313,19441,19861,19237,19681,19477,20113,20533,19717,21397,20353,20773,21193]) rfl rfl (kcons r1131 (kcons r1141 (kcons r1147 (kcons r1128 (kcons r1139 (kcons r1136 (kcons r1144 (kcons r1148 (kcons r1146 (kcons r1150 (kcons r1137 (kcons r1129 (kcons r1151 (kcons r1132 (kcons r1138 (kcons r1130 (kcons r1134 (kcons r1133 (kcons r1140 (kcons r1143 (kcons r1135 (kcons r1152 (kcons r1142 (kcons r1145 (kcons r1149 noKids)))))))))))))))))))))))))
theorem band_r2408_21443 : Band 942000783360 35044672 35040961 21443 23843 := windowBand [] .wheel [[17,29,37,67,113,163],[17,29,37,113,149],[17,29,31],[],[17,29,37],[17,29,37,113,5573],[],[],[17,29,37,113,5783],[],[131],[],[],[17,29,37,113],[],[],[17,29],[11,17,29,37],[121],[17,29,37,43,113],[],[17,23,29,37,113,467],[121],[17,29],[17,29,37,43,113],[17,29,37,83,113,137],[17,29,37,113,5843],[],[17,29,37],[11,17,29,37,113,977],[17,29,37,113,5531],[17,29,37],[17,29,37,113,5741],[],[17,29,37,47,113,251],[17,29,37,113,5381],[17,29,37,113],[11,17,19,29,37,53],[],[],[17,29,37,113,5801],[17,29,37,113],[],[17,29,37,113],[17,29,37,79,113,139],[17,23,29,37,113],[17,19,29,31,37,113],[],[11,17,29,37,113],[17,29,37,101],[11,17,23,29,37,43],[17,29,37,113],[],[17,29,37,113,5807],[17,29,37,113],[],[],[17,29,37,41,113,281],[17,29,37,113,5813],[11,17,29,37],[],[17,29,37,113,419],[],[],[17,29,37,113,5501],[],[11,17,29,37,97,113],[],[17,29,37,113,5507],[17,23,29],[139],[17,29,31,37,113,379],[151],[17,29,37,101,107,113],[17,29,37,103,109,113],[131],[17,19,29,37,113,613]] (xs:=[21661,22501,22921,23761,22717,23557,21673,22093,23773,23581,23173,22573,22993,23833,22801,23017,22201,22621,21577,21997,23677,23053,21817]) rfl rfl (kcons r1154 (kcons r1160 (kcons r1165 (kcons r1173 (kcons r1163 (kcons r1170 (kcons r1155 (kcons r1158 (kcons r1174 (kcons r1171 (kcons r1169 (kcons r1161 (kcons r1166 (kcons r1175 (kcons r1164 (kcons r1167 (kcons r1159 (kcons r1162 (kcons r1153 (kcons r1157 (kcons r1172 (kcons r1168 (kcons r1156 noKids)))))))))))))))))))))))
theorem band_r2408_23843 : Band 942000783360 35044672 35040961 23843 26243 := windowBand [] .wheel [[17,29,37,113],[17,29,37,113,6143],[],[17,29,37,113,6353],[17,23,29,37,113,557],[],[17,29,37,113,461],[],[17,29,37,113],[131],[841],[17,19,29,37,113,631],[],[17,29,37,113],[],[17,29,37,113,223],[151],[],[17,29,37,113,6311],[11,17,29,37,89,113],[],[17,29,37,113,6521],[11,17,29,37,113,1091],[],[17,29,37,113],[],[],[17,29,37,113],[17,29,37],[11,17,29,37,67,113],[17,29,37,61,107],[17,29],[127],[],[17,29,37],[11,17,29,37,113,1187],[17,29,37,113,6011],[149],[17,29,37,113],[],[17,29,37,53,113,227],[],[17,29,37,113,6173],[17,29,37,43],[11,17,29,37,113,1151],[121],[17,29,37,61,113,211],[17,29],[17,29,37,103,113,127],[17,29,37,79,113,151],[17,29,37,53,113,233],[17,29,37,113,479],[17,19,29,37,113,661],[],[17,29,37,41,113],[137],[17,19,29,37,113],[],[17,29,37,113,379],[11,17,29,37,113,1181],[17,29,37],[],[17,23,29,37,41,113],[17,29,37,113,6287],[17,29,31,37,113,409],[149],[],[17,23,29,37],[137],[17,29,37,83,113,149],[17,29,37],[],[17,29,37,113,6551],[],[17,29,37,43,113,283],[17,19,29,37,113],[17,29,37,113],[131],[],[17,29,37,79,83],[11,17,29,37,113,1097],[17,29,37,41,113],[17,29],[17,29,37,113,173]] (xs:=[24781,26041,24181,25237,25657,25033,25873,24421,24841,25261,25693,25933,24481,25537,25561,24097,23893,25153,23917,26017]) rfl rfl (kcons (close 5 [17,29,37,113,12391] rfl) (kcons (close 5 [17,29,37,113,449] rfl) (kcons r1179 (kcons (close 5 [17,29,37,113,12619] rfl) (kcons (close 5 [17,29,37,113,12829] rfl) (kcons (close 5 [17,29,37,113,12517] rfl) (kcons (close 5 [17,29,37,113,761] rfl) (kcons (close 5 [17,29,37,113,12211] rfl) (kcons (close 5 [17,29,37,113,12421] rfl) (kcons (close 5 [17,29,37,113,743] rfl) (kcons (close 5 [17,29,37,113,443] rfl) (kcons (close 5 [17,29,37,113,12967] rfl) (kcons (close 5 [17,29,37,113,12241] rfl) (kcons r1188 (kcons (close 5 [17,29,37,113,12781] rfl) (kcons r1178 (kcons r1176 (kcons (close 5 [17,29,37,113,12577] rfl) (kcons r1177 (kcons (close 5 [17,29,37,113,13009] rfl) noKids))))))))))))))))))))
theorem band_r2408_26243 : Band 942000783360 35044672 35040961 26243 27748 := windowBand [] .wheel [[17,29,37,113,6563],[149],[],[17,29,37,113,521],[151],[17,29,37,47,113,293],[],[17,29,37,113],[],[],[],[17,29,37,41,113],[],[],[],[17,29,37,113,6737],[11,17,29,37],[],[121],[17,19,29,37,113],[17,29,37,113,6803],[11,17,29],[127],[17,29,37,113,6857],[],[17,29,31,37],[17,29,37,53,113,257],[139],[17,29,37,113],[139],[],[],[17,29,37,113,6761],[],[17,29,37,101,113,137],[],[17,29,37,113],[17,29,37,67,101],[17,23,29,37,113,593],[17,29],[11,17,29,37,113,1259],[17,23,29],[],[17,19,29,37,113]] (xs:=[26881,26497,27337,26293,26713,27361,26317,26737,26953,26821,27457,26833,27253,26437,27073]) rfl rfl (kcons (close 5 [17,29,37,113,13441] rfl) (kcons (close 5 [17,29,37,113,13249] rfl) (kcons (close 5 [17,29,37,113,13669] rfl) (kcons (close 5 [17,29,37,113,13147] rfl) (kcons (close 5 [17,19,29,37,113] rfl) (kcons (close 5 [17,29,37,113,13681] rfl) (kcons (close 5 [17,29,37,113,13159] rfl) (kcons (close 5 [17,29,37,113,461] rfl) (kcons (close 5 [17,29,37,113,13477] rfl) (kcons (close 5 [17,29,37,113,13411] rfl) (kcons (close 5 [17,29,37,113,13729] rfl) (kcons (close 5 [17,29,37,113,13417] rfl) (kcons (close 5 [17,29,37,113,13627] rfl) (kcons (close 5 [17,29,37,113,13219] rfl) (kcons (close 5 [17,29,37,113,13537] rfl) noKids)))))))))))))))
theorem r2408 : Row 942000783360 579 35044672 35040961 := splitChecked 27748 6 9443 [17,29,37,113] rfl rfl rfl (join (join (join band_r2408_9443 band_r2408_11843) (join band_r2408_14243 band_r2408_16643)) (join (join band_r2408_19043 band_r2408_21443) (join band_r2408_23843 band_r2408_26243)))
theorem band_r2409_4819 : Band 1000773795840 37231168 37223443 4819 7219 := windowBand [] .wheel [[29,37],[],[17,29,37,113,173,307],[29,37,113,307,1523],[23,29,37,113,137,307],[11,17,29,37,113,307],[19,29,37,113,139,307],[289],[],[],[],[],[],[29,37,113,307,1637],[29,37,67,113],[],[67],[29,37,113,307,1481],[],[29,37,61,113],[],[19,29,37,89,113],[],[11,29,37,113,251,307],[29,37,113,307],[],[29,31,37,53,113],[],[19,23,29],[29,37,113,307,1277],[29,37,113,307],[19,29,37,113,151,307],[29,37],[11,23,29,37,113,307],[],[17,29,37,53],[29,37,113,307],[],[11,29,37,113,307],[29,37,113],[],[23,29,37,67,113],[],[29,37,43,79,113,307],[],[],[29,37,107,113,307],[29,37,113,307],[29,37,113,307],[],[29,37],[29,37,113,307,1553],[11,29,37,113,307,311],[],[17,19,29],[29,37,113,307],[],[29,37,113,307,1607],[],[],[29,37,41,71,113,307],[],[29,37,113,307,1613],[],[29,37,113,307],[29,37,43,113,307],[],[29,31,37,47,113],[],[11,29,37,71],[11,29,37,113,227,307],[],[19,29,37,113],[29,37,113,307,1511],[29,37,47,71,113,307],[29,37,113,307,1721],[29,37,113,307,1307],[],[29,37,113],[],[29,37,41,113,307],[],[11,29,37,113,157],[29,37],[],[29,37,113,307,1361],[11,29,37,113,257,307],[],[29,37,113]] (xs:=[5041,5701,6121,6961,5077,6337,7177,6133,6553,5101,6361,6781,6997,5113,5953,6373,7213,4933,5581,4957,6217,6637,7057,6241,6661,5197,6037,5413,5437,5857,6277,5233,6073]) rfl rfl (kcons (splitChecked 94250 5 109227 [29,37,113,307,2521] rfl rfl rfl (emptyBand rfl)) (kcons r1222 (kcons r1227 (kcons r1239 (kcons (splitChecked 94250 5 94683 [29,37,113,307,2539] rfl rfl rfl (emptyBand rfl)) (kcons r1232 (kcons r1242 (kcons r1228 (kcons r1235 (kcons r1215 (kcons r1233 (kcons r1238 (kcons r1240 (kcons r1216 (kcons r1224 (kcons r1234 (kcons r1243 (kcons (splitChecked 94250 5 207765 [29,37,113,307,2467] rfl rfl rfl (emptyBand rfl)) (kcons r1221 (kcons r1212 (kcons r1229 (kcons r1236 (kcons r1241 (kcons r1230 (kcons r1237 (kcons r1217 (kcons r1225 (kcons r1219 (kcons r1220 (kcons (splitChecked 24390 5 27183 [29,37,101,113,307] rfl rfl rfl (emptyBand rfl)) (kcons r1231 (kcons (splitChecked 50654 5 60857 [29,37,113,307,2617] rfl rfl rfl (emptyBand rfl)) (kcons r1226 noKids)))))))))))))))))))))))))))))))))
theorem band_r2409_7219 : Band 1000773795840 37231168 37223443 7219 9619 := windowBand [] .wheel [[29,37,113,307],[19,29,37,113,199,307],[11,29,37,113,307,401],[],[29,37,113,307],[29,37,113,307,2003],[],[17,29,31],[],[83],[19,29,37,113,211,307],[23,29,37,47],[29,37,113,307,2267],[],[],[29,37,113,307,1901],[23,29,37,113,179,307],[29,37,113,307,2111],[29,37],[11,29,37,113,211],[17,29,37,109,113],[],[],[83],[29,37,113,307,2273],[29,37,41,113],[],[],[],[11,29,37,101],[],[29,37,113,307],[],[29,37,113],[89],[29,37,113,307,1811],[29,31,37,113,127,307],[],[],[23,29,37,97,113],[],[23,29,37,113,167,307],[],[29,37,113,307],[],[29,37,59,113,307],[17,29,37,113,263,307],[],[29,31,37,113],[],[29,37,41],[17,29,37,113,257,307],[19,29,37,113,241,307],[17,29,37,113,233,307],[],[29,37,113,307,2243],[],[29,37,113],[],[29,37,41,89,113,307],[29,37,113,307,1877],[17,29,37,113,227,307],[29,37,113,307],[29,37,113,307,2297],[],[29,37,113,307,1931],[],[],[29,37,113,307,2141],[29,37,113,307,2351],[11,19,23,29,37,113],[],[29,37,113,307],[29,37,59,71,113,307],[29,37,113],[19,29,37,113,193,307],[],[11,29,37,113,181],[29,31,37,71,113],[],[29,37,53,89,113,307]] (xs:=[9241,8221,8641,9277,7393,7621,8461,7417,8467,8677,8053,8893,8293,8713,9133,8101,8521,7477,8317,8761,9181,9601,9397,7933,8353,7537,7753,9013]) rfl rfl (kcons r1268 (kcons r1253 (kcons r1260 (kcons r1269 (kcons (splitChecked 12770 5 13841 [29,37,113,307,3697] rfl rfl rfl (emptyBand rfl)) (kcons (splitChecked 12770 5 13107 [29,37,103,113,307] rfl rfl rfl (emptyBand rfl)) (kcons r1257 (kcons (splitChecked 12770 5 13757 [29,37,113,307,3709] rfl rfl rfl (emptyBand rfl)) (kcons r1258 (kcons r1261 (kcons r1251 (kcons r1264 (kcons r1254 (kcons r1262 (kcons r1266 (kcons r1252 (kcons r1259 (kcons (splitChecked 12770 5 13555 [29,37,113,307,3739] rfl rfl rfl (emptyBand rfl)) (kcons r1255 (kcons r1263 (kcons r1267 (kcons r1271 (kcons r1270 (kcons r1250 (kcons r1256 (kcons (splitChecked 12770 5 13363 [29,37,113,307,3769] rfl rfl rfl (emptyBand rfl)) (kcons r1249 (kcons r1265 noKids))))))))))))))))))))))))))))
theorem band_r2409_9619 : Band 1000773795840 37231168 37223443 9619 12019 := windowBand [] .wheel [[],[29,37,113],[29,37,59,89,113,307],[29,37,103,113],[11,23,29,37,113],[19,29],[29,37,41,113,307],[],[],[29,37,113,307,2633],[],[],[29,37,113,307,2477],[],[29,37,113,307,2897],[19,29,37,79],[],[19,29,37,113,283,307],[],[29,37,113,307],[11,17,29,31,37,113],[],[29,37,113,191,307],[11,29,37,113,307,461],[29,37,113,307,2693],[23,29,37,113,257,307],[],[29,37,113,307],[29,37,41,67,113],[11,29,37,113,307,509],[],[29,37,113,307,2957],[29,31,37,113,157,307],[97],[23,29,37,113,239,307],[101],[29,37,61,97,113,307],[],[29,37,113,307,2861],[29,37,113,307],[],[97],[],[29,37,113],[29,37,97,113,307],[],[29,37,113,307,2447],[29,37,113,307,2657],[],[29,37,113,307],[],[29,37,47,61,113],[],[29,37,113],[11,29,37,113,223],[29,37,113,307,2663],[],[],[],[11,19,29,37,113],[17,29,37,83],[],[29,37,113,197,307],[],[29,31,37,43],[17,29,37,113,163],[29,37,113],[11,29,37,113,271],[89],[17,29,37,113,151],[],[11,29,37,113],[29,37,113,307,2411],[11,29,37,113,307,467],[29,37,47,113],[],[29,37],[29,37,43,113,139,307]] (xs:=[9661,9901,10321,11161,9697,10957,10333,11173,9721,10357,11617,9973,9781,10201,11881,10837,11257,11677,10861,11701,9817,11497,10453,11317,11113]) rfl rfl (kcons r1272 (kcons r1277 (kcons r1280 (kcons r1288 (kcons r1273 (kcons r1286 (kcons r1281 (kcons r1289 (kcons r1274 (kcons r1282 (kcons r1293 (kcons r1278 (kcons r1275 (kcons r1279 (kcons r1296 (kcons r1284 (kcons r1290 (kcons r1294 (kcons r1285 (kcons r1295 (kcons r1276 (kcons r1292 (kcons r1283 (kcons r1291 (kcons r1287 noKids)))))))))))))))))))))))))
theorem band_r2409_12019 : Band 1000773795840 37231168 37223443 12019 14419 := windowBand [] .wheel [[29,37,113,307],[],[11,29,37,47,113,307],[29,37,113,307],[],[29,37,43,71,113],[],[],[],[29,37,71,89,113,307],[29,31,37,107,113],[23,29,37,113,293,307],[29,37,59,113],[29,37,113,307,3527],[],[],[23,29,37,71],[29,37,41,113,167,307],[11,29,37],[29,37,113,307,3581],[],[11,29,37,113,283],[29,37,113,307,3323],[29,37,113],[],[29,37,71,101,113,307],[],[],[29,37,61,109,113,307],[17,29,37,113,211],[29,37,113,307,3011],[11,29,37,113,307,557],[],[],[29,37,47,113,307],[],[],[29,37],[29,37,113,307,3491],[19,29,37,113,307,373],[107],[],[17,23],[],[19,29,37,113,307,379],[23,29,37,113,263,307],[11,29,37,113,307,569],[19,29,37,113,173],[29,31,37,113,229,307],[29,37,113,307],[],[29,37,89,113,307],[],[29,37,113,307],[29,31,37,113,307],[],[29,37,113,307,3137],[],[29,37,113,307],[11,29,37,113,307,599],[],[29,37,113],[29,37,113,307],[],[29,37,113,307,3191],[],[],[19,29,37,113,307,331],[],[29,37,113,307,3407],[29,37,113,307,3041],[23,29,37,113,269,307],[11,29,37,113],[29,37,113,307,3251],[17,29,37,113,307,401]] (xs:=[12601,14281,12421,12841,13681,12433,12853,12241,13921,12037,12457,13093,13513,13933,12073,12301,12721,12541,13381,14221,12757,13597,12553,12973,12157,13417]) rfl rfl (kcons r1307 (kcons (close 5 [29,37,113,193,307] rfl) (kcons r1302 (kcons (close 5 [29,37,113,307,6421] rfl) (kcons (close 5 [29,37,113,307,6841] rfl) (kcons r1303 (kcons (close 5 [29,37,113,307,6427] rfl) (kcons r1300 (kcons (close 5 [29,37,113,307,6961] rfl) (kcons r1297 (kcons r1304 (kcons (close 5 [29,37,113,307,6547] rfl) (kcons (close 5 [29,37,113,233,307] rfl) (kcons (close 5 [29,37,113,307,6967] rfl) (kcons r1298 (kcons r1301 (kcons r1308 (kcons r1305 (kcons (close 5 [29,37,113,307,6691] rfl) (kcons (close 5 [29,37,113,307,547] rfl) (kcons r1309 (kcons (close 5 [29,37,113,307,523] rfl) (kcons r1306 (kcons (close 5 [29,37,113,307,499] rfl) (kcons r1299 (kcons (close 5 [29,37,113,307,6709] rfl) noKids))))))))))))))))))))))))))
theorem band_r2409_14419 : Band 1000773795840 37231168 37223443 14419 14764 := windowBand [] .wheel [[29,37,113,127,307],[],[17,29,37,107],[],[11,29,37,113,307],[],[11,29],[],[],[17,29,37,113,307,431],[29,37,113,307,3671]] (xs:=[14737,14557,14593,14641,14437]) rfl rfl (kcons (close 5 [29,37,113,307,7369] rfl) (kcons (close 5 [29,37,113,251,307] rfl) (kcons (close 5 [29,37,113,307,7297] rfl) (kcons (close 5 [29,37,113,307,7321] rfl) (kcons (close 5 [29,37,113,307,7219] rfl) noKids)))))
theorem r2409 : Row 1000773795840 615 37231168 37223443 := splitChecked 14764 6 4819 [29,37,113,307] rfl rfl rfl (join (join band_r2409_4819 band_r2409_7219) (join band_r2409_9619 (join band_r2409_12019 band_r2409_14419)))
theorem r2410 : Row 1030160302080 633 9581104 9578671 := branch 6242 4 3937 [29,37,79,113] .powers [[29,37,113,3121]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem band_r2411_3071 : Band 1079137812480 40146496 40133419 3071 5471 := windowBand [] .wheel [[],[19,29,37,47,113],[11,29,37,113,191,331],[],[29,37],[],[],[],[23,29,37,113],[],[29,37,113,331,1163],[11,17,29,37,113,331],[19,29,37,113,139,331],[29,37,113,331,797],[43],[11,29,37,41],[19,29,37,53,113],[29,37],[17,29,37,113,137,331],[],[],[29,37,113],[29,37,113,331,1061],[11,29,37,53],[67],[29,37,113],[29,37,113,331,1013],[],[],[],[17,29,37,107,113,331],[29,37,113,331],[],[29,37,113,331,1277],[17,29,37,101,113,331],[29,37,113,331,911],[29,37,41,47,113,331],[],[19,29,37,59,113],[29,37,113,331],[],[11,29,37,113,331],[],[29,37,113,331],[11,29,37,113,167,331],[23,29,37,89,113,331],[],[29,37,113,331,1181],[],[29,37,113,331],[],[29,37,71,113,331],[29,37,113],[29,37,113,331],[],[29,37,113,331,977],[29,37,113,331],[],[17,19,29],[],[29,37,113,331],[],[29,37,113,331,983],[],[29,37,113,331,827],[],[29,37,113],[],[29,37,113,331],[29,37,43,113,331],[],[],[],[17,29,37,113],[29,31,37,67,113,331],[29,37,113,331,1091],[23,29,37],[11,29,37,113,227,331],[],[53],[47],[29,37,113,331,887],[],[11,19,29,37,113,331],[11],[29,37,113,331,1307],[],[11,19,29],[11],[53],[29,37,113,331,1151],[],[29,37],[],[29,37,113,331,1361]] (xs:=[3361,4621,5041,3181,4021,4441,5077,3613,4261,5101,3217,4057,4273,5113,3253,4513,4933,3481,3697,4957,3301,3721,4561,3517,4357,5197,3313,3733,5413,4177,5437,4813,5233]) rfl rfl (kcons r1333 (kcons r1349 (kcons r1353 (kcons r1328 (kcons (splitChecked 12770 5 12967 [29,37,113,331,2011] rfl rfl rfl (emptyBand rfl)) (kcons r1346 (kcons r1354 (kcons r1336 (kcons r1343 (kcons r1355 (kcons (splitChecked 50654 5 66735 [29,37,113,331,1609] rfl rfl rfl (emptyBand rfl)) (kcons r1341 (kcons r1344 (kcons r1356 (kcons (splitChecked 50654 5 54279 [29,37,113,331,1627] rfl rfl rfl (emptyBand rfl)) (kcons r1347 (kcons r1351 (kcons (splitChecked 24390 5 25939 [29,37,113,331,1741] rfl rfl rfl (emptyBand rfl)) (kcons r1337 (kcons r1352 (kcons r1331 (kcons r1338 (kcons r1348 (kcons r1335 (kcons r1345 (kcons r1357 (kcons r1332 (kcons r1339 (kcons r1359 (kcons r1342 (kcons r1360 (kcons r1350 (kcons r1358 noKids)))))))))))))))))))))))))))))))))
theorem band_r2411_5471 : Band 1079137812480 40146496 40133419 5471 7871 := windowBand [] .wheel [[17,29,37,113,173,331],[29,37,113,331,1523],[23,29,37,113,137,331],[29,37,113,331],[19,29,37,113,199,331],[289],[],[],[],[29,37,113,331],[],[29,37,113,331,1637],[29,37,67,113],[],[83],[29,37,113,331,1481],[],[29,37,61,113],[],[19,29,37,89,113],[],[29,37,113,331,1901],[11,29,37,113,251,331],[29,37,113,331],[],[29,31,37,53,113],[],[19,23,29],[17,29,37,109,113],[],[29,37,113,331],[19,29,37,113,151,331],[29,37],[11,23,29,37,113,331],[],[17,29,37,53],[],[29,37,113],[],[23,29,37,67,113],[],[29,37,43,79,113,331],[],[29,37,107,113,331],[29,37,113,331],[29,37,113,331,1811],[],[29,37],[29,37,113,331,1553],[11,29,37,113,311,331],[23,29,37,113,167,331],[29,37,113,331],[],[29,37,113,331,1607],[],[],[],[29,31,37,113],[29,37,41,71,113,331],[],[29,37,113,331,1613],[],[29,37,113,331],[29,31,37,47,113],[],[11,29,37,71],[29,37,41,89,113,331],[29,37,113,331,1877],[17,29,37,113,227,331],[19,29,37,113],[29,37,113,331,1511],[29,37,47,71,113,331],[29,37,113,331,1721],[29,37,113,331,1931],[29,37,113],[],[29,37,41,113,331],[],[11,29,37,113,157],[],[11,29,37,113,257,331],[],[29,37,113],[19,29,37,113,193,331],[]] (xs:=[5701,6121,6961,6337,7177,6133,6553,7393,6361,6781,7621,6997,7417,5953,6373,7213,5581,6217,6637,7057,7477,6241,6661,6037,5857,6277,7537,6073,7753]) rfl rfl (kcons (close 5 [29,37,113,331,2851] rfl) (kcons (close 5 [29,37,113,331,3061] rfl) (kcons (close 5 [29,37,59,113,331] rfl) (kcons (close 5 [29,37,113,331,3169] rfl) (kcons r1382 (kcons (close 5 [29,37,113,331,3067] rfl) (kcons r1375 (kcons (close 5 [29,37,113,331,3697] rfl) (kcons (close 5 [29,37,113,331,3181] rfl) (kcons (close 5 [29,37,113,331,3391] rfl) (kcons r1388 (kcons (close 5 [29,37,113,331,3499] rfl) (kcons (close 5 [29,37,113,331,3709] rfl) (kcons r1364 (kcons (close 5 [29,37,113,331,3187] rfl) (kcons (close 5 [29,37,113,331,3607] rfl) (kcons r1361 (kcons (close 5 [29,37,113,331,3109] rfl) (kcons (close 5 [29,37,113,331,3319] rfl) (kcons (close 5 [29,37,113,331,3529] rfl) (kcons (close 5 [29,37,113,331,3739] rfl) (kcons (close 5 [29,37,113,331,3121] rfl) (kcons (close 5 [29,37,113,331,3331] rfl) (kcons (close 5 [29,37,113,331,3019] rfl) (kcons r1363 (kcons (close 5 [29,37,43,113,331] rfl) (kcons (close 5 [29,37,113,331,3769] rfl) (kcons (close 5 [29,37,113,331,3037] rfl) (kcons (close 5 [29,37,113,331,3877] rfl) noKids)))))))))))))))))))))))))))))
theorem band_r2411_7871 : Band 1079137812480 40146496 40133419 7871 10271 := windowBand [] .wheel [[11,29,37,113,331,401],[],[],[29,37,113],[29,37,113,331,2003],[],[17,29,31],[],[],[19,29,37,113,211,331],[23,29,37,47],[29,37,113,331,2267],[],[],[29,37,113,331,2477],[23,29,37,113,179,331],[29,37,113,331,2111],[29,37],[11,29,37,113,211],[],[83],[29,37,113,331,2273],[29,37,41,113],[],[29,37,113,191,331],[11,29,37,113,331,461],[],[],[11,29,37,101],[],[29,37,113,331],[],[29,37,113],[89],[29,31,37,113,157,331],[29,31,37,113,127,331],[],[],[23,29,37,97,113],[],[],[],[29,37,113,331],[],[29,37,59,113,331],[17,29,37,113,263,331],[],[97],[],[],[29,37,41],[17,29,37,113,257,331],[19,29,37,113,241,331],[29,37,113,331,2447],[17,29,37,113,233,331],[],[29,37,113,331,2243],[],[29,37,113],[],[11,29,37,113,223],[29,37,113,331],[29,37,113,331,2297],[],[],[],[],[29,37,113,331,2141],[29,37,113,331,2351],[11,19,23,29,37,113],[29,37,113,197,331],[29,37,113,331],[29,37,59,71,113,331],[29,37,113],[89],[17,29,37,113,151],[11,29,37,113,181],[29,31,37,71,113],[],[29,37,53,89,113,331],[29,37,113,331,2411]] (xs:=[9241,9661,8221,8641,9901,9277,9697,8461,9721,8467,8677,8053,8893,8293,8713,9133,9973,8101,8521,9781,10201,8317,8761,9181,9601,9397,9817,7933,8353,9013]) rfl rfl (kcons (close 5 [29,37,113,331,4621] rfl) (kcons (close 5 [29,37,113,331,4831] rfl) (kcons (close 5 [29,37,113,331,4111] rfl) (kcons (close 5 [29,37,113,149,331] rfl) (kcons (close 5 [29,37,113,331,4951] rfl) (kcons (close 5 [29,37,113,331,4639] rfl) (kcons (close 5 [29,37,113,331,373] rfl) (kcons (close 5 [29,37,113,331,4231] rfl) (kcons (close 5 [29,37,113,331,4861] rfl) (kcons (close 4 [29,37,113,331] rfl) (kcons (close 5 [29,37,113,331,4339] rfl) (kcons (close 5 [29,37,113,331,4027] rfl) (kcons (close 5 [29,37,113,331,4447] rfl) (kcons r1394 (kcons (close 5 [29,37,113,331,4357] rfl) (kcons (close 5 [29,37,113,331,4567] rfl) (kcons (close 5 [29,37,113,331,4987] rfl) (kcons (close 5 [29,37,113,331,4051] rfl) (kcons (close 5 [29,37,113,331,4261] rfl) (kcons (close 5 [29,37,67,113,331] rfl) (kcons (close 5 [29,37,113,331,5101] rfl) (kcons (close 5 [29,37,113,331,4159] rfl) (kcons (close 5 [29,37,113,331,337] rfl) (kcons (close 5 [29,37,113,331,4591] rfl) (kcons (close 5 [29,37,113,331,4801] rfl) (kcons (close 5 [29,37,113,127,331] rfl) (kcons (close 5 [29,37,113,331,4909] rfl) (kcons (close 5 [29,37,113,331,3967] rfl) (kcons (close 5 [29,37,113,331,4177] rfl) (kcons (close 5 [29,37,113,331,4507] rfl) noKids))))))))))))))))))))))))))))))
theorem band_r2411_10271 : Band 1079137812480 40146496 40133419 10271 11261 := windowBand [] .wheel [[29,37,59,89,113,331],[29,37,103,113],[11,23,29,37,113],[],[29,37,113,331,2633],[],[],[],[19,29,37,113,283,331],[],[29,37,113,331,2693],[],[29,37,113,331],[29,37,41,67,113],[11,29,37,113,331,509],[97],[23,29,37,113,239,331],[29,37,113],[29,37,97,113,331],[29,37,113,331,2657],[],[29,37,113,331],[],[29,37,113,331,2663],[],[11,19,29,37,113],[],[29,31,37,43],[17,29,37,113,163],[11,29,37,113,331,467],[29,37,47,113],[]] (xs:=[10321,11161,10957,10333,11173,10357,10837,11257,10861,10453,11113]) rfl rfl (kcons (close 5 [29,37,113,331,397] rfl) (kcons (close 5 [29,37,113,331,5581] rfl) (kcons (close 5 [29,37,113,331,5479] rfl) (kcons (close 5 [29,37,113,331,5167] rfl) (kcons (close 5 [29,37,113,151,331] rfl) (kcons (close 5 [29,37,113,331,5179] rfl) (kcons (close 5 [29,37,113,331,5419] rfl) (kcons (close 5 [29,37,113,331,433] rfl) (kcons (close 5 [29,37,113,331,5431] rfl) (kcons (close 5 [29,37,113,331,5227] rfl) (kcons (close 5 [29,37,113,331,5557] rfl) noKids)))))))))))
theorem r2411 : Row 1079137812480 663 40146496 40133419 := splitChecked 11261 6 3071 [29,37,113,331] rfl rfl rfl (join (join band_r2411_3071 band_r2411_5471) (join band_r2411_7871 band_r2411_10271))
theorem band_r2412_2835 : Band 1098728816640 40875328 40860913 2835 5235 := windowBand [] .wheel [[],[19,29,37,47,113],[11,29,37,113,191,337],[],[29,37],[],[29,37,113,337,743],[],[],[23,29,37,113],[],[29,37,113,337,1163],[11,17,29,37,113,337],[29,37,113,337,797],[43],[11,29,37,41],[19,29,37,53,113],[29,37],[17,29,37,113,137,337],[],[],[29,37,113],[29,37,113,337,1061],[11,29,37,53],[19,29,37,79,113,337],[29,37,113],[29,37,113,337,1013],[],[],[],[17,29,37,107,113,337],[29,37,113,337],[],[29,37,113,337,1277],[17,29,37,101,113,337],[29,37,113,337,911],[29,37,41,47,113,337],[],[19,29,37,59,113],[29,37,113,337],[],[],[29,37,113,337],[11,29,37,113,167,337],[23,29,37,89,113,337],[],[29,37,113,337,1181],[],[23,29,31,37,113],[],[29,37,113,337],[],[29,37,71,113,337],[29,37,113],[29,37,113,337],[],[29,37,59,113,337],[],[29,37,113,337,977],[29,37,113,337],[],[17,19,29],[43],[],[29,37,113,337],[],[29,37,113,337,983],[],[19,29,37,113],[29,37,113,337,827],[],[29,37,113],[],[29,37,113,337],[29,37,43,113,337],[],[],[],[17,29,37,113],[29,31,37,67,113,337],[29,37,113,337,1091],[23,29,37],[11,29,37,113,227,337],[],[53],[47],[29,37,113,337,887],[],[11,19,29,37,113,337],[11],[29,37,113,337,1307],[37],[11,19,29],[11],[53],[29,37,113,337,1151],[],[29,37],[]] (xs:=[3361,4621,5041,3181,4021,4441,5077,3613,4261,5101,3217,4057,4273,5113,3253,4513,4933,3061,3481,2857,3697,4957,3301,3721,4561,3517,4357,5197,3313,3733,2917,4177,4813,5233]) rfl rfl (kcons r1439 (kcons r1455 (kcons (close 5 [29,37,113,337,2521] rfl) (kcons r1434 (kcons r1446 (kcons r1452 (kcons (close 5 [29,37,113,337,2539] rfl) (kcons r1442 (kcons r1449 (kcons (close 5 [29,37,113,337,2551] rfl) (kcons r1435 (kcons r1447 (kcons r1450 (kcons (close 5 [29,37,113,337,2557] rfl) (kcons r1436 (kcons r1453 (kcons (close 5 [29,37,113,337,2467] rfl) (kcons r1433 (kcons r1440 (kcons r1431 (kcons r1443 (kcons r1458 (kcons r1437 (kcons r1444 (kcons r1454 (kcons r1441 (kcons r1451 (kcons r1463 (kcons r1438 (kcons r1445 (kcons r1432 (kcons r1448 (kcons r1456 (kcons (close 5 [29,37,113,337,2617] rfl) noKids))))))))))))))))))))))))))))))))))
theorem band_r2412_5235 : Band 1098728816640 40875328 40860913 5235 7635 := windowBand [] .wheel [[17,29,37,113,173,337],[29,37,113,337,1523],[23,29,37,113,137,337],[29,37,113,337],[19,29,37,113,199,337],[19,29,37,113,139,337],[289],[],[],[],[29,37,113,337],[],[29,37,113,337,1637],[29,37,67,113],[],[83],[67],[29,37,113,337,1481],[],[29,37,61,113],[],[19,29,37,89,113],[],[29,37,113,337,1901],[11,29,37,113,251,337],[29,37,113,337],[],[29,31,37,53,113],[],[19,23,29],[17,29,37,109,113],[],[29,37,113,337],[19,29,37,113,151,337],[29,37],[11,23,29,37,113,337],[],[17,29,37,53],[],[11,29,37,113,337],[29,37,113],[],[23,29,37,67,113],[],[29,37,43,79,113,337],[],[29,37,107,113,337],[29,37,113,337],[29,37,113,337,1811],[],[29,37],[29,37,113,337,1553],[11,29,37,113,311,337],[29,37,113,337],[],[29,37,113,337,1607],[],[],[],[29,37,41,71,113,337],[],[29,37,113,337,1613],[],[29,37,113,337],[29,31,37,47,113],[],[11,29,37,71],[29,37,41,89,113,337],[29,37,113,337,1877],[],[19,29,37,113],[29,37,113,337,1511],[29,37,47,71,113,337],[29,37,113,337,1721],[],[29,37,113],[],[29,37,41,113,337],[],[11,29,37,113,157],[],[29,37,113,337,1361],[11,29,37,113,257,337],[],[29,37,113],[19,29,37,113,193,337]] (xs:=[5701,6121,6961,6337,7177,6133,6553,7393,6361,6781,7621,6997,7417,5953,6373,7213,5581,6217,6637,7057,7477,6241,6661,6037,5413,5437,5857,6277,7537,6073]) rfl rfl (kcons (close 5 [29,37,113,337,2851] rfl) (kcons (close 5 [29,37,113,337,3061] rfl) (kcons (close 5 [29,37,59,113,337] rfl) (kcons (close 5 [29,37,113,337,3169] rfl) (kcons r1488 (kcons (close 5 [29,37,113,337,3067] rfl) (kcons r1481 (kcons (close 5 [29,37,113,337,3697] rfl) (kcons (close 5 [29,37,113,337,3181] rfl) (kcons (close 5 [29,37,113,337,3391] rfl) (kcons r1494 (kcons (close 5 [29,37,113,337,3499] rfl) (kcons (close 5 [29,37,113,337,3709] rfl) (kcons (close 5 [29,37,113,229,337] rfl) (kcons (close 5 [29,37,113,337,3187] rfl) (kcons (close 5 [29,37,113,337,3607] rfl) (kcons (close 5 [29,37,113,337,2791] rfl) (kcons (close 5 [29,37,113,337,3109] rfl) (kcons (close 5 [29,37,113,337,3319] rfl) (kcons (close 5 [29,37,113,337,3529] rfl) (kcons (close 5 [29,37,113,337,3739] rfl) (kcons (close 5 [29,37,113,337,3121] rfl) (kcons (close 5 [29,37,113,337,3331] rfl) (kcons (close 5 [29,37,113,337,3019] rfl) (kcons (close 5 [29,37,113,337,2707] rfl) (kcons (close 5 [29,37,113,337,2719] rfl) (kcons r1469 (kcons (close 5 [29,37,43,113,337] rfl) (kcons (close 5 [29,37,113,337,3769] rfl) (kcons (close 5 [29,37,113,337,3037] rfl) noKids))))))))))))))))))))))))))))))
theorem band_r2412_7635 : Band 1098728816640 40875328 40860913 7635 9763 := windowBand [] .wheel [[11,29,37,113,337,401],[],[],[29,37,113,337,2003],[],[17,29,31],[],[19,29,37,113,211,337],[23,29,37,47],[29,37,113,337,2267],[],[],[23,29,37,113,179,337],[29,37,113,337,2111],[29,37],[11,29,37,113,211],[],[83],[29,37,113,337,2273],[29,37,41,113],[],[],[],[11,29,37,101],[],[29,37,113,337],[],[29,37,113],[89],[29,31,37,113,157,337],[29,31,37,113,127,337],[],[],[23,29,37,97,113],[],[23,29,37,113,167,337],[],[29,37,113,337],[],[29,37,59,113,337],[17,29,37,113,263,337],[29,31,37,113],[],[29,37,41],[17,29,37,113,257,337],[19,29,37,113,241,337],[17,29,37,113,233,337],[],[29,37,113,337,2243],[],[29,37,113],[],[17,29,37,113,227,337],[29,37,113,337],[29,37,113,337,2297],[],[29,37,113,337,1931],[],[],[29,37,113,337,2141],[29,37,113,337,2351],[11,19,23,29,37,113],[29,37,113,337],[29,37,59,71,113,337],[29,37,113],[],[11,29,37,113,181],[29,31,37,71,113],[],[29,37,53,89,113,337],[29,37,113,337,2411]] (xs:=[9241,9661,8221,8641,9277,9697,8461,9721,8467,8677,8053,8893,8293,8713,9133,8101,8521,8317,8761,9181,9601,9397,7933,8353,7753,9013]) rfl rfl (kcons (close 5 [29,37,113,337,4621] rfl) (kcons (close 5 [29,37,113,337,4831] rfl) (kcons (close 5 [29,37,113,337,4111] rfl) (kcons (close 5 [29,37,113,149,337] rfl) (kcons (close 5 [29,37,113,337,4639] rfl) (kcons (close 5 [29,37,113,337,373] rfl) (kcons (close 5 [29,37,113,337,4231] rfl) (kcons (close 5 [29,37,113,337,4861] rfl) (kcons (close 4 [29,37,113,337] rfl) (kcons (close 5 [29,37,113,337,4339] rfl) (kcons (close 5 [29,37,113,337,4027] rfl) (kcons (close 5 [29,37,113,337,4447] rfl) (kcons (close 5 [11,29,37,113,337] rfl) (kcons (close 5 [29,37,113,337,4357] rfl) (kcons (close 5 [29,37,113,337,4567] rfl) (kcons (close 5 [29,37,113,337,4051] rfl) (kcons (close 5 [29,37,113,337,4261] rfl) (kcons (close 5 [29,37,113,337,4159] rfl) (kcons r1509 (kcons (close 5 [29,37,113,337,4591] rfl) (kcons (close 5 [29,37,113,337,4801] rfl) (kcons (close 5 [29,37,113,127,337] rfl) (kcons (close 5 [29,37,113,337,3967] rfl) (kcons (close 5 [29,37,113,337,4177] rfl) (kcons (close 5 [29,37,113,337,3877] rfl) (kcons (close 5 [29,37,113,337,4507] rfl) noKids))))))))))))))))))))))))))
theorem r2412 : Row 1098728816640 675 40875328 40860913 := splitChecked 9763 6 2835 [29,37,113,337] rfl rfl rfl (join band_r2412_2835 (join band_r2412_5235 band_r2412_7635))
theorem r2413 : Row 1128115322880 693 20984288 20976077 := branch 4568 5 2555 [29,37,113,173] (.smooth [2,13,73,691]) [[29,37,113],[29,37]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem band_r2414_2109 : Band 1196683837440 44519488 44498383 2109 4509 := windowBand [] .wheel [[17,29,37,113],[],[29,37,113,367,683],[],[19,29,37,47,113],[11,29,37,113,191,367],[29,37,41,113,367],[],[11,29,37,113],[29,37,113,367,743],[],[],[23,29,37,113],[],[],[29,37,113,367,587],[],[29,37,113],[29,37,113,367,797],[43],[11,29,37,41],[19,29,37,53,113],[29,37],[29,37],[47],[],[29,37,113],[29,37,113,367,1061],[23,29,37,47,113,367],[29,37,113,367,593],[29,37,113,349],[19,29,37,79,113,367],[29,37,113],[29,37,113,367,1013],[],[],[],[],[17,29,37,107,113,367],[29,37,113,367],[],[41],[29,37,113],[],[29,37,113,367,701],[17,29,37,101,113,367],[29,37,113,367,911],[29,37,41,47,113,367],[],[19,29,37,59,113],[19,29,37,113,367],[],[],[29,37,113,367],[11,29,37,113,167,367],[23,29,37,89,113,367],[11,29,37,101,113,367],[23,29,31,37,113],[],[29,37,113,367],[],[29,37,71,113,367],[29,37,113],[23,29,37,53,113,367],[29,37,113,331],[],[29,37,59,113,367],[],[29,37,113,367,977],[29,37,113,367],[29,37,113,367,563],[29,37,113],[43],[],[29,37,113,367],[],[29,37,113,367,983],[37],[29,37,113,367,617],[],[19,29,37,113],[29,37,113,367,827],[],[29,37,113],[],[],[11,29,37,61,113],[],[],[17,29,37,113],[29,31,37,67,113,367],[29,37,113,367,1091],[11,29,37],[29,37,113,367,677],[],[53],[47],[29,37,113,367,887],[],[],[29,37,113,313],[23,29,37,59,113,367],[37],[11,19,29],[11],[53]] (xs:=[2521,3361,2341,3181,4021,4441,2137,2557,3613,4261,2377,2797,3217,4057,2593,4273,2833,3253,3061,3481,2857,3697,3301,3721,2677,3517,4357,2473,3313,3733,2917,4177,2293]) rfl rfl (kcons (splitChecked 12770 5 12889 [29,37,97,113,367] rfl rfl rfl (emptyBand rfl)) (kcons (close 5 [29,37,41,113,367] rfl) (kcons r1523 (kcons (close 5 [29,37,43,113,367] rfl) (kcons (close 5 [29,37,113,367,2011] rfl) (kcons (close 5 [29,37,113,367,2221] rfl) (kcons (splitChecked 134690 5 157775 [29,37,113,367,1069] rfl rfl rfl (emptyBand rfl)) (kcons r1527 (kcons r1543 (kcons (close 5 [29,37,113,367,2131] rfl) (kcons r1524 (kcons r1530 (kcons (close 5 [29,37,113,367,1609] rfl) (kcons (close 5 [29,37,113,367,2029] rfl) (kcons r1528 (kcons (close 5 [29,37,113,367,2137] rfl) (kcons r1531 (kcons (close 5 [29,37,113,367,1627] rfl) (kcons (close 5 [29,37,113,367,1531] rfl) (kcons (close 5 [29,37,113,367,1741] rfl) (kcons r1532 (kcons (close 5 [29,37,43,113,367] rfl) (kcons r1538 (kcons (close 5 [29,37,113,367,1861] rfl) (kcons r1529 (kcons (close 5 [29,37,113,367,1759] rfl) (kcons (close 5 [29,37,113,367,2179] rfl) (kcons (splitChecked 12770 5 14309 [29,37,113,367,1237] rfl rfl rfl (emptyBand rfl)) (kcons (close 5 [29,37,113,367,1657] rfl) (kcons (close 5 [29,37,113,367,1867] rfl) (kcons r1533 (kcons (close 5 [29,37,113,367,2089] rfl) (kcons r1522 noKids)))))))))))))))))))))))))))))))))
theorem band_r2414_4509 : Band 1196683837440 44519488 44498383 4509 6103 := windowBand [] .wheel [[],[29,37],[],[17,29,37,113,173,367],[29,37,113,367,1523],[29,37,113,367,1163],[11,17,29,37,113,367],[19,29,37,113,139,367],[289],[],[17,29,37,113,137,367],[],[11,29,37,53],[67],[29,37,113,367,1481],[],[11,29,37,113,251,367],[29,37,113,367,1277],[29,37,113,367],[19,29,37,113,151,367],[29,37,113,367],[],[11,29,37,113,367],[29,37,113],[],[],[29,37,113,367,1181],[],[29,37,107,113,367],[29,37,113,367],[],[29,37],[],[17,19,29],[29,37,113,367],[],[29,37,41,71,113,367],[29,37,113,367],[29,37,43,113,367],[],[29,31,37,47,113],[],[23,29,37],[11,29,37,113,227,367],[],[19,29,37,113],[29,37,113,367,1511],[11,19,29,37,113,367],[11],[29,37,113,367,1307],[],[29,37,113],[],[29,37,41,113,367],[29,37,113,367,1151],[],[29,37],[],[29,37,113,367,1361],[11,29,37,113,257,367],[]] (xs:=[4621,5041,5701,5077,5101,5113,5953,4513,4933,5581,4957,4561,5197,6037,5413,5437,5857,4813,5233,6073]) rfl rfl (kcons (close 5 [29,37,113,367,2311] rfl) (kcons (close 5 [29,37,113,367,2521] rfl) (kcons (close 5 [29,37,113,367,2851] rfl) (kcons (close 5 [29,37,113,367,2539] rfl) (kcons (close 5 [29,37,113,367,2551] rfl) (kcons (close 5 [29,37,113,367,2557] rfl) (kcons (close 5 [29,37,113,229,367] rfl) (kcons (close 5 [29,37,61,113,367] rfl) (kcons (close 5 [29,37,113,367,2467] rfl) (kcons (close 5 [29,37,113,367,2791] rfl) (kcons (close 5 [29,37,67,113,367] rfl) (kcons (close 5 [29,37,113,367,2281] rfl) (kcons (close 5 [23,29,37,113,367] rfl) (kcons (close 5 [29,37,113,367,3019] rfl) (kcons (close 5 [29,37,113,367,2707] rfl) (kcons (close 5 [29,37,113,367,2719] rfl) (kcons (close 5 [29,37,101,113,367] rfl) (kcons r1557 (kcons (close 5 [29,37,113,367,2617] rfl) (kcons (close 5 [29,37,113,367,3037] rfl) noKids))))))))))))))))))))
theorem r2414 : Row 1196683837440 735 44519488 44498383 := splitChecked 6103 6 2109 [29,37,113,367] rfl rfl rfl (join band_r2414_2109 band_r2414_4509)
theorem band_r2415_1933 : Band 1235865845760 45977152 45953371 1933 4333 := windowBand [] .wheel [[17,29,37,113],[],[29,37,113,379,683],[],[19,29,37,47,113],[11,29,37,113,191,379],[29,37,41,113,379],[],[11,29,37,113],[29,37,113,379,743],[],[],[23,29,37,113],[],[29,37,113,379,587],[],[29,37,113],[29,37,113,379,797],[43],[11,29,37,41],[19,29,37,53,113],[],[29,37],[47],[],[29,37,113],[29,37,113,379,1061],[29,37],[23,29,37,47,113,379],[29,37,113,379,593],[29,37,113,349],[19,29,37,79,113,379],[29,37,113],[29,37,113,379,1013],[],[],[],[],[17,29,37,107,113,379],[29,37,113,379],[],[41],[29,37,113],[],[29,37,113,379,701],[17,29,37,101,113,379],[29,37,113,379,911],[29,37,41,47,113,379],[],[],[19,29,37,113,379],[],[],[29,37,113,379],[11,29,37,113,167,379],[23,29,37,89,113,379],[29,37,113,379,503],[11,29,37,101,113,379],[23,29,31,37,113],[],[29,37,113,379],[],[29,37,71,113,379],[29,37,113],[],[23,29,37,53,113,379],[29,37,113,331],[],[29,37,59,113,379],[],[29,37,113,379,977],[29,37,113,379],[29,37,113,379,563],[29,37,113],[43],[],[29,37,113,379],[],[29,37,113,379,983],[37],[29,37,113,379,617],[],[19,29,37,113],[29,37,113,379,827],[],[29,37,113],[],[],[11,29,37,61,113],[],[],[17,29,37,113],[29,31,37,67,113,379],[31],[11,29,37],[29,37,113,379,677],[],[53],[47],[29,37,113,379,887],[],[29,37,113,379,521],[],[29,37,113,313],[23,29,37,59,113,379],[37],[11,19,29],[11],[53]] (xs:=[2521,3361,2341,3181,4021,2137,2557,1933,3613,4261,2377,2797,3217,4057,2593,4273,1993,2833,3253,3061,3481,2017,2857,3697,3301,3721,2677,3517,2053,2473,3313,3733,2917,4177,2293]) rfl rfl (kcons r1583 (kcons (close 5 [29,37,41,113,379] rfl) (kcons r1580 (kcons (close 5 [29,37,43,113,379] rfl) (kcons (close 5 [29,37,113,379,2011] rfl) (kcons r1578 (kcons r1584 (kcons (splitChecked 1874162 5 5807989 [29,37,113,379,967] rfl rfl rfl (emptyBand rfl)) (kcons (close 5 [29,37,113,139,379] rfl) (kcons (close 5 [29,37,113,379,2131] rfl) (kcons r1581 (kcons (close 5 [29,37,113,379,1399] rfl) (kcons (close 5 [29,37,113,379,1609] rfl) (kcons (close 5 [29,37,113,379,2029] rfl) (kcons r1585 (kcons (close 5 [29,37,113,379,2137] rfl) (kcons (splitChecked 50654 5 63539 [29,37,113,379,997] rfl rfl rfl (emptyBand rfl)) (kcons r1588 (kcons (close 5 [29,37,113,379,1627] rfl) (kcons (close 5 [29,37,113,379,1531] rfl) (kcons (close 5 [29,37,113,379,1741] rfl) (kcons r1576 (kcons (close 5 [29,37,113,379,1429] rfl) (kcons (close 5 [29,37,43,113,379] rfl) (kcons (close 5 [29,37,113,127,379] rfl) (kcons (close 5 [29,37,113,379,1861] rfl) (kcons r1586 (kcons (close 5 [29,37,113,379,1759] rfl) (kcons r1577 (kcons r1582 (kcons (close 5 [29,37,113,379,1657] rfl) (kcons (close 5 [29,37,113,379,1867] rfl) (kcons (close 5 [29,37,113,379,1459] rfl) (kcons (close 5 [29,37,113,379,2089] rfl) (kcons r1579 noKids)))))))))))))))))))))))))))))))))))
theorem band_r2415_4333 : Band 1235865845760 45977152 45953371 4333 5386 := windowBand [] .wheel [[],[29,37],[],[],[29,37,113,379,1163],[11,17,29,37,113,379],[19,29,37,113,139,379],[29,37],[17,29,37,113,137,379],[],[11,29,37,53],[67],[],[29,37,113,379,1277],[19,29,37,59,113],[29,37,113,379],[],[11,29,37,113,379],[],[29,37,113,379,1181],[],[29,37,113,379],[],[17,19,29],[],[],[29,37,113,379],[29,37,43,113,379],[],[29,37,113,379,1091],[23,29,37],[11,29,37,113,227,379],[11,19,29,37,113,379],[11],[29,37,113,379,1307],[29,37,113,379,1151],[],[29,37],[]] (xs:=[4621,5041,4441,5077,5101,5113,4513,4933,4957,4561,4357,5197,4813,5233]) rfl rfl (kcons (close 5 [29,37,113,379,2311] rfl) (kcons (close 5 [29,37,113,379,2521] rfl) (kcons (close 5 [29,37,113,379,2221] rfl) (kcons (close 5 [29,37,113,379,2539] rfl) (kcons (close 5 [29,37,113,379,2551] rfl) (kcons (close 5 [29,37,113,379,2557] rfl) (kcons (close 5 [29,37,61,113,379] rfl) (kcons (close 5 [29,37,113,379,2467] rfl) (kcons (close 5 [29,37,67,113,379] rfl) (kcons (close 5 [29,37,113,379,2281] rfl) (kcons (close 5 [29,37,113,379,2179] rfl) (kcons (close 5 [23,29,37,113,379] rfl) (kcons (close 5 [29,37,83,113,379] rfl) (kcons (close 5 [29,37,113,379,2617] rfl) noKids))))))))))))))
theorem r2415 : Row 1235865845760 759 45977152 45953371 := splitChecked 5386 6 1933 [29,37,113,379] rfl rfl rfl (join band_r2415_1933 band_r2415_4333)
theorem r2416 : Row 1284843356160 789 23899616 23886053 := branch 2482 5 1763 [29,37,113,197] (.smooth [2,13,73,787]) [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem band_r2418_1541 : Band 1373002874880 1761344 1760201 1541 3941 := windowBand [] .wheel [[31],[17,37,113,421],[],[],[],[19,37,47,113,421],[],[],[11,37,113,421],[],[],[41],[],[],[],[37,113,173],[],[43],[11,37,41,113],[],[],[37,67],[47],[],[37,113,239],[],[37,61],[],[],[37,113,349,421],[],[37,113,227],[19,23,37,113,421],[],[],[],[],[],[37,113,193,421],[],[41],[37,113,149],[],[],[],[],[],[37,113,223,421],[],[],[],[],[37,113,421,433],[],[37],[],[],[],[23,31,37,113,421],[],[37,113,409,421],[],[],[],[],[],[37,113,331,421],[],[],[],[],[],[37,113,229,421],[],[37,113,167],[43],[],[37,113,421,439],[],[],[],[37],[],[],[19,37,113,421],[],[],[37,113,233],[],[],[11,37,61,113,421],[],[],[],[],[31],[11,37,113],[],[],[53],[47],[],[],[],[],[37,113,313,421],[],[37],[11,19,37],[11],[53]] (xs:=[2521,2731,3361,2131,2341,2971,3181,2137,2347,2557,3187,1723,1933,3613,1741,2161,2371,3001,2377,2797,3217,3637,3847,1753,2593,2803,3433,3643,3853,1993,2203,2833,3253,3673,1801,2011,2221,3061,3481,3691,1597,2017,2437,2857,3067,3697,3907,1621,2251,3301,3721,3931,1627,2467,2677,3307,3517,2053,2473,3313,3733,1657,1867,2707,2917,3547,1873,2083,2293,2713]) rfl rfl (kcons r1653 (kcons (close 4 [37,113,421,683] rfl) (kcons r1676 (kcons (close 4 [37,41,113,421] rfl) (kcons r1646 (kcons (close 4 [37,113,421,743] rfl) (kcons r1669 (kcons r1640 (kcons (close 4 [37,113,421,587] rfl) (kcons r1654 (kcons (close 4 [37,113,421,797] rfl) (kcons (splitChecked 12770 4 14507 [37,113,421,431] rfl rfl rfl (emptyBand rfl)) (kcons r1633 (kcons r1681 (kcons r1628 (kcons r1641 (kcons (close 4 [37,113,421,593] rfl) (kcons r1666 (kcons r1649 (kcons r1660 (kcons r1671 (kcons r1682 (kcons (close 3 [37,113,421] rfl) (kcons r1629 (kcons r1655 (kcons (close 4 [37,113,421,701] rfl) (kcons r1677 (kcons (close 4 [37,113,421,911] rfl) (kcons (close 5 [37,41,47,113,421] rfl) (kcons r1634 (kcons r1642 (kcons r1662 (kcons r1672 (kcons (close 5 [11,37,113,167,421] rfl) (kcons r1630 (kcons (close 4 [37,113,421,503] rfl) (kcons r1643 (kcons r1667 (kcons r1678 (kcons (close 4 [37,71,113,421] rfl) (kcons r1623 (kcons r1636 (kcons (splitChecked 2810 5 4187 [23,37,53,113,421] rfl rfl rfl (emptyBand rfl)) (kcons r1663 (kcons r1668 (kcons r1686 (kcons (close 4 [37,113,421,977] rfl) (kcons r1624 (kcons (close 4 [37,113,421,563] rfl) (kcons r1673 (kcons (close 5 [37,113,421,1861] rfl) (kcons (close 4 [37,113,421,983] rfl) (kcons (splitChecked 14642 4 28813 [11,37,113,421] rfl rfl rfl (emptyBand rfl)) (kcons (close 4 [37,113,421,617] rfl) (kcons r1656 (kcons (close 4 [37,113,421,827] rfl) (kcons r1679 (kcons r1637 (kcons r1652 (kcons r1675 (kcons (close 5 [37,113,421,1867] rfl) (kcons r1626 (kcons (close 4 [37,113,421,467] rfl) (kcons (close 4 [37,113,421,677] rfl) (kcons r1664 (kcons (close 4 [37,113,421,887] rfl) (kcons r1632 (kcons (close 4 [37,113,421,521] rfl) (kcons r1645 (kcons (splitChecked 3482 5 3565 [23,37,59,113,421] rfl rfl rfl (emptyBand rfl)) noKids))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
theorem band_r2418_3941 : Band 1373002874880 1761344 1760201 3941 5500 := windowBand [] .wheel [[],[],[37,113],[],[],[23,37,113,421],[],[],[],[],[289],[19,37,53,113,421],[37,113],[],[],[],[11,37,53,113],[67],[],[],[],[],[],[],[19,37,59,113,421],[37,113,421,613],[],[],[],[],[],[],[37,113,257],[37,113,421,619],[37,113,421,541],[],[17,19,37],[],[],[37,113,421,571],[],[],[17,37,113,421],[],[],[23,37,113],[],[],[],[],[11],[],[],[],[],[37,113],[],[]] (xs:=[4201,4621,5041,4021,4441,4651,4861,5281,4657,5077,4243,4051,4261,5101,4057,5107,4273,5113,5323,4093,4513,4723,4933,4957,4561,4357,4987,5197,4153,4363,4993,5413,4177,4597,5227,5437,4603,4813,5233,5443]) rfl rfl (kcons (close 5 [11,37,113,191,421] rfl) (kcons (close 5 [37,113,421,2311] rfl) (kcons (close 5 [37,113,421,2521] rfl) (kcons (close 5 [37,113,421,2011] rfl) (kcons (close 5 [37,113,421,2221] rfl) (kcons (close 4 [37,113,421,1163] rfl) (kcons (close 5 [11,17,37,113,421] rfl) (kcons (close 5 [19,37,113,139,421] rfl) (kcons (close 5 [17,37,113,137,421] rfl) (kcons (close 5 [37,113,421,2539] rfl) (kcons (close 4 [37,113,421,1061] rfl) (kcons (close 4 [37,113,421,1013] rfl) (kcons (close 5 [37,113,421,2131] rfl) (kcons (close 5 [37,113,421,2551] rfl) (kcons (close 5 [37,113,421,2029] rfl) (kcons (close 4 [37,113,421,1277] rfl) (kcons (close 5 [37,113,421,2137] rfl) (kcons (close 5 [37,113,421,2557] rfl) (kcons (close 4 [11,37,113,421] rfl) (kcons (close 5 [23,37,89,113,421] rfl) (kcons (close 5 [37,61,113,421] rfl) (kcons (close 4 [37,113,421,1181] rfl) (kcons (close 5 [37,113,421,2467] rfl) (kcons (close 5 [37,67,113,421] rfl) (kcons (close 5 [37,113,421,2281] rfl) (kcons (close 5 [37,113,421,2179] rfl) (kcons (close 4 [37,43,113,421] rfl) (kcons (close 5 [23,37,113,421] rfl) (kcons (close 5 [31,37,67,113,421] rfl) (kcons (close 4 [37,113,421,1091] rfl) (kcons (close 5 [11,37,113,227,421] rfl) (kcons (close 5 [37,113,421,2707] rfl) (kcons (close 5 [37,113,421,2089] rfl) (kcons (close 5 [11,19,37,113,421] rfl) (kcons (close 4 [37,113,421,1307] rfl) (kcons (close 5 [37,113,421,2719] rfl) (kcons (close 4 [37,113,421,1151] rfl) (kcons r1714 (kcons (close 5 [37,113,421,2617] rfl) (kcons (close 4 [37,113,421,1361] rfl) noKids))))))))))))))))))))))))))))))))))))))))
theorem r2418 : Row 1373002874880 843 1761344 1760201 := splitChecked 5500 6 1541 [37,113,421] rfl rfl rfl (join band_r2418_1541 band_r2418_3941)
theorem r2419 : Row 1431775887360 879 53265472 53228311 := branch 3612 6 1433 [29,37,113,439] .wheel [[],[31],[17,29,37,113],[],[29,37,113,439,683],[],[19,29,37,47,113],[29],[29,37,41,113,439],[],[11,29,37,113],[29,37,113,439,743],[],[41],[],[29,37,113,439,587],[],[29,37,113],[29,37,113,439,797],[43],[11,29,37,41],[29,37,113,431,439],[],[29,37],[47],[29,37,113,383,439],[],[29,37],[23,29,37,47,113,439],[29,37,113,439,593],[29,37,113,349],[19,29,37,79,113,439],[29],[19,23,29,37,113],[],[],[],[29,37,113,193],[],[41],[29,37,113],[],[29,37,113,439,701],[17,29,37,101,113,439],[29,37,113,223],[],[19,29,37,113,439],[],[],[29,37,113,433],[37],[17,29,37,53,113,439],[29,37,113,439,503],[11,29,37,101,113,439],[23,29,31,37,113],[],[29,37,113,409],[],[17,29,37,47,113,439],[],[23,29,37,53,113,439],[29,37,113,331],[],[29,37,59,113,439],[],[29,37,113,229],[29,37,113,439,563],[29,37,113],[43],[],[29,37,113,439],[11,29,37,113,439],[37],[29,37,113,439,617],[],[19,29,37,113],[29,37,113,439,827],[],[],[],[11,29,37,61,113],[],[29,37,113,181],[],[29,37,113,439,467],[31],[11,29,37],[29,37,113,439,677],[],[53],[47],[29,37,113,439,887],[],[],[29,37,113,439,521],[],[29,37,113,313],[23,29,37,59,113,439],[37],[11,19,29],[11]] (xs:=[1681,2521,3361,2341,3181,2137,2557,1933,1741,2377,2797,3217,1753,2593,1993,2833,3253,3061,3481,2017,2857,1621,3301,2677,3517,2053,2473,3313,1657,2917,1453,1873,2293]) rfl rfl rfl rfl rfl (kcons r1736 (kcons (close 5 [29,37,97,113,439] rfl) (kcons (close 5 [29,37,41,113,439] rfl) (kcons (close 5 [29,37,113,439,1171] rfl) (kcons (close 5 [29,37,43,113,439] rfl) (kcons (close 5 [29,37,113,439,1069] rfl) (kcons (close 5 [29,37,113,439,1279] rfl) (kcons (close 5 [29,37,113,439,967] rfl) (kcons r1737 (kcons (close 5 [29,37,41,113,439] rfl) (kcons (close 5 [29,37,113,439,1399] rfl) (kcons (close 5 [29,37,113,439,1609] rfl) (kcons r1738 (kcons (close 5 [29,37,113,439,1297] rfl) (kcons (close 5 [29,37,113,439,997] rfl) (kcons (close 5 [29,37,109,113,439] rfl) (kcons (close 5 [29,37,113,439,1627] rfl) (kcons (close 5 [29,37,113,439,1531] rfl) (kcons (close 5 [29,37,113,439,1741] rfl) (kcons (close 5 [29,37,113,439,1009] rfl) (kcons (close 5 [29,37,113,439,1429] rfl) (kcons r1734 (kcons (close 5 [29,37,113,127,439] rfl) (kcons (close 5 [29,37,103,113,439] rfl) (kcons (close 5 [29,37,113,439,1759] rfl) (kcons r1743 (kcons (close 5 [29,37,113,439,1237] rfl) (kcons (close 5 [29,37,113,439,1657] rfl) (kcons r1735 (kcons (close 5 [29,37,113,439,1459] rfl) (kcons (splitChecked 50654 5 100955 [29,37,113,439,727] rfl rfl rfl (emptyBand rfl)) (kcons (close 5 [29,37,113,439,937] rfl) (kcons (close 5 [29,31,37,113,439] rfl) noKids)))))))))))))))))))))))))))))))))
theorem r2420 : Row 1441571389440 885 2062688 2061233 := branch 2754 5 1417 [17,29,37,113] (.smooth [2,73,883]) [[17,29,37],[]] (xs:=[1681]) rfl rfl rfl rfl rfl (kcons r1766 noKids)
theorem r2421 : Row 1480753397760 909 27543776 27523523 := branch 1733 5 1359 [29,37,113,227] (.smooth [2,13,73,907]) [[]] (xs:=[1681]) rfl rfl rfl rfl rfl (kcons r1767 noKids)
theorem band_r2422_1255 : Band 1568912916480 4489792 4486213 1255 3655 := windowBand [] .wheel [[],[17,29,37,113],[],[],[19,29,37,47,113],[17,19,29,37,113],[29],[],[11,29,37,113],[],[],[],[41],[],[],[],[29,37,113],[],[43],[11,29,37,41],[29,37,113,163],[],[],[29,37],[47],[],[],[29,37],[],[],[29,37,113,349],[],[29,37,113],[29,37,83],[29],[19,23,29,37,113],[],[],[],[],[29,37,113,193],[],[41],[29,37,113],[],[],[],[],[29],[29,37,113,223],[],[],[],[29,37,113,433],[],[],[],[],[],[],[29,37,113,409],[],[],[],[],[29,37,113,331],[],[],[29,37,113,229],[],[29,37,113],[43],[29,37,113,439],[],[],[19,29,37,113],[],[],[29,37,89],[],[11,29,37,61,113],[],[29,37,113,181],[],[],[],[],[53],[47],[],[],[],[],[],[29,37,113,313],[],[11,19,29],[11]] (xs:=[1681,2731,3361,2341,2971,3181,1297,2137,2347,2557,3187,1723,1933,1321,1531,2161,2371,3001,2377,2797,3217,3637,1753,2593,2803,3433,3643,1993,2203,3253,1381,1801,2011,2221,2851,3061,3481,1597,2017,2437,2857,1621,2251,1627,2467,3307,3517,2473,3313,1657,1867,2707,2917,3547,1453,1873,2083,2293,2713]) rfl rfl (kcons r1777 (kcons (close 4 [29,37,113,683] rfl) (kcons (close 5 [29,37,41,113] rfl) (kcons r1794 (kcons (close 4 [29,37,113,743] rfl) (kcons (close 5 [29,37,43,113] rfl) (kcons r1768 (kcons r1788 (kcons (close 4 [29,37,113,587] rfl) (kcons r1801 (kcons (close 4 [29,37,113,797] rfl) (kcons (close 4 [29,37,113,431] rfl) (kcons r1783 (kcons r1769 (kcons r1772 (kcons (splitChecked 2210 5 2987 [23,29,37,47,113] rfl rfl rfl (emptyBand rfl)) (kcons (close 4 [29,37,113,593] rfl) (kcons (close 5 [19,29,37,79,113] rfl) (kcons r1797 (kcons r1806 (kcons (close 5 [29,37,113,1609] rfl) (kcons (close 5 [17,29,37,107,113] rfl) (kcons r1779 (kcons r1802 (kcons (close 4 [29,37,113,701] rfl) (kcons (close 5 [17,29,37,101,113] rfl) (kcons (close 4 [29,37,113,911] rfl) (kcons r1784 (kcons (close 4 [19,29,37,113] rfl) (kcons (close 5 [29,37,113,1627] rfl) (kcons r1770 (kcons r1780 (kcons (close 4 [29,37,113,503] rfl) (kcons (close 5 [11,29,37,101,113] rfl) (kcons (close 4 [23,29,37,113] rfl) (kcons (close 5 [29,37,113,1531] rfl) (kcons (close 5 [29,37,113,1741] rfl) (kcons (splitChecked 4914 5 5833 [17,29,37,47,113] rfl rfl rfl (emptyBand rfl)) (kcons r1786 (kcons r1798 (kcons r1809 (kcons r1774 (kcons (close 4 [29,37,113,563] rfl) (kcons r1775 (kcons (close 4 [29,37,113,617] rfl) (kcons (close 4 [29,37,113,827] rfl) (kcons (close 5 [29,37,113,1759] rfl) (kcons r1800 (kcons (close 5 [29,37,113,1657] rfl) (kcons r1776 (kcons (close 4 [29,37,113,467] rfl) (kcons (close 4 [29,37,113,677] rfl) (kcons r1810 (kcons (close 4 [29,37,113,887] rfl) (kcons r1771 (kcons r1782 (kcons (close 4 [29,37,113,521] rfl) (kcons r1793 (kcons r1804 noKids)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
theorem band_r2422_3655 : Band 1568912916480 4489792 4486213 3655 4556 := windowBand [] .wheel [[],[],[23,29,37,113],[],[19,29,37,53,113],[29,37],[29,37,113],[],[],[],[],[],[],[19,29,37,59,113],[],[],[],[29,37,113],[],[],[29,37,113,541],[],[],[29,37,113],[],[],[17,29,37,113],[],[],[],[53]] (xs:=[4201,4021,4441,4243,4051,4261,4057,3853,4273,3673,4093,4513,3697,3907,3721,3931,4357,3733,4153,4363,4177]) rfl rfl (kcons (close 5 [11,29,37,113,191] rfl) (kcons (close 5 [29,37,113,2011] rfl) (kcons (close 5 [29,37,113,2221] rfl) (kcons (close 4 [29,37,113,1061] rfl) (kcons (close 4 [29,37,113,1013] rfl) (kcons (close 5 [29,37,113,2131] rfl) (kcons (close 5 [29,37,113,2029] rfl) (kcons (close 5 [29,37,41,47,113] rfl) (kcons (close 5 [29,37,113,2137] rfl) (kcons (close 5 [11,29,37,113,167] rfl) (kcons (close 5 [23,29,37,89,113] rfl) (kcons (close 5 [29,37,61,113] rfl) (kcons (close 5 [29,37,43,113] rfl) (kcons (close 4 [29,37,113,977] rfl) (kcons (close 5 [29,37,113,1861] rfl) (kcons (close 4 [29,37,113,983] rfl) (kcons (close 5 [29,37,113,2179] rfl) (kcons (close 5 [29,37,113,1867] rfl) (kcons r1838 (kcons (close 4 [29,37,113,1091] rfl) (kcons (close 5 [29,37,113,2089] rfl) noKids)))))))))))))))))))))
theorem r2422 : Row 1568912916480 963 4489792 4486213 := splitChecked 4556 6 1255 [29,37,113] rfl rfl rfl (join band_r2422_1255 band_r2422_3655)
theorem r2423 : Row 1578708418560 969 14682928 14671129 := branch 1370 4 1245 [11,29,37,113] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r2424 : Row 1627685928960 999 60553792 60503251 := branch 2890 6 1199 [29,37,113,499] .wheel [[],[31],[17,29,37,113],[],[29,37,113,499,683],[17,19,29,37,113],[29],[29,37,41,113,499],[],[11,29,37,113],[11,29,37,59,113,499],[41],[],[29,37,113,499,587],[],[29,37,113],[29,37,113,163],[29,37,113,431,499],[],[29,37],[47],[],[29,37,113,383,499],[],[29,37],[23,29,37,47,113,499],[29,37,113,499,593],[29,37,113,349],[29,37,83],[29],[19,23,29,37,113],[],[],[31],[29,37,113,193],[],[41],[29,37,113],[],[29,37,113,499,701],[29],[29,37,113,223],[],[19,29,37,113,499],[],[],[37],[17,29,37,53,113,499],[29,37,113,499,503],[11,29,37,101,113,499],[23,29,31,37,113],[17,29,37,47,113,499],[],[23,29,37,53,113,499],[29,37,113,331],[],[],[],[29,37,113,229],[29,37,113,499,563],[29,37,113],[43],[11,29,37,113,499],[37],[29,37,113,499,617],[],[19,29,37,113],[],[29,37,89],[],[],[11,29,37,61,113],[],[29,37,113,181],[],[29,37,113,467,499],[31],[11,29,37],[29,37,113,499,677],[],[],[29,37,113,499,521],[],[29,37,113,313],[23,29,37,59,113,499]] (xs:=[1681,2521,2341,2137,2557,1933,1321,1741,2377,2797,1753,2593,1993,2833,1381,2017,2857,1201,1621,2677,1213,2053,2473,1237,1657,1453,1873,2293]) rfl rfl rfl rfl rfl (kcons r1856 (kcons (close 5 [29,37,97,113,499] rfl) (kcons (close 5 [29,37,113,499,1171] rfl) (kcons (close 5 [29,37,113,499,1069] rfl) (kcons (close 5 [29,37,113,499,1279] rfl) (kcons (close 5 [29,37,113,499,967] rfl) (kcons (splitChecked 12770 5 12775 [29,37,113,499,661] rfl rfl rfl (emptyBand rfl)) (kcons r1857 (kcons (close 5 [29,37,41,113,499] rfl) (kcons (close 5 [29,37,113,499,1399] rfl) (kcons (close 5 [29,37,113,499,877] rfl) (kcons (close 5 [29,37,113,499,1297] rfl) (kcons r1861 (kcons (close 5 [29,37,109,113,499] rfl) (kcons r1852 (kcons (close 5 [29,37,113,499,1009] rfl) (kcons (close 5 [29,37,113,499,1429] rfl) (kcons (splitChecked 361202 5 370121 [29,37,113,499,601] rfl rfl rfl (emptyBand rfl)) (kcons (close 5 [29,37,113,499,811] rfl) (kcons (close 5 [29,37,103,113,499] rfl) (kcons (splitChecked 50654 5 91473 [29,37,113,499,607] rfl rfl rfl (emptyBand rfl)) (kcons (close 5 [29,37,79,113,499] rfl) (kcons (close 5 [29,37,113,499,1237] rfl) (kcons r1850 (kcons (close 5 [29,37,113,499,829] rfl) (kcons (close 5 [29,37,113,499,727] rfl) (kcons (close 5 [29,37,113,499,937] rfl) (kcons (close 5 [29,31,37,113,499] rfl) noKids))))))))))))))))))))))))))))
theorem r2425 : Row 1686458941440 1035 62740288 62685733 := branch 2210 6 1151 [11,29,37,47,113] (.smooth [2,13,73,1033]) [[],[11,29,37,47,113]] (xs:=[1681]) rfl rfl rfl rfl rfl (kcons (splitChecked 2210 5 3635 [11,29,37,47,113] rfl rfl rfl (emptyBand rfl)) noKids)
theorem r2426 : Row 1715845447680 1053 31916768 31888487 := branch 1370 5 1129 [29,37,113,263] (.smooth [2,13,73,1051]) [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r2427 : Row 1784413962240 1095 66384448 66323203 := branch 2562 6 1095 [29,37,113,547] .wheel [[],[31],[17,29,37,113],[],[17,19,29,37,113],[29],[29,37,41,113,547],[],[11,29,37,113],[11,29,37,59,113,547],[41],[],[29,37,113,547,587],[],[29,37,113,163],[29,37,113,431,547],[],[29,37],[],[29,37,113,383,547],[],[29,37],[23,29,37,47,113,547],[29,37,113,547,593],[],[29,37,83],[29],[19,23,29,37,113],[],[29,37,113,281,547],[31],[29,37,113,193],[],[41],[29,37,113],[],[29],[29,37,113,223],[],[19,29,37,113,547],[29,37,113,293,547],[],[37],[17,29,37,53,113,547],[29,37,113,503,547],[11,29,37,101,113,547],[17,29,37,47,113,547],[],[23,29,37,53,113,547],[],[],[29,37,113,229],[29,37,113,547,563],[11,29,37,113,547],[37],[29,37,113,547,617],[],[29,37,89],[],[],[],[29,37,113,181],[],[29,37,113,467,547],[31],[11,29,37],[],[],[29,37,113,521,547],[],[29,37,113,313]] (xs:=[1681,2521,2341,2137,2557,1933,1321,1741,1117,2377,1753,1153,1993,1381,2017,1201,1621,1213,2053,2473,1237,1657,1453,1873,2293]) rfl rfl rfl rfl rfl (kcons r1887 (kcons (close 5 [29,37,97,113,547] rfl) (kcons (close 5 [29,37,113,547,1171] rfl) (kcons (close 5 [29,37,113,547,1069] rfl) (kcons (close 5 [29,37,113,547,1279] rfl) (kcons (close 5 [29,37,113,547,967] rfl) (kcons (splitChecked 1370 5 6015 [29,37,113,547,661] rfl rfl rfl (emptyBand rfl)) (kcons r1888 (kcons r1877 (kcons (close 5 [29,37,41,113,547] rfl) (kcons (close 5 [29,37,113,547,877] rfl) (kcons r1878 (kcons (close 5 [29,37,113,547,997] rfl) (kcons (close 5 [29,37,113,547,691] rfl) (kcons (close 5 [29,37,113,547,1009] rfl) (kcons r1879 (kcons (close 5 [29,37,113,547,811] rfl) (kcons r1880 (kcons (close 5 [29,37,79,113,547] rfl) (kcons (close 5 [29,37,113,547,1237] rfl) (kcons r1881 (kcons (close 5 [29,37,113,547,829] rfl) (kcons (close 5 [29,37,113,547,727] rfl) (kcons (close 5 [29,37,113,547,937] rfl) (kcons (close 5 [29,31,37,113,547] rfl) noKids)))))))))))))))))))))))))
theorem r2428 : Row 1823595970560 1119 5218624 5213707 := branch 2528 6 1119 [29,37,43,113] .wheel [[],[31],[17,29,37,43],[17,19,29,37,43],[29],[],[11,29,37,43,59,113],[41],[],[29,37,43,113,587],[29,37,43,113],[29,37,43,113,431],[],[29,37],[],[29,37,43,113,383],[29,37],[23,29,37,43,47,113],[29,37,43,113,593],[29,37,43],[29],[19,23,29,37,43],[],[29,37,43,113,281],[31],[29,37,43,113],[],[41],[29,37,43],[],[29],[29,37,43,113],[],[19,29,37,43,113],[29,37,43,113,293],[],[37],[17,29,37,43,53,113],[29,37,43,113,503],[11,29,37,43,101,113],[17,29,37,43,47,113],[],[23,29,37,43,53,113],[],[],[29,37,43,113],[29,37,43,113,563],[11,29,37,43,113],[37],[29,37,43,113,617],[],[29,37,43],[],[],[29,37,43,113],[],[29,37,43,113,467],[31],[],[],[29,37,43,113,521],[],[29,37,43,113]] (xs:=[1681,2341,2137,1933,1321,2377,1753,1153,1993,1381,2017,1201,1621,1213,2473,1237,1657,1453,1873,2293]) rfl rfl rfl rfl rfl (kcons r1911 (kcons (close 5 [29,37,43,113,1171] rfl) (kcons (close 5 [29,37,43,113,1069] rfl) (kcons (close 5 [29,37,43,113,967] rfl) (kcons (splitChecked 1850 5 5379 [29,37,43,113,661] rfl rfl rfl (emptyBand rfl)) (kcons (close 5 [29,37,41,43,113] rfl) (kcons (splitChecked 1850 5 2687 [29,37,43,113,877] rfl rfl rfl (emptyBand rfl)) (kcons r1902 (kcons (close 5 [29,37,43,113,997] rfl) (kcons (splitChecked 1850 5 4571 [29,37,43,113,691] rfl rfl rfl (emptyBand rfl)) (kcons (close 5 [29,37,43,113,1009] rfl) (kcons r1903 (kcons (splitChecked 1850 5 3069 [29,37,43,113,811] rfl rfl rfl (emptyBand rfl)) (kcons r1904 (kcons (close 5 [29,37,43,113,1237] rfl) (kcons r1905 (kcons (splitChecked 1850 5 2947 [29,37,43,113,829] rfl rfl rfl (emptyBand rfl)) (kcons (splitChecked 1850 5 3927 [29,37,43,113,727] rfl rfl rfl (emptyBand rfl)) (kcons (close 5 [29,37,43,113,937] rfl) (kcons (close 5 [29,31,37,43,113] rfl) noKids))))))))))))))))))))
theorem r2429 : Row 1833391472640 1125 34103264 34070969 := branch 1370 5 1125 [29,37,113,281] (.smooth [2,13,73,1123]) [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r2430 : Row 1882368983040 1155 70028608 69960673 := branch 2414 6 1155 [29,37,113,577] .wheel [[],[31],[17,29,37,113],[17,19,29,37,113],[29],[29,37,41,113,577],[],[11,29,37,59,113,577],[41],[],[29,37,113,577,587],[29,37,113,163],[29,37,113,431,577],[],[29,37],[],[29,37,113,383,577],[],[29,37],[23,29,37,47,113,577],[29,37,113,577,593],[29,37,83],[29],[19,23,29,37,113],[],[31],[29,37,113,193],[],[41],[29,37,113],[29],[29,37,113,223],[],[19,29,37,113,577],[29,37,113,293,577],[],[37],[17,29,37,53,113,577],[29,37,113,503,577],[11,29,37,101,113,577],[17,29,37,47,113,577],[],[],[],[29,37,113,229],[29,37,113,563,577],[11,29,37,113,577],[37],[],[29,37,89],[],[],[29,37,113,181],[],[29,37,113,467,577],[31],[11,29,37],[],[],[29,37,113,521,577],[]] (xs:=[1681,2341,2137,1933,1321,1741,2377,1753,1993,1381,2017,1201,1621,1213,2053,1237,1657,1453,1873,2293]) rfl rfl rfl rfl rfl (kcons r1930 (kcons (close 5 [29,37,113,577,1171] rfl) (kcons (close 5 [29,37,113,577,1069] rfl) (kcons (close 5 [29,37,113,577,967] rfl) (kcons (splitChecked 1370 5 4677 [29,37,113,577,661] rfl rfl rfl (emptyBand rfl)) (kcons (close 5 [29,37,67,113,577] rfl) (kcons (close 5 [29,37,41,113,577] rfl) (kcons (close 5 [29,37,113,577,877] rfl) (kcons (close 5 [29,37,113,577,997] rfl) (kcons (close 5 [29,37,113,577,691] rfl) (kcons (close 5 [29,37,113,577,1009] rfl) (kcons r1922 (kcons (close 5 [29,37,113,577,811] rfl) (kcons (splitChecked 1370 5 6825 [29,37,113,577,607] rfl rfl rfl (emptyBand rfl)) (kcons (close 5 [29,37,79,113,577] rfl) (kcons (splitChecked 1370 5 6155 [29,37,113,577,619] rfl rfl rfl (emptyBand rfl)) (kcons (close 5 [29,37,113,577,829] rfl) (kcons (close 5 [29,37,113,577,727] rfl) (kcons (close 5 [29,37,113,577,937] rfl) (kcons (close 5 [29,31,37,113,577] rfl) noKids))))))))))))))))))))
theorem r2431 : Row 1911755489280 1173 35560928 35525957 := branch 1370 5 1173 [29,37,113,293] .odds [[29,37,113,293,601],[29,37,113,293,607],[29,37,113,293,619],[17,19,29,37],[11,29,37,59,113],[29,37,113],[29,37,113,293,661],[29,37],[31],[29]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r2432 : Row 1960732999680 1203 72943936 72870649 := branch 2316 6 1203 [29,37,113,601] .wheel [[],[31],[17,29,37,113],[17,19,29,37,113],[29],[29,37,41,113,601],[11,29,37,59,113,601],[41],[],[29,37,113,163],[29,37,113,431,601],[],[29,37],[],[29,37,113,383,601],[],[29,37],[23,29,37,47,113,601],[29,37,83],[29],[19,23,29,37,113],[31],[29,37,113,193],[],[41],[29],[29,37,113,223],[],[19,29,37,113,601],[],[37],[17,29,37,53,113,601],[29,37,113,503,601],[11,29,37,101,113,601],[17,29,37,47,113,601],[],[],[29,37,113,229],[29,37,113,563,601],[11,29,37,113,601],[37],[],[29,37,89],[],[],[29,37,113,181],[],[29,37,113,467,601],[31],[11,29,37],[],[],[29,37,113,521,601],[]] (xs:=[1681,2137,1933,1321,1741,1753,1993,1381,2017,1621,1213,2053,1237,1657,1453,1873,2293]) rfl rfl rfl rfl rfl (kcons r1949 (kcons (close 5 [29,37,113,601,1069] rfl) (kcons (close 5 [29,37,113,601,967] rfl) (kcons (splitChecked 1370 5 4025 [29,37,113,601,661] rfl rfl rfl (emptyBand rfl)) (kcons (close 5 [29,37,67,113,601] rfl) (kcons (close 5 [29,37,113,601,877] rfl) (kcons (close 5 [29,37,113,601,997] rfl) (kcons (close 5 [29,37,113,601,691] rfl) (kcons (close 5 [29,37,113,601,1009] rfl) (kcons (close 5 [29,37,113,601,811] rfl) (kcons (splitChecked 1370 5 5521 [29,37,113,601,607] rfl rfl rfl (emptyBand rfl)) (kcons (close 5 [29,37,79,113,601] rfl) (kcons (splitChecked 1370 5 5073 [29,37,113,601,619] rfl rfl rfl (emptyBand rfl)) (kcons (close 5 [29,37,113,601,829] rfl) (kcons (close 5 [29,37,113,601,727] rfl) (kcons (close 5 [29,37,113,601,937] rfl) (kcons (close 5 [29,31,37,113,601] rfl) noKids)))))))))))))))))
theorem r2433 : Row 1980324003840 1215 73672768 73598143 := branch 2294 6 1215 [29,37,113,607] .wheel [[],[31],[17,19,29,37,113],[29],[29,37,41,113,607],[11,29,37,59,113,607],[41],[],[29,37,113,163],[29,37,113,431,607],[],[29,37],[],[29,37,113,383,607],[],[29,37],[23,29,37,47,113,607],[29,37,83],[29],[19,23,29,37,113],[31],[29,37,113,193],[],[41],[29],[29,37,113,223],[],[19,29,37,113,607],[],[37],[17,29,37,53,113,607],[29,37,113,503,607],[11,29,37,101,113,607],[17,29,37,47,113,607],[],[],[29,37,113,229],[29,37,113,563,607],[11,29,37,113,607],[37],[29,37,89],[],[],[29,37,113,181],[],[29,37,113,467,607],[31],[11,29,37],[],[],[29,37,113,521,607],[]] (xs:=[1681,2137,1933,1321,1741,1753,1993,1381,2017,1621,2053,1237,1657,1453,1873,2293]) rfl rfl rfl rfl rfl (kcons r1965 (kcons (close 5 [29,37,113,607,1069] rfl) (kcons (close 5 [29,37,113,607,967] rfl) (kcons (splitChecked 1370 5 3895 [29,37,113,607,661] rfl rfl rfl (emptyBand rfl)) (kcons (close 5 [29,37,67,113,607] rfl) (kcons (close 5 [29,37,113,607,877] rfl) (kcons (close 5 [29,37,113,607,997] rfl) (kcons (close 5 [29,37,113,607,691] rfl) (kcons (close 5 [29,37,113,607,1009] rfl) (kcons (close 5 [29,37,113,607,811] rfl) (kcons (close 5 [29,37,79,113,607] rfl) (kcons (splitChecked 1370 5 4871 [29,37,113,607,619] rfl rfl rfl (emptyBand rfl)) (kcons (close 5 [29,37,113,607,829] rfl) (kcons (close 5 [29,37,113,607,727] rfl) (kcons (close 5 [29,37,113,607,937] rfl) (kcons (close 5 [29,31,37,113,607] rfl) noKids))))))))))))))))
theorem r2434 : Row 2019506012160 1239 75130432 75053131 := branch 2253 6 1239 [29,37,113,619] .wheel [[],[31],[17,19,29,37,113],[29],[29,37,41,113,619],[11,29,37,59,113,619],[41],[],[29,37,113,163],[29,37,113,431,619],[],[29,37],[],[29,37,113,383,619],[],[29,37],[23,29,37,47,113,619],[29,37,83],[29],[19,23,29,37,113],[31],[29,37,113,193],[],[41],[29],[29,37,113,223],[],[19,29,37,113,619],[],[37],[17,29,37,53,113,619],[29,37,113,503,619],[11,29,37,101,113,619],[17,29,37,47,113,619],[],[],[29,37,113,229],[29,37,113,563,619],[11,29,37,113,619],[29,37,89],[],[29,37,113,181],[],[29,37,113,467,619],[31],[],[],[29,37,113,521,619]] (xs:=[1681,2137,1933,1321,1741,1753,1993,1381,2017,1621,2053,1657,1453,1873]) rfl rfl rfl rfl rfl (kcons r1980 (kcons (close 5 [29,37,113,619,1069] rfl) (kcons (close 5 [29,37,113,619,967] rfl) (kcons (splitChecked 1370 5 3667 [29,37,113,619,661] rfl rfl rfl (emptyBand rfl)) (kcons (close 5 [29,37,67,113,619] rfl) (kcons (close 5 [29,37,113,619,877] rfl) (kcons (close 5 [29,37,113,619,997] rfl) (kcons (close 5 [29,37,113,619,691] rfl) (kcons (close 5 [29,37,113,619,1009] rfl) (kcons (close 5 [29,37,113,619,811] rfl) (kcons (close 5 [29,37,79,113,619] rfl) (kcons (close 5 [29,37,113,619,829] rfl) (kcons (close 5 [29,37,113,619,727] rfl) (kcons (close 5 [29,37,113,619,937] rfl) noKids))))))))))))))
theorem r2435 : Row 2107665530880 1293 39205088 39163427 := branch 1370 5 1293 [17,19,29,37,113] .powers [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r2436 : Row 2117461032960 1299 78774592 78690601 := branch 1748 6 1299 [11,29,37,59,113] (.smooth [2,13,73,1297]) [[],[11,29,37,59,113]] (xs:=[1681]) rfl rfl rfl rfl rfl (kcons r1989 noKids)
theorem r2438 : Row 2156643041280 1323 80232256 80145589 := branch 2129 6 1323 [29,37,113,661] .wheel [[],[31],[29],[41],[29,37,113,431,661],[],[29,37,113,383,661],[],[29,37],[29,37,83],[29],[19,23,29,37,113],[31],[29,37,113,193],[],[29],[29,37,113,223],[],[],[37],[17,29,37,53,113,661],[29,37,113,503,661],[17,29,37,47,113,661],[],[],[29,37,113,229],[11,29,37,113,661],[29,37,89],[],[29,37,113,181],[],[29,37,113,467,661],[31],[],[],[29,37,113,521,661]] (xs:=[1681,1933,1741,1753,1993,1381,2017,1621,2053,1657,1453,1873]) rfl rfl rfl rfl rfl (kcons r1994 (kcons (close 5 [29,37,113,661,967] rfl) (kcons (close 5 [29,37,67,113,661] rfl) (kcons (close 5 [29,37,113,661,877] rfl) (kcons (close 5 [29,37,113,661,997] rfl) (kcons (close 5 [29,37,113,661,691] rfl) (kcons (close 5 [29,37,113,661,1009] rfl) (kcons (close 5 [29,37,113,661,811] rfl) (kcons (close 5 [29,37,79,113,661] rfl) (kcons (close 5 [29,37,113,661,829] rfl) (kcons (close 5 [29,37,113,661,727] rfl) (kcons (close 5 [29,37,113,661,937] rfl) noKids))))))))))))
theorem r2439 : Row 2254598062080 1383 83876416 83783059 := branch 2057 6 1383 [29,37,113,691] .wheel [[],[31],[29],[41],[29,37,113,431,691],[],[29,37,113,383,691],[],[29,37],[29],[19,23,29,37,113],[29,37,113,193],[],[29,37,113,223],[],[37],[17,29,37,53,113,691],[29,37,113,503,691],[17,29,37,47,113,691],[],[],[29,37,113,229],[11,29,37,113,691],[29,37,89],[],[29,37,113,181],[],[29,37,113,467,691],[],[]] (xs:=[1681,1933,1741,1753,1993,2017,1621,2053,1657,1453,1873]) rfl rfl rfl rfl rfl (kcons r2005 (kcons (close 5 [29,37,113,691,967] rfl) (kcons (close 5 [29,37,67,113,691] rfl) (kcons (close 5 [29,37,113,691,877] rfl) (kcons (close 5 [29,37,113,691,997] rfl) (kcons (close 5 [29,37,113,691,1009] rfl) (kcons (close 5 [29,37,113,691,811] rfl) (kcons (close 5 [29,37,79,113,691] rfl) (kcons (close 5 [29,37,113,691,829] rfl) (kcons (close 5 [29,37,113,691,727] rfl) (kcons (close 5 [29,37,113,691,937] rfl) noKids)))))))))))
theorem r2441 : Row 2372144087040 1455 88249408 88148023 := branch 1983 6 1455 [29,37,113,727] .wheel [[],[31],[29],[41],[29,37,113,431,727],[],[29,37,113,383,727],[],[29,37],[29],[19,23,29,37,113],[29,37,113,193],[],[29,37,113,223],[37],[17,29,37,53,113,727],[17,29,37,47,113,727],[],[29,37,113,229],[11,29,37,113,727],[],[29,37,113,467,727],[]] (xs:=[1681,1933,1741,1753,1621,1657,1873]) rfl rfl rfl rfl rfl (kcons r2015 (kcons (close 5 [29,37,113,727,967] rfl) (kcons (close 5 [29,37,67,113,727] rfl) (kcons (close 5 [29,37,113,727,877] rfl) (kcons (close 5 [29,37,113,727,811] rfl) (kcons (close 5 [29,37,113,727,829] rfl) (kcons (close 5 [29,37,113,727,937] rfl) noKids)))))))
theorem r2444 : Row 2607236136960 1599 96995392 96877951 := branch 2210 6 1599 [17,29,37,47,113] (.smooth [2,13,73,1597]) [[]] (xs:=[1681]) rfl rfl rfl rfl rfl (kcons r2020 noKids)
theorem r2445 : Row 2646418145280 1623 98453056 98332939 := branch 1851 6 1623 [29,37,113,811] .wheel [[],[29],[29,37,113,431,811],[],[19,23,29,37,113],[],[29,37,113,223],[17,29,37,53,113,811],[29,37,113,229],[11,29,37,113,811],[]] (xs:=[1681,1741,1753,1657]) rfl rfl rfl rfl rfl (kcons r2022 (kcons (close 5 [29,37,67,113,811] rfl) (kcons (close 5 [29,37,113,811,877] rfl) (kcons (close 5 [29,37,113,811,829] rfl) noKids))))
theorem r2447 : Row 2705191157760 1659 100639552 100515421 := branch 1829 6 1659 [29,37,113,829] .odds [[],[29],[29,37,113,431,829],[],[19,23,29,37,113],[],[29,37,113,223],[17,29,37,53,113,829]] (xs:=[1681,1741,1753]) rfl rfl rfl rfl rfl (kcons r2025 (kcons (close 5 [29,37,67,113,829] rfl) (kcons (close 5 [29,37,113,829,877] rfl) noKids)))
theorem r2448 : Row 2744373166080 1683 102097216 101970409 := branch 2718 6 1683 [29,37,113] .wheel [[31],[17,29,37,113],[],[],[],[11,29,37,113],[],[],[],[],[],[29,37],[],[29,37],[],[],[19,23,29,37,113],[],[],[29,37,113],[],[29,37,113,223],[],[],[],[],[],[],[],[29,37,113,331],[29,37,113,229],[],[29,37,113],[37],[],[],[],[],[11,29,37,61,113],[],[31],[11,29,37],[],[],[],[],[29,37,113,313],[]] (xs:=[2521,2131,2341,2137,2347,2557,1723,1933,1741,2161,2371,2377,1753,2593,1993,2203,1801,2011,2221,2017,2437,2251,2467,2677,2053,2473,1867,2707,1873,2083,2293,2713]) rfl rfl rfl rfl rfl (kcons (close 5 [29,37,97,113] rfl) (kcons (close 4 [29,37,113] rfl) (kcons (close 5 [29,37,113,1171] rfl) (kcons (close 5 [29,37,113,1069] rfl) (kcons (close 4 [29,37,113,587] rfl) (kcons (close 5 [29,37,113,1279] rfl) (kcons (close 4 [29,37,113,431] rfl) (kcons (close 5 [29,37,113,967] rfl) (kcons r2029 (kcons (close 5 [23,29,37,47,113] rfl) (kcons (close 4 [29,37,113,593] rfl) (kcons r2050 (kcons r2030 (kcons (close 5 [29,37,113,1297] rfl) (kcons (close 5 [29,37,113,997] rfl) (kcons (close 4 [19,29,37,113] rfl) (kcons r2031 (kcons (close 4 [29,37,113,503] rfl) (kcons (close 5 [11,29,37,101,113] rfl) (kcons (close 5 [29,37,113,1009] rfl) (kcons (close 5 [23,29,37,53,113] rfl) (kcons (close 4 [29,37,113,563] rfl) (kcons (close 4 [29,37,113,617] rfl) (kcons (close 5 [29,37,103,113] rfl) (kcons r2038 (kcons (close 5 [29,37,113,1237] rfl) (kcons (close 4 [29,37,113,467] rfl) (kcons (close 4 [29,37,113,677] rfl) (kcons (close 5 [29,37,113,937] rfl) (kcons (close 4 [29,37,113,521] rfl) (kcons (close 5 [29,31,37,113] rfl) (kcons (close 5 [23,29,37,59,113] rfl) noKids))))))))))))))))))))))))))))))))
theorem r2450 : Row 2842328186880 1743 8133952 8123683 := branch 2219 6 1743 [29,37,67,113] .wheel [[31],[41],[],[],[29,37],[29,37],[23,29,37,47,67,113],[19,23,29,37,67],[],[41],[29,37,67,113],[],[19,29,37,67,113],[17,29,37,53,67,113],[29,37,67,113,503],[],[29,37,67,113],[29,37,67,113,467],[31],[],[29,37,67,113,521]] (xs:=[2137,1933,1753,1993,2017,1873]) rfl rfl rfl rfl rfl (kcons (close 5 [29,37,67,113,1069] rfl) (kcons (close 5 [29,37,67,113,967] rfl) (kcons (close 5 [29,37,67,113,877] rfl) (kcons (close 5 [29,37,67,113,997] rfl) (kcons (close 5 [29,37,67,113,1009] rfl) (kcons (close 5 [29,37,67,113,937] rfl) noKids))))))
theorem r2452 : Row 2861919191040 1755 106470208 106335373 := branch 1775 6 1755 [29,37,113,877] .odds [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r2474 : Row 444577136640 195 318064 317869 := branch 2579 4 1631 [29,97,113] (.smooth [2,103,193]) [[]] (xs:=[1681]) rfl rfl rfl rfl rfl (kcons (splitChecked 24390 3 53865 [29,97,113] rfl rfl rfl (emptyBand rfl)) noKids)
theorem r2476 : Row 555145543680 243 397168 396517 := branch 1299 4 611 [11,29,113] (.smooth [2,103,241]) [[],[11,29],[11,29]] (xs:=[841]) rfl rfl rfl rfl rfl (kcons (splitChecked 1332 3 2213 [11,113,421] rfl rfl rfl (emptyBand rfl)) noKids)
theorem r2477 : Row 638071848960 279 456496 455503 := branch 842 4 459 [29,113,139] (.smooth [2,103,277]) [[],[29,113]] (xs:=[841]) rfl rfl rfl rfl rfl (kcons (close 3 [113,139,421] rfl) noKids)
theorem r2479 : Row 720998154240 315 515824 514489 := branch 779 4 387 [29,113,157] (.smooth [2,103,313]) [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r2481 : Row 831566561280 363 594928 593137 := branch 582 4 363 [29,113,181] (.smooth [2,19,103]) [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r2483 : Row 914492866560 399 654256 652123 := branch 507 4 399 [29,113,199] .odds [[29,113,199,211],[29,113,199,229],[29,61]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r2484 : Row 969777070080 423 693808 691447 := branch 472 4 423 [29,113,211] .odds [[29,113,211,229]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem band_r2493_1159 : Band 424851947520 15805504 15791863 1159 3559 := windowBand [] .wheel [[],[31],[17,29,61,79],[],[29,61,79,113,683],[],[17,19,29,61,79],[29],[29,41,61,79,113],[],[29,61,79,113],[29,61,79,113,743],[29,37,43,61,79,113],[],[41],[],[29,61,79,113,587],[],[29,61,79],[29,61,79,113,797],[43],[29,61,79,113],[29,61,79,113,431],[],[29,61],[47],[],[29,61,79,113,383],[],[29,61],[23,29,47,61,79,113],[29,61,79,113,593],[29,61,79,113],[],[29,61,79],[29],[19,23,29,61,79],[],[],[],[31],[29,61,79,113],[],[41],[29,61,79],[],[29,61,79,113,701],[17,29,61,79,101,113],[29],[29,61,79,113],[],[19,29,61,79,113],[],[],[29,61,79,113],[29,61,79,113,293],[],[37],[17,29,53,61,79,113],[29,61,79,113,503],[],[23,29,31,61,79],[],[29,61,79,113],[],[17,29,47,61,79,113],[],[23,29,53,61,79,113],[29,61,79,113],[],[29,59,61,79,113],[],[],[29,61,79,113],[29,61,79,113,563],[29,61,79],[43],[],[29,61,79,113],[29,37,61,79,113],[37],[29,61,79,113,617],[],[19,29,61,79],[29,61,79,113,827],[],[],[29,61,79],[],[31],[],[],[],[],[29,61,79,113],[],[29,61,79,113,467],[31],[29,61,79],[29,61,79,113,677],[],[53],[47],[29,61,79,113,887],[],[],[29,61,79,113,521],[29,31,37,61,79,113],[29,61,79,113],[23,29,59,61,79,113],[37],[19,29,61]] (xs:=[1681,2521,3361,2341,1297,2137,2557,1933,1321,1741,3001,2377,2797,3217,1753,2593,1993,2833,3253,1381,2221,3061,3481,2017,2857,1201,1621,3301,2677,3517,1213,2053,2473,2683,3313,1237,1657,2917,1453,1873]) rfl rfl (kcons r2078 (kcons r2091 (kcons (close 5 [29,41,61,79,113] rfl) (kcons r2088 (kcons r2072 (kcons r2086 (kcons r2092 (kcons r2082 (kcons r2073 (kcons r2079 (kcons r2100 (kcons r2089 (kcons r2096 (kcons (close 5 [29,61,79,113,1609] rfl) (kcons r2080 (kcons r2093 (kcons r2083 (kcons r2097 (kcons (close 5 [29,61,79,113,1627] rfl) (kcons (splitChecked 6242 5 7165 [29,61,79,113,691] rfl rfl rfl (emptyBand rfl)) (kcons r2087 (kcons r2101 (kcons (close 5 [29,61,79,113,1741] rfl) (kcons r2084 (kcons r2098 (kcons (splitChecked 24390 5 32121 [29,61,79,113,601] rfl rfl rfl (emptyBand rfl)) (kcons r2076 (kcons r2104 (kcons r2094 (kcons (close 5 [29,61,79,113,1759] rfl) (kcons (splitChecked 24390 5 25405 [29,61,79,113,607] rfl rfl rfl (emptyBand rfl)) (kcons r2085 (kcons r2090 (kcons r2095 (kcons (close 5 [29,61,79,113,1657] rfl) (kcons (splitChecked 12770 5 18069 [29,61,79,113,619] rfl rfl rfl (emptyBand rfl)) (kcons r2077 (kcons r2099 (kcons r2075 (kcons r2081 noKids))))))))))))))))))))))))))))))))))))))))
theorem band_r2493_3559 : Band 424851947520 15805504 15791863 3559 3722 := windowBand [] .wheel [[19,29,47,61,79],[29,41,61,79],[],[29,61,79],[17,29,61,79,107,113],[29,61,79,113,911],[],[29,61,71,79,113],[],[]] (xs:=[3613,3673,3697,3721]) rfl rfl (kcons r2109 (kcons (close 5 [29,61,79,113,167] rfl) (kcons (close 5 [29,43,61,79,113] rfl) (kcons (close 5 [29,79,113,1861] rfl) noKids))))
theorem r2493 : Row 424851947520 159 15805504 15791863 := splitChecked 3722 6 1159 [29,61,79,113] rfl rfl rfl (join band_r2493_1159 band_r2493_3559)
theorem r2494 : Row 441088327680 165 8204768 8195777 := branch 1682 5 913 [29,41,61,113] (.smooth [2,11,13,163]) [[],[29,41,61],[29,41,61],[]] (xs:=[1681,1681]) rfl rfl rfl rfl rfl (kcons r2113 (kcons r2113 noKids))
theorem r2495 : Row 522270228480 195 19429696 19390009 := branch 1290 6 489 [29,61,97,113] .wheel [[29,61,79,97],[],[29,61,97,113,263],[],[],[],[17,29,61,97,113],[],[29,61,97,113,173],[29,61,97,113,227],[],[29,61,97,113,281],[29,61,97,113,131],[],[],[],[29,47,61],[],[29,61,97,113,293],[29,61,97,113,137],[],[29,61,97,113],[],[29,31],[],[],[29,61,97,113,197],[],[],[19,29],[],[],[29,61,97,103],[]] (xs:=[841,661,877,673,1093,1117,733,1153,541,961,757,571,1201,577,997,1213,1237,613,1033]) rfl rfl rfl rfl rfl (kcons r2122 (kcons (splitChecked 842 5 1877 [29,61,97,113,331] rfl rfl rfl (emptyBand rfl)) (kcons (close 5 [29,61,97,113,439] rfl) (kcons (splitChecked 842 5 1787 [29,61,97,113,337] rfl rfl rfl (emptyBand rfl)) (kcons (close 5 [29,61,97,113,547] rfl) (kcons (close 5 [29,43,61,97,113] rfl) (kcons (splitChecked 842 5 1469 [29,61,97,113,367] rfl rfl rfl (emptyBand rfl)) (kcons (close 5 [29,61,97,113,577] rfl) (kcons r2114 (kcons r2124 (kcons (splitChecked 842 5 1381 [29,61,97,113,379] rfl rfl rfl (emptyBand rfl)) (kcons r2115 (kcons (close 5 [29,61,97,113,601] rfl) (kcons r2116 (kcons (close 5 [29,61,97,113,499] rfl) (kcons (close 5 [29,61,97,113,607] rfl) (kcons (close 5 [29,61,97,113,619] rfl) (kcons r2117 (kcons (close 5 [29,47,61,97,113] rfl) noKids)))))))))))))))))))
theorem r2496 : Row 570979368960 213 10620896 10594541 := branch 842 5 403 [29,53,61,113] (.smooth [2,11,13,211]) [[],[29,53,61,113],[],[29,53],[29,53,61]] (xs:=[841,421]) rfl rfl rfl rfl rfl (kcons (close 4 [53,61,113,421] rfl) (kcons r2133 noKids))
theorem r2497 : Row 652161269760 243 200512 199897 := branch 1118 6 327 [29,61,113] .wheel [[],[29,61,79,113],[],[],[],[],[],[29,61,113],[],[],[],[],[],[],[],[],[],[],[],[29,47,61],[],[],[],[],[29,31],[23,29,61],[],[],[],[],[19,29],[],[29,61,103,113]] (xs:=[421,841,1051,661,457,877,673,883,1093,691,487,907,1117,523,733,331,541,961,547,757,361,577,787,997,397,613]) rfl rfl rfl rfl rfl (kcons r2138 (kcons r2152 (kcons (close 4 [29,61,113,263] rfl) (kcons r2146 (kcons r2139 (kcons (close 5 [29,61,113,439] rfl) (kcons r2147 (kcons (close 4 [17,29,61,113] rfl) (kcons (close 5 [29,61,113,547] rfl) (kcons (close 4 [29,61,113,173] rfl) (kcons (splitChecked 842 3 981 [29,61,113] rfl rfl rfl (emptyBand rfl)) (kcons (close 4 [29,61,113,227] rfl) (kcons (close 5 [29,43,61,113] rfl) (kcons (splitChecked 842 4 861 [29,61,113,131] rfl rfl rfl (emptyBand rfl)) (kcons r2149 (kcons (splitChecked 12770 4 18095 [29,61,83,113] rfl rfl rfl (emptyBand rfl)) (kcons r2142 (kcons r2156 (kcons r2143 (kcons r2150 (kcons r2136 (kcons r2144 (kcons (close 4 [29,61,113,197] rfl) (kcons (close 5 [29,61,113,499] rfl) (kcons r2137 (kcons r2145 noKids))))))))))))))))))))))))))
theorem r2498 : Row 749579550720 279 27886144 27785683 := branch 842 6 279 [29,61,113,139] .wheel [[],[29,61,79,113],[],[],[],[29,61,113],[],[29,61,113,139,173],[29,61,113,139],[29,61,71,113,139],[],[29,61,113,131,139],[],[29,61,83,113,139],[],[29,47,61],[29,61,113,137,139],[],[],[],[23,29,61],[],[29,61,113,139,197],[],[],[19,29],[],[29,61,103,113]] (xs:=[421,841,661,457,673,313,733,541,757,361,571,577,373,397,613]) rfl rfl rfl rfl rfl (kcons r2165 (kcons (close 5 [61,113,139,421] rfl) (kcons (close 5 [29,61,113,139,331] rfl) (kcons r2166 (kcons (close 5 [29,61,113,139,337] rfl) (kcons r2161 (kcons (close 5 [29,61,113,139,367] rfl) (kcons (close 5 [29,61,113,139,271] rfl) (kcons (close 5 [29,61,113,139,379] rfl) (kcons (splitChecked 842 5 1187 [29,61,113,139,181] rfl rfl rfl (emptyBand rfl)) (kcons (close 4 [29,61,113,139] rfl) (kcons (close 5 [17,29,61,113,139] rfl) (kcons (splitChecked 842 5 1073 [17,29,61,113,139] rfl rfl rfl (emptyBand rfl)) (kcons (splitChecked 842 5 915 [29,61,113,139,199] rfl rfl rfl (emptyBand rfl)) (kcons (close 5 [29,61,113,139,307] rfl) noKids)))))))))))))))
theorem r2499 : Row 765815930880 285 14245088 14192687 := branch 512 5 285 [29,61,71,113] (.smooth [2,11,13,283]) [[29,61],[29,61,71]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r2500 : Row 846997831680 315 31510336 31383829 := branch 817 6 315 [29,61,113,157] .wheel [[],[29,61,79,113],[],[],[29,61,113],[],[29,61,113,157,173],[29,61,113,157],[29,61,113,131,157],[],[29,61,83,113,157],[],[29,47,61],[29,61,113,137,157],[],[],[],[23,29,61],[],[29,61,113,157,197],[],[],[19,29],[]] (xs:=[421,661,457,673,733,541,757,361,571,577,373,397,613]) rfl rfl rfl rfl rfl (kcons (close 5 [29,61,113,157,211] rfl) (kcons (close 5 [29,61,113,157,331] rfl) (kcons (close 5 [29,61,113,157,229] rfl) (kcons (close 5 [29,61,113,157,337] rfl) (kcons (close 5 [29,61,113,157,367] rfl) (kcons (close 5 [29,61,113,157,271] rfl) (kcons (close 5 [29,61,113,157,379] rfl) (kcons r2176 (kcons (close 4 [29,61,113,157] rfl) (kcons (close 5 [17,29,61,113,157] rfl) (kcons r2177 (kcons r2178 (kcons (close 5 [29,61,113,157,307] rfl) noKids)))))))))))))
theorem r2501 : Row 895706972160 333 16661216 16591451 := branch 398 5 333 [29,61,83,113] .odds [[29,61,83,113,181],[23,29],[17,29,61,83,113],[29,61,83,113,199]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r2502 : Row 976888872960 363 36342592 36181357 := branch 694 6 363 [29,61,113,181] .wheel [[],[29,61,79,113],[],[],[29,61,113],[],[29,61,113,173,181],[29,61,113,181],[29,61,113,131,181],[],[29,61,113,137,181],[],[23,29,61],[],[],[],[29,61],[]] (xs:=[421,661,457,673,541,571,577,373,397,613]) rfl rfl rfl rfl rfl (kcons (close 5 [29,61,113,181,211] rfl) (kcons (close 5 [29,61,113,181,331] rfl) (kcons (close 5 [29,61,113,181,229] rfl) (kcons (close 5 [29,61,113,181,337] rfl) (kcons (close 5 [29,61,113,181,271] rfl) (kcons (close 4 [29,61,113,181] rfl) (kcons (close 5 [17,29,61,113,181] rfl) (kcons r2189 (kcons (close 5 [29,61,113,181,199] rfl) (kcons (close 5 [29,61,113,181,307] rfl) noKids))))))))))
theorem r2503 : Row 1009361633280 375 3413696 3398249 := branch 715 6 375 [17,29,61,113] .wheel [[],[17,29,61,79],[],[],[17,29,61],[],[17,29,61,113,173],[17,29,61,113],[17,29,61,113,131],[],[17,29,61,113,137],[],[],[],[17,19],[]] (xs:=[421,661,457,673,541,571,577,397,613]) rfl rfl rfl rfl rfl (kcons (close 5 [17,29,61,113,211] rfl) (kcons (close 5 [17,29,61,113,331] rfl) (kcons (close 5 [17,29,61,113,229] rfl) (kcons (close 5 [17,29,61,113,337] rfl) (kcons (close 5 [17,29,61,113,271] rfl) (kcons (close 4 [17,29,61,113] rfl) (kcons r2204 (kcons (close 5 [17,29,61,113,199] rfl) (kcons (close 5 [17,29,61,113,307] rfl) noKids)))))))))
theorem r2504 : Row 1074307153920 399 39966784 39779503 := branch 638 6 399 [29,61,113,199] .wheel [[],[29,61,79,113],[],[29,61,113],[29,61,113,199],[29,61,113,131,199],[],[29,61,113,137,199],[],[],[19,29],[]] (xs:=[421,457,541,571,577,613]) rfl rfl rfl rfl rfl (kcons (close 5 [29,61,113,199,211] rfl) (kcons (close 5 [29,61,113,199,229] rfl) (kcons (close 5 [29,61,113,199,271] rfl) (kcons (close 4 [29,61,113,199] rfl) (kcons (close 5 [17,29,61,113,199] rfl) (kcons (close 5 [29,61,113,199,307] rfl) noKids))))))
theorem r2505 : Row 1139252674560 423 42382912 42178267 := branch 609 6 423 [29,61,113,211] .wheel [[],[29,61,113],[29,61,113,211],[29,61,113,131,211],[],[29,61,113,137,211],[],[],[19,29]] (xs:=[457,541,571,577]) rfl rfl rfl rfl rfl (kcons (close 5 [29,61,113,211,229] rfl) (kcons (close 5 [29,61,113,211,271] rfl) (kcons (close 4 [29,61,113,211] rfl) (kcons (close 5 [17,29,61,113,211] rfl) noKids))))
theorem r2506 : Row 1236670955520 459 46007104 45776413 := branch 576 6 459 [29,61,113,229] .odds [[29,61,113],[29,61,113,229],[29,61,113,131,229],[],[29,61,113,137,229],[]] (xs:=[541,571]) rfl rfl rfl rfl rfl (kcons (close 5 [29,61,113,229,271] rfl) (kcons (close 4 [29,61,113,229] rfl) noKids))
theorem r2520 : Row 651758714880 195 6061744 6039511 := branch 362 4 273 [19,29,97,113] .powers [[29,97,113,181]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r2521 : Row 813854146560 243 7569328 7533823 := branch 362 4 243 [11,19,29,113] .powers [[11,29,113,181]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r2525 : Row 572321218560 165 10645856 10614203 := branch 842 5 337 [29,41,79,113] (.smooth [2,13,157,163]) [[],[29,41],[29,41,79]] (xs:=[841]) rfl rfl rfl rfl rfl (kcons (close 4 [41,79,113,421] rfl) noKids)
theorem r2526 : Row 677656412160 195 25210432 25111651 := branch 836 6 255 [29,79,97,113] .wheel [[],[29,79,97,113],[],[],[29,79,97],[],[17,29,79],[29,79,97,113,173],[],[29,61,79,97],[29,71,79,97,113],[],[29,79,97,113,131],[],[29,79,83,97,113],[],[29,47,79],[29,79,97,113,137],[],[],[11,29,79,97,113],[23,29,79],[],[29,79,97,113,197],[11,17,29,79,97,113],[],[19,29],[],[29,79,97,103]] (xs:=[421,661,457,673,277,313,733,541,757,361,577,397,613]) rfl rfl rfl rfl rfl (kcons r2225 (kcons (close 5 [29,79,97,113,331] rfl) (kcons (close 5 [29,79,97,113,229] rfl) (kcons (close 5 [29,79,97,113,337] rfl) (kcons r2221 (kcons r2222 (kcons (close 5 [29,79,97,113,367] rfl) (kcons (close 5 [29,79,97,113,271] rfl) (kcons (close 5 [29,79,97,113,379] rfl) (kcons (splitChecked 842 5 863 [29,79,97,113,181] rfl rfl rfl (emptyBand rfl)) (kcons (close 5 [17,29,79,97,113] rfl) (kcons r2224 (kcons (close 5 [29,79,97,113,307] rfl) noKids)))))))))))))
theorem r2527 : Row 740857528320 213 13780832 13720799 := branch 387 5 229 [29,53,79,113] .odds [[11,29,53,79,113],[11],[17,29],[29,53,79,113,139],[29,53,71,79],[],[29,53,79,83],[29,53,79,113,181],[23,29],[11,17,29,53,79]] (xs:=[313]) rfl rfl rfl rfl rfl (kcons (splitChecked 842 4 851 [29,53,79,113] rfl rfl rfl (emptyBand rfl)) noKids)
theorem r2528 : Row 846192721920 243 31480384 31324843 := branch 721 6 243 [11,29,79,113] .wheel [[],[11,29,79,113],[],[],[11,29,79],[],[11,17,29],[11,29,79,113,173],[],[11,29,61,79],[11,29,71,79,113],[],[11,29,79,113,131],[11,29,79,83,113],[],[11,29,79,113,137],[],[],[11,23,29],[],[],[],[11,19],[]] (xs:=[421,661,457,673,277,313,541,361,571,577,373,397,613]) rfl rfl rfl rfl rfl (kcons (close 5 [11,29,79,113,211] rfl) (kcons (close 5 [11,29,79,113,331] rfl) (kcons (close 5 [11,29,79,113,229] rfl) (kcons (close 5 [11,29,79,113,337] rfl) (kcons r2235 (kcons r2236 (kcons (close 5 [11,29,79,113,271] rfl) (kcons r2237 (kcons (close 4 [11,29,79,113] rfl) (kcons (close 5 [11,17,29,79,113] rfl) (kcons r2238 (kcons (close 5 [11,29,79,113,199] rfl) (kcons (close 5 [11,29,79,113,307] rfl) noKids)))))))))))))
theorem r2529 : Row 972594954240 279 36182848 35984737 := branch 499 6 279 [29,79,113,139] .wheel [[],[],[29,79,113],[29,61,79,113],[29,71,79,113,139],[],[29,79,83,113,139],[],[23,29,79],[11,17,29,79,113,139],[]] (xs:=[421,457,313,361,397]) rfl rfl rfl rfl rfl (kcons (close 5 [29,79,113,139,211] rfl) (kcons (close 5 [29,79,113,139,229] rfl) (kcons r2248 (kcons (close 5 [29,79,113,139,181] rfl) (kcons (close 5 [29,79,113,139,199] rfl) noKids)))))
theorem r2531 : Row 1098997186560 315 260416 258883 := branch 670 6 315 [29,79,113] .wheel [[],[],[],[],[29,79,113],[29,61,79,113],[],[],[],[],[],[],[23,29,79],[],[],[],[19,29],[]] (xs:=[421,631,661,457,523,331,541,547,361,571,577,373,397,613]) rfl rfl rfl rfl rfl (kcons r2257 (kcons (close 3 [29,79,113] rfl) (kcons (close 5 [29,79,113,331] rfl) (kcons (close 5 [29,79,113,229] rfl) (kcons (close 4 [29,79,113,131] rfl) (kcons (close 4 [29,79,83,113] rfl) (kcons (close 5 [29,79,113,271] rfl) (kcons (close 4 [29,79,113,137] rfl) (kcons r2254 (kcons (close 4 [11,29,79,113] rfl) (kcons (close 5 [17,29,79,113] rfl) (kcons (close 5 [11,17,29,79,113] rfl) (kcons r2256 (kcons (close 5 [29,79,113,307] rfl) noKids))))))))))))))
theorem r2533 : Row 1267533496320 363 47155264 46857823 := branch 411 6 363 [29,79,113,181] .odds [[23,29,79],[11,17,29,79,113,181],[]] (xs:=[397]) rfl rfl rfl rfl rfl (kcons (close 5 [29,79,113,181,199] rfl) noKids)
theorem r2540 : Row 703554109440 195 13086944 13032629 := branch 456 5 241 [29,41,97,113] (.smooth [2,13,163,193]) [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r2542 : Row 878531297280 243 16341728 16257197 := branch 389 5 243 [11,29,41,113] .odds [[11,17],[11,29,41,113,139],[11,29,41,71],[11,29,41,113,157],[11,29,41,83],[11,29,41,113,181],[11,23],[11,17,29,41,113]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r2550 : Row 910735687680 213 16940768 16847057 := branch 262 5 213 [29,53,97,113] .odds [[11,29,53,97,113],[11]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r2551 : Row 1040224174080 243 38698816 38462149 := branch 499 6 243 [11,29,97,113] .wheel [[],[],[11,29,97],[11,17,29],[],[11,29,61,97],[11,29,71,97,113],[],[11,29,83,97,113],[],[11,23,29],[],[]] (xs:=[421,457,277,313,361,373,397]) rfl rfl rfl rfl rfl (kcons (close 5 [11,29,97,113,211] rfl) (kcons (close 5 [11,29,97,113,229] rfl) (kcons (close 5 [11,29,97,113,139] rfl) (kcons (close 5 [11,29,97,113,157] rfl) (kcons (close 5 [11,29,97,113,181] rfl) (kcons (close 5 [11,17,29,97,113] rfl) (kcons (close 5 [11,29,97,113,199] rfl) noKids)))))))
theorem r2552 : Row 1195610357760 279 44479552 44183791 := branch 381 6 279 [29,97,113,139] .odds [[29,71,97,113,139],[],[29,83,97,113,139],[],[23,29,97],[11,17,29,97,113,139]] (xs:=[313,361]) rfl rfl rfl rfl rfl (kcons (close 5 [29,97,113,139,157] rfl) (kcons (close 5 [29,97,113,139,181] rfl) noKids))
theorem r2554 : Row 1350996541440 315 50260288 49905433 := branch 353 6 315 [29,97,113,157] .odds [[29,83,97,113,157]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r2564 : Row 1492964229120 279 55541824 55115863 := branch 355 6 279 [11,29,113,139] .odds [[11,29,71,113,139],[],[11,29,83,113,139]] (xs:=[313]) rfl rfl rfl rfl rfl (kcons (close 5 [11,29,113,139,157] rfl) noKids)
theorem r2566 : Row 1686995681280 315 62760256 62253169 := branch 330 6 315 [11,29,113,157] .odds [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r2580 : Row 199803125760 75 703136 684893 := branch 114 5 75 [11,19,29,113] .odds [[11,13,19]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r2582 : Row 283441643520 75 1994944 1930153 := branch 104 6 75 [19,29,31,113] .odds [[13,19,29,31]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r2584 : Row 23370547200 27 3344 3277 := branch 114 4 49 [29,113] .odds [[],[17,29,113],[]] (xs:=[61,73]) rfl rfl rfl rfl rfl (kcons (splitChecked 114 3 251 [29,31,113] rfl rfl rfl (emptyBand rfl)) (kcons (splitChecked 114 3 151 [29,37,113] rfl rfl rfl (emptyBand rfl)) noKids))
theorem r2585 : Row 34588409856 39 84656 81925 := branch 67 4 39 [5,29,113] .odds [[5,29,113],[5,29,31,113]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r2587 : Row 45511065600 39 65120 62263 := branch 62 5 39 [19,29,113] .odds [[],[]] (xs:=[43,61]) rfl rfl rfl rfl rfl (kcons (close 3 [19,29,113] rfl) (kcons (close 4 [19,29,31,113] rfl) noKids))
theorem r2588 : Row 52891238400 45 3440 3277 := branch 52 4 45 [29,113] .odds [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r2590 : Row 48865689600 27 3496 3277 := branch 30 3 27 [29,113] .odds [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r2591 : Row 78610022400 39 3552 3277 := branch 43 5 39 [29,113] .odds [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r2592 : Row 91187625984 39 15392 14125 := branch 43 5 39 [5,113] .odds [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r2594 : Row 119983718400 39 2368 2147 := branch 46 6 39 [19,113] .odds [[]] (xs:=[43]) rfl rfl rfl rfl rfl (kcons (close 4 [11,19,113] rfl) noKids)
theorem band_r2597_1593 : Band 1498398720 55744 55709 1593 3993 := windowBand [] .wheel [[],[31],[],[],[],[],[17,19,29,47,113],[29],[],[],[11,17,29,113],[],[],[41],[],[],[],[17,29,113],[],[43],[11,17,29,41],[],[],[17,29],[47],[],[17,29,113],[],[17,29],[],[],[17,29,113,349],[],[17,29,113],[17,19,23,29,113],[],[],[],[],[17,29,37,113],[],[41],[17,29,113],[],[],[],[],[],[17,29,113,223],[],[],[],[],[17,29,113,433],[],[],[],[],[17,23,29,31,113],[],[17,29,113,409],[],[],[],[],[],[17,29,113,331],[],[],[],[],[],[17,29,113,229],[],[17,29,113],[],[17,29,113,439],[],[],[11,17,29,37,113],[37],[],[],[17,19,29,113],[],[],[17,29,113],[],[31],[],[11,17,29,61,113],[],[],[],[],[],[11,17,29],[],[],[53],[47],[],[],[],[],[17,29,113,313],[],[37],[11,17,19],[11],[53]] (xs:=[1681,2311,2521,2731,3361,2131,2341,2971,3181,2137,2347,2557,3187,1723,1933,3613,1741,2161,2371,3001,2377,2797,3217,3637,1753,2593,2803,3433,3643,3853,1993,2203,2833,3253,3673,1801,2011,2221,3061,3481,3691,1597,2017,2437,2857,3067,3697,3907,1621,2251,3301,3721,3931,2467,2677,3307,3517,2053,2473,3313,3733,3943,1657,1867,2707,2917,3547,1873,2083,2293,2713]) rfl rfl (kcons r2286 (kcons (splitChecked 4914 3 5117 [17,29,113] rfl rfl rfl (emptyBand rfl)) (kcons r2314 (kcons r2320 (kcons r2337 (kcons (splitChecked 4914 4 6293 [17,29,41,113] rfl rfl rfl (emptyBand rfl)) (kcons r2307 (kcons r2326 (kcons r2330 (kcons r2300 (kcons (splitChecked 4914 4 4949 [17,29,113,587] rfl rfl rfl (emptyBand rfl)) (kcons r2315 (kcons r2331 (kcons r2287 (kcons r2293 (kcons r2342 (kcons r2288 (kcons r2301 (kcons r2309 (kcons r2327 (kcons r2310 (kcons r2321 (kcons r2332 (kcons r2343 (kcons r2289 (kcons r2316 (kcons r2322 (kcons r2338 (kcons (close 4 [17,29,113,911] rfl) (kcons (close 5 [17,29,41,47,113] rfl) (kcons r2294 (kcons r2302 (kcons r2323 (kcons r2333 (kcons r2345 (kcons r2290 (kcons r2295 (kcons r2303 (kcons r2328 (kcons r2339 (kcons r2346 (kcons r2283 (kcons r2296 (kcons r2311 (kcons r2324 (kcons r2329 (kcons r2347 (kcons (close 4 [17,29,113,977] rfl) (kcons r2284 (kcons (splitChecked 4914 4 5437 [17,29,113,563] rfl rfl rfl (emptyBand rfl)) (kcons r2334 (kcons r2348 (kcons (close 4 [17,29,113,983] rfl) (kcons r2312 (kcons r2317 (kcons (close 4 [17,29,113,827] rfl) (kcons r2340 (kcons r2297 (kcons r2313 (kcons r2336 (kcons r2349 (kcons (close 3 [17,29,113] rfl) (kcons r2285 (kcons r2291 (kcons r2318 (kcons r2325 (kcons (close 4 [17,29,113,887] rfl) (kcons r2292 (kcons (splitChecked 4914 4 6753 [17,29,113,521] rfl rfl rfl (emptyBand rfl)) (kcons (splitChecked 4914 5 5207 [17,29,31,37,113] rfl rfl rfl (emptyBand rfl)) (kcons r2319 noKids)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
theorem band_r2597_3993 : Band 1498398720 55744 55709 3993 6039 := windowBand [] .wheel [[],[],[17,29],[],[],[],[17,23,29,113],[],[],[],[],[289],[],[17,19,29,53,113],[17,29],[],[],[],[61],[11,17,29,53],[],[],[],[],[],[],[],[17,29,113,691],[],[],[17,19,29,59,113],[17,29,113,613],[],[],[17,29,113],[],[],[],[],[],[],[17,29,113],[17,29,113,619],[],[17,29],[17,29,113,541],[],[17,19,29],[17,29,113,751],[],[],[],[17,29,113,571],[],[],[17,29,31,47,113],[],[],[],[17,23,29],[],[],[17,19,29,37],[],[],[11],[],[],[17,29,113],[],[],[],[17,29],[],[],[]] (xs:=[4201,4621,5041,5881,4021,4441,4651,4861,5281,5701,4657,5077,4243,5923,4051,4261,5101,5521,4057,5107,5737,4273,5113,5323,5953,4093,4513,4723,4933,5563,5581,4957,4561,5821,4357,4987,5197,6037,4153,4363,4993,5413,4177,4597,5227,5437,5857,4603,4813,5233,5443,5653]) rfl rfl (kcons r2360 (kcons r2371 (kcons (close 5 [17,29,113,2521] rfl) (kcons (close 5 [17,29,113,173] rfl) (kcons r2354 (kcons r2366 (kcons (close 4 [17,29,113,1163] rfl) (kcons r2376 (kcons (close 5 [17,19,29,113,139] rfl) (kcons (close 5 [17,29,113,2851] rfl) (kcons r2373 (kcons (close 5 [17,29,113,2539] rfl) (kcons (close 4 [17,29,113,1061] rfl) (kcons (close 4 [17,29,113,1481] rfl) (kcons (close 4 [17,29,113,1013] rfl) (kcons r2362 (kcons (close 5 [17,29,113,2551] rfl) (kcons (close 5 [11,17,29,113,251] rfl) (kcons r2356 (kcons (close 4 [17,29,113,1277] rfl) (kcons (close 5 [17,19,29,113,151] rfl) (kcons r2363 (kcons (close 5 [17,29,113,2557] rfl) (kcons (close 4 [11,17,29,113] rfl) (kcons (close 5 [17,29,113,229] rfl) (kcons r2357 (kcons (close 5 [17,29,37,61,113] rfl) (kcons (close 4 [17,29,113,1181] rfl) (kcons (close 5 [17,29,113,2467] rfl) (kcons (close 4 [17,29,107,113] rfl) (kcons (close 5 [17,29,113,2791] rfl) (kcons (close 5 [17,29,37,113] rfl) (kcons r2368 (kcons (close 5 [17,29,41,71,113] rfl) (kcons r2364 (kcons (close 4 [17,29,43,113] rfl) (kcons (close 5 [17,23,29,113] rfl) (kcons (close 5 [17,29,113,3019] rfl) (kcons r2358 (kcons (close 4 [17,29,113,1091] rfl) (kcons (close 5 [11,17,29,113,227] rfl) (kcons (close 5 [17,29,113,2707] rfl) (kcons r2359 (kcons r2369 (kcons (close 4 [17,29,113,1307] rfl) (kcons (close 5 [17,29,113,2719] rfl) (kcons (close 5 [17,29,101,113] rfl) (kcons (close 4 [17,29,113,1151] rfl) (kcons r2375 (kcons (close 5 [17,29,113,2617] rfl) (kcons (close 4 [17,29,113,1361] rfl) (kcons (close 5 [11,17,29,113,257] rfl) noKids))))))))))))))))))))))))))))))))))))))))))))))))))))
theorem r2597 : Row 1498398720 69 55744 55709 := splitChecked 6039 6 1593 [17,29,113] rfl rfl rfl (join band_r2597_1593 band_r2597_3993)
theorem r2598 : Row 1632583680 75 121472 121249 := branch 2355 7 545 [29,37,113] .wheel [[],[],[],[23,29],[],[31],[],[],[],[29],[],[],[],[17,29],[],[41],[],[],[],[],[],[],[],[],[29,37,67],[],[],[],[],[29,37,61],[],[],[],[29,37,83,113],[29],[],[],[31],[],[],[41],[],[],[29],[],[],[],[29,37,47,113],[],[],[],[37],[],[],[],[],[],[],[],[],[],[29,31,37],[],[],[],[],[],[],[],[],[37],[],[29,37,89,113],[],[19,29,37],[],[],[],[],[31],[11,29,37,113],[],[],[],[],[],[],[]] (xs:=[631,841,1051,1681,2311,661,1291,2131,2341,877,1297,2137,2347,673,883,1093,1303,1723,1933,691,1321,1531,1741,2161,907,1117,1747,1123,1543,1753,733,1153,1783,1993,2203,961,1171,1381,1801,2011,2221,547,757,967,1597,2017,571,1201,1621,1831,2251,577,787,997,1627,1213,2053,1237,1447,1657,1867,613,823,1033,1453,1873,2083,2293]) rfl rfl rfl rfl rfl (kcons r2410 (kcons r2418 (kcons r2426 (kcons r2448 (kcons (close 4 [17,29,37,113] rfl) (kcons r2411 (kcons r2435 (kcons (close 5 [29,37,41,113] rfl) (kcons (close 6 [29,37,113,1171] rfl) (kcons r2419 (kcons r2436 (kcons (close 6 [29,37,113,1069] rfl) (kcons (close 5 [29,37,113,587] rfl) (kcons r2412 (kcons r2420 (kcons r2427 (kcons (close 4 [29,37,113,163] rfl) (kcons (close 5 [29,37,113,431] rfl) (kcons (close 6 [29,37,113,967] rfl) (kcons r2413 (kcons r2438 (kcons (close 5 [29,37,113,383] rfl) (kcons r2450 (kcons (close 6 [23,29,37,47,113] rfl) (kcons r2421 (kcons r2428 (kcons (close 5 [19,23,29,37,113] rfl) (kcons r2429 (kcons (close 4 [29,37,113,193] rfl) (kcons r2452 (kcons r2414 (kcons r2430 (kcons (close 4 [29,37,113,223] rfl) (kcons (close 6 [29,37,113,997] rfl) (kcons (close 5 [19,29,37,113] rfl) (kcons r2422 (kcons r2431 (kcons r2439 (kcons (close 6 [17,29,37,53,113] rfl) (kcons (close 5 [29,37,113,503] rfl) (kcons (close 6 [11,29,37,101,113] rfl) (kcons r2406 (kcons r2415 (kcons r2423 (kcons r2444 (kcons (close 6 [29,37,113,1009] rfl) (kcons r2407 (kcons r2432 (kcons r2445 (kcons (close 4 [29,37,113,229] rfl) (kcons (close 5 [29,37,113,563] rfl) (kcons r2408 (kcons r2416 (kcons r2424 (kcons (close 5 [11,29,37,113] rfl) (kcons r2433 (kcons (close 6 [29,37,79,113] rfl) (kcons r2434 (kcons (close 4 [29,37,113,181] rfl) (kcons r2447 (kcons (close 5 [29,37,113,467] rfl) (kcons r2409 (kcons (splitChecked 1370 4 1605 [29,37,103,113] rfl rfl rfl (emptyBand rfl)) (kcons r2425 (kcons r2441 (kcons (close 6 [29,37,113,937] rfl) (kcons (close 5 [29,37,113,521] rfl) (kcons (close 6 [29,31,37,113] rfl) noKids))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
theorem r2599 : Row 2303508480 105 3296 3277 := branch 665 5 173 [29,113] .wheel [[],[],[29,79,113],[],[],[],[11],[29,113],[17,29],[],[29,61,113],[],[],[],[],[],[],[],[23,29],[],[],[11],[],[],[]] (xs:=[211,421,241,661,457,277,283,313,523,331,541,547,361,577,373,397,193,613]) rfl rfl rfl rfl rfl (kcons (splitChecked 842 3 951 [29,53,113] rfl rfl rfl (emptyBand rfl)) (kcons r2484 (kcons r2476 (kcons (close 4 [29,113,331] rfl) (kcons (close 4 [29,113,229] rfl) (kcons r2477 (kcons (close 3 [29,71,113] rfl) (kcons r2479 (kcons (close 3 [29,113,131] rfl) (kcons (close 3 [29,83,113] rfl) (kcons (close 4 [29,113,271] rfl) (kcons (close 3 [29,113,137] rfl) (kcons r2481 (kcons (close 4 [17,29,113] rfl) (kcons (close 4 [11,17,29,113] rfl) (kcons r2483 (kcons r2474 (kcons (close 4 [29,113,307] rfl) noKids))))))))))))))))))
theorem r2600 : Row 2706063360 123 201344 199897 := branch 705 7 139 [29,61,113] .wheel [[],[],[],[],[],[],[],[],[17,29,61,113],[],[],[],[],[],[],[],[],[],[],[],[],[],[23,29,61,113],[],[],[],[],[19,29,61],[],[]] (xs:=[211,421,631,241,661,457,463,673,691,277,487,283,313,523,331,541,547,151,361,571,157,577,163,373,397,193,613]) rfl rfl rfl rfl rfl (kcons r2496 (kcons r2505 (kcons (close 4 [29,61,79,113] rfl) (kcons r2497 (kcons (close 6 [29,61,113,331] rfl) (kcons r2506 (kcons (close 3 [29,61,113] rfl) (kcons (close 6 [29,61,113,337] rfl) (kcons (close 5 [29,61,113,173] rfl) (kcons r2498 (kcons (close 4 [29,61,113] rfl) (kcons r2499 (kcons r2500 (kcons (close 5 [29,61,113,131] rfl) (kcons r2501 (kcons (close 6 [29,61,113,271] rfl) (kcons (close 5 [29,61,113,137] rfl) (kcons (splitChecked 842 4 1635 [19,29,61,113] rfl rfl rfl (emptyBand rfl)) (kcons r2502 (kcons (close 5 [29,61,113] rfl) (kcons r2493 (kcons (close 6 [17,29,61,113] rfl) (kcons r2494 (kcons r2503 (kcons r2504 (kcons r2495 (kcons (close 6 [29,61,113,307] rfl) noKids)))))))))))))))))))))))))))
theorem r2601 : Row 3376988160 153 62816 62263 := branch 362 5 153 [19,29,113] .wheel [[19,29,53,113],[],[11],[17,19],[],[19,29,71,113],[],[19,29,83,113],[],[],[19,29,41,113],[11],[]] (xs:=[241,277,313,361,157,193]) rfl rfl rfl rfl rfl (kcons r2521 (kcons (close 4 [19,29,113,139] rfl) (kcons (close 4 [19,29,113,157] rfl) (kcons (close 4 [29,113,181] rfl) (kcons (splitChecked 362 4 401 [19,29,79,113] rfl rfl rfl (emptyBand rfl)) (kcons r2520 noKids))))))
theorem r2602 : Row 3511173120 159 261248 258883 := branch 522 7 159 [29,79,113] .wheel [[],[],[],[],[11],[],[17,29,79,113],[],[],[],[],[],[],[23,29,79,113],[],[],[11],[],[]] (xs:=[211,421,241,457,463,277,487,283,313,331,361,163,373,397,193]) rfl rfl rfl rfl rfl (kcons r2527 (kcons (close 6 [29,79,113,211] rfl) (kcons r2528 (kcons (close 6 [29,79,113,229] rfl) (kcons (close 3 [29,79,113] rfl) (kcons r2529 (kcons (close 4 [29,61,79,113] rfl) (kcons (close 5 [29,71,79,113] rfl) (kcons r2531 (kcons (close 5 [29,79,83,113] rfl) (kcons r2533 (kcons r2525 (kcons (close 6 [11,17,29,79,113] rfl) (kcons (close 6 [29,79,113,199] rfl) (kcons r2526 noKids)))))))))))))))
theorem r2603 : Row 3645358080 165 135616 134357 := branch 402 6 165 [29,41,113] .wheel [[],[],[11],[17,29,41],[],[],[],[],[],[23,29,41],[],[11],[],[]] (xs:=[211,241,277,283,313,331,361,373,397,193]) rfl rfl rfl rfl rfl (kcons (close 4 [29,41,53,113] rfl) (kcons r2542 (kcons (close 5 [29,41,113,139] rfl) (kcons (close 4 [29,41,71,113] rfl) (kcons (close 5 [29,41,113,157] rfl) (kcons (close 4 [29,41,83,113] rfl) (kcons (close 5 [29,41,113,181] rfl) (kcons (close 5 [11,17,29,41,113] rfl) (kcons (close 5 [29,41,113,199] rfl) (kcons r2540 noKids))))))))))
theorem r2604 : Row 4316282880 195 321152 317869 := branch 449 7 195 [29,97,113] .wheel [[],[],[],[11],[17,29,97,113],[],[],[],[],[],[23,29,97,113],[],[]] (xs:=[211,421,241,277,283,313,331,361,373,397]) rfl rfl rfl rfl rfl (kcons r2550 (kcons (close 6 [29,97,113,211] rfl) (kcons r2551 (kcons r2552 (kcons (close 5 [29,71,97,113] rfl) (kcons r2554 (kcons (close 5 [29,83,97,113] rfl) (kcons (close 6 [29,97,113,181] rfl) (kcons (close 6 [11,17,29,97,113] rfl) (kcons (close 6 [29,97,113,199] rfl) noKids))))))))))
theorem r2605 : Row 4718837760 213 175552 173681 := branch 330 6 213 [29,53,113] .odds [[],[11],[17,29,53],[],[],[]] (xs:=[241,277,283,313]) rfl rfl rfl rfl rfl (kcons (close 5 [11,29,53,113] rfl) (kcons (close 5 [29,53,113,139] rfl) (kcons (close 4 [29,53,71,113] rfl) (kcons (close 5 [29,53,113,157] rfl) noKids))))
theorem r2606 : Row 5389762560 243 401024 396517 := branch 431 7 243 [11,29,113] .wheel [[],[11,17,29,113],[],[],[],[],[],[11,23,29,113],[],[]] (xs:=[421,277,283,313,331,361,373,397]) rfl rfl rfl rfl rfl (kcons (close 6 [11,29,113,211] rfl) (kcons r2564 (kcons (close 5 [11,29,71,113] rfl) (kcons r2566 (kcons (close 5 [11,29,83,113] rfl) (kcons (close 6 [11,29,113,181] rfl) (kcons (close 6 [11,17,29,113] rfl) (kcons (close 6 [11,29,113,199] rfl) noKids))))))))
theorem r2608 : Row 6194872320 279 460928 455503 := branch 380 7 279 [29,113,139] .odds [[],[],[],[],[23,29,113,139],[]] (xs:=[283,313,331,361,373]) rfl rfl rfl rfl rfl (kcons (close 5 [29,71,113,139] rfl) (kcons (close 6 [29,113,139,157] rfl) (kcons (close 5 [29,83,113,139] rfl) (kcons (close 6 [29,113,139,181] rfl) (kcons (close 6 [11,17,29,113,139] rfl) noKids)))))
theorem r2609 : Row 6329057280 285 235456 232667 := branch 287 6 285 [29,71,113] .odds [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r2610 : Row 6999982080 315 520832 514489 := branch 365 7 315 [29,113,157] .odds [[],[]] (xs:=[331,361]) rfl rfl rfl rfl rfl (kcons (close 5 [29,83,113,157] rfl) (kcons (close 6 [29,113,157,181] rfl) noKids))
theorem r2618 : Row 2737029120 45 712768 684893 := branch 106 6 45 [11,19,29,113] .odds [[],[11,17,19,29,113],[],[11,13,19,29]] (xs:=[61,73]) rfl rfl rfl rfl rfl (kcons (close 5 [11,19,29,31,113] rfl) (kcons r2580 noKids))
theorem r2619 : Row 3882762240 63 2022272 1930153 := branch 91 7 63 [19,29,31,113] .odds [[],[]] (xs:=[67,73]) rfl rfl rfl rfl rfl (kcons (close 5 [17,19,29,31,113] rfl) (kcons r2582 noKids))
theorem r2621 : Row 4646584320 75 65408 62263 := branch 110 7 75 [19,29,113] .odds [[]] (xs:=[103]) rfl rfl rfl rfl rfl (kcons (close 4 [13,19,29,113] rfl) noKids)
theorem r2622 : Row 4512399360 63 1175104 1117457 := branch 64 6 63 [11,29,31,113] .odds [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r2627 : Row 5083054080 45 5294848 4794251 := branch 50 8 45 [7,11,19,29,113] .odds [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r2628 : Row 934821888 21 86944 81925 := branch 48 5 21 [5,29,113] .odds [[],[],[]] (xs:=[25,37,43]) rfl rfl rfl rfl rfl (kcons r2584 (kcons r2585 (kcons (close 3 [5,29,113] rfl) noKids)))
theorem r2629 : Row 1230028800 27 3520 3277 := branch 65 6 27 [29,113] .odds [[29,113],[],[],[]] (xs:=[37,43,61]) rfl rfl rfl rfl rfl (kcons r2587 (kcons r2588 (kcons (close 5 [29,31,113] rfl) noKids)))
theorem r2631 : Row 1797734400 27 46816 42601 := branch 30 5 27 [13,29,113] .odds [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r2632 : Row 1954627584 25 90896 81925 := branch 26 4 25 [5,29,113] .odds [[]] (xs:=[25]) rfl rfl rfl rfl rfl (kcons r2590 noKids)
theorem r2633 : Row 2124595200 27 3648 3277 := branch 41 6 27 [29,113] .odds [[29,113],[]] (xs:=[37]) rfl rfl rfl rfl rfl (kcons r2591 noKids)
theorem r2634 : Row 2464530432 31 15808 14125 := branch 42 6 31 [5,113] .odds [[5,113],[]] (xs:=[37]) rfl rfl rfl rfl rfl (kcons r2592 noKids)
theorem r2635 : Row 2571878400 27 3680 3277 := branch 30 5 27 [29,113] .odds [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r2636 : Row 3242803200 31 128 113 := branch 52 7 31 [113] .odds [[],[],[]] (xs:=[31,37,43]) rfl rfl rfl rfl rfl (kcons (close 2 [113] rfl) (kcons r2594 (kcons (close 5 [11,113] rfl) noKids)))
theorem r2642 : Row 3338649600 27 26752 22939 := branch 32 7 27 [7,29,113] .odds [[7,29,113]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r2645 : Row 1394032640 19 311168 265437 := branch 30 7 19 [3,29,113] .odds [[]] (xs:=[23]) rfl rfl rfl rfl rfl (kcons (close 4 [3,29,113] rfl) noKids)
theorem r2653 : Row 22364160 15 3328 3277 := branch 423 8 65 [29,113] .wheel [[],[],[],[11],[],[],[],[],[],[],[],[],[],[29,113],[],[],[],[],[],[],[11],[],[]] (xs:=[211,421,241,271,67,277,73,283,103,313,121,331,151,361,157,367,163,373,397,193]) rfl rfl rfl rfl rfl (kcons r2605 (kcons (close 7 [29,113,211] rfl) (kcons r2606 (kcons (close 4 [17,29,113] rfl) (kcons r2597 (kcons r2608 (kcons r2598 (kcons r2609 (kcons r2599 (kcons r2610 (kcons r2600 (kcons (close 6 [29,83,113] rfl) (kcons r2601 (kcons (close 7 [29,113,181] rfl) (kcons r2602 (kcons (close 4 [23,29,113] rfl) (kcons r2603 (kcons (close 7 [11,17,29,113] rfl) (kcons (close 7 [29,113,199] rfl) (kcons r2604 noKids))))))))))))))))))))
theorem r2654 : Row 53329920 33 3472 3277 := branch 42 4 33 [29,113] .odds [[]] (xs:=[37]) rfl rfl rfl rfl rfl (kcons (close 3 [19,29,113] rfl) noKids)
theorem r2655 : Row 63651840 39 66304 62263 := branch 100 8 39 [19,29,113] .odds [[],[],[],[]] (xs:=[43,61,67,73]) rfl rfl rfl rfl rfl (kcons r2618 (kcons r2619 (kcons (close 6 [17,19,29,113] rfl) (kcons r2621 noKids))))
theorem r2656 : Row 73973760 45 38528 36047 := branch 83 7 45 [11,29,113] .odds [[],[],[]] (xs:=[61,67,73]) rfl rfl rfl rfl rfl (kcons r2622 (kcons (close 5 [11,17,29,113] rfl) (kcons (close 6 [11,29,37,113] rfl) noKids)))
theorem r2657 : Row 104939520 63 109312 101587 := branch 80 8 63 [29,31,113] .odds [[],[]] (xs:=[67,73]) rfl rfl rfl rfl rfl (kcons (close 6 [17,29,31,113] rfl) (kcons (close 7 [29,31,37,113] rfl) noKids))
theorem r2659 : Row 125583360 75 130816 121249 := branch 77 8 75 [29,37,113] .odds [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r2660 : Row 99041280 33 25792 22939 := branch 34 6 33 [7,29,113] .odds [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r2661 : Row 118210560 39 492544 435841 := branch 56 10 39 [7,19,29,113] .odds [[]] (xs:=[43]) rfl rfl rfl rfl rfl (kcons r2627 noKids)
theorem r2662 : Row 137379840 45 286208 252329 := branch 50 9 45 [7,11,29,113] .odds [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r2664 : Row 49201152 15 18304 16385 := branch 43 7 15 [5,29,113] .odds [[],[],[5,29,113],[]] (xs:=[19,25,37]) rfl rfl rfl rfl rfl (kcons r2628 (kcons r2629 (kcons (close 6 [5,19,29,113] rfl) noKids)))
theorem r2665 : Row 71909376 21 93632 81925 := branch 30 6 21 [5,29,113] .odds [[]] (xs:=[25]) rfl rfl rfl rfl rfl (kcons r2631 noKids)
theorem r2666 : Row 94617600 27 49280 42601 := branch 31 7 27 [13,29,113] .odds [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r2667 : Row 84983808 21 94848 81925 := branch 31 7 21 [5,29,113] .odds [[],[],[]] (xs:=[23,25,29]) rfl rfl rfl rfl rfl (kcons r2632 (kcons r2633 (kcons r2634 noKids)))
theorem r2668 : Row 102875136 25 19136 16385 := branch 29 6 25 [5,29,113] .odds [[]] (xs:=[25]) rfl rfl rfl rfl rfl (kcons r2635 noKids)
theorem r2669 : Row 111820800 27 3840 3277 := branch 40 8 27 [29,113] .odds [[],[],[]] (xs:=[29,31,37]) rfl rfl rfl rfl rfl (kcons r2636 (kcons (close 3 [29,113] rfl) (kcons (close 7 [19,29,113] rfl) noKids)))
theorem r2670 : Row 129712128 31 3328 2825 := branch 41 8 31 [5,113] .odds [[],[]] (xs:=[31,37]) rfl rfl rfl rfl rfl (kcons (close 3 [5,113] rfl) (kcons (close 7 [5,19,113] rfl) noKids))
theorem r2673 : Row 163430400 27 51072 42601 := branch 30 7 27 [13,29,113] .odds [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r2675 : Row 249446400 31 1792 1469 := branch 33 8 31 [13,113] .odds [[]] (xs:=[31]) rfl rfl rfl rfl rfl (kcons (close 3 [13,113] rfl) noKids)
theorem r2677 : Row 133545984 21 695552 573475 := branch 30 8 21 [5,7,29,113] .odds [[]] (xs:=[25]) rfl rfl rfl rfl rfl (kcons r2642 noKids)
theorem r2678 : Row 175718400 27 28160 22939 := branch 34 9 27 [7,29,113] .odds [[]] (xs:=[31]) rfl rfl rfl rfl rfl (kcons (close 4 [7,29,113] rfl) noKids)
theorem r2679 : Row 256819200 27 53504 42601 := branch 28 8 27 [13,29,113] .odds [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r2681 : Row 303513600 27 29184 22939 := branch 30 9 27 [7,29,113] .odds [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r2683 : Row 463257600 31 1024 791 := branch 35 10 31 [7,113] .odds [[]] (xs:=[31]) rfl rfl rfl rfl rfl (kcons (close 5 [7,113] rfl) noKids)
theorem r2684 : Row 82001920 15 36608 29493 := branch 30 8 15 [3,29,113] .odds [[],[]] (xs:=[17,23]) rfl rfl rfl rfl rfl (kcons r2645 (kcons (close 5 [3,29,113] rfl) noKids))
theorem r2685 : Row 107233280 19 335104 265437 := branch 28 8 19 [3,29,113] .odds [[]] (xs:=[23]) rfl rfl rfl rfl rfl (kcons (close 5 [3,29,113] rfl) noKids)
theorem r2688 : Row 126730240 19 113152 88479 := branch 30 9 19 [3,29,113] .odds [[]] (xs:=[23]) rfl rfl rfl rfl rfl (kcons (close 6 [3,29,113] rfl) noKids)
theorem r2692 : Row 199147520 19 2489344 1858059 := branch 28 10 19 [3,7,29,113] .odds [[]] (xs:=[23]) rfl rfl rfl rfl rfl (kcons (close 7 [3,7,29,113] rfl) noKids)
theorem r2698 : Row 147603456 15 109824 81925 := branch 24 8 15 [5,29,113] .odds [[],[]] (xs:=[19,23]) rfl rfl rfl rfl rfl (kcons (close 6 [5,29,113] rfl) (kcons (close 5 [5,29,113] rfl) noKids))
theorem r2700 : Row 228114432 19 113152 81925 := branch 25 9 19 [5,29,113] .odds [[]] (xs:=[19]) rfl rfl rfl rfl rfl (kcons (close 7 [5,29,113] rfl) noKids)
theorem r2706 : Row 1720320 9 3584 3277 := branch 88 9 11 [29,113] .odds [[],[],[],[],[],[],[]] (xs:=[13,31,37,43,61,67,73]) rfl rfl rfl rfl rfl (kcons r2653 (kcons r2654 (kcons r2655 (kcons r2656 (kcons r2657 (kcons (close 7 [17,29,113] rfl) (kcons r2659 noKids)))))))
theorem r2707 : Row 3194880 15 26624 22939 := branch 59 11 15 [7,29,113] .odds [[],[],[]] (xs:=[31,37,43]) rfl rfl rfl rfl rfl (kcons r2660 (kcons r2661 (kcons r2662 noKids)))
theorem r2709 : Row 9093120 39 75776 62263 := branch 44 11 39 [19,29,113] .odds [[]] (xs:=[43]) rfl rfl rfl rfl rfl (kcons (close 9 [11,19,29,113] rfl) noKids)
theorem r2711 : Row 3784704 13 19712 16385 := branch 30 8 13 [5,29,113] .odds [[],[],[]] (xs:=[13,19,25]) rfl rfl rfl rfl rfl (kcons r2664 (kcons r2665 (kcons r2666 noKids)))
theorem r2712 : Row 4472832 15 19968 16385 := branch 33 9 15 [5,29,113] .odds [[],[],[],[],[]] (xs:=[19,23,25,29,31]) rfl rfl rfl rfl rfl (kcons r2667 (kcons r2668 (kcons r2669 (kcons r2670 (kcons (close 4 [5,29,113] rfl) noKids)))))
theorem r2713 : Row 6537216 21 102144 81925 := branch 29 8 21 [5,29,113] .odds [[],[]] (xs:=[23,25]) rfl rfl rfl rfl rfl (kcons (close 5 [5,29,113] rfl) (kcons r2673 noKids))
theorem r2714 : Row 7913472 25 20608 16385 := branch 26 7 25 [5,29,113] .odds [[]] (xs:=[25]) rfl rfl rfl rfl rfl (kcons (close 6 [13,29,113] rfl) noKids)
theorem r2715 : Row 8601600 27 53760 42601 := branch 30 9 27 [13,29,113] .odds [[]] (xs:=[29]) rfl rfl rfl rfl rfl (kcons r2675 noKids)
theorem r2716 : Row 9977856 31 3584 2825 := branch 32 9 31 [5,113] .odds [[]] (xs:=[31]) rfl rfl rfl rfl rfl (kcons (close 4 [5,113] rfl) noKids)
theorem r2717 : Row 7028736 15 146432 114695 := branch 30 10 15 [5,7,29,113] .odds [[],[]] (xs:=[19,25]) rfl rfl rfl rfl rfl (kcons r2677 (kcons r2678 noKids))
theorem r2718 : Row 10272768 21 107008 81925 := branch 28 9 21 [5,29,113] .odds [[]] (xs:=[25]) rfl rfl rfl rfl rfl (kcons r2679 noKids)
theorem r2719 : Row 13516800 27 56320 42601 := branch 30 10 27 [13,29,113] .odds [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r2720 : Row 12140544 21 758784 573475 := branch 29 10 21 [5,7,29,113] .odds [[],[]] (xs:=[23,25]) rfl rfl rfl rfl rfl (kcons (close 7 [5,7,29,113] rfl) (kcons r2681 noKids))
theorem r2721 : Row 14696448 25 153088 114695 := branch 26 9 25 [5,7,29,113] .odds [[]] (xs:=[25]) rfl rfl rfl rfl rfl (kcons (close 8 [7,29,113] rfl) noKids)
theorem r2722 : Row 15974400 27 30720 22939 := branch 31 11 27 [7,29,113] .odds [[]] (xs:=[29]) rfl rfl rfl rfl rfl (kcons r2683 noKids)
theorem r2726 : Row 6307840 13 39424 29493 := branch 28 9 13 [3,29,113] .odds [[],[],[],[]] (xs:=[13,17,23,27]) rfl rfl rfl rfl rfl (kcons r2684 (kcons r2685 (kcons (close 6 [3,29,113] rfl) (kcons (close 7 [29,113] rfl) noKids))))
theorem r2727 : Row 7454720 15 13312 9831 := branch 28 10 15 [3,29,113] .odds [[],[]] (xs:=[17,23]) rfl rfl rfl rfl rfl (kcons r2688 (kcons (close 7 [3,29,113] rfl) noKids))
theorem r2728 : Row 9748480 19 121856 88479 := branch 28 10 19 [3,29,113] .odds [[],[]] (xs:=[23,27]) rfl rfl rfl rfl rfl (kcons (close 7 [3,29,113] rfl) (kcons (close 8 [29,113] rfl) noKids))
theorem r2730 : Row 11714560 15 292864 206451 := branch 28 11 15 [3,7,29,113] .odds [[],[],[]] (xs:=[17,23,27]) rfl rfl rfl rfl rfl (kcons r2692 (kcons (close 8 [3,7,29,113] rfl) (kcons (close 9 [7,29,113] rfl) noKids)))
theorem r2731 : Row 15319040 19 382976 265437 := branch 26 11 19 [3,29,113] .odds [[]] (xs:=[23]) rfl rfl rfl rfl rfl (kcons (close 8 [3,29,113] rfl) noKids)
theorem r2733 : Row 18104320 19 905216 619353 := branch 28 12 19 [3,7,29,113] .odds [[],[]] (xs:=[23,27]) rfl rfl rfl rfl rfl (kcons (close 9 [3,7,29,113] rfl) (kcons (close 10 [7,29,113] rfl) noKids))
theorem r2736 : Row 11354112 13 118272 81925 := branch 21 9 13 [5,29,113] .odds [[],[]] (xs:=[13,19]) rfl rfl rfl rfl rfl (kcons r2698 (kcons (close 7 [5,29,113] rfl) noKids))
theorem r2737 : Row 13418496 15 119808 81925 := branch 23 10 15 [5,29,113] .odds [[],[]] (xs:=[17,19]) rfl rfl rfl rfl rfl (kcons r2700 (kcons (close 8 [5,29,113] rfl) noKids))
theorem r2738 : Row 17547264 19 121856 81925 := branch 22 10 19 [5,29,113] .odds [[]] (xs:=[19]) rfl rfl rfl rfl rfl (kcons (close 8 [5,29,113] rfl) noKids)
theorem r2740 : Row 16400384 15 73216 49155 := branch 18 9 15 [3,5,29,113] .odds [[3],[]] (xs:=[17]) rfl rfl rfl rfl rfl (kcons (close 8 [3,5,29,113] rfl) noKids)
theorem r2743 : Row 21086208 15 878592 573475 := branch 22 11 15 [5,7,29,113] .odds [[]] (xs:=[19]) rfl rfl rfl rfl rfl (kcons (close 9 [5,7,29,113] rfl) noKids)
theorem r2745 : Row 32587776 19 905216 573475 := branch 23 12 19 [5,7,29,113] .odds [[]] (xs:=[19]) rfl rfl rfl rfl rfl (kcons (close 10 [5,7,29,113] rfl) noKids)
theorem r2749 : Row 245760 7 4096 3277 := branch 47 12 7 [29,113] .odds [[],[],[],[],[]] (xs:=[7,13,31,37,43]) rfl rfl rfl rfl rfl (kcons r2706 (kcons r2707 (kcons (close 7 [29,113] rfl) (kcons r2709 (kcons (close 10 [11,29,113] rfl) noKids)))))
theorem r2750 : Row 344064 9 21504 16385 := branch 30 10 9 [5,29,113] .odds [[],[],[],[],[],[]] (xs:=[11,13,19,23,25,29]) rfl rfl rfl rfl rfl (kcons r2711 (kcons r2712 (kcons r2713 (kcons r2714 (kcons r2715 (kcons r2716 noKids))))))
theorem r2751 : Row 540672 13 22528 16385 := branch 30 11 13 [5,29,113] .odds [[],[],[]] (xs:=[13,19,25]) rfl rfl rfl rfl rfl (kcons r2717 (kcons r2718 (kcons r2719 noKids)))
theorem r2752 : Row 638976 15 159744 114695 := branch 30 12 15 [5,7,29,113] .odds [[],[],[],[]] (xs:=[19,23,25,29]) rfl rfl rfl rfl rfl (kcons r2720 (kcons r2721 (kcons r2722 (kcons (close 11 [5,7,113] rfl) noKids))))
theorem r2753 : Row 933888 21 116736 81925 := branch 26 11 21 [5,29,113] .odds [[],[]] (xs:=[23,25]) rfl rfl rfl rfl rfl (kcons (close 8 [5,29,113] rfl) (kcons (close 10 [13,29,113] rfl) noKids))
theorem r2755 : Row 1228800 27 61440 42601 := branch 28 12 27 [13,29,113] .odds [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r2756 : Row 573440 9 14336 9831 := branch 27 11 9 [3,29,113] .odds [[],[],[],[]] (xs:=[11,13,17,23]) rfl rfl rfl rfl rfl (kcons r2726 (kcons r2727 (kcons r2728 (kcons (close 8 [3,29,113] rfl) noKids))))
theorem r2757 : Row 901120 13 45056 29493 := branch 26 12 13 [3,29,113] .odds [[],[],[]] (xs:=[13,17,23]) rfl rfl rfl rfl rfl (kcons r2730 (kcons r2731 (kcons (close 9 [3,29,113] rfl) noKids)))
theorem r2758 : Row 1064960 15 106496 68817 := branch 27 13 15 [3,7,29,113] .odds [[],[3],[]] (xs:=[17,23]) rfl rfl rfl rfl rfl (kcons r2733 (kcons (close 10 [3,7,29,113] rfl) noKids))
theorem r2759 : Row 1392640 19 139264 88479 := branch 27 13 19 [3,29,113] .odds [[]] (xs:=[23]) rfl rfl rfl rfl rfl (kcons (close 10 [3,29,113] rfl) noKids)
theorem r2761 : Row 1032192 11 129024 81925 := branch 21 11 11 [5,29,113] .odds [[],[],[],[]] (xs:=[11,13,17,19]) rfl rfl rfl rfl rfl (kcons r2736 (kcons r2737 (kcons r2738 (kcons (close 9 [5,29,113] rfl) noKids))))
theorem r2762 : Row 1261568 13 78848 49155 := branch 17 10 13 [3,5,29,113] .odds [[],[3]] (xs:=[13]) rfl rfl rfl rfl rfl (kcons r2740 noKids)
theorem r2763 : Row 1490944 15 26624 16385 := branch 20 11 15 [5,29,113] .odds [[3],[],[]] (xs:=[17,19]) rfl rfl rfl rfl rfl (kcons (close 10 [3,5,29,113] rfl) (kcons (close 9 [5,29,113] rfl) noKids))
theorem r2765 : Row 1622016 13 135168 81925 := branch 21 12 13 [5,29,113] .odds [[],[]] (xs:=[13,19]) rfl rfl rfl rfl rfl (kcons r2743 (kcons (close 10 [5,29,113] rfl) noKids))
theorem r2766 : Row 1916928 15 958464 573475 := branch 22 13 15 [5,7,29,113] .odds [[],[]] (xs:=[17,19]) rfl rfl rfl rfl rfl (kcons r2745 (kcons (close 11 [5,7,29,113] rfl) noKids))
theorem r2767 : Row 2506752 19 139264 81925 := branch 22 13 19 [5,29,113] .odds [[]] (xs:=[19]) rfl rfl rfl rfl rfl (kcons (close 11 [5,29,113] rfl) noKids)
theorem r2769 : Row 2342912 15 585728 344085 := branch 18 12 15 [3,5,7,29,113] .odds [[3],[]] (xs:=[17]) rfl rfl rfl rfl rfl (kcons (close 11 [3,5,7,29,113] rfl) noKids)
theorem r2772 : Row 49152 5 24576 16385 := branch 28 13 5 [5,29,113] .odds [[],[],[],[],[],[],[]] (xs:=[5,7,11,13,19,23,25]) rfl rfl rfl rfl rfl (kcons r2749 (kcons r2750 (kcons r2751 (kcons r2752 (kcons r2753 (kcons (close 10 [5,29,113] rfl) (kcons r2755 noKids)))))))
theorem r2773 : Row 81920 7 16384 9831 := branch 25 14 7 [3,29,113] .odds [[],[],[],[],[3],[]] (xs:=[7,11,13,17,23]) rfl rfl rfl rfl rfl (kcons r2756 (kcons r2757 (kcons r2758 (kcons r2759 (kcons (close 11 [3,29,113] rfl) noKids)))))
theorem r2774 : Row 114688 9 28672 16385 := branch 19 12 9 [5,29,113] .odds [[],[],[],[3],[]] (xs:=[9,11,13,17]) rfl rfl rfl rfl rfl (kcons r2761 (kcons r2762 (kcons r2763 (kcons (close 11 [3,5,29,113] rfl) noKids))))
theorem r2775 : Row 147456 11 147456 81925 := branch 22 14 11 [5,29,113] .odds [[],[],[],[]] (xs:=[11,13,17,19]) rfl rfl rfl rfl rfl (kcons r2765 (kcons r2766 (kcons r2767 (kcons (close 12 [5,29,113] rfl) noKids))))
theorem r2776 : Row 180224 13 90112 49155 := branch 18 13 13 [3,5,29,113] .odds [[],[3],[]] (xs:=[13,17]) rfl rfl rfl rfl rfl (kcons r2769 (kcons (close 12 [3,5,29,113] rfl) noKids))
theorem r2777 : Row 212992 15 212992 114695 := branch 19 14 15 [5,7,29,113] .odds [[3],[]] (xs:=[17]) rfl rfl rfl rfl rfl (kcons (close 13 [3,5,7,29,113] rfl) noKids)
theorem row_14 : Row 16384 3 32768 16385 := branch 20 15 3 [5,29,113] .odds [[],[],[],[],[],[],[3],[],[]] (xs:=[3,5,7,9,11,13,17,19]) rfl rfl rfl rfl rfl (kcons r2772 (kcons r2773 (kcons r2774 (kcons r2775 (kcons r2776 (kcons r2777 (kcons (close 14 [3,5,29,113] rfl) (kcons (close 13 [5,29,113] rfl) noKids))))))))
end Codex1052Replay.Layer14
namespace Codex1052Replay.Layer15
open Erdos1052Residual Codex1052Coverage
theorem noKids {M u v : ℕ} : Kids M u v [] := knil M u v
theorem r4 : Row 52973240320 21 268736 241299 := branch 39 6 21 [3,331] .odds [[],[3,331],[]] (xs:=[23,37]) rfl rfl rfl rfl rfl (kcons (close 3 [3,331] rfl) (kcons (close 5 [3,331] rfl) noKids))
theorem r5 : Row 64125501440 25 813280 723897 := branch 27 5 25 [3,331] .odds [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r6 : Row 80853893120 31 820352 723897 := branch 41 7 31 [3,331] .odds [[],[]] (xs:=[31,37]) rfl rfl rfl rfl rfl (kcons (close 2 [3,331] rfl) (kcons (close 6 [3,19,331] rfl) noKids))
theorem r15 : Row 2788065280 19 282880 241299 := branch 39 8 19 [3,331] .odds [[],[],[],[],[]] (xs:=[19,23,29,31,37]) rfl rfl rfl rfl rfl (kcons r4 (kcons r5 (kcons r6 (kcons (close 3 [3,331] rfl) (kcons (close 7 [3,19,331] rfl) noKids)))))
theorem r16 : Row 3116072960 21 31616 26811 := branch 33 7 21 [3,331] .odds [[],[]] (xs:=[23,31]) rfl rfl rfl rfl rfl (kcons (close 4 [3,331] rfl) (kcons (close 2 [3,331] rfl) noKids))
theorem r18 : Row 4756111360 31 96512 80433 := branch 34 8 31 [3,331] .odds [[]] (xs:=[31]) rfl rfl rfl rfl rfl (kcons (close 3 [3,331] rfl) noKids)
theorem r20 : Row 4074864640 21 289408 241299 := branch 28 7 21 [3,331] .odds [[]] (xs:=[23]) rfl rfl rfl rfl rfl (kcons (close 4 [3,331] rfl) noKids)
theorem r24 : Row 4815749120 21 1074944 884763 := branch 28 8 21 [3,11,331] .odds [[]] (xs:=[23]) rfl rfl rfl rfl rfl (kcons (close 5 [3,11,331] rfl) noKids)
theorem r29 : Row 7567605760 21 2149888 1689093 := branch 28 9 21 [3,7,331] .odds [[]] (xs:=[23]) rfl rfl rfl rfl rfl (kcons (close 6 [3,7,331] rfl) noKids)
theorem r36 : Row 164003840 15 33280 26811 := branch 35 9 15 [3,331] .odds [[],[],[],[],[]] (xs:=[17,19,23,29,31]) rfl rfl rfl rfl rfl (kcons r15 (kcons r16 (kcons (close 6 [3,331] rfl) (kcons r18 (kcons (close 4 [3,331] rfl) noKids)))))
theorem r37 : Row 214466560 19 304640 241299 := branch 31 9 19 [3,331] .odds [[],[],[]] (xs:=[19,23,29]) rfl rfl rfl rfl rfl (kcons r20 (kcons (close 6 [3,331] rfl) (kcons (close 8 [3,331] rfl) noKids)))
theorem r38 : Row 239697920 21 34048 26811 := branch 27 8 21 [3,331] .odds [[]] (xs:=[23]) rfl rfl rfl rfl rfl (kcons (close 5 [3,331] rfl) noKids)
theorem r40 : Row 253460480 19 1131520 884763 := branch 30 10 19 [3,11,331] .odds [[],[],[]] (xs:=[19,23,29]) rfl rfl rfl rfl rfl (kcons r24 (kcons (close 7 [3,11,331] rfl) (kcons (close 9 [3,11,331] rfl) noKids)))
theorem r41 : Row 283279360 21 126464 98307 := branch 28 9 21 [3,11,331] .odds [[]] (xs:=[23]) rfl rfl rfl rfl rfl (kcons (close 6 [3,11,331] rfl) noKids)
theorem r43 : Row 370442240 21 1157632 884763 := branch 24 9 21 [3,11,331] .odds [[]] (xs:=[23]) rfl rfl rfl rfl rfl (kcons (close 6 [3,11,331] rfl) noKids)
theorem r46 : Row 398295040 19 2263040 1689093 := branch 30 11 19 [3,7,331] .odds [[],[],[]] (xs:=[19,23,29]) rfl rfl rfl rfl rfl (kcons r29 (kcons (close 8 [3,7,331] rfl) (kcons (close 10 [3,7,331] rfl) noKids)))
theorem r47 : Row 445153280 21 252928 187677 := branch 27 10 21 [3,7,331] .odds [[]] (xs:=[23]) rfl rfl rfl rfl rfl (kcons (close 7 [3,7,331] rfl) noKids)
theorem r49 : Row 582123520 21 330752 241299 := branch 26 10 21 [3,331] .odds [[]] (xs:=[23]) rfl rfl rfl rfl rfl (kcons (close 7 [3,331] rfl) noKids)
theorem r52 : Row 687964160 21 8599552 6193341 := branch 24 11 21 [3,7,11,331] .odds [[]] (xs:=[23]) rfl rfl rfl rfl rfl (kcons (close 8 [3,7,11,331] rfl) noKids)
theorem r55 : Row 509902848 21 126464 91025 := branch 22 9 21 [5,11,331] .odds [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r56 : Row 557613056 19 113152 80433 := branch 21 9 19 [3,331] .odds [[]] (xs:=[19]) rfl rfl rfl rfl rfl (kcons (close 7 [3,5,331] rfl) noKids)
theorem r61 : Row 12615680 13 35840 26811 := branch 29 10 13 [3,331] .odds [[],[],[],[]] (xs:=[13,17,19,23]) rfl rfl rfl rfl rfl (kcons r36 (kcons r37 (kcons r38 (kcons (close 7 [3,331] rfl) noKids))))
theorem r62 : Row 14909440 15 133120 98307 := branch 29 11 15 [3,11,331] .odds [[],[],[]] (xs:=[17,19,23]) rfl rfl rfl rfl rfl (kcons r40 (kcons r41 (kcons (close 8 [3,11,331] rfl) noKids)))
theorem r63 : Row 19496960 19 1218560 884763 := branch 26 11 19 [3,11,331] .odds [[],[]] (xs:=[19,23]) rfl rfl rfl rfl rfl (kcons r43 (kcons (close 8 [3,11,331] rfl) noKids))
theorem r64 : Row 21790720 21 136192 98307 := branch 25 10 21 [3,11,331] .odds [[]] (xs:=[23]) rfl rfl rfl rfl rfl (kcons (close 7 [3,11,331] rfl) noKids)
theorem r66 : Row 23429120 15 266240 187677 := branch 29 12 15 [3,7,331] .odds [[],[],[]] (xs:=[17,19,23]) rfl rfl rfl rfl rfl (kcons r46 (kcons r47 (kcons (close 9 [3,7,331] rfl) noKids)))
theorem r67 : Row 30638080 19 348160 241299 := branch 28 12 19 [3,331] .odds [[],[]] (xs:=[19,23]) rfl rfl rfl rfl rfl (kcons r49 (kcons (close 9 [3,331] rfl) noKids))
theorem r68 : Row 34242560 21 38912 26811 := branch 25 11 21 [3,331] .odds [[]] (xs:=[23]) rfl rfl rfl rfl rfl (kcons (close 8 [3,331] rfl) noKids)
theorem r70 : Row 36208640 19 9052160 6193341 := branch 26 13 19 [3,7,11,331] .odds [[],[]] (xs:=[19,23]) rfl rfl rfl rfl rfl (kcons r52 (kcons (close 10 [3,7,11,331] rfl) noKids))
theorem r71 : Row 40468480 21 1011712 688149 := branch 25 12 21 [3,7,11,331] .odds [[]] (xs:=[23]) rfl rfl rfl rfl rfl (kcons (close 9 [3,7,11,331] rfl) noKids)
theorem r73 : Row 52920320 21 1323008 884763 := branch 23 12 21 [3,11,331] .odds [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r76 : Row 26836992 15 26624 18205 := branch 24 11 15 [5,11,331] .odds [[]] (xs:=[19]) rfl rfl rfl rfl rfl (kcons r55 noKids)
theorem r78 : Row 32800768 15 13312 8937 := branch 22 10 15 [3,331] .odds [[],[]] (xs:=[17,19]) rfl rfl rfl rfl rfl (kcons r56 (kcons (close 8 [3,5,331] rfl) noKids))
theorem r79 : Row 42893312 19 121856 80433 := branch 20 10 19 [3,331] .odds [[]] (xs:=[19]) rfl rfl rfl rfl rfl (kcons (close 8 [3,5,331] rfl) noKids)
theorem r81 : Row 50692096 19 452608 294921 := branch 20 11 19 [3,11,331] .odds [[]] (xs:=[19]) rfl rfl rfl rfl rfl (kcons (close 9 [3,5,11,331] rfl) noKids)
theorem r84 : Row 79659008 19 905216 563031 := branch 20 12 19 [3,7,331] .odds [[]] (xs:=[19]) rfl rfl rfl rfl rfl (kcons (close 10 [3,5,7,331] rfl) noKids)
theorem r87 : Row 1146880 9 143360 98307 := branch 27 12 9 [3,11,331] .odds [[],[],[],[],[]] (xs:=[11,13,17,19,23]) rfl rfl rfl rfl rfl (kcons r61 (kcons r62 (kcons r63 (kcons r64 (kcons (close 9 [3,11,331] rfl) noKids)))))
theorem r88 : Row 1802240 13 40960 26811 := branch 27 13 13 [3,331] .odds [[],[],[],[]] (xs:=[13,17,19,23]) rfl rfl rfl rfl rfl (kcons r66 (kcons r67 (kcons r68 (kcons (close 10 [3,331] rfl) noKids))))
theorem r89 : Row 2129920 15 1064960 688149 := branch 27 14 15 [3,7,11,331] .odds [[],[],[]] (xs:=[17,19,23]) rfl rfl rfl rfl rfl (kcons r70 (kcons r71 (kcons (close 11 [3,7,11,331] rfl) noKids)))
theorem r90 : Row 2785280 19 1392640 884763 := branch 25 14 19 [3,11,331] .odds [[],[]] (xs:=[19,23]) rfl rfl rfl rfl rfl (kcons r73 (kcons (close 11 [3,11,331] rfl) noKids))
theorem r91 : Row 3112960 21 155648 98307 := branch 24 13 21 [3,11,331] .odds [[]] (xs:=[23]) rfl rfl rfl rfl rfl (kcons (close 10 [3,11,331] rfl) noKids)
theorem r93 : Row 2064384 11 28672 18205 := branch 22 12 11 [5,11,331] .odds [[],[]] (xs:=[13,19]) rfl rfl rfl rfl rfl (kcons r76 (kcons (close 10 [5,11,331] rfl) noKids))
theorem r94 : Row 2523136 13 14336 8937 := branch 21 11 13 [3,331] .odds [[],[],[]] (xs:=[13,17,19]) rfl rfl rfl rfl rfl (kcons r78 (kcons r79 (kcons (close 9 [3,5,331] rfl) noKids)))
theorem r95 : Row 2981888 15 53248 32769 := branch 21 12 15 [3,11,331] .odds [[],[]] (xs:=[17,19]) rfl rfl rfl rfl rfl (kcons r81 (kcons (close 10 [3,5,11,331] rfl) noKids))
theorem r98 : Row 3833856 15 212992 127435 := branch 23 14 15 [5,7,11,331] .odds [[]] (xs:=[19]) rfl rfl rfl rfl rfl (kcons (close 12 [5,7,11,331] rfl) noKids)
theorem r100 : Row 4685824 15 106496 62559 := branch 21 13 15 [3,7,331] .odds [[],[]] (xs:=[17,19]) rfl rfl rfl rfl rfl (kcons r84 (kcons (close 11 [3,5,7,331] rfl) noKids))
theorem r101 : Row 6127616 19 139264 80433 := branch 20 13 19 [3,331] .odds [[]] (xs:=[19]) rfl rfl rfl rfl rfl (kcons (close 11 [3,5,331] rfl) noKids)
theorem r106 : Row 163840 7 163840 98307 := branch 26 15 7 [3,11,331] .odds [[],[],[],[],[],[]] (xs:=[7,11,13,17,19,23]) rfl rfl rfl rfl rfl (kcons r87 (kcons r88 (kcons r89 (kcons r90 (kcons r91 (kcons (close 12 [3,11,331] rfl) noKids))))))
theorem r107 : Row 229376 9 57344 32769 := branch 20 13 9 [3,11,331] .odds [[],[],[],[],[]] (xs:=[9,11,13,17,19]) rfl rfl rfl rfl rfl (kcons r93 (kcons r94 (kcons r95 (kcons (close 12 [3,11,331] rfl) (kcons (close 11 [3,5,11,331] rfl) noKids)))))
theorem r108 : Row 294912 11 32768 18205 := branch 22 15 11 [5,11,331] .odds [[],[]] (xs:=[13,19]) rfl rfl rfl rfl rfl (kcons r98 (kcons (close 13 [5,11,331] rfl) noKids))
theorem r109 : Row 360448 13 16384 8937 := branch 21 14 13 [3,331] .odds [[],[],[]] (xs:=[13,17,19]) rfl rfl rfl rfl rfl (kcons r100 (kcons r101 (kcons (close 12 [3,5,331] rfl) noKids)))
theorem r110 : Row 425984 15 425984 229383 := branch 20 15 15 [3,7,11,331] .odds [[],[]] (xs:=[17,19]) rfl rfl rfl rfl rfl (kcons (close 14 [3,7,11,331] rfl) (kcons (close 13 [3,5,7,11,331] rfl) noKids))
theorem r111 : Row 557056 19 557056 294921 := branch 20 15 19 [3,11,331] .odds [[]] (xs:=[19]) rfl rfl rfl rfl rfl (kcons (close 13 [3,5,11,331] rfl) noKids)
theorem row_15 : Row 32768 3 65536 32769 := branch 20 16 3 [3,11,331] .odds [[],[],[],[],[],[],[]] (xs:=[5,7,9,11,13,17,19]) rfl rfl rfl rfl rfl (kcons r106 (kcons r107 (kcons r108 (kcons r109 (kcons r110 (kcons r111 (kcons (close 14 [3,5,11,331] rfl) noKids)))))))
end Codex1052Replay.Layer15
namespace Codex1052Replay.Layer17
open Erdos1052Residual Codex1052Coverage
theorem noKids {M u v : ℕ} : Kids M u v [] := knil M u v
theorem r7 : Row 1974054882508800 75 502240 480601 := branch 84 5 75 [11,43691] .odds [[11,43691]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r10 : Row 2800403437977600 75 1424960 1354421 := branch 80 6 75 [31,43691] .odds [[]] (xs:=[79]) rfl rfl rfl rfl rfl (kcons (close 2 [31,43691] rfl) noKids)
theorem r12 : Row 180320910049280 39 33100496 31850739 := branch 54 4 39 [3,43691] .odds [[],[]] (xs:=[43,53]) rfl rfl rfl rfl rfl (kcons (close 2 [3,43691] rfl) (kcons (close 3 [3,43691] rfl) noKids))
theorem r14 : Row 337121701396480 45 11251552 10616913 := branch 56 5 45 [3,43691] .odds [[3,43691],[]] (xs:=[53]) rfl rfl rfl rfl rfl (kcons (close 4 [3,43691] rfl) noKids)
theorem r16 : Row 415522097070080 55 305100224 286656651 := branch 64 6 55 [3,43691] .odds [[]] (xs:=[61]) rfl rfl rfl rfl rfl (kcons (close 5 [3,31,43691] rfl) noKids)
theorem r25 : Row 19495285555200 39 45880 43691 := branch 41 3 39 [43691] .odds [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r26 : Row 27041847705600 45 509120 480601 := branch 81 6 45 [11,43691] .odds [[],[],[],[]] (xs:=[61,67,73,79]) rfl rfl rfl rfl rfl (kcons (close 5 [11,31,43691] rfl) (kcons (close 4 [11,17,43691] rfl) (kcons r7 (kcons (close 2 [11,43691] rfl) noKids))))
theorem r27 : Row 38361690931200 63 1444480 1354421 := branch 79 7 63 [31,43691] .odds [[],[]] (xs:=[67,73]) rfl rfl rfl rfl rfl (kcons (close 5 [17,31,43691] rfl) (kcons r10 noKids))
theorem r29 : Row 45908253081600 75 46720 43691 := branch 90 7 75 [43691] .odds [[]] (xs:=[79]) rfl rfl rfl rfl rfl (kcons (close 3 [43691] rfl) noKids)
theorem r32 : Row 4873538109440 25 33995104 31850739 := branch 47 5 25 [3,43691] .odds [[],[]] (xs:=[37,43]) rfl rfl rfl rfl rfl (kcons r12 (kcons (close 3 [3,43691] rfl) noKids))
theorem r34 : Row 7840039567360 39 11513216 10616913 := branch 65 7 39 [3,43691] .odds [[],[],[],[]] (xs:=[43,47,53,61]) rfl rfl rfl rfl rfl (kcons r14 (kcons (close 3 [3,43691] rfl) (kcons r16 (kcons (close 6 [3,31,43691] rfl) noKids))))
theorem r35 : Row 9111397335040 45 11555648 10616913 := branch 50 6 45 [3,43691] .odds [[]] (xs:=[47]) rfl rfl rfl rfl rfl (kcons (close 2 [3,43691] rfl) noKids)
theorem r37 : Row 11230326947840 55 313346176 286656651 := branch 56 7 55 [3,43691] .odds [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r38 : Row 7438558167040 31 103774528 95552217 := branch 49 6 31 [3,43691] .odds [[3,43691],[],[],[]] (xs:=[37,43,47]) rfl rfl rfl rfl rfl (kcons (close 5 [3,19,43691] rfl) (kcons (close 4 [3,43691] rfl) (kcons (close 2 [3,43691] rfl) noKids)))
theorem r42 : Row 11966376181760 39 667766528 605164041 := branch 53 8 39 [3,19,43691] .odds [[],[]] (xs:=[43,47]) rfl rfl rfl rfl rfl (kcons (close 6 [3,19,43691] rfl) (kcons (close 4 [3,19,43691] rfl) noKids))
theorem r43 : Row 13906869616640 45 35275136 31850739 := branch 50 7 45 [3,43691] .odds [[]] (xs:=[47]) rfl rfl rfl rfl rfl (kcons (close 3 [3,43691] rfl) noKids)
theorem r45 : Row 17141025341440 55 956530432 859969953 := branch 56 8 55 [3,43691] .odds [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r56 : Row 526899609600 33 47120 43691 := branch 40 4 33 [43691] .odds [[]] (xs:=[37]) rfl rfl rfl rfl rfl (kcons r25 noKids)
theorem r57 : Row 628880179200 39 47360 43691 := branch 87 8 39 [43691] .odds [[],[],[],[],[]] (xs:=[43,61,67,73,79]) rfl rfl rfl rfl rfl (kcons r26 (kcons r27 (kcons (close 6 [17,43691] rfl) (kcons r29 (kcons (close 4 [43691] rfl) noKids)))))
theorem r58 : Row 730860748800 45 522880 480601 := branch 66 7 45 [11,43691] .odds [[]] (xs:=[61]) rfl rfl rfl rfl rfl (kcons (close 6 [11,31,43691] rfl) noKids)
theorem r59 : Row 1036802457600 63 1483520 1354421 := branch 67 8 63 [31,43691] .odds [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r62 : Row 1081673908224 45 2647424 2403005 := branch 50 7 45 [5,11,43691] .odds [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r65 : Row 1423255142400 45 10182400 9131419 := branch 51 8 45 [11,19,43691] .odds [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r70 : Row 211892961280 21 11824384 10616913 := branch 58 8 21 [3,43691] .odds [[],[],[],[],[],[]] (xs:=[23,31,37,43,47,53]) rfl rfl rfl rfl rfl (kcons r32 (kcons (close 3 [3,43691] rfl) (kcons r34 (kcons r35 (kcons (close 4 [3,43691] rfl) (kcons r37 noKids))))))
theorem r71 : Row 256502005760 25 35784320 31850739 := branch 43 7 25 [3,43691] .odds [[],[],[]] (xs:=[29,31,37]) rfl rfl rfl rfl rfl (kcons r38 (kcons (close 2 [3,43691] rfl) (kcons (close 6 [3,19,43691] rfl) noKids)))
theorem r72 : Row 323415572480 31 36095488 31850739 := branch 57 9 31 [3,43691] .odds [[],[],[],[],[]] (xs:=[31,37,43,47,53]) rfl rfl rfl rfl rfl (kcons (close 4 [3,43691] rfl) (kcons r42 (kcons r43 (kcons (close 5 [3,43691] rfl) (kcons r45 noKids)))))
theorem r74 : Row 412633661440 39 230264320 201721347 := branch 48 9 39 [3,19,43691] .odds [[],[]] (xs:=[43,47]) rfl rfl rfl rfl rfl (kcons (close 7 [3,19,43691] rfl) (kcons (close 5 [3,19,43691] rfl) noKids))
theorem r77 : Row 286678712320 25 3999424 3538971 := branch 36 6 25 [3,43691] .odds [[3,43691]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r79 : Row 461178798080 39 1354496 1179657 := branch 48 8 39 [3,43691] .odds [[],[]] (xs:=[43,47]) rfl rfl rfl rfl rfl (kcons (close 6 [3,43691] rfl) (kcons (close 4 [3,43691] rfl) noKids))
theorem r81 : Row 437562245120 31 12208768 10616913 := branch 37 7 31 [3,43691] .odds [[]] (xs:=[31]) rfl rfl rfl rfl rfl (kcons (close 2 [3,43691] rfl) noKids)
theorem r84 : Row 703904481280 39 78560768 67240449 := branch 43 9 39 [3,19,43691] .odds [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r86 : Row 374887546880 25 36610112 31850739 := branch 29 6 25 [3,43691] .odds [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r88 : Row 603079966720 39 12398848 10616913 := branch 40 8 39 [3,43691] .odds [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r89 : Row 572196782080 31 111757184 95552217 := branch 32 7 31 [3,43691] .odds [[]] (xs:=[31]) rfl rfl rfl rfl rfl (kcons (close 2 [3,43691] rfl) noKids)
theorem r94 : Row 443048919040 25 12361856 10616913 := branch 34 7 25 [3,43691] .odds [[]] (xs:=[31]) rfl rfl rfl rfl rfl (kcons (close 2 [3,43691] rfl) noKids)
theorem r96 : Row 712730869760 39 4186624 3538971 := branch 45 9 39 [3,43691] .odds [[]] (xs:=[43]) rfl rfl rfl rfl rfl (kcons (close 7 [3,11,43691] rfl) noKids)
theorem r98 : Row 676232560640 31 37736192 31850739 := branch 36 8 31 [3,43691] .odds [[]] (xs:=[31]) rfl rfl rfl rfl rfl (kcons (close 3 [3,43691] rfl) noKids)
theorem r103 : Row 696219729920 25 271960832 222955173 := branch 28 8 25 [3,7,43691] .odds [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r109 : Row 560893132800 27 53504 43691 := branch 35 8 27 [43691] .odds [[]] (xs:=[31]) rfl rfl rfl rfl rfl (kcons (close 3 [43691] rfl) noKids)
theorem r113 : Row 16996761600 27 48640 43691 := branch 75 9 27 [43691] .odds [[],[],[],[],[],[]] (xs:=[31,37,43,61,67,73]) rfl rfl rfl rfl rfl (kcons r56 (kcons r57 (kcons r58 (kcons r59 (kcons (close 7 [17,43691] rfl) (kcons (close 8 [37,43691] rfl) noKids))))))
theorem r115 : Row 25155207168 39 246272 218455 := branch 63 9 39 [5,43691] .odds [[],[]] (xs:=[43,61]) rfl rfl rfl rfl rfl (kcons r62 (kcons (close 8 [5,31,43691] rfl) noKids))
theorem r116 : Row 29234429952 45 2718976 2403005 := branch 47 8 45 [5,11,43691] .odds [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r117 : Row 27731558400 33 49600 43691 := branch 39 6 33 [43691] .odds [[]] (xs:=[37]) rfl rfl rfl rfl rfl (kcons (close 5 [19,43691] rfl) noKids)
theorem r118 : Row 33098956800 39 947200 830129 := branch 62 10 39 [19,43691] .odds [[],[]] (xs:=[43,61]) rfl rfl rfl rfl rfl (kcons r65 (kcons (close 9 [19,31,43691] rfl) noKids))
theorem r119 : Row 38466355200 45 550400 480601 := branch 55 9 45 [11,43691] .odds [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r123 : Row 48375398400 39 663040 567983 := branch 47 9 39 [13,43691] .odds [[]] (xs:=[43]) rfl rfl rfl rfl rfl (kcons (close 7 [11,13,43691] rfl) noKids)
theorem r126 : Row 89840025600 39 378880 305837 := branch 46 11 39 [7,43691] .odds [[]] (xs:=[43]) rfl rfl rfl rfl rfl (kcons (close 9 [7,11,43691] rfl) noKids)
theorem r128 : Row 16638935040 33 51584 43691 := branch 36 7 33 [43691] .odds [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r129 : Row 19859374080 39 985088 830129 := branch 53 11 39 [19,43691] .odds [[]] (xs:=[43]) rfl rfl rfl rfl rfl (kcons (close 9 [11,19,43691] rfl) noKids)
theorem r130 : Row 23079813120 45 572416 480601 := branch 48 10 45 [11,43691] .odds [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r131 : Row 11152261120 19 12446720 10616913 := branch 52 10 19 [3,43691] .odds [[],[],[],[],[],[],[]] (xs:=[19,23,29,31,37,43,47]) rfl rfl rfl rfl rfl (kcons r70 (kcons r71 (kcons r72 (kcons (close 5 [3,43691] rfl) (kcons r74 (kcons (close 8 [3,43691] rfl) (kcons (close 6 [3,43691] rfl) noKids)))))))
theorem r132 : Row 12464291840 21 1391104 1179657 := branch 46 9 21 [3,43691] .odds [[],[],[],[]] (xs:=[23,31,37,43]) rfl rfl rfl rfl rfl (kcons r77 (kcons (close 4 [3,43691] rfl) (kcons r79 (kcons (close 7 [3,43691] rfl) noKids))))
theorem r133 : Row 15088353280 25 4209920 3538971 := branch 37 8 25 [3,43691] .odds [[],[]] (xs:=[29,31]) rfl rfl rfl rfl rfl (kcons r81 (kcons (close 3 [3,43691] rfl) noKids))
theorem r134 : Row 19024445440 31 4246528 3538971 := branch 47 10 31 [3,43691] .odds [[],[],[]] (xs:=[31,37,43]) rfl rfl rfl rfl rfl (kcons (close 5 [3,43691] rfl) (kcons r84 (kcons (close 8 [3,43691] rfl) noKids)))
theorem r136 : Row 24272568320 39 27089920 22413483 := branch 40 10 39 [3,19,43691] .odds [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r138 : Row 16299458560 21 12733952 10616913 := branch 39 9 21 [3,43691] .odds [[],[],[]] (xs:=[23,31,37]) rfl rfl rfl rfl rfl (kcons r86 (kcons (close 4 [3,43691] rfl) (kcons r88 noKids)))
theorem r139 : Row 19730923520 25 38536960 31850739 := branch 32 8 25 [3,43691] .odds [[],[]] (xs:=[29,31]) rfl rfl rfl rfl rfl (kcons r89 (kcons (close 3 [3,43691] rfl) noKids))
theorem r140 : Row 24878120960 31 38872064 31850739 := branch 40 10 31 [3,43691] .odds [[],[]] (xs:=[31,37]) rfl rfl rfl rfl rfl (kcons (close 5 [3,43691] rfl) (kcons (close 9 [3,19,43691] rfl) noKids))
theorem r143 : Row 22052208640 25 4307072 3538971 := branch 27 7 25 [3,43691] .odds [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r144 : Row 25887375360 29 53504 43691 := branch 35 8 29 [43691] .odds [[]] (xs:=[31]) rfl rfl rfl rfl rfl (kcons (close 3 [43691] rfl) noKids)
theorem r149 : Row 19262996480 21 4299776 3538971 := branch 44 10 21 [3,43691] .odds [[],[],[],[]] (xs:=[23,31,37,43]) rfl rfl rfl rfl rfl (kcons r94 (kcons (close 5 [3,43691] rfl) (kcons r96 (kcons (close 8 [3,11,43691] rfl) noKids))))
theorem r150 : Row 23318364160 25 13012480 10616913 := branch 35 9 25 [3,43691] .odds [[],[]] (xs:=[29,31]) rfl rfl rfl rfl rfl (kcons r98 (kcons (close 4 [3,43691] rfl) noKids))
theorem r151 : Row 29401415680 31 13125632 10616913 := branch 43 11 31 [3,43691] .odds [[],[]] (xs:=[31,37]) rfl rfl rfl rfl rfl (kcons (close 6 [3,43691] rfl) (kcons (close 10 [3,19,43691] rfl) noKids))
theorem r154 : Row 26061701120 25 1454336 1179657 := branch 30 8 25 [3,43691] .odds [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r157 : Row 39778385920 31 4439552 3538971 := branch 33 9 31 [3,43691] .odds [[]] (xs:=[31]) rfl rfl rfl rfl rfl (kcons (close 4 [3,43691] rfl) noKids)
theorem r161 : Row 34080686080 25 13312768 10616913 := branch 27 8 25 [3,43691] .odds [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r166 : Row 30270423040 21 94595072 74318391 := branch 37 11 21 [3,7,43691] .odds [[],[]] (xs:=[23,31]) rfl rfl rfl rfl rfl (kcons r103 (kcons (close 6 [3,7,43691] rfl) noKids))
theorem r167 : Row 36643143680 25 286274560 222955173 := branch 31 10 25 [3,7,43691] .odds [[]] (xs:=[29]) rfl rfl rfl rfl rfl (kcons (close 9 [3,7,43691] rfl) noKids)
theorem r168 : Row 46202224640 31 288763904 222955173 := branch 38 12 31 [3,7,43691] .odds [[],[]] (xs:=[31,37]) rfl rfl rfl rfl rfl (kcons (close 7 [3,7,43691] rfl) (kcons (close 11 [3,7,19,43691] rfl) noKids))
theorem r170 : Row 40954101760 25 31995392 24772797 := branch 27 9 25 [3,7,43691] .odds [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r171 : Row 48076554240 29 2782208 2140859 := branch 33 10 29 [7,43691] .odds [[]] (xs:=[31]) rfl rfl rfl rfl rfl (kcons (close 5 [7,43691] rfl) noKids)
theorem r175 : Row 53555363840 25 41840128 31850739 := branch 26 9 25 [3,43691] .odds [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r178 : Row 63292702720 25 98894848 74318391 := branch 27 10 25 [3,7,43691] .odds [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r183 : Row 22435725312 21 1391104 1092275 := branch 30 9 21 [5,43691] .odds [[]] (xs:=[25]) rfl rfl rfl rfl rfl (kcons r109 noKids)
theorem r184 : Row 29520691200 27 56320 43691 := branch 35 10 27 [43691] .odds [[]] (xs:=[31]) rfl rfl rfl rfl rfl (kcons (close 5 [43691] rfl) noKids)
theorem r188 : Row 50990284800 27 58368 43691 := branch 31 10 27 [43691] .odds [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r190 : Row 77827276800 31 59392 43691 := branch 33 11 31 [43691] .odds [[]] (xs:=[31]) rfl rfl rfl rfl rfl (kcons (close 6 [43691] rfl) noKids)
theorem r192 : Row 42378592256 21 23648768 17694855 := branch 25 9 21 [3,5,43691] .odds [[]] (xs:=[23]) rfl rfl rfl rfl rfl (kcons (close 6 [3,5,43691] rfl) noKids)
theorem r194 : Row 55761305600 27 4787200 3538971 := branch 28 10 27 [3,43691] .odds [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r199 : Row 80127590400 27 428032 305837 := branch 28 11 27 [7,43691] .odds [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r200 : Row 679870464 21 252928 218455 := branch 58 10 21 [5,43691] .odds [[],[],[],[]] (xs:=[25,31,37,43]) rfl rfl rfl rfl rfl (kcons r113 (kcons (close 5 [5,43691] rfl) (kcons r115 (kcons r116 noKids))))
theorem r201 : Row 894566400 27 51200 43691 := branch 63 11 27 [43691] .odds [[],[],[],[]] (xs:=[31,37,43,61]) rfl rfl rfl rfl rfl (kcons r117 (kcons r118 (kcons r119 (kcons (close 10 [31,43691] rfl) noKids))))
theorem r202 : Row 1109262336 33 51584 43691 := branch 36 7 33 [43691] .odds [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r203 : Row 1323958272 39 985088 830129 := branch 53 11 39 [19,43691] .odds [[]] (xs:=[43]) rfl rfl rfl rfl rfl (kcons (close 9 [11,19,43691] rfl) noKids)
theorem r204 : Row 1538654208 45 572416 480601 := branch 48 10 45 [11,43691] .odds [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r205 : Row 1307443200 27 680960 567983 := branch 46 10 27 [13,43691] .odds [[],[],[]] (xs:=[31,37,43]) rfl rfl rfl rfl rfl (kcons (close 5 [13,43691] rfl) (kcons r123 (kcons (close 8 [11,13,43691] rfl) noKids)))
theorem r207 : Row 1935015936 39 265216 218455 := branch 43 10 39 [5,43691] .odds [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r209 : Row 2546073600 39 13260800 10791677 := branch 41 11 39 [13,19,43691] .odds [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r211 : Row 2428108800 27 389120 305837 := branch 45 12 27 [7,43691] .odds [[],[],[]] (xs:=[31,37,43]) rfl rfl rfl rfl rfl (kcons (close 7 [7,43691] rfl) (kcons r126 (kcons (close 10 [7,11,43691] rfl) noKids)))
theorem r213 : Row 3593601024 39 1970176 1529185 := branch 40 12 39 [5,7,43691] .odds [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r215 : Row 4728422400 39 7577600 5810903 := branch 41 13 39 [7,19,43691] .odds [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r218 : Row 536739840 15 53248 43691 := branch 56 12 15 [43691] .odds [[],[],[]] (xs:=[31,37,43]) rfl rfl rfl rfl rfl (kcons r128 (kcons r129 (kcons r130 noKids)))
theorem r220 : Row 1527644160 39 1060864 830129 := branch 41 12 39 [19,43691] .odds [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r222 : Row 656015360 15 1464320 1179657 := branch 44 11 15 [3,43691] .odds [[],[],[],[],[],[],[]] (xs:=[17,19,23,29,31,37,43]) rfl rfl rfl rfl rfl (kcons r131 (kcons r132 (kcons r133 (kcons r134 (kcons (close 6 [3,43691] rfl) (kcons r136 (kcons (close 9 [3,43691] rfl) noKids)))))))
theorem r223 : Row 857866240 19 13404160 10616913 := branch 39 11 19 [3,43691] .odds [[],[],[],[],[]] (xs:=[19,23,29,31,37]) rfl rfl rfl rfl rfl (kcons r138 (kcons r139 (kcons r140 (kcons (close 6 [3,43691] rfl) (kcons (close 10 [3,19,43691] rfl) noKids)))))
theorem r224 : Row 958791680 21 1498112 1179657 := branch 35 10 21 [3,43691] .odds [[],[],[]] (xs:=[23,27,31]) rfl rfl rfl rfl rfl (kcons r143 (kcons r144 (kcons (close 5 [3,43691] rfl) noKids)))
theorem r225 : Row 1160642560 25 4533760 3538971 := branch 30 9 25 [3,43691] .odds [[]] (xs:=[29]) rfl rfl rfl rfl rfl (kcons (close 8 [3,43691] rfl) noKids)
theorem r226 : Row 1362493440 29 56320 43691 := branch 35 10 29 [43691] .odds [[]] (xs:=[31]) rfl rfl rfl rfl rfl (kcons (close 5 [43691] rfl) noKids)
theorem r227 : Row 1463418880 31 4573184 3538971 := branch 37 11 31 [3,43691] .odds [[]] (xs:=[31]) rfl rfl rfl rfl rfl (kcons (close 6 [3,43691] rfl) noKids)
theorem r229 : Row 1013841920 19 4526080 3538971 := branch 43 12 19 [3,43691] .odds [[],[],[],[],[]] (xs:=[19,23,29,31,37]) rfl rfl rfl rfl rfl (kcons r149 (kcons r150 (kcons r151 (kcons (close 7 [3,43691] rfl) (kcons (close 11 [3,19,43691] rfl) noKids)))))
theorem r230 : Row 1133117440 21 505856 393219 := branch 38 11 21 [3,43691] .odds [[],[],[]] (xs:=[23,31,37]) rfl rfl rfl rfl rfl (kcons r154 (kcons (close 6 [3,43691] rfl) (kcons (close 10 [3,43691] rfl) noKids)))
theorem r231 : Row 1371668480 25 1530880 1179657 := branch 32 10 25 [3,43691] .odds [[],[]] (xs:=[29,31]) rfl rfl rfl rfl rfl (kcons r157 (kcons (close 5 [3,43691] rfl) noKids))
theorem r232 : Row 1729495040 31 1544192 1179657 := branch 39 12 31 [3,43691] .odds [[],[]] (xs:=[31,37]) rfl rfl rfl rfl rfl (kcons (close 7 [3,43691] rfl) (kcons (close 11 [3,19,43691] rfl) noKids))
theorem r235 : Row 1481768960 21 4630528 3538971 := branch 35 11 21 [3,43691] .odds [[],[]] (xs:=[23,31]) rfl rfl rfl rfl rfl (kcons r161 (kcons (close 6 [3,43691] rfl) noKids))
theorem r236 : Row 1793720320 25 14013440 10616913 := branch 29 10 25 [3,43691] .odds [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r237 : Row 2261647360 31 14135296 10616913 := branch 35 12 31 [3,43691] .odds [[]] (xs:=[31]) rfl rfl rfl rfl rfl (kcons (close 7 [3,43691] rfl) noKids)
theorem r239 : Row 2004746240 25 1566208 1179657 := branch 28 9 25 [3,43691] .odds [[]] (xs:=[27]) rfl rfl rfl rfl rfl (kcons (close 7 [43691] rfl) noKids)
theorem r240 : Row 2353397760 29 58368 43691 := branch 31 10 29 [43691] .odds [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r243 : Row 3592028160 31 59392 43691 := branch 33 11 31 [43691] .odds [[]] (xs:=[31]) rfl rfl rfl rfl rfl (kcons (close 6 [43691] rfl) noKids)
theorem r248 : Row 1593180160 19 99573760 74318391 := branch 37 13 19 [3,7,43691] .odds [[],[],[],[]] (xs:=[19,23,29,31]) rfl rfl rfl rfl rfl (kcons r166 (kcons r167 (kcons r168 (kcons (close 8 [3,7,43691] rfl) noKids))))
theorem r249 : Row 1780613120 21 11128832 8257599 := branch 34 12 21 [3,7,43691] .odds [[],[],[]] (xs:=[23,27,31]) rfl rfl rfl rfl rfl (kcons r170 (kcons r171 (kcons (close 7 [3,7,43691] rfl) noKids)))
theorem r250 : Row 2155479040 25 33679360 24772797 := branch 29 11 25 [3,7,43691] .odds [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r251 : Row 2530344960 29 2928640 2140859 := branch 34 12 29 [7,43691] .odds [[]] (xs:=[31]) rfl rfl rfl rfl rfl (kcons (close 7 [7,43691] rfl) noKids)
theorem r252 : Row 2717777920 31 33972224 24772797 := branch 35 13 31 [3,7,43691] .odds [[]] (xs:=[31]) rfl rfl rfl rfl rfl (kcons (close 8 [3,7,43691] rfl) noKids)
theorem r254 : Row 2328494080 21 14553088 10616913 := branch 32 12 21 [3,43691] .odds [[],[]] (xs:=[23,31]) rfl rfl rfl rfl rfl (kcons r175 (kcons (close 7 [3,43691] rfl) noKids))
theorem r255 : Row 2818703360 25 44042240 31850739 := branch 28 11 25 [3,43691] .odds [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r256 : Row 3554017280 31 44425216 31850739 := branch 33 13 31 [3,43691] .odds [[]] (xs:=[31]) rfl rfl rfl rfl rfl (kcons (close 8 [3,43691] rfl) noKids)
theorem r261 : Row 2751856640 21 34398208 24772797 := branch 34 13 21 [3,7,43691] .odds [[],[]] (xs:=[23,31]) rfl rfl rfl rfl rfl (kcons r178 (kcons (close 8 [3,7,43691] rfl) noKids))
theorem r262 : Row 3331194880 25 104099840 74318391 := branch 29 12 25 [3,7,43691] .odds [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r263 : Row 4200202240 31 105005056 74318391 := branch 34 14 31 [3,7,43691] .odds [[]] (xs:=[31]) rfl rfl rfl rfl rfl (kcons (close 9 [3,7,43691] rfl) noKids)
theorem r265 : Row 3723100160 25 11634688 8257599 := branch 28 11 25 [3,7,43691] .odds [[]] (xs:=[27]) rfl rfl rfl rfl rfl (kcons (close 9 [7,43691] rfl) noKids)
theorem r266 : Row 4370595840 29 3035136 2140859 := branch 30 12 29 [7,43691] .odds [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r268 : Row 6670909440 31 3088384 2140859 := branch 32 13 31 [7,43691] .odds [[]] (xs:=[31]) rfl rfl rfl rfl rfl (kcons (close 8 [7,43691] rfl) noKids)
theorem r272 : Row 1180827648 15 292864 218455 := branch 32 11 15 [5,43691] .odds [[],[],[]] (xs:=[19,25,31]) rfl rfl rfl rfl rfl (kcons r183 (kcons r184 (kcons (close 6 [5,43691] rfl) noKids)))
theorem r273 : Row 1725825024 21 1498112 1092275 := branch 26 10 21 [5,43691] .odds [[]] (xs:=[25]) rfl rfl rfl rfl rfl (kcons (close 9 [13,43691] rfl) noKids)
theorem r274 : Row 2270822400 27 788480 567983 := branch 28 11 27 [13,43691] .odds [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r275 : Row 2039611392 21 1517568 1092275 := branch 28 11 21 [5,43691] .odds [[],[]] (xs:=[23,25]) rfl rfl rfl rfl rfl (kcons (close 8 [5,43691] rfl) (kcons r188 noKids))
theorem r276 : Row 2469003264 25 306176 218455 := branch 26 10 25 [5,43691] .odds [[]] (xs:=[25]) rfl rfl rfl rfl rfl (kcons (close 9 [43691] rfl) noKids)
theorem r277 : Row 2683699200 27 61440 43691 := branch 32 12 27 [43691] .odds [[],[]] (xs:=[29,31]) rfl rfl rfl rfl rfl (kcons r190 (kcons (close 7 [43691] rfl) noKids))
theorem r281 : Row 2230452224 19 4978688 3538971 := branch 27 11 19 [3,43691] .odds [[],[],[]] (xs:=[19,23,25]) rfl rfl rfl rfl rfl (kcons r192 (kcons (close 8 [3,43691] rfl) (kcons r194 noKids)))
theorem r282 : Row 2492858368 21 2782208 1966095 := branch 26 10 21 [3,5,43691] .odds [[],[]] (xs:=[23,25]) rfl rfl rfl rfl rfl (kcons (close 7 [3,5,43691] rfl) (kcons (close 9 [3,43691] rfl) noKids))
theorem r284 : Row 3280076800 27 563200 393219 := branch 28 11 27 [3,43691] .odds [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r285 : Row 3259891712 21 25467904 17694855 := branch 22 10 21 [3,5,43691] .odds [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r287 : Row 3852599296 21 8599552 5898285 := branch 26 11 21 [3,5,43691] .odds [[],[]] (xs:=[23,25]) rfl rfl rfl rfl rfl (kcons (close 8 [3,5,43691] rfl) (kcons (close 10 [3,43691] rfl) noKids))
theorem r289 : Row 5069209600 27 1740800 1179657 := branch 28 12 27 [3,43691] .odds [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r292 : Row 3205103616 21 11128832 7645925 := branch 26 12 21 [5,7,43691] .odds [[]] (xs:=[25]) rfl rfl rfl rfl rfl (kcons r199 noKids)
theorem r293 : Row 4217241600 27 450560 305837 := branch 30 13 27 [7,43691] .odds [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r297 : Row 6054084608 21 189190144 123863985 := branch 23 12 21 [3,5,7,43691] .odds [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r300 : Row 35782656 15 53248 43691 := branch 56 12 15 [43691] .odds [[],[],[],[],[]] (xs:=[19,25,31,37,43]) rfl rfl rfl rfl rfl (kcons r200 (kcons r201 (kcons r202 (kcons r203 (kcons r204 noKids)))))
theorem r301 : Row 52297728 21 272384 218455 := branch 42 11 21 [5,43691] .odds [[],[],[]] (xs:=[25,31,37]) rfl rfl rfl rfl rfl (kcons r205 (kcons (close 6 [5,43691] rfl) (kcons r207 noKids)))
theorem r302 : Row 68812800 27 716800 567983 := branch 44 12 27 [13,43691] .odds [[],[],[]] (xs:=[31,37,43]) rfl rfl rfl rfl rfl (kcons (close 7 [13,43691] rfl) (kcons r209 (kcons (close 10 [11,13,43691] rfl) noKids)))
theorem r304 : Row 101842944 39 1060864 830129 := branch 41 12 39 [19,43691] .odds [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r306 : Row 97124352 21 2023424 1529185 := branch 40 13 21 [5,7,43691] .odds [[],[],[]] (xs:=[25,31,37]) rfl rfl rfl rfl rfl (kcons r211 (kcons (close 8 [5,7,43691] rfl) (kcons r213 noKids)))
theorem r307 : Row 127795200 27 409600 305837 := branch 44 14 27 [7,43691] .odds [[],[],[]] (xs:=[31,37,43]) rfl rfl rfl rfl rfl (kcons (close 9 [7,43691] rfl) (kcons r215 (kcons (close 12 [7,11,43691] rfl) noKids)))
theorem r310 : Row 186777600 27 778240 567983 := branch 36 13 27 [13,43691] .odds [[]] (xs:=[31]) rfl rfl rfl rfl rfl (kcons (close 8 [13,43691] rfl) noKids)
theorem r313 : Row 41287680 11 57344 43691 := branch 44 13 11 [43691] .odds [[],[],[],[]] (xs:=[13,31,37,43]) rfl rfl rfl rfl rfl (kcons r218 (kcons (close 8 [43691] rfl) (kcons r220 (kcons (close 11 [11,43691] rfl) noKids))))
theorem r314 : Row 50462720 13 1576960 1179657 := branch 36 12 13 [3,43691] .odds [[],[],[],[],[],[],[]] (xs:=[13,17,19,23,27,29,31]) rfl rfl rfl rfl rfl (kcons r222 (kcons r223 (kcons r224 (kcons r225 (kcons r226 (kcons r227 (kcons (close 7 [3,43691] rfl) noKids)))))))
theorem r315 : Row 59637760 15 532480 393219 := branch 38 13 15 [3,43691] .odds [[],[],[],[],[],[]] (xs:=[17,19,23,29,31,37]) rfl rfl rfl rfl rfl (kcons r229 (kcons r230 (kcons r231 (kcons r232 (kcons (close 8 [3,43691] rfl) (kcons (close 12 [3,19,43691] rfl) noKids))))))
theorem r316 : Row 77987840 19 4874240 3538971 := branch 36 13 19 [3,43691] .odds [[],[],[],[]] (xs:=[19,23,29,31]) rfl rfl rfl rfl rfl (kcons r235 (kcons r236 (kcons r237 (kcons (close 8 [3,43691] rfl) noKids))))
theorem r317 : Row 87162880 21 544768 393219 := branch 32 12 21 [3,43691] .odds [[],[],[]] (xs:=[23,27,31]) rfl rfl rfl rfl rfl (kcons r239 (kcons r240 (kcons (close 7 [3,43691] rfl) noKids)))
theorem r318 : Row 105512960 25 1648640 1179657 := branch 28 11 25 [3,43691] .odds [[]] (xs:=[27]) rfl rfl rfl rfl rfl (kcons (close 9 [43691] rfl) noKids)
theorem r319 : Row 123863040 29 61440 43691 := branch 32 12 29 [43691] .odds [[],[]] (xs:=[29,31]) rfl rfl rfl rfl rfl (kcons r243 (kcons (close 7 [43691] rfl) noKids))
theorem r320 : Row 133038080 31 1662976 1179657 := branch 33 13 31 [3,43691] .odds [[]] (xs:=[31]) rfl rfl rfl rfl rfl (kcons (close 8 [3,43691] rfl) noKids)
theorem r322 : Row 76677120 15 425984 305837 := branch 42 15 15 [7,43691] .odds [[],[]] (xs:=[31,37]) rfl rfl rfl rfl rfl (kcons (close 10 [7,43691] rfl) (kcons (close 14 [7,19,43691] rfl) noKids))
theorem r324 : Row 93716480 15 11714560 8257599 := branch 35 14 15 [3,7,43691] .odds [[],[],[],[],[],[]] (xs:=[17,19,23,27,29,31]) rfl rfl rfl rfl rfl (kcons r248 (kcons r249 (kcons r250 (kcons r251 (kcons r252 (kcons (close 9 [3,7,43691] rfl) noKids))))))
theorem r325 : Row 122552320 19 15319040 10616913 := branch 33 14 19 [3,43691] .odds [[],[],[],[]] (xs:=[19,23,29,31]) rfl rfl rfl rfl rfl (kcons r254 (kcons r255 (kcons r256 (kcons (close 9 [3,43691] rfl) noKids))))
theorem r326 : Row 136970240 21 1712128 1179657 := branch 31 13 21 [3,43691] .odds [[],[]] (xs:=[23,27]) rfl rfl rfl rfl rfl (kcons (close 10 [3,43691] rfl) (kcons (close 11 [7,43691] rfl) noKids))
theorem r327 : Row 165806080 25 5181440 3538971 := branch 27 12 25 [3,43691] .odds [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r328 : Row 194641920 29 450560 305837 := branch 30 13 29 [7,43691] .odds [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r329 : Row 209059840 31 5226496 3538971 := branch 32 14 31 [3,43691] .odds [[]] (xs:=[31]) rfl rfl rfl rfl rfl (kcons (close 9 [3,43691] rfl) noKids)
theorem r331 : Row 144834560 19 36208640 24772797 := branch 35 15 19 [3,7,43691] .odds [[],[],[],[]] (xs:=[19,23,29,31]) rfl rfl rfl rfl rfl (kcons r261 (kcons r262 (kcons r263 (kcons (close 10 [3,7,43691] rfl) noKids))))
theorem r332 : Row 161873920 21 4046848 2752533 := branch 31 14 21 [3,7,43691] .odds [[],[]] (xs:=[23,27]) rfl rfl rfl rfl rfl (kcons r265 (kcons r266 noKids))
theorem r333 : Row 195952640 25 12247040 8257599 := branch 28 13 25 [3,7,43691] .odds [[]] (xs:=[27]) rfl rfl rfl rfl rfl (kcons (close 11 [7,43691] rfl) noKids)
theorem r334 : Row 230031360 29 3194880 2140859 := branch 32 14 29 [7,43691] .odds [[],[]] (xs:=[29,31]) rfl rfl rfl rfl rfl (kcons r268 (kcons (close 9 [7,43691] rfl) noKids))
theorem r335 : Row 247070720 31 12353536 8257599 := branch 32 15 31 [3,7,43691] .odds [[]] (xs:=[31]) rfl rfl rfl rfl rfl (kcons (close 10 [3,7,43691] rfl) noKids)
theorem r337 : Row 211681280 21 5292032 3538971 := branch 31 14 21 [3,43691] .odds [[]] (xs:=[23]) rfl rfl rfl rfl rfl (kcons (close 11 [3,43691] rfl) noKids)
theorem r338 : Row 256245760 25 16015360 10616913 := branch 27 13 25 [3,43691] .odds [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r341 : Row 286392320 25 1789952 1179657 := branch 26 12 25 [3,43691] .odds [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r344 : Row 90832896 13 315392 218455 := branch 28 12 13 [5,43691] .odds [[],[],[]] (xs:=[13,19,25]) rfl rfl rfl rfl rfl (kcons r272 (kcons r273 (kcons r274 noKids)))
theorem r345 : Row 107347968 15 319488 218455 := branch 30 13 15 [5,43691] .odds [[],[],[],[]] (xs:=[19,23,25,29]) rfl rfl rfl rfl rfl (kcons r275 (kcons r276 (kcons r277 (kcons (close 12 [5,43691] rfl) noKids))))
theorem r346 : Row 156893184 21 1634304 1092275 := branch 26 12 21 [5,43691] .odds [[],[]] (xs:=[23,25]) rfl rfl rfl rfl rfl (kcons (close 9 [5,43691] rfl) (kcons (close 11 [13,43691] rfl) noKids))
theorem r349 : Row 131203072 15 585728 393219 := branch 28 12 15 [3,43691] .odds [[],[],[],[]] (xs:=[17,19,23,25]) rfl rfl rfl rfl rfl (kcons r281 (kcons r282 (kcons (close 9 [3,43691] rfl) (kcons r284 noKids))))
theorem r350 : Row 171573248 19 5361664 3538971 := branch 25 12 19 [3,43691] .odds [[],[]] (xs:=[19,23]) rfl rfl rfl rfl rfl (kcons r285 (kcons (close 9 [3,43691] rfl) noKids))
theorem r351 : Row 191758336 21 2996224 1966095 := branch 23 11 21 [3,5,43691] .odds [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r353 : Row 202768384 19 1810432 1179657 := branch 28 13 19 [3,43691] .odds [[],[],[]] (xs:=[19,23,25]) rfl rfl rfl rfl rfl (kcons r287 (kcons (close 10 [3,43691] rfl) (kcons r289 noKids)))
theorem r354 : Row 226623488 21 1011712 655365 := branch 25 12 21 [3,5,43691] .odds [[]] (xs:=[23]) rfl rfl rfl rfl rfl (kcons (close 9 [3,5,43691] rfl) noKids)
theorem r357 : Row 296353792 21 9261056 5898285 := branch 24 12 21 [3,5,43691] .odds [[]] (xs:=[23]) rfl rfl rfl rfl rfl (kcons (close 9 [3,5,43691] rfl) noKids)
theorem r360 : Row 168689664 15 2342912 1529185 := branch 28 14 15 [5,7,43691] .odds [[],[]] (xs:=[19,25]) rfl rfl rfl rfl rfl (kcons r292 (kcons r293 noKids))
theorem r361 : Row 246546432 21 1712128 1092275 := branch 26 13 21 [5,43691] .odds [[]] (xs:=[25]) rfl rfl rfl rfl rfl (kcons (close 12 [13,43691] rfl) noKids)
theorem r363 : Row 291373056 21 12140544 7645925 := branch 26 14 21 [5,7,43691] .odds [[],[]] (xs:=[23,25]) rfl rfl rfl rfl rfl (kcons (close 11 [5,7,43691] rfl) (kcons (close 13 [7,43691] rfl) noKids))
theorem r365 : Row 383385600 27 491520 305837 := branch 29 15 27 [7,43691] .odds [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r368 : Row 318636032 19 39829504 24772797 := branch 25 14 19 [3,7,43691] .odds [[],[]] (xs:=[19,23]) rfl rfl rfl rfl rfl (kcons r297 (kcons (close 11 [3,7,43691] rfl) noKids))
theorem r369 : Row 356122624 21 22257664 13762665 := branch 23 13 21 [3,5,7,43691] .odds [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r371 : Row 465698816 21 29106176 17694855 := branch 22 13 21 [3,5,43691] .odds [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r373 : Row 550371328 21 68796416 41287995 := branch 24 14 21 [3,5,7,43691] .odds [[]] (xs:=[23]) rfl rfl rfl rfl rfl (kcons (close 11 [3,5,7,43691] rfl) noKids)
theorem r377 : Row 2752512 9 57344 43691 := branch 44 13 9 [43691] .odds [[],[],[],[],[],[]] (xs:=[13,19,25,31,37,43]) rfl rfl rfl rfl rfl (kcons r300 (kcons r301 (kcons r302 (kcons (close 8 [43691] rfl) (kcons r304 (kcons (close 11 [11,43691] rfl) noKids))))))
theorem r378 : Row 5111808 15 425984 305837 := branch 42 15 15 [7,43691] .odds [[],[],[],[]] (xs:=[19,25,31,37]) rfl rfl rfl rfl rfl (kcons r306 (kcons r307 (kcons (close 10 [7,43691] rfl) (kcons (close 14 [7,19,43691] rfl) noKids))))
theorem r379 : Row 7471104 21 311296 218455 := branch 35 14 21 [5,43691] .odds [[],[]] (xs:=[25,31]) rfl rfl rfl rfl rfl (kcons r310 (kcons (close 9 [5,43691] rfl) noKids))
theorem r380 : Row 9830400 27 819200 567983 := branch 36 15 27 [13,43691] .odds [[]] (xs:=[31]) rfl rfl rfl rfl rfl (kcons (close 10 [13,43691] rfl) noKids)
theorem r382 : Row 4587520 9 573440 393219 := branch 33 14 9 [3,43691] .odds [[],[],[],[],[],[],[],[],[]] (xs:=[9,11,13,17,19,23,27,29,31]) rfl rfl rfl rfl rfl (kcons r313 (kcons r314 (kcons r315 (kcons r316 (kcons r317 (kcons r318 (kcons r319 (kcons r320 (kcons (close 9 [3,43691] rfl) noKids)))))))))
theorem r383 : Row 5898240 11 65536 43691 := branch 37 16 11 [43691] .odds [[],[]] (xs:=[13,31]) rfl rfl rfl rfl rfl (kcons r322 (kcons (close 11 [43691] rfl) noKids))
theorem r384 : Row 7208960 13 1802240 1179657 := branch 32 15 13 [3,43691] .odds [[],[],[],[],[],[],[]] (xs:=[13,17,19,23,27,29,31]) rfl rfl rfl rfl rfl (kcons r324 (kcons r325 (kcons r326 (kcons r327 (kcons r328 (kcons r329 (kcons (close 10 [3,43691] rfl) noKids)))))))
theorem r385 : Row 8519680 15 4259840 2752533 := branch 32 16 15 [3,7,43691] .odds [[],[],[],[],[],[]] (xs:=[17,19,23,27,29,31]) rfl rfl rfl rfl rfl (kcons r331 (kcons r332 (kcons r333 (kcons r334 (kcons r335 (kcons (close 11 [3,7,43691] rfl) noKids))))))
theorem r386 : Row 11141120 19 5570560 3538971 := branch 32 16 19 [3,43691] .odds [[],[],[],[]] (xs:=[19,23,29,31]) rfl rfl rfl rfl rfl (kcons r337 (kcons r338 (kcons (close 15 [3,43691] rfl) (kcons (close 11 [3,43691] rfl) noKids))))
theorem r387 : Row 12451840 21 622592 393219 := branch 29 15 21 [3,43691] .odds [[],[]] (xs:=[23,27]) rfl rfl rfl rfl rfl (kcons r341 (kcons (close 13 [7,43691] rfl) noKids))
theorem r388 : Row 15073280 25 1884160 1179657 := branch 28 14 25 [3,43691] .odds [[]] (xs:=[27]) rfl rfl rfl rfl rfl (kcons (close 12 [7,43691] rfl) noKids)
theorem r391 : Row 8257536 11 344064 218455 := branch 27 14 11 [5,43691] .odds [[],[],[],[],[]] (xs:=[11,13,19,23,25]) rfl rfl rfl rfl rfl (kcons r344 (kcons r345 (kcons r346 (kcons (close 11 [5,43691] rfl) (kcons (close 13 [13,43691] rfl) noKids)))))
theorem r392 : Row 10092544 13 630784 393219 := branch 25 13 13 [3,43691] .odds [[],[],[],[]] (xs:=[13,17,19,23]) rfl rfl rfl rfl rfl (kcons r349 (kcons r350 (kcons r351 (kcons (close 10 [3,43691] rfl) noKids))))
theorem r393 : Row 11927552 15 212992 131073 := branch 27 14 15 [3,43691] .odds [[3],[],[],[],[]] (xs:=[17,19,23,25]) rfl rfl rfl rfl rfl (kcons r353 (kcons r354 (kcons (close 11 [3,43691] rfl) (kcons (close 13 [3,43691] rfl) noKids))))
theorem r394 : Row 15597568 19 1949696 1179657 := branch 26 14 19 [3,43691] .odds [[],[],[]] (xs:=[19,23,25]) rfl rfl rfl rfl rfl (kcons r357 (kcons (close 11 [3,43691] rfl) (kcons (close 13 [3,13,43691] rfl) noKids)))
theorem r395 : Row 17432576 21 1089536 655365 := branch 23 13 21 [3,5,43691] .odds [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r397 : Row 12976128 13 360448 218455 := branch 26 15 13 [5,43691] .odds [[],[],[]] (xs:=[13,19,25]) rfl rfl rfl rfl rfl (kcons r360 (kcons r361 (kcons (close 14 [13,43691] rfl) noKids)))
theorem r398 : Row 15335424 15 2555904 1529185 := branch 27 16 15 [5,7,43691] .odds [[],[],[]] (xs:=[19,23,25]) rfl rfl rfl rfl rfl (kcons r363 (kcons (close 13 [5,7,43691] rfl) (kcons r365 noKids)))
theorem r399 : Row 22413312 21 1867776 1092275 := branch 26 15 21 [5,43691] .odds [[],[]] (xs:=[23,25]) rfl rfl rfl rfl rfl (kcons (close 12 [5,43691] rfl) (kcons (close 14 [13,43691] rfl) noKids))
theorem r402 : Row 18743296 15 4685824 2752533 := branch 25 15 15 [3,7,43691] .odds [[],[],[]] (xs:=[17,19,23]) rfl rfl rfl rfl rfl (kcons r368 (kcons r369 (kcons (close 12 [3,7,43691] rfl) noKids)))
theorem r403 : Row 24510464 19 6127616 3538971 := branch 24 15 19 [3,43691] .odds [[],[]] (xs:=[19,23]) rfl rfl rfl rfl rfl (kcons r371 (kcons (close 12 [3,43691] rfl) noKids))
theorem r404 : Row 27394048 21 3424256 1966095 := branch 23 14 21 [3,5,43691] .odds [] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r406 : Row 28966912 19 14483456 8257599 := branch 26 16 19 [3,7,43691] .odds [[],[],[]] (xs:=[19,23,25]) rfl rfl rfl rfl rfl (kcons r373 (kcons (close 13 [3,7,43691] rfl) (kcons (close 15 [3,7,43691] rfl) noKids)))
theorem r407 : Row 32374784 21 8093696 4587555 := branch 23 15 21 [3,5,7,43691] .odds [[3]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem r409 : Row 42336256 21 10584064 5898285 := branch 24 15 21 [3,5,43691] .odds [[]] (xs:=[23]) rfl rfl rfl rfl rfl (kcons (close 12 [3,5,43691] rfl) noKids)
theorem r411 : Row 393216 5 65536 43691 := branch 37 16 5 [43691] .odds [[],[],[],[],[]] (xs:=[7,13,19,25,31]) rfl rfl rfl rfl rfl (kcons r377 (kcons r378 (kcons r379 (kcons r380 (kcons (close 11 [43691] rfl) noKids)))))
theorem r412 : Row 655360 7 655360 393219 := branch 30 17 7 [3,43691] .odds [[],[],[],[],[],[],[],[],[]] (xs:=[7,9,11,13,17,19,23,27,29]) rfl rfl rfl rfl rfl (kcons r382 (kcons r383 (kcons r384 (kcons r385 (kcons r386 (kcons r387 (kcons r388 (kcons (close 15 [7,43691] rfl) (kcons (close 16 [3,43691] rfl) noKids)))))))))
theorem r413 : Row 917504 9 229376 131073 := branch 25 15 9 [3,43691] .odds [[],[],[],[3],[],[],[]] (xs:=[9,11,13,17,19,23]) rfl rfl rfl rfl rfl (kcons r391 (kcons r392 (kcons r393 (kcons r394 (kcons r395 (kcons (close 12 [3,43691] rfl) noKids))))))
theorem r414 : Row 1179648 11 393216 218455 := branch 26 17 11 [5,43691] .odds [[],[],[],[],[]] (xs:=[11,13,19,23,25]) rfl rfl rfl rfl rfl (kcons r397 (kcons r398 (kcons r399 (kcons (close 14 [5,43691] rfl) (kcons (close 16 [13,43691] rfl) noKids)))))
theorem r415 : Row 1441792 13 720896 393219 := branch 25 16 13 [3,43691] .odds [[],[],[],[]] (xs:=[13,17,19,23]) rfl rfl rfl rfl rfl (kcons r402 (kcons r403 (kcons r404 (kcons (close 13 [3,43691] rfl) noKids))))
theorem r416 : Row 1703936 15 1703936 917511 := branch 25 17 15 [3,7,43691] .odds [[3],[],[],[3],[]] (xs:=[17,19,23]) rfl rfl rfl rfl rfl (kcons r406 (kcons r407 (kcons (close 14 [3,7,43691] rfl) noKids)))
theorem r417 : Row 2228224 19 2228224 1179657 := branch 25 17 19 [3,43691] .odds [[],[]] (xs:=[19,23]) rfl rfl rfl rfl rfl (kcons r409 (kcons (close 14 [3,43691] rfl) noKids))
theorem r418 : Row 2490368 21 1245184 655365 := branch 23 16 21 [3,5,43691] .odds [[3]] (xs:=[]) rfl rfl rfl rfl rfl noKids
theorem row_17 : Row 131072 3 262144 131073 := branch 24 18 3 [3,43691] .odds [[],[],[],[],[],[],[3],[],[],[3],[]] (xs:=[3,5,7,9,11,13,17,19,23]) rfl rfl rfl rfl rfl (kcons r411 (kcons r412 (kcons r413 (kcons r414 (kcons r415 (kcons r416 (kcons r417 (kcons r418 (kcons (close 15 [3,43691] rfl) noKids)))))))))
end Codex1052Replay.Layer17

namespace Codex1052Replay
open Erdos1052Residual

theorem excludeAt (a : ℕ) (ha : 14 ≤ a) (row : Row (2^a) 3 (2^(a+1)) (2^a+1))
    (n : ℕ) (h : Erdos1052.IsUnitaryPerfect n) (he : n.factorization 2 = a) : False := by
  have hn := h.2
  have h2 := Claude1052.two_dvd_of_isUnitaryPerfect h
  have hres := residual_of_prod hn he (by omega) ((Claude1052.isUnitaryPerfect_iff hn).1 h)
  have key := row (oddComponents n) hres (by
    intro q hq
    obtain ⟨p, hp, hp2, e, rfl⟩ := mem_oddComponents hq
    exact (show 3 ≤ p by have := hp.two_le; omega).trans (Nat.le_self_pow e p)) (by
    intro q hq
    exact Nat.Coprime.pow_left _ (Nat.coprime_two_left.2 (hres.hodd q hq)))
  have hnprod := two_pow_mul_prod_oddComponents hn h2
  rw [he] at hnprod
  rw [hnprod] at key
  have hd : 2^14 ∣ n := (Nat.prime_two.pow_dvd_iff_le_factorization hn.ne').mpr (he ▸ ha)
  simp only [Target, Finset.mem_insert, Finset.mem_singleton] at key
  rcases key with rfl | rfl | rfl | rfl <;> norm_num at hd

theorem exclude_14_15_17 (n : ℕ) (h : Erdos1052.IsUnitaryPerfect n) :
    ¬ (n.factorization 2 = 14 ∨ n.factorization 2 = 15 ∨ n.factorization 2 = 17) := by
  intro he
  rcases he with h14 | h15 | h17
  · exact excludeAt 14 (by decide) Layer14.row_14 n h h14
  · exact excludeAt 15 (by decide) Layer15.row_15 n h h15
  · exact excludeAt 17 (by decide) Layer17.row_17 n h h17

end Codex1052Replay

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H2_R1_H3_R2_H2_R1_H2_R1.H1 := Codex1052Replay.exclude_14_15_17
