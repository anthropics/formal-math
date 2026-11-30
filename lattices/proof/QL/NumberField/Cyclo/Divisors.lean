/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.NumberField.Cyclo.Primes
public import QL.NumberField.Dedekind.Divisors
import QL.Num.Special.Exp
import QL.Num.Series.Harmonic
import QL.Num.Prime.Count
import QL.Num.Logs.Basic
import QL.Num.Prime.Factors

/-! # The ideals of `R = ℤ[X]/(Xⁿ + 1)` that divide `q` (P01 Lemma 12.6 (b), Remark 12.11) -/

public section

namespace QL

open Finset Ideal UniqueFactorizationMonoid

variable {a q : ℕ}

theorem mem_idealDivisors (hq : q ≠ 0) {𝔞 : Ideal (Negacyclic ℤ (2 ^ a))} :
    𝔞 ∈ idealDivisors (2 ^ a) q ↔ 𝔞 ∣ span {(q : Negacyclic ℤ (2 ^ a))} :=
  mem_divisorsOf (span_natCast_ne_bot hq.bot_lt)

theorem mem_idealDivisors_iff_mem (hq : q ≠ 0) {𝔞 : Ideal (Negacyclic ℤ (2 ^ a))} :
    𝔞 ∈ idealDivisors (2 ^ a) q ↔ (q : Negacyclic ℤ (2 ^ a)) ∈ 𝔞 := by
  rw [mem_idealDivisors hq, dvd_iff_le, span_singleton_le_iff_mem]

theorem thetaQ_pow : thetaQ (2 ^ a) q ^ 2 ^ a = #(idealDivisors (2 ^ a) q) :=
  Real.rpow_inv_natCast_pow (Nat.cast_nonneg _) (by positivity)

theorem one_le_thetaQ (hq : q ≠ 0) : 1 ≤ thetaQ (2 ^ a) q :=
  Real.one_le_rpow (Nat.one_le_cast.2 (card_pos.2 ⟨_, (mem_idealDivisors hq).2 dvd_rfl⟩)) (by positivity)

private theorem thetaQ_le_of_card_le {c : ℝ} (hc : 0 ≤ c) (h : (#(idealDivisors (2 ^ a) q) : ℝ) ≤ c ^ 2 ^ a) :
    thetaQ (2 ^ a) q ≤ c :=
  le_of_pow_le_pow_left₀ (by positivity) hc (thetaQ_pow.trans_le h)

/-! ## The sum of the inverse norms -/

/-- Proof of Lemma 12.6 (b), the end: `2 exp (∑_(i ≤ ℓ) 1/i) ≤ max {2, 2 e log q / log 3} ≤ 5 log 2q`, where `ℓ` odd
primes divide `q ≥ 2`. -/
private theorem two_mul_exp_harmonic_le (hq : 2 ≤ q) :
    2 * Real.exp (harmonic #(q.primeFactors.erase 2)) ≤ 5 * Real.log (2 * q) := by
  have three_pow_le := Nat.three_pow_card_odd_primeFactors_le (n := q) (by omega)
  generalize #(q.primeFactors.erase 2) = l at three_pow_le ⊢
  calc _ ≤ max 2 (2 * Real.exp 1 * Real.log q / Real.log 3) := by
        obtain rfl | hl := l.eq_zero_or_pos
        · simp
        refine le_max_of_le_right ?_
        have exp_le : Real.exp (harmonic l) ≤ Real.exp 1 * l := by
          rw [← Real.exp_log (Nat.cast_pos.2 hl), ← Real.exp_add]
          exact Real.exp_le_exp.2 (harmonic_le_one_add_log l)
        have card_le : (l : ℝ) ≤ Real.log q / Real.log 3 := by
          rw [le_div_iff₀ (Real.log_pos (by norm_num)), ← Real.log_pow]
          exact Real.log_le_log (by positivity) (mod_cast three_pow_le)
        calc _ ≤ 2 * (Real.exp 1 * l) := by gcongr
          _ ≤ 2 * (Real.exp 1 * (Real.log q / Real.log 3)) := by gcongr
          _ = _ := by ring
    _ ≤ 5 * Real.log (2 * q) := by logs

/-- PAPER. P01 Lemma 12.6 (b). -/
theorem sum_inv_absNorm_le (hq : 2 ≤ q) :
    ∑ 𝔠 ∈ idealDivisors (2 ^ a) q, ((absNorm 𝔠 : ℝ))⁻¹ ≤ 5 * Real.log (2 * q) := by
  classical
  have hq0 : q ≠ 0 := by omega
  have inv_lt_one {𝔭 : Ideal (Negacyclic ℤ (2 ^ a))} (h : Prime 𝔭) : (absNorm 𝔭 : ℝ)⁻¹ < 1 :=
    inv_lt_one_of_one_lt₀ (mod_cast two_le_absNorm h)
  obtain ⟨B, hB, card_eq, primes⟩ := exists_sum_primes_le (a := a) hq0
  have split := primes (fun Q => Real.log (1 - (Q : ℝ)⁻¹)⁻¹) fun Q => by
    rw [Real.log_inv, neg_nonneg]
    exact Real.log_nonpos (sub_nonneg.2 (Nat.cast_inv_le_one Q)) (by simp)
  have odd_primes : (2 : ℝ) ^ a * ∑ b ∈ B, Real.log (1 - ((2 * 2 ^ a * b + 1 : ℕ) : ℝ)⁻¹)⁻¹ ≤ harmonic #B := by
    rw [mul_sum]
    refine (sum_le_sum fun b hb => ?_).trans (Finset.sum_inv_le_harmonic hB)
    have hb : 0 < b := Nat.pos_of_ne_zero fun h0 => hB (h0 ▸ hb)
    have le_half : ((2 * 2 ^ a * b + 1 : ℕ) : ℝ)⁻¹ ≤ 1 / 2 := by logs
    calc _ ≤ 2 ^ a * (2 * ((2 * 2 ^ a * b + 1 : ℕ) : ℝ)⁻¹) := by
          gcongr
          rw [Real.log_inv, neg_le, Real.le_log_iff_exp_le (by linarith)]
          exact Real.exp_neg_two_mul_le (by positivity) le_half
      _ = 2 * 2 ^ a / ((2 * 2 ^ a * b + 1 : ℕ) : ℝ) := by ring
      _ ≤ 2 * 2 ^ a / (2 * 2 ^ a * b) := by
          gcongr
          exact_mod_cast Nat.le_succ _
      _ = (b : ℝ)⁻¹ := by field_simp
  have prime_two : (if 2 ∣ q then Real.log (1 - ((2 : ℕ) : ℝ)⁻¹)⁻¹ else 0) ≤ Real.log 2 := by
    split_ifs
    exacts [le_of_eq (by norm_num), Real.log_nonneg one_le_two]
  calc _ ≤ ∏ 𝔭 ∈ primesOf (Negacyclic ℤ (2 ^ a)) q, (1 - (absNorm 𝔭 : ℝ)⁻¹)⁻¹ :=
        divisorSum_le_prod_primes
          (g := ⟨⟨fun 𝔠 => (absNorm 𝔠 : ℝ)⁻¹, by simp [one_eq_top]⟩, fun _ _ => by simp [mul_comm]⟩)
          (fun _ => inv_nonneg.2 (Nat.cast_nonneg _)) (fun _ => inv_lt_one) (span_natCast_ne_bot hq0.bot_lt)
    _ = Real.exp (∑ 𝔭 ∈ primesOf (Negacyclic ℤ (2 ^ a)) q, Real.log (1 - (absNorm 𝔭 : ℝ)⁻¹)⁻¹) := by
        rw [Real.exp_sum]
        exact prod_congr rfl fun 𝔭 h𝔭 =>
          (Real.exp_log (inv_pos.2 (sub_pos.2 (inv_lt_one (prime_of_mem_primesOf h𝔭))))).symm
    _ ≤ Real.exp (Real.log 2 + harmonic #B) := Real.exp_le_exp.2 (split.trans (add_le_add prime_two odd_primes))
    _ = 2 * Real.exp (harmonic #(q.primeFactors.erase 2)) := by rw [Real.exp_add, Real.exp_log two_pos, card_eq]
    _ ≤ 5 * Real.log (2 * q) := two_mul_exp_harmonic_le hq

/-! ## Their number -/

private theorem card_idealDivisors (hq : q ≠ 0) :
    #(idealDivisors (2 ^ a) q) =
      ∏ 𝔭 ∈ (normalizedFactors (span {(q : Negacyclic ℤ (2 ^ a))})).toFinset,
      ((normalizedFactors (span {(q : Negacyclic ℤ (2 ^ a))})).count 𝔭 + 1) :=
  card_divisorsOf (span_natCast_ne_bot hq.bot_lt)

/-- PAPER. P01 Remark 12.11: `2^i` is divisible by exactly `i n + 1 ≤ (i + 1)^n` ideals. -/
theorem card_idealDivisors_two_pow (a i : ℕ) :
    #(idealDivisors (2 ^ a) (2 ^ i)) = i * 2 ^ a + 1 ∧ i * 2 ^ a + 1 ≤ (i + 1) ^ 2 ^ a := by
  have bernoulli := one_add_mul_le_pow (show (-2 : ℤ) ≤ i by omega) (2 ^ a)
  rw [add_comm, mul_comm, add_comm 1] at bernoulli
  refine ⟨?_, mod_cast bernoulli⟩
  obtain ⟨h𝔭, -, e⟩ := span_two_eq (zeta_pow_card (S := ℤ) (N := 2 ^ a))
  rw [card_idealDivisors (by positivity), Nat.cast_pow, ← span_singleton_pow, e, ← pow_mul, normalizedFactors_pow,
    normalizedFactors_irreducible h𝔭.irreducible, normalize_eq]
  rcases i.eq_zero_or_pos with rfl | hi
  · simp
  · rw [Multiset.toFinset_nsmul _ _ (by positivity)]
    simp [mul_comm]

/-- PAPER. P01 Remark 12.11: a power `p^i` of an odd prime is divisible by exactly `(i + 1)^(n/f)` ideals, where `f` is
the order of `p` modulo `2n`. -/
theorem card_idealDivisors_odd_pow (a i : ℕ) {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) :
    #(idealDivisors (2 ^ a) (p ^ i)) = (i + 1) ^ (2 ^ a / orderOf (p : ZMod (2 * 2 ^ a))) := by
  rw [← (primesOf_odd hp h2).2, card_idealDivisors (pow_ne_zero _ hp.ne_zero), Nat.cast_pow, ← span_singleton_pow,
    normalizedFactors_pow]
  rcases i.eq_zero_or_pos with rfl | hi
  · simp
  · rw [Multiset.toFinset_nsmul _ _ hi.ne', prod_congr rfl fun 𝔭 h => by
      rw [Multiset.count_nsmul, Multiset.count_eq_one_of_mem (nodup_normalizedFactors_odd hp h2)
        (Multiset.mem_toFinset.1 h), mul_one], prod_const, primesOf]

private theorem divisorSum_one_pow (p v : ℕ) :
    divisorSum 1 (span {(p : Negacyclic ℤ (2 ^ a))} ^ v) = #(idealDivisors (2 ^ a) (p ^ v)) := by
  rw [span_singleton_pow, ← Nat.cast_pow]
  exact (sum_const 1).trans (nsmul_one _)

private theorem divisorSum_two_pow_le (v : ℕ) :
    divisorSum 1 (span {((2 : ℕ) : Negacyclic ℤ (2 ^ a))} ^ v) ≤ 2 ^ 2 ^ a * ((2 : ℕ) : ℝ) ^ v := by
  have h : v * 2 ^ a + 1 ≤ 2 ^ 2 ^ a * 2 ^ v :=
    calc _ ≤ (2 ^ a + 1) * (v + 1) := (Nat.le_add_right _ (2 ^ a + v)).trans_eq (by ring)
      _ ≤ _ := Nat.mul_le_mul Nat.lt_two_pow_self Nat.lt_two_pow_self
  rw [divisorSum_one_pow, (card_idealDivisors_two_pow a v).1]
  exact_mod_cast h

/-- For an odd prime `p`, `p^v` has at most `(p^v)^(n / log 2n)` divisors in `R`. -/
private theorem divisorSum_odd_pow_le {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (v : ℕ) :
    divisorSum 1 (span {(p : Negacyclic ℤ (2 ^ a))} ^ v) ≤ ((p : ℝ) ^ v) ^ (2 ^ a / Real.log (2 * 2 ^ a)) := by
  have primes : ((2 ^ a / orderOf (p : ZMod (2 * 2 ^ a)) : ℕ) : ℝ) ≤ 2 ^ a * Real.log p / Real.log (2 * 2 ^ a) := by
    have norm := ((Nat.le_mul_of_pos_right _ (orderQuot_pos hp.one_lt (coprime_two_mul_two_pow a hp h2))).trans
      (Nat.le_succ _)).trans_eq (pow_orderOf_eq hp.pos).symm
    logs [hp.two_le, Real.log (2 * 2 ^ a) ≤ orderOf (p : ZMod (2 * 2 ^ a)) * Real.log p, 0 < Real.log (2 * 2 ^ a)]
  rw [divisorSum_one_pow, card_idealDivisors_odd_pow a v hp h2]
  logs [hp.two_le]

/-- `θ_q = q^(o(1))` (compare P01 Remark 12.11). -/
theorem thetaQ_le {q : ℕ} (hq : q ≠ 0) :
    thetaQ (2 ^ a) q ≤ 2 * (q : ℝ) ^ (1 / (2 ^ a : ℝ) + 1 / Real.log (2 * 2 ^ a)) := by
  set β : ℝ := 2 ^ a / Real.log (2 * 2 ^ a) with hβ
  have hβ0 : 0 ≤ β := by logs [β]
  have hq' : ∏ p ∈ q.primeFactors, (p : ℝ) ^ q.factorization p = q := by
    exact_mod_cast congrArg (Nat.cast : ℕ → ℝ) (Nat.prod_factorization_pow_eq_self hq)
  refine thetaQ_le_of_card_le (by positivity) ((card_divisorsOf_natCast_le hq (c := fun p =>
    (if p = 2 then 2 ^ 2 ^ a else 1) * ((p : ℝ) ^ q.factorization p) ^ (1 + β)) fun p hp => ?_).trans ?_)
  · have hY : (1 : ℝ) ≤ (p : ℝ) ^ q.factorization p := one_le_pow₀ (by exact_mod_cast hp.one_le)
    split_ifs with h
    · subst h
      exact (divisorSum_two_pow_le _).trans (by logs)
    · exact (divisorSum_odd_pow_le hp h _).trans (by logs [β])
  · rw [prod_mul_distrib, prod_ite_eq', Real.finsetProd_rpow _ _ fun p _ => by positivity, hq', mul_pow,
      ← Real.rpow_natCast (_ ^ _), ← Real.rpow_mul (Nat.cast_nonneg _)]
    refine mul_le_mul ?_ (le_of_eq (congrArg _ ?_)) (by positivity) (by positivity)
    · split_ifs; exacts [le_rfl, one_le_pow₀ one_le_two]
    · rw [hβ]
      push_cast
      field_simp

/-- An ideal that divides `q q'` is the product of a divisor of `q` and a divisor of `q'`. -/
private theorem card_idealDivisors_mul_le {q q' : ℕ} (hq : q ≠ 0) (hq' : q' ≠ 0) :
    #(idealDivisors (2 ^ a) (q * q')) ≤ #(idealDivisors (2 ^ a) q) * #(idealDivisors (2 ^ a) q') := by
  have sum_le :=
    divisorSum_mul_le (g := 1) (fun _ => zero_le_one) (span_natCast_ne_bot (R := Negacyclic ℤ (2 ^ a)) hq.bot_lt)
    (span_natCast_ne_bot hq'.bot_lt)
  simp only [divisorSum, span_singleton_mul_span_singleton, ← Nat.cast_mul, MonoidHom.one_apply, sum_const,
    nsmul_one] at sum_le
  exact_mod_cast sum_le

/-- PAPER. P01 Remark 12.11: `θ_q` is at most the number of divisors of `q`, by the two counts for prime powers. -/
theorem thetaQ_le_card_divisors {q : ℕ} (hq : q ≠ 0) : thetaQ (2 ^ a) q ≤ #q.divisors := by
  have h : #(idealDivisors (2 ^ a) q) ≤ #q.divisors ^ 2 ^ a := by
    induction q using Nat.recOnPosPrimePosCoprime with
    | zero => exact absurd rfl hq
    | one => simpa using (card_idealDivisors_two_pow a 0).1.le
    | prime_pow p i hp _ =>
      rw [Nat.divisors_prime_pow hp, card_map, card_range]
      obtain rfl | h2 := eq_or_ne p 2
      · exact (card_idealDivisors_two_pow a i).1.trans_le (card_idealDivisors_two_pow a i).2
      · exact (card_idealDivisors_odd_pow a i hp h2).trans_le (Nat.pow_le_pow_right i.succ_pos (Nat.div_le_self ..))
    | coprime q q' h h' hc ih ih' =>
      rw [hc.card_divisors_mul, mul_pow]
      exact (card_idealDivisors_mul_le (by omega) (by omega)).trans (Nat.mul_le_mul (ih (by omega)) (ih' (by omega)))
  exact thetaQ_le_of_card_le (Nat.cast_nonneg _) (mod_cast h)

/-- PAPER. Proof of P01 Theorem 9.1: `θ_q ≤ 2` for a prime `q`. If `q` is odd, `q R` is the product of at most `n`
distinct primes and is divisible by at most `2ⁿ` ideals; for `q = 2` the number of these ideals is `n + 1 ≤ 2ⁿ`. -/
theorem thetaQ_le_two {q : ℕ} (hq : q.Prime) : thetaQ (2 ^ a) q ≤ 2 := by
  have h : #(idealDivisors (2 ^ a) q) ≤ 2 ^ 2 ^ a := by
    obtain rfl | h2 := eq_or_ne q 2
    · obtain ⟨count, le⟩ := card_idealDivisors_two_pow a 1
      exact count.trans_le le
    · have count := card_idealDivisors_odd_pow a 1 hq h2
      rw [pow_one] at count
      exact count.trans_le (Nat.pow_le_pow_right two_pos (Nat.div_le_self ..))
  exact thetaQ_le_of_card_le zero_le_two (mod_cast h)

end QL
