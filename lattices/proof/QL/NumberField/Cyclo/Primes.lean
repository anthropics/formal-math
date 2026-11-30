/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.NumberField.Cyclo.Integers
public import QL.NumberField.Dedekind.Primes
public import QL.Num.ZMod.Order
public import QL.Algebra.Negacyclic.Mod
import QL.Num.Prime.Totient
import Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal

/-! # The primes of `R = ℤ[X]/(Xⁿ + 1)`, `n = 2^a`

The number `2` is the `n`-th power of a prime of norm 2, and a prime over an odd `p` has norm `p^f`, `f` the order
of `p` modulo `2n`. -/

public section

namespace QL

open Finset Ideal NumberField Polynomial IsCyclotomicExtension UniqueFactorizationMonoid

variable {a p q : ℕ}

/-- `(2) = 𝔭ⁿ` for the prime `𝔭 = (z - 1)` of norm 2, `z` any root of `Xⁿ + 1`. -/
theorem span_two_eq {z : Negacyclic ℤ (2 ^ a)} (hz : z ^ 2 ^ a = -1) :
    Prime (span {z - 1}) ∧ absNorm (span {z - 1}) = 2 ∧ span {((2 : ℕ) : Negacyclic ℤ (2 ^ a))} =
      span {z - 1} ^ 2 ^ a := by
  obtain ⟨K, _, _, _, ⟨e⟩⟩ := exists_equiv_ringOfIntegers a
  have hζ : IsPrimitiveRoot (e z : K) (2 ^ (a + 1)) :=
    isPrimitiveRoot_of_pow (by simpa using congrArg (fun x => (e x : K)) hz)
  have span_eq : span {z - 1} = (span {hζ.toInteger - 1}).map e.symm := by
    simp [map_span, show hζ.toInteger = e z from rfl]
  have h := congrArg (Ideal.map e.symm) (Rat.map_eq_span_zeta_sub_one_pow 2 a hζ)
  have hN := (absNorm_map_equiv e.symm _).trans (Rat.absNorm_span_zeta_sub_one 2 a hζ)
  rw [Rat.finrank (2 ^ (a + 1)), Nat.totient_two_pow, Ideal.map_pow, ← span_eq] at h
  rw [← span_eq] at hN
  have := Rat.isPrime_span_zeta_sub_one 2 a hζ
  refine ⟨prime_of_isPrime (fun h0 => by simp [h0] at hN) (span_eq ▸ map_isPrime_of_equiv e.symm), hN, ?_⟩
  simpa [map_span, map_ofNat] using h

theorem primesOf_two {z : Negacyclic ℤ (2 ^ a)} (hz : z ^ 2 ^ a = -1) : primesOf _ 2 = {span {z - 1}} := by
  obtain ⟨prime, -, span_two⟩ := span_two_eq hz
  rw [primesOf, span_two, normalizedFactors_pow, normalizedFactors_irreducible prime.irreducible, normalize_eq,
    Multiset.toFinset_nsmul _ _ (by positivity), Multiset.toFinset_singleton]

theorem coprime_two_mul_two_pow (a : ℕ) (hp : p.Prime) (h2 : p ≠ 2) : p.Coprime (2 * 2 ^ a) :=
  pow_succ' 2 a ▸ ((Nat.coprime_primes hp Nat.prime_two).2 h2).pow_right _

theorem absNorm_span_natCast_negacyclic : absNorm (span {(p : Negacyclic ℤ (2 ^ a))}) = p ^ 2 ^ a := by
  rw [absNorm_span_natCast, Negacyclic.finrank_eq]

section
variable (hp : p.Prime) (h2 : p ≠ 2)
include hp h2

/-- A prime of `R` over an odd prime `p` has norm `p^f`, `f` the order of `p` modulo `2n`. -/
theorem absNorm_eq_pow_orderOf {𝔭 : Ideal (Negacyclic ℤ (2 ^ a))} (h : 𝔭 ∈ primesOf _ p) :
    absNorm 𝔭 = p ^ orderOf (p : ZMod (2 * 2 ^ a)) := by
  obtain ⟨K, _, _, _, ⟨e⟩⟩ := exists_equiv_ringOfIntegers a
  rw [pow_succ'] at *
  have := Fact.mk hp
  obtain ⟨prime, dvd⟩ := (mem_primesOf hp.pos).1 h
  have hP : (𝔭.map e).IsPrime := map_isPrime_of_equiv e
  have := liesOver_of_mem_primesOf hp ((mem_primesOf hp.pos).2
    ⟨hP, dvd_span_singleton.2 (by simpa using mem_map_of_mem e (dvd_span_singleton.1 dvd))⟩)
  rw [← absNorm_map_equiv e, ← pow_inertiaDeg p, Rat.inertiaDeg_eq_of_not_dvd (m := 2 * 2 ^ a) p _ _
    (hp.coprime_iff_not_dvd.1 (coprime_two_mul_two_pow a hp h2))]

/-- As `Xⁿ + 1` is squarefree modulo an odd `p`, so is `p R`. -/
theorem nodup_normalizedFactors_odd : (normalizedFactors (span {(p : Negacyclic ℤ (2 ^ a))})).Nodup := by
  have := Fact.mk hp
  have degree_ne : ((2 ^ a : ℕ) : ZMod p) ≠ 0 := fun h =>
    h2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 (hp.dvd_of_dvd_pow ((ZMod.natCast_eq_zero_iff ..).1 h)))
  have squarefree : Squarefree (X ^ 2 ^ a + 1 : (ZMod p)[X]) := by
    simpa using (separable_X_pow_sub_C (-1 : ZMod p) degree_ne (by simp)).squarefree
  have : IsReduced (NegacyclicMod (2 ^ a) p) :=
    (isRadical_iff_quotient_reduced _).1 (isRadical_iff_span_singleton.1 squarefree.isRadical)
  have hr : (span {(p : Negacyclic ℤ (2 ^ a))}).IsRadical := (isRadical_iff_quotient_reduced _).2
    (isReduced_of_injective _ (Negacyclic.quotEquiv (2 ^ a) p).injective)
  refine (squarefree_iff_nodup_normalizedFactors (span_natCast_ne_bot hp.pos)).1 ?_
  exact IsRadical.squarefree (span_natCast_ne_bot hp.pos) fun k 𝔞 h =>
    dvd_iff_le.2 fun x hx => hr ⟨k, le_of_dvd h (pow_mem_pow hx k)⟩

/-- An odd prime is the product of `n / f` distinct primes of `R`. -/
theorem primesOf_odd :
    ∏ 𝔭 ∈ primesOf (Negacyclic ℤ (2 ^ a)) p, 𝔭 = span {(p : Negacyclic ℤ (2 ^ a))} ∧
      (primesOf (Negacyclic ℤ (2 ^ a)) p).card = 2 ^ a / orderOf (p : ZMod (2 * 2 ^ a)) := by
  have product : ∏ 𝔭 ∈ primesOf (Negacyclic ℤ (2 ^ a)) p, 𝔭 = span {(p : Negacyclic ℤ (2 ^ a))} := by
    rw [primesOf, Finset.prod, Multiset.map_id', Multiset.toFinset_val, (nodup_normalizedFactors_odd hp h2).dedup,
      Ideal.prod_normalizedFactors_eq_self (span_natCast_ne_bot hp.pos)]
  have norms := congrArg absNorm product
  rw [map_prod, Finset.prod_congr rfl fun _ => absNorm_eq_pow_orderOf hp h2, Finset.prod_const, ← pow_mul,
    absNorm_span_natCast_negacyclic, Nat.pow_right_inj hp.one_lt] at norms
  exact ⟨product, (Nat.div_eq_of_eq_mul_right
    (ZMod.orderOf_natCast_pos (coprime_two_mul_two_pow a hp h2)) norms.symm).symm⟩

end

/-- The primes of `R` over `q` (proof of Lemma 12.6 (b)): one of norm 2 if `q` is even; for each odd prime `p ∣ q` at
most `n` primes of one norm `2 n b + 1`, with distinct `b ≥ 1`. -/
theorem exists_sum_primes_le (hq : q ≠ 0) :
    ∃ B : Finset ℕ, 0 ∉ B ∧ #B = #(q.primeFactors.erase 2) ∧ ∀ φ : ℕ → ℝ, (∀ Q, 0 ≤ φ Q) →
      ∑ 𝔭 ∈ primesOf (Negacyclic ℤ (2 ^ a)) q, φ (absNorm 𝔭) ≤
        (if 2 ∣ q then φ 2 else 0) + 2 ^ a * ∑ b ∈ B, φ (2 * 2 ^ a * b + 1) := by
  have odd {p} (hp : p ∈ q.primeFactors.erase 2) : p.Prime ∧ p.Coprime (2 * 2 ^ a) :=
    have prime := Nat.prime_of_mem_primeFactors (mem_of_mem_erase hp)
    ⟨prime, coprime_two_mul_two_pow a prime (ne_of_mem_erase hp)⟩
  have distinct : Set.InjOn (orderQuot (2 * 2 ^ a)) (q.primeFactors.erase 2) := injOn_orderQuot.mono fun _ => odd
  refine ⟨image (orderQuot (2 * 2 ^ a)) _, fun h => ?_, card_image_of_injOn distinct, fun φ hφ => ?_⟩
  · obtain ⟨p, hp, h0⟩ := mem_image.1 h
    exact (orderQuot_pos (odd hp).1.one_lt (odd hp).2).ne' h0
  have above (p) (hp : p ∈ q.primeFactors) : ∑ 𝔭 ∈ primesOf (Negacyclic ℤ (2 ^ a)) p, φ (absNorm 𝔭) ≤
      if p = 2 then φ 2 else 2 ^ a * φ (2 * 2 ^ a * orderQuot (2 * 2 ^ a) p + 1) := by
    split_ifs with h2
    · have root := zeta_pow_card (S := ℤ) (N := 2 ^ a)
      rw [h2, primesOf_two root, sum_singleton, (span_two_eq root).2.1]
    · have prime := Nat.prime_of_mem_primeFactors hp
      rw [← pow_orderOf_eq prime.pos, sum_congr rfl fun 𝔭 h𝔭 => by rw [absNorm_eq_pow_orderOf prime h2 h𝔭],
        sum_const, nsmul_eq_mul, (primesOf_odd prime h2).2]
      exact mul_le_mul_of_nonneg_right (mod_cast Nat.div_le_self ..) (hφ _)
  rw [sum_image distinct, mul_sum]
  refine ((sum_primesOf_le hq.bot_lt fun _ _ => hφ _).trans (sum_le_sum above)).trans_eq ?_
  rw [sum_ite, filter_eq', filter_ne']
  by_cases h : 2 ∣ q <;> simp [h, hq, Nat.prime_two]

end QL
