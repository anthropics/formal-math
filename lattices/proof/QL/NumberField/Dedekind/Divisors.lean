/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Number.Divisors
public import QL.NumberField.Dedekind.Primes
import Mathlib.Data.Multiset.Interval
public import QL.Algebra.Ring.Integers
import QL.Comb.Sums

/-! # The divisors of an ideal of a Dedekind domain: their number, sums over them -/

public section

namespace QL

open Finset Ideal UniqueFactorizationMonoid

variable {R : Type*} [CommRing R] {g : Ideal R →* ℝ}

/-- `∑_(𝔡 ∣ 𝔮) g(𝔡)`, for a multiplicative `g`. -/
@[expose] noncomputable def divisorSum (g : Ideal R →* ℝ) (𝔮 : Ideal R) : ℝ := ∑ 𝔡 ∈ divisorsOf 𝔮, g 𝔡

theorem divisorSum_nonneg (h0 : ∀ 𝔡, 0 ≤ g 𝔡) (𝔮 : Ideal R) : 0 ≤ divisorSum g 𝔮 := sum_nonneg fun _ _ => h0 _

variable [IsDedekindDomain R]

theorem mem_divisorsOf {𝔮 𝔡 : Ideal R} (h : 𝔮 ≠ ⊥) : 𝔡 ∈ divisorsOf 𝔮 ↔ 𝔡 ∣ 𝔮 := by
  have := fintypeSubtypeDvd 𝔮 h
  have finite : {𝔡 | 𝔡 ∣ 𝔮}.Finite := (Finite.of_fintype {𝔡 : Ideal R // 𝔡 ∣ 𝔮} :)
  simp [divisorsOf, finite]

theorem card_divisorsOf {𝔮 : Ideal R} (h0 : 𝔮 ≠ ⊥) :
    #(divisorsOf 𝔮) = ∏ 𝔭 ∈ (normalizedFactors 𝔮).toFinset, ((normalizedFactors 𝔮).count 𝔭 + 1) := by
  have ne {𝔞} (h : 𝔞 ∈ divisorsOf 𝔮) : 𝔞 ≠ 0 := ne_zero_of_dvd_ne_zero h0 ((mem_divisorsOf h0).1 h)
  rw [← Multiset.card_Iic]
  refine card_bij (fun 𝔞 _ => normalizedFactors 𝔞) (fun 𝔞 h => ?_) (fun 𝔞 h 𝔟 h' e => ?_) fun s hs => ?_
  · exact mem_Iic.2 ((dvd_iff_normalizedFactors_le_normalizedFactors (ne h) h0).1 ((mem_divisorsOf h0).1 h))
  · rw [← Ideal.prod_normalizedFactors_eq_self (ne h), e, Ideal.prod_normalizedFactors_eq_self (ne h')]
  · have hs := mem_Iic.1 hs
    refine ⟨s.prod, (mem_divisorsOf h0).2 ?_,
      normalizedFactors_prod_of_prime fun 𝔭 h => prime_of_normalized_factor 𝔭 (Multiset.mem_of_le hs h)⟩
    exact (Multiset.prod_dvd_prod_of_le hs).trans (Ideal.prod_normalizedFactors_eq_self h0).dvd

theorem divisorSum_one_le : divisorSum g 1 ≤ 1 := by
  have divisors_eq : divisorsOf (1 : Ideal R) = {1} := by
    ext 𝔡
    rw [mem_divisorsOf one_ne_zero, ← isUnit_iff_dvd_one, Ideal.isUnit_iff, mem_singleton, one_eq_top]
  rw [divisorSum, divisors_eq, sum_singleton, map_one]

theorem divisorSum_mul_le (h0 : ∀ 𝔡, 0 ≤ g 𝔡) {𝔞 𝔟 : Ideal R} (h𝔞 : 𝔞 ≠ ⊥) (h𝔟 : 𝔟 ≠ ⊥) :
    divisorSum g (𝔞 * 𝔟) ≤ divisorSum g 𝔞 * divisorSum g 𝔟 := by
  simp_rw [divisorSum, sum_mul_sum, ← sum_product', ← map_mul]
  refine Finset.sum_le_sum_of_cover (fun p : Ideal R × Ideal R => p.1 * p.2) h0 fun 𝔡 h𝔡 => ?_
  obtain ⟨𝔡₁, 𝔡₂, h₁, h₂, rfl⟩ := exists_dvd_and_dvd_of_dvd_mul ((mem_divisorsOf (mul_ne_zero h𝔞 h𝔟)).1 h𝔡)
  exact ⟨(𝔡₁, 𝔡₂), mem_product.2 ⟨(mem_divisorsOf h𝔞).2 h₁, (mem_divisorsOf h𝔟).2 h₂⟩, rfl⟩

theorem divisorSum_prod_le (h0 : ∀ 𝔡, 0 ≤ g 𝔡) {ι : Type*} {s : Finset ι} {𝔞 : ι → Ideal R} {c : ι → ℝ}
    (h : ∀ i ∈ s, 𝔞 i ≠ ⊥) (hc : ∀ i ∈ s, divisorSum g (𝔞 i) ≤ c i) : divisorSum g (∏ i ∈ s, 𝔞 i) ≤ ∏ i ∈ s, c i :=
  (le_prod_of_submultiplicative_on_pred_of_nonneg (divisorSum g) (· ≠ ⊥) (divisorSum_nonneg h0) divisorSum_one_le
    (fun _ _ => divisorSum_mul_le h0) (fun _ _ => mul_ne_zero) _ _ h).trans
    (prod_le_prod₀ (fun _ _ => divisorSum_nonneg h0 _) hc)

theorem divisorSum_prime_pow_le (h0 : ∀ 𝔡, 0 ≤ g 𝔡) {𝔭 : Ideal R} (h𝔭 : Prime 𝔭) (e : ℕ) :
    divisorSum g (𝔭 ^ e) ≤ ∑ i ∈ range (e + 1), g 𝔭 ^ i := by
  simp_rw [← map_pow]
  refine Finset.sum_le_sum_of_cover (fun i => 𝔭 ^ i) h0 fun 𝔡 h𝔡 => ?_
  obtain ⟨i, hi, h⟩ := (dvd_prime_pow h𝔭 e).1 ((mem_divisorsOf (pow_ne_zero _ h𝔭.ne_zero)).1 h𝔡)
  exact ⟨i, mem_range.2 (Nat.lt_succ_of_le hi), (associated_iff_eq.1 h).symm⟩

/-- `∑_(𝔡 ∣ 𝔮) g(𝔡) ≤ ∏_(𝔭 ∣ 𝔮) (1 - g(𝔭))⁻¹`, `𝔮 ≠ 0`, if `g ≥ 0` and `g < 1` at the primes. -/
theorem divisorSum_le_prod_primes (h0 : ∀ 𝔡, 0 ≤ g 𝔡) (h1 : ∀ 𝔭, Prime 𝔭 → g 𝔭 < 1) {𝔮 : Ideal R}
    (h : 𝔮 ≠ ⊥) : divisorSum g 𝔮 ≤ ∏ 𝔭 ∈ (normalizedFactors 𝔮).toFinset, (1 - g 𝔭)⁻¹ := by
  have hp 𝔭 (h𝔭 : 𝔭 ∈ (normalizedFactors 𝔮).toFinset) := prime_of_normalized_factor 𝔭 (Multiset.mem_toFinset.1 h𝔭)
  conv_lhs => rw [← Ideal.prod_normalizedFactors_eq_self h, prod_multiset_count]
  refine divisorSum_prod_le h0 (fun 𝔭 h𝔭 => pow_ne_zero _ (hp 𝔭 h𝔭).ne_zero)
    fun 𝔭 h𝔭 => (divisorSum_prime_pow_le h0 (hp 𝔭 h𝔭) _).trans ?_
  rw [← one_div, le_div_iff₀ (sub_pos.2 (h1 𝔭 (hp 𝔭 h𝔭))), mul_comm, mul_neg_geom_sum]
  exact sub_le_self _ (pow_nonneg (h0 𝔭) _)

theorem card_divisorsOf_natCast_le [CharZero R] {q : ℕ} (hq : q ≠ 0) {c : ℕ → ℝ}
    (hc : ∀ p : ℕ, p.Prime → divisorSum 1 (span {(p : R)} ^ q.factorization p) ≤ c p) :
    (#(divisorsOf (span {(q : R)})) : ℝ) ≤ ∏ p ∈ q.primeFactors, c p := by
  refine le_trans (by simp [divisorSum])
    (span_natCast_eq_prod (A := R) hq ▸ divisorSum_prod_le (g := 1) (fun _ => zero_le_one)
    (fun p hp => pow_ne_zero _ (span_natCast_ne_bot (Nat.pos_of_mem_primeFactors hp)))
    fun p hp => hc p (Nat.prime_of_mem_primeFactors hp))

end QL
