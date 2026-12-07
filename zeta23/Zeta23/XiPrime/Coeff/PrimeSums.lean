/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/-
Zeta23/XiPrime/Coeff/PrimeSums.lean — Mertens-level monomial sums and the prime sums Σ_{p≤e^u} log^b p / p.
Used for the k = 1 (N prime) part of the diagonal law [XF′ Lemma 7.1 (i), D_{1,1}].

  |Σ_{n ≤ e^u} (Λ(n)/n)(log n)^a − u^{a+1}/(a+1)| ≤ 2K(1+u)^a                    (mertens_step with f = v^a),
  |Σ_{p ≤ e^u, p prime} (log p)^{b}/p − u^{b}/b| ≤ C_b (1+u)^{b−1}   (b ≥ 2)      (non-primes: defect bound).
-/
import Zeta23.XiPrime.Coeff.NonSquarefree
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

open scoped BigOperators ArithmeticFunction
open Finset Real

noncomputable section

namespace Zeta23
namespace XiPrime

/-- Σ_{n ≤ e^u} (Λ n/n)·(log n)^a = u^{a+1}/(a+1) + O((1+u)^a). -/
theorem mertens_monomial (a : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    |(∑ n ∈ Ioc 0 ⌊Real.exp u⌋₊, Λ n / n * Real.log n ^ a) - u ^ (a + 1) / (a + 1)|
      ≤ 2 * KM * (1 + u) ^ a := by
  have h := mertens_step hu (fun v _ => by simpa using (hasDerivAt_id v).fun_pow a) (by fun_prop)
  rw [integral_pow, zero_pow (Nat.succ_ne_zero a), sub_zero] at h
  have h1 : |u ^ a| ≤ (1 + u) ^ a := by rw [abs_of_nonneg (pow_nonneg hu a)]; exact pow_le_pow_left₀ hu (by linarith) a
  have h2 : ∫ v in (0:ℝ)..u, |(a : ℝ) * v ^ (a - 1)| ≤ (1 + u) ^ a := by
    rw [intervalIntegral.integral_congr (g := fun v => (a : ℝ) * v ^ (a - 1)) (fun v hv => by
        rw [Set.uIcc_of_le hu] at hv; exact abs_of_nonneg (mul_nonneg (Nat.cast_nonneg a) (pow_nonneg hv.1 _))),
      intervalIntegral.integral_const_mul, integral_pow]
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · simp
    · rw [Nat.sub_add_cancel ha, zero_pow ha.ne', sub_zero, show ((a - 1 : ℕ) : ℝ) + 1 = a by rw [Nat.cast_sub ha]; push_cast; ring,
        mul_div_cancel₀ _ (by exact_mod_cast ha.ne')]
      exact pow_le_pow_left₀ hu (by linarith) a
  exact (h.trans (mul_le_mul_of_nonneg_left (add_le_add h1 h2) KM_nonneg)).trans_eq (by ring)

/-- Σ_{n ≤ X, n not prime} Λ(n)(log n)^a/n ≤ 2·Cdef·(log X)^{a−1}... we only need the crude form with u:
for n ≤ e^u:  Σ_{n not prime} Λ n (log n)^{b-1}/n ≤ u^{b-2}·2Cdef  (b ≥ 2). -/
lemma sum_not_prime_lam_logpow_div_le (b : ℕ) (hb : 2 ≤ b) {u : ℝ} (hu : 0 ≤ u) :
    ∑ n ∈ (Ioc 0 ⌊Real.exp u⌋₊).filter (fun n => ¬ n.Prime), Λ n / n * Real.log n ^ (b - 1)
      ≤ u ^ (b - 2) * (2 * Cdef) := by
  calc ∑ n ∈ (Ioc 0 ⌊Real.exp u⌋₊).filter (fun n => ¬ n.Prime), Λ n / n * Real.log n ^ (b - 1)
      ≤ ∑ n ∈ (Ioc 0 ⌊Real.exp u⌋₊).filter (fun n => ¬ n.Prime), u ^ (b - 2) * (2 * (Λ n * (Real.log n - Λ n) / n)) := by
        refine sum_le_sum fun n hn => ?_
        obtain ⟨hn', hnp⟩ := mem_filter.mp hn
        rcases eq_or_ne (Λ n) 0 with h0 | h0
        · simp [h0]
        · have h1 := (vonMangoldt_le_log_sub_of_not_prime h0 hnp).1
          have hlog : Real.log n ≤ u := log_le_of_mem_Ioc_floor_exp hn'
          have hlog0 : 0 ≤ Real.log n := Real.log_natCast_nonneg n
          have hsplit : Real.log n ^ (b - 1) = Real.log n ^ (b - 2) * Real.log n := by
            rw [← pow_succ]; congr 1; omega
          have hlog2 : Real.log n ≤ 2 * (Real.log n - Λ n) := by linarith
          calc Λ n / n * Real.log n ^ (b - 1)
              = (Λ n * (n:ℝ)⁻¹) * (Real.log n ^ (b - 2) * Real.log n) := by rw [hsplit, div_eq_mul_inv]
            _ ≤ (Λ n * (n:ℝ)⁻¹) * (u ^ (b - 2) * (2 * (Real.log n - Λ n))) := by
                have := ArithmeticFunction.vonMangoldt_nonneg (n := n); gcongr
            _ = u ^ (b - 2) * (2 * (Λ n * (Real.log n - Λ n) / n)) := by ring
    _ = u ^ (b - 2) * (2 * ∑ n ∈ (Ioc 0 ⌊Real.exp u⌋₊).filter (fun n => ¬ n.Prime),
          Λ n * (Real.log n - Λ n) / n) := by rw [mul_sum, mul_sum]
    _ ≤ u ^ (b - 2) * (2 * Cdef) := by
        have := sum_filter_le_Cdef ⌊Real.exp u⌋₊ (fun n => ¬ n.Prime) _ fun _ _ => le_rfl; gcongr

/-- the prime sum as "all n" minus "non-primes":  Σ_p log^b p/p = Σ_n Λ n log^{b−1} n/n − Σ_{n not prime} Λ n log^{b−1} n/n. -/
lemma sum_prime_logpow_eq (b : ℕ) (hb : 1 ≤ b) (X : ℕ) :
    ∑ p ∈ (Ioc 0 X).filter Nat.Prime, Real.log p ^ b / p
      = (∑ n ∈ Ioc 0 X, Λ n / n * Real.log n ^ (b - 1))
        - ∑ n ∈ (Ioc 0 X).filter (fun n => ¬ n.Prime), Λ n / n * Real.log n ^ (b - 1) := by
  rw [eq_sub_iff_add_eq, ← sum_filter_add_sum_filter_not (Ioc 0 X) Nat.Prime]
  congr 1
  refine sum_congr rfl fun p hp => ?_
  have hpp : p.Prime := (mem_filter.mp hp).2
  rw [ArithmeticFunction.vonMangoldt_apply_prime hpp, div_mul_eq_mul_div, ← pow_succ']
  congr 2; omega

/-- **Σ_{p ≤ e^u} (log p)^b/p = u^b/b + O((1+u)^{b−1})**  for b ≥ 2. -/
theorem prime_logpow_sum (b : ℕ) (hb : 2 ≤ b) : ∃ C : ℝ, ∀ u : ℝ, 0 ≤ u →
    |(∑ p ∈ (Ioc 0 ⌊Real.exp u⌋₊).filter Nat.Prime, Real.log p ^ b / p) - u ^ b / b|
      ≤ C * (1 + u) ^ (b - 1) := by
  refine ⟨2 * KM + 2 * Cdef, fun u hu => ?_⟩
  have hb1 : 1 ≤ b := by omega
  rw [sum_prime_logpow_eq b hb1]
  have hmain := mertens_monomial (b - 1) hu
  rw [Nat.sub_add_cancel hb1, show ((b - 1 : ℕ) : ℝ) + 1 = b by rw [Nat.cast_sub hb1]; push_cast; ring] at hmain
  have hnp := sum_not_prime_lam_logpow_div_le b hb hu
  have hnp0 : 0 ≤ ∑ n ∈ (Ioc 0 ⌊Real.exp u⌋₊).filter (fun n => ¬ n.Prime), Λ n / n * Real.log n ^ (b - 1) :=
    sum_nonneg fun n _ => mul_nonneg (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg n))
      (pow_nonneg (Real.log_natCast_nonneg n) _)
  have hu1 : u ^ (b - 2) ≤ (1 + u) ^ (b - 1) :=
    (pow_le_pow_left₀ hu (by linarith) _).trans (pow_le_pow_right₀ (by linarith) (by omega))
  have hCdef : (0:ℝ) ≤ Cdef := by unfold Cdef; norm_num
  rw [abs_le] at hmain ⊢
  constructor <;> nlinarith [hmain.1, hmain.2, hnp, hnp0, hu1, KM_nonneg, pow_nonneg (by linarith : (0:ℝ) ≤ 1 + u) (b - 1)]

end XiPrime
end Zeta23
