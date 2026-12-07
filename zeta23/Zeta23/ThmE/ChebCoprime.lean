/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/-
Zeta23/ThmE/ChebCoprime.lean — [eq:cheb2] restricted to
(n,q) = 1, derived from the unrestricted Zeta23.Cheb.chebyshevMertens by bounding the removed
prime-power terms: Σ_{p ∣ q} Σ_{k≥1} (log p)²/p^k ≤ Σ_{p∣q} (log p)² ≤ (log q)²
([thm:E] proof (iii): 'finitely many primes removed', O_q(·) errors).
-/
import Zeta23.ThmE.Hypotheses
import Zeta23.Chebyshev

open Finset
open scoped BigOperators ArithmeticFunction

noncomputable section

namespace Zeta23
namespace ThmE

private lemma sum_half_pow_Icc_le (N : ℕ) :
    ∑ k ∈ Finset.Icc 1 N, ((1:ℝ)/2) ^ k ≤ 1 - ((1:ℝ)/2) ^ N := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1), pow_succ]
    nlinarith [pow_nonneg (by norm_num : (0:ℝ) ≤ 1/2) n]

/-- The removed-terms bound: for a weight `w` with `0 ≤ w ≤ W` on the window,
`Σ_{n ≤ x, ¬(n,q)=1} Λ(n)²/n · w(n) ≤ W·(log q)²`. -/
private lemma removed_le (q : ℕ) (hq : 1 ≤ q) (x : ℝ) (w : ℕ → ℝ) (W : ℝ)
    (hw : ∀ n ∈ Finset.Ioc 0 ⌊x⌋₊, 0 ≤ w n ∧ w n ≤ W) (hW : 0 ≤ W) :
    ∑ n ∈ (Finset.Ioc 0 ⌊x⌋₊).filter (fun n => ¬ Nat.Coprime n q),
        (Λ n : ℝ) ^ 2 / n * w n
      ≤ W * Real.log q ^ 2 := by
  classical
  have hq0 : 0 < q := hq
  set f : ℕ → ℝ := fun n => (Λ n : ℝ) ^ 2 / n * w n with hf
  have hlogp0 : ∀ p ∈ q.primeFactors, (0 : ℝ) ≤ Real.log p := fun p hp =>
    Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le)
  set U : ℕ → Finset ℕ :=
    fun p => (Finset.Ioc 0 ⌊x⌋₊).filter (fun n => ∃ k, 0 < k ∧ n = p ^ k) with hU
  have hsub : ((Finset.Ioc 0 ⌊x⌋₊).filter (fun n => ¬ Nat.Coprime n q)).filter (fun n => f n ≠ 0)
      ⊆ q.primeFactors.biUnion U := by
    intro n hn
    obtain ⟨⟨hnIoc, hncop⟩, hne⟩ := by simpa only [Finset.mem_filter] using hn
    have hΛ : Λ n ≠ 0 := fun h0 => hne (by simp [hf, h0])
    obtain ⟨p, k, hp, hk, rfl⟩ := ArithmeticFunction.vonMangoldt_ne_zero_iff.1 hΛ
    have hp' : p.Prime := hp.nat_prime
    have hpq : p ∣ q := by_contra fun hnd => hncop (Nat.Coprime.pow_left k ((Nat.Prime.coprime_iff_not_dvd hp').2 hnd))
    exact Finset.mem_biUnion.2 ⟨p, Nat.mem_primeFactors.2 ⟨hp', hpq, hq0.ne'⟩, Finset.mem_filter.2 ⟨hnIoc, k, hk, rfl⟩⟩
  have hdisj : ∀ p₁ ∈ q.primeFactors, ∀ p₂ ∈ q.primeFactors, p₁ ≠ p₂ → Disjoint (U p₁) (U p₂) :=
    fun p₁ h₁ p₂ h₂ hne => Finset.disjoint_left.2 fun n hn₁ hn₂ => by
      obtain ⟨-, k₁, -, rfl⟩ := Finset.mem_filter.1 hn₁
      obtain ⟨-, k₂, hk₂, he⟩ := Finset.mem_filter.1 hn₂
      have hp₁ := Nat.prime_of_mem_primeFactors h₁; have hp₂ := Nat.prime_of_mem_primeFactors h₂
      exact hne ((Nat.prime_dvd_prime_iff_eq hp₂ hp₁).1 (hp₂.dvd_of_dvd_pow (he ▸ dvd_pow_self p₂ hk₂.ne'))).symm
  have hfiber : ∀ p ∈ q.primeFactors, ∑ n ∈ U p, f n ≤ W * Real.log p ^ 2 := fun p hpmem => by
    have hp' : p.Prime := Nat.prime_of_mem_primeFactors hpmem
    have hp2 : 2 ≤ p := hp'.two_le
    set Kp := (Finset.Icc 1 ⌊x⌋₊).filter (fun k => p ^ k ∈ Finset.Ioc 0 ⌊x⌋₊) with hKp
    have hUeq : U p = Kp.image (fun k => p ^ k) := by
      ext n; simp only [hU, hKp, Finset.mem_filter, Finset.mem_image, Finset.mem_Icc]
      refine ⟨fun ⟨hnIoc, k, hk, h⟩ => ⟨k, ⟨⟨hk, ?_⟩, h ▸ hnIoc⟩, h.symm⟩, fun ⟨k, ⟨⟨hk, _⟩, hIoc⟩, h⟩ => ⟨h ▸ hIoc, k, hk, h.symm⟩⟩
      have := Nat.lt_two_pow_self (n := k); have := Nat.pow_le_pow_left hp2 k; have := (Finset.mem_Ioc.1 (h ▸ hnIoc)).2; omega
    rw [hUeq, Finset.sum_image (fun _ _ _ _ hab => Nat.pow_right_injective hp2 hab)]
    have hterm : ∀ k ∈ Kp, f (p ^ k) ≤ W * Real.log p ^ 2 * ((1:ℝ)/2) ^ k := fun k hkmem => by
      obtain ⟨⟨hk1, -⟩, hIoc⟩ := by simpa only [hKp, Finset.mem_filter, Finset.mem_Icc] using hkmem
      have hΛpk : (Λ (p ^ k) : ℝ) = Real.log p := by
        rw [ArithmeticFunction.vonMangoldt_apply_pow (by omega), ArithmeticFunction.vonMangoldt_apply_prime hp']
      have hpk2 : ((2:ℝ)) ^ k ≤ (p : ℝ) ^ k := pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hp2) k
      simp only [hf, hΛpk, Nat.cast_pow]
      calc Real.log p ^ 2 / ((p:ℝ) ^ k) * w (p ^ k)
          ≤ Real.log p ^ 2 / ((p:ℝ) ^ k) * W := mul_le_mul_of_nonneg_left (hw (p ^ k) hIoc).2 (by positivity)
        _ ≤ Real.log p ^ 2 / ((2:ℝ) ^ k) * W := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by positivity) (by positivity) hpk2) hW
        _ = W * Real.log p ^ 2 * ((1:ℝ)/2) ^ k := by rw [div_pow, one_pow]; ring
    calc ∑ k ∈ Kp, f (p ^ k) ≤ ∑ k ∈ Kp, W * Real.log p ^ 2 * ((1:ℝ)/2) ^ k := Finset.sum_le_sum hterm
      _ ≤ ∑ k ∈ Finset.Icc 1 ⌊x⌋₊, W * Real.log p ^ 2 * ((1:ℝ)/2) ^ k :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity
      _ = W * Real.log p ^ 2 * ∑ k ∈ Finset.Icc 1 ⌊x⌋₊, ((1:ℝ)/2) ^ k := by rw [Finset.mul_sum]
      _ ≤ W * Real.log p ^ 2 * 1 := mul_le_mul_of_nonneg_left ((sum_half_pow_Icc_le _).trans (by linarith [pow_nonneg (by norm_num : (0:ℝ) ≤ 1/2) ⌊x⌋₊])) (by positivity)
      _ = W * Real.log p ^ 2 := mul_one _
  calc ∑ n ∈ (Finset.Ioc 0 ⌊x⌋₊).filter (fun n => ¬ Nat.Coprime n q), f n
      = ∑ n ∈ ((Finset.Ioc 0 ⌊x⌋₊).filter (fun n => ¬ Nat.Coprime n q)).filter (fun n => f n ≠ 0), f n :=
        (Finset.sum_filter_ne_zero _).symm
    _ ≤ ∑ n ∈ q.primeFactors.biUnion U, f n :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun n hn _ => by
          obtain ⟨p, -, hp⟩ := Finset.mem_biUnion.1 hn
          have := (hw n (Finset.mem_filter.1 hp).1).1; have := ArithmeticFunction.vonMangoldt_nonneg (n := n); positivity
    _ = ∑ p ∈ q.primeFactors, ∑ n ∈ U p, f n := Finset.sum_biUnion hdisj
    _ ≤ ∑ p ∈ q.primeFactors, W * Real.log p ^ 2 := Finset.sum_le_sum hfiber
    _ = W * ∑ p ∈ q.primeFactors, Real.log p ^ 2 := by rw [Finset.mul_sum]
    _ ≤ W * (∑ p ∈ q.primeFactors, Real.log p) ^ 2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_sq_le_sq_sum_of_nonneg hlogp0) hW
    _ ≤ W * Real.log q ^ 2 := by
        refine mul_le_mul_of_nonneg_left ?_ hW
        have h1 : ∑ p ∈ q.primeFactors, Real.log p ≤ Real.log q := by
          rw [← Real.log_prod fun p hp => by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos.ne']
          refine Real.log_le_log (Finset.prod_pos fun p hp => by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos) ?_
          exact (by simpa [Nat.cast_prod] using (Nat.cast_le (α := ℝ)).mpr (Nat.le_of_dvd hq0 (Nat.prod_primeFactors_dvd q)))
        have h2 : (0:ℝ) ≤ ∑ p ∈ q.primeFactors, Real.log p := Finset.sum_nonneg hlogp0
        nlinarith

private lemma coprime_bound_of_removed {q : ℕ} (hq : 1 ≤ q) {x C main W : ℝ}
    (hx : 2 ≤ x) (hW : 0 ≤ W) (w : ℕ → ℝ)
    (hw : ∀ n ∈ Finset.Ioc 0 ⌊x⌋₊, 0 ≤ w n ∧ w n ≤ W)
    (hall : |(∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, (Λ n : ℝ) ^ 2 / n * w n) - main| ≤ C * (W * Real.log x)) :
    |(∑ n ∈ (Finset.Ioc 0 ⌊x⌋₊).filter (fun n => Nat.Coprime n q), (Λ n : ℝ) ^ 2 / n * w n) - main|
      ≤ (C + 2 * Real.log q ^ 2) * (W * Real.log x) := by
  have hlogx : Real.log 2 ≤ Real.log x := Real.log_le_log two_pos hx
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.Ioc 0 ⌊x⌋₊)
    (fun n => Nat.Coprime n q) (fun n => (Λ n : ℝ) ^ 2 / n * w n)
  have hrem := removed_le q hq x w W hw hW
  have hrem0 : (0:ℝ) ≤ ∑ n ∈ (Finset.Ioc 0 ⌊x⌋₊).filter (fun n => ¬ Nat.Coprime n q), (Λ n : ℝ) ^ 2 / n * w n :=
    Finset.sum_nonneg fun n hn => by have := (hw n (Finset.mem_filter.1 hn).1).1; have := ArithmeticFunction.vonMangoldt_nonneg (n := n); positivity
  have hq2 : W * Real.log q ^ 2 ≤ 2 * Real.log q ^ 2 * (W * Real.log x) := by
    have : 0 ≤ W * Real.log q ^ 2 := by positivity
    nlinarith [Real.log_two_gt_d9]
  rw [show (∑ n ∈ (Finset.Ioc 0 ⌊x⌋₊).filter (fun n => Nat.Coprime n q), (Λ n : ℝ) ^ 2 / n * w n) - main
      = ((∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, (Λ n : ℝ) ^ 2 / n * w n) - main)
        - ∑ n ∈ (Finset.Ioc 0 ⌊x⌋₊).filter (fun n => ¬ Nat.Coprime n q), (Λ n : ℝ) ^ 2 / n * w n by linarith]
  have htri := abs_sub ((∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, (Λ n : ℝ) ^ 2 / n * w n) - main)
    (∑ n ∈ (Finset.Ioc 0 ⌊x⌋₊).filter (fun n => ¬ Nat.Coprime n q), (Λ n : ℝ) ^ 2 / n * w n)
  rw [abs_of_nonneg hrem0] at htri; linarith

/-- **[eq:cheb2] with the (n,q)=1 restriction** ([thm:E] proof (iii)). -/
theorem chebyshevMertensCoprime (q : ℕ) (hq : 1 ≤ q) : ChebyshevMertensCoprime q := by
  obtain ⟨Ca, hCa⟩ := Zeta23.Cheb.chebyshevMertens.cheb2a
  obtain ⟨Cb, hCb⟩ := Zeta23.Cheb.chebyshevMertens.cheb2b
  constructor
  · refine ⟨Ca + 2 * Real.log q ^ 2, fun x hx => ?_⟩
    simpa only [mul_one, one_mul] using
      coprime_bound_of_removed (C := Ca) (main := Real.log x ^ 2 / 2) hq hx zero_le_one
        (fun _ => 1) (fun _ _ => ⟨zero_le_one, le_rfl⟩)
        (by simpa only [mul_one, one_mul] using hCa x hx)
  · refine ⟨Cb + 2 * Real.log q ^ 2, fun x hx => ?_⟩
    have hlogx0 : (0:ℝ) ≤ Real.log x := Real.log_nonneg (by linarith)
    have hwbd : ∀ n ∈ Finset.Ioc 0 ⌊x⌋₊,
        0 ≤ Real.log x - Real.log n ∧ Real.log x - Real.log n ≤ Real.log x := fun n hn => by
      obtain ⟨hn0, hnx⟩ := Finset.mem_Ioc.1 hn
      have hn1 : (1:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn0
      have hnn : (n:ℝ) ≤ x := le_trans (by exact_mod_cast hnx) (Nat.floor_le (by linarith))
      exact ⟨by linarith [Real.log_le_log (by linarith : (0:ℝ) < (n:ℝ)) hnn],
        by linarith [Real.log_nonneg hn1]⟩
    simpa only [sq] using
      coprime_bound_of_removed (C := Cb) (main := Real.log x ^ 3 / 6) hq hx hlogx0
        (fun n => Real.log x - Real.log n) hwbd (by simpa only [sq] using hCb x hx)

end ThmE
end Zeta23
