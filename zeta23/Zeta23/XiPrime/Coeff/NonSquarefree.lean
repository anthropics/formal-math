/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/-
Zeta23/XiPrime/Coeff/NonSquarefree.lean — "each repeated prime costs a factor 1/l"  [XF′ Lemma 7.1 (ii)].

For each fixed m:  Σ_{N ≤ e^u, N not squarefree} Λ^{∗m}(N)/N ≤ C_m·(u + mK + 1)^{m−1}   — one power of u less than
the full sum Σ_{N≤e^u}Λ^{∗m}(N)/N ≍ u^m/m! (Coeff/PowerSums).  Route: a PREDICATED version of the swap recursion,
  Σ_{N≤X, P N}(g∗f)(N)/N ≤ Σ_{d≤X, Q d} g(d)/d·Sdiv f(·) + Σ_{d≤X} g(d)/d·Σ_{e, R d e} f(e)/e    whenever P(de) ⇒ Q d ∨ R d e,
applied with P = ¬Squarefree:  de not squarefree ⇒ d not prime ∨ e not squarefree ∨ (d prime ∧ d ∣ e), and with
P = (p ∣ ·).  The only arithmetic input beyond Mertens is the tree's proper-prime-power defect bound
Cheb.defect_bounded_explicit:  Σ_{n≤x} Λ(n)(log n − Λ(n))/n ≤ 1537, which dominates Σ_{n not prime}Λ(n)/n,
Σ_{n not sqfree}Λ(n)²/n, Σ_{n not sqfree}Λ(n)log n/n and Σ_p log²p/p².
-/
import Zeta23.XiPrime.Coeff.PowerSums

open scoped BigOperators ArithmeticFunction ArithmeticFunction.Omega
open Finset Real

noncomputable section

namespace Zeta23
namespace XiPrime

/-! ### predicated sums and the predicated recursion -/

/-- Σ_{N ≤ e^u, P N} f(N)/N. -/
def SdivP (f : ArithmeticFunction ℝ) (P : ℕ → Prop) [DecidablePred P] (u : ℝ) : ℝ :=
  ∑ N ∈ (Ioc 0 ⌊Real.exp u⌋₊).filter P, f N / N

lemma SdivP_mono_pred {f : ArithmeticFunction ℝ} (hf : ∀ n, 0 ≤ f n) {P Q : ℕ → Prop} [DecidablePred P]
    [DecidablePred Q] (hPQ : ∀ n, P n → Q n) (u : ℝ) : SdivP f P u ≤ SdivP f Q u :=
  sum_le_sum_of_subset_of_nonneg (fun N hN => mem_filter.mpr ⟨(mem_filter.mp hN).1, hPQ N (mem_filter.mp hN).2⟩)
    fun N _ _ => div_nonneg (hf N) (Nat.cast_nonneg N)

lemma SdivP_or_le {f : ArithmeticFunction ℝ} (hf : ∀ n, 0 ≤ f n) (P Q : ℕ → Prop) [DecidablePred P]
    [DecidablePred Q] (u : ℝ) : SdivP f (fun n => P n ∨ Q n) u ≤ SdivP f P u + SdivP f Q u := by
  unfold SdivP; rw [filter_or]
  linarith [sum_union_inter (s₁ := (Ioc 0 ⌊Real.exp u⌋₊).filter P)
    (s₂ := (Ioc 0 ⌊Real.exp u⌋₊).filter Q) (f := fun N => f N / (N:ℝ)),
    sum_nonneg (s := (Ioc 0 ⌊Real.exp u⌋₊).filter P ∩ (Ioc 0 ⌊Real.exp u⌋₊).filter Q)
      fun N _ => div_nonneg (hf N) (Nat.cast_nonneg N)]

/-- SdivP as an unrestricted sum with an indicator. -/
lemma SdivP_eq_sum_ite (f : ArithmeticFunction ℝ) (P : ℕ → Prop) [DecidablePred P] (u : ℝ) :
    SdivP f P u = ∑ N ∈ Ioc 0 ⌊Real.exp u⌋₊, f N * (if P N then ((N:ℕ):ℝ)⁻¹ else 0) := by
  unfold SdivP; rw [sum_filter]
  exact sum_congr rfl fun N _ => by split_ifs <;> simp [div_eq_mul_inv]

/-- **the predicated recursion.**  If P(de) (with g d ≠ 0 ≠ f e) forces Q d ∨ R d e, then
  Σ_{N≤e^u, P N}(g∗f)(N)/N ≤ Σ_{d ≤ e^u, Q d} g(d)/d · Sdiv f (u − log d) + Σ_{d ≤ e^u} g(d)/d · SdivP f (R d) (u − log d). -/
theorem SdivP_mul_le {g f : ArithmeticFunction ℝ} (hg : ∀ n, 0 ≤ g n) (hf : ∀ n, 0 ≤ f n)
    (P Q : ℕ → Prop) (R : ℕ → ℕ → Prop) [DecidablePred P] [DecidablePred Q] [∀ d, DecidablePred (R d)]
    (hsplit : ∀ d e, g d ≠ 0 → f e ≠ 0 → P (d * e) → Q d ∨ R d e) (u : ℝ) :
    SdivP (g * f) P u ≤
      (∑ d ∈ (Ioc 0 ⌊Real.exp u⌋₊).filter Q, g d / d * Sdiv f (u - Real.log d))
      + ∑ d ∈ Ioc 0 ⌊Real.exp u⌋₊, g d / d * SdivP f (R d) (u - Real.log d) := by
  set X : ℕ := ⌊Real.exp u⌋₊ with hX
  rw [SdivP_eq_sum_ite, sum_Ioc_mul_apply g f (fun N => if P N then ((N:ℕ):ℝ)⁻¹ else 0) X]
  let tQ (d e : ℕ) : ℝ := g d * (f e * (((d * e : ℕ) : ℝ)⁻¹ * (if Q d then 1 else 0)))
  let tR (d e : ℕ) : ℝ := g d * (f e * (((d * e : ℕ) : ℝ)⁻¹ * (if R d e then 1 else 0)))
  have hterm : ∀ d ∈ Ioc 0 X, ∀ e ∈ Ioc 0 (X / d),
      g d * (f e * (if P (d * e) then (((d * e : ℕ)) : ℝ)⁻¹ else 0)) ≤ tQ d e + tR d e := fun d _ e _ => by
    have hc : 0 ≤ g d * (f e * (((d * e : ℕ)) : ℝ)⁻¹) :=
      mul_nonneg (hg d) (mul_nonneg (hf e) (inv_nonneg.mpr (Nat.cast_nonneg _)))
    dsimp only [tQ, tR]
    by_cases hP : P (d * e)
    · rcases eq_or_ne (g d) 0 with hg0 | hg0; · simp [hg0]
      rcases eq_or_ne (f e) 0 with hf0 | hf0; · simp [hf0]
      rcases hsplit d e hg0 hf0 hP with hQ | hR
      · simp only [hP, hQ, if_true, mul_one]; split_ifs <;> simp only [mul_one, mul_zero] <;> linarith
      · simp only [hP, hR, if_true, mul_one]; split_ifs <;> simp only [mul_one, mul_zero] <;> linarith
    · simp only [hP, if_false, mul_zero]; split_ifs <;> simp only [mul_one, mul_zero] <;> linarith
  calc _ ≤ ∑ d ∈ Ioc 0 X, ∑ e ∈ Ioc 0 (X / d), (tQ d e + tR d e) :=
        sum_le_sum fun d hd => by rw [mul_sum]; exact sum_le_sum fun e he => hterm d hd e he
    _ = (∑ d ∈ Ioc 0 X, ∑ e ∈ Ioc 0 (X / d), tQ d e) + ∑ d ∈ Ioc 0 X, ∑ e ∈ Ioc 0 (X / d), tR d e := by
        simp_rw [sum_add_distrib]
    _ = _ := by
        congr 1
        · rw [sum_filter]; refine sum_congr rfl fun d hd => ?_
          split_ifs with hQd
          · unfold Sdiv; rw [← floor_exp_div u (mem_Ioc.mp hd).1, ← hX, mul_sum]
            exact sum_congr rfl fun e _ => by dsimp only [tQ]; rw [if_pos hQd, Nat.cast_mul, mul_inv]; ring
          · simp [tQ, hQd]
        · refine sum_congr rfl fun d hd => ?_
          rw [SdivP_eq_sum_ite, ← floor_exp_div u (mem_Ioc.mp hd).1, ← hX, mul_sum]
          exact sum_congr rfl fun e _ => by dsimp only [tR]; split_ifs <;> simp [Nat.cast_mul] <;> ring

/-! ### the arithmetic inputs: proper prime powers are sparse -/

/-- the defect constant. -/
def Cdef : ℝ := 1537

lemma defect_le (x : ℝ) : ∑ n ∈ Ioc 0 ⌊x⌋₊, Λ n * (Real.log n - Λ n) / n ≤ Cdef :=
  Cheb.defect_bounded_explicit x

lemma defect_term_nonneg (n : ℕ) : 0 ≤ Λ n * (Real.log n - Λ n) / n :=
  div_nonneg (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg
    (sub_nonneg.mpr ArithmeticFunction.vonMangoldt_le_log)) (Nat.cast_nonneg n)

/-- structure of n with Λ n ≠ 0: n = p^k, p prime, k ≥ 1, Λ n = log p, log n = k log p. -/
lemma exists_prime_pow_of_vonMangoldt_ne_zero {n : ℕ} (h : Λ n ≠ 0) :
    ∃ p k : ℕ, p.Prime ∧ 1 ≤ k ∧ p ^ k = n ∧ Λ n = Real.log p ∧ Real.log n = k * Real.log p := by
  obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff _).mp (ArithmeticFunction.vonMangoldt_ne_zero_iff.mp h)
  refine ⟨p, k, hp, hk, rfl, ?_, ?_⟩
  · rw [ArithmeticFunction.vonMangoldt_apply_pow (Nat.pos_iff_ne_zero.mp hk),
      ArithmeticFunction.vonMangoldt_apply_prime hp]
  · push_cast; rw [Real.log_pow]

/-- if Λ n ≠ 0 and n is not prime, then log n − Λ n ≥ Λ n ≥ log 2  (n = p^k with k ≥ 2). -/
lemma vonMangoldt_le_log_sub_of_not_prime {n : ℕ} (h : Λ n ≠ 0) (hn : ¬ n.Prime) :
    Λ n ≤ Real.log n - Λ n ∧ Real.log 2 ≤ Λ n := by
  obtain ⟨p, k, hp, hk, hpk, hΛ, hlog⟩ := exists_prime_pow_of_vonMangoldt_ne_zero h
  have hk2 : (2 : ℝ) ≤ k := by
    exact_mod_cast (by by_contra hlt; obtain rfl : k = 1 := by omega
                       exact hn (by rw [← hpk, pow_one]; exact hp) : 2 ≤ k)
  exact ⟨by rw [hΛ, hlog]; nlinarith [Real.log_natCast_nonneg p],
    hΛ ▸ Real.log_le_log (by norm_num) (by exact_mod_cast hp.two_le)⟩

/-- a non-squarefree n with Λ n ≠ 0 is not prime. -/
lemma not_prime_of_not_squarefree {n : ℕ} (hn : ¬ Squarefree n) : ¬ n.Prime :=
  fun hp => hn hp.prime.squarefree

lemma sum_filter_le_Cdef (X : ℕ) (P : ℕ → Prop) [DecidablePred P] (f : ℕ → ℝ)
    (hf : ∀ n ∈ (Ioc 0 X).filter P, f n ≤ Λ n * (Real.log n - Λ n) / n) :
    ∑ n ∈ (Ioc 0 X).filter P, f n ≤ Cdef :=
  (sum_le_sum hf).trans ((sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    fun n _ _ => defect_term_nonneg n).trans (by simpa using defect_le (X : ℝ)))

/-- Σ_{n ≤ x, n not prime} Λ(n)/n ≤ Cdef / log 2. -/
lemma sum_not_prime_vonMangoldt_div_le (X : ℕ) :
    ∑ n ∈ (Ioc 0 X).filter (fun n => ¬ n.Prime), Λ n / n ≤ Cdef / Real.log 2 := by
  rw [le_div_iff₀ (Real.log_pos (by norm_num)), sum_mul]
  refine sum_filter_le_Cdef X _ _ fun n hn => (eq_or_ne (Λ n) 0).elim (fun h0 => by simp [h0]) fun h0 => ?_
  obtain ⟨h1, h2⟩ := vonMangoldt_le_log_sub_of_not_prime h0 (mem_filter.mp hn).2
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (h2.trans h1)
    ArithmeticFunction.vonMangoldt_nonneg) (Nat.cast_nonneg n)

/-- Σ_{n ≤ x, n not squarefree} Λ(n)²/n ≤ Cdef. -/
lemma sum_not_squarefree_vonMangoldt_sq_div_le (X : ℕ) :
    ∑ n ∈ (Ioc 0 X).filter (fun n => ¬ Squarefree n), Λ n ^ 2 / n ≤ Cdef :=
  sum_filter_le_Cdef X _ _ fun n hn => (eq_or_ne (Λ n) 0).elim (fun h0 => by simp [h0]) fun h0 => by
    rw [sq]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (vonMangoldt_le_log_sub_of_not_prime h0 (not_prime_of_not_squarefree (mem_filter.mp hn).2)).1
      ArithmeticFunction.vonMangoldt_nonneg) (Nat.cast_nonneg n)

/-- Σ_{p ≤ X prime} log²p/p² ≤ Cdef  (the a = 2 slice of the defect sum at X²). -/
lemma sum_prime_log_sq_div_sq_le (X : ℕ) :
    ∑ p ∈ (Ioc 0 X).filter Nat.Prime, Real.log p ^ 2 / (p:ℝ) ^ 2 ≤ Cdef := by
  calc ∑ p ∈ (Ioc 0 X).filter Nat.Prime, Real.log p ^ 2 / (p:ℝ) ^ 2
      = ∑ n ∈ ((Ioc 0 X).filter Nat.Prime).image (fun p => p ^ 2), Λ n * (Real.log n - Λ n) / n := by
        rw [sum_image fun a _ b _ h => by simpa using Nat.pow_left_injective two_ne_zero h]
        refine sum_congr rfl fun p hp => ?_
        rw [ArithmeticFunction.vonMangoldt_apply_pow two_ne_zero,
          ArithmeticFunction.vonMangoldt_apply_prime (mem_filter.mp hp).2]
        push_cast; rw [Real.log_pow]; ring
    _ ≤ ∑ n ∈ Ioc 0 (X ^ 2), Λ n * (Real.log n - Λ n) / n :=
        sum_le_sum_of_subset_of_nonneg (fun n hn => by
          obtain ⟨p, hp, rfl⟩ := mem_image.mp hn
          have hp' := mem_Ioc.mp (mem_filter.mp hp).1
          exact mem_Ioc.mpr ⟨pow_pos hp'.1 2, Nat.pow_le_pow_left hp'.2 2⟩)
          fun n _ _ => defect_term_nonneg n
    _ ≤ Cdef := by simpa using defect_le ((X ^ 2 : ℕ) : ℝ)

/-- Σ_{d ≤ X, p ∣ d} Λ(d)/d ≤ 2 log p / p  for p prime (d ranges over the powers of p). -/
lemma sum_dvd_vonMangoldt_div_le {p : ℕ} (hp : p.Prime) (X : ℕ) :
    ∑ d ∈ (Ioc 0 X).filter (fun d => p ∣ d), Λ d / d ≤ 2 * Real.log p / p := by
  have hp2 : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hsub : ((Ioc 0 X).filter (fun d => p ∣ d)).filter (fun d => Λ d ≠ 0)
      ⊆ (range X).image (fun a => p ^ (a + 1)) := fun d hd => by
    simp only [mem_filter, mem_Ioc] at hd
    obtain ⟨q, k, hq, hk, hqk, -, -⟩ := exists_prime_pow_of_vonMangoldt_ne_zero hd.2
    obtain rfl : p = q := (Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow (hqk ▸ hd.1.2))
    exact mem_image.mpr ⟨k - 1, mem_range.mpr (by have : k < p ^ k := Nat.lt_pow_self hp.one_lt; omega),
      by rw [Nat.sub_add_cancel hk, hqk]⟩
  calc ∑ d ∈ (Ioc 0 X).filter (fun d => p ∣ d), Λ d / d
      = ∑ d ∈ ((Ioc 0 X).filter (fun d => p ∣ d)).filter (fun d => Λ d ≠ 0), Λ d / d :=
        Eq.symm (sum_filter_of_ne fun d _ h h0 => h (by rw [h0, zero_div]))
    _ ≤ ∑ d ∈ (range X).image (fun a => p ^ (a + 1)), Λ d / d :=
        sum_le_sum_of_subset_of_nonneg hsub fun d _ _ =>
          div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg d)
    _ ≤ ∑ a ∈ range X, Λ (p ^ (a + 1)) / ((p ^ (a + 1) : ℕ) : ℝ) :=
        sum_image_le_of_nonneg fun a _ => div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg _)
    _ = Real.log p / p * ∑ a ∈ range X, (1 / p : ℝ) ^ a := by
        rw [mul_sum]; refine sum_congr rfl fun a _ => ?_
        rw [ArithmeticFunction.vonMangoldt_apply_pow (Nat.succ_ne_zero a),
          ArithmeticFunction.vonMangoldt_apply_prime hp, Nat.cast_pow, one_div, inv_pow, pow_succ',
          div_eq_mul_inv, mul_inv, div_eq_mul_inv]; ring
    _ ≤ Real.log p / p * 2 :=
        mul_le_mul_of_nonneg_left ((sum_le_sum fun a _ => pow_le_pow_left₀ (by positivity)
          (one_div_le_one_div_of_le (by norm_num) hp2) a).trans (sum_geometric_two_le X))
          (div_nonneg (Real.log_nonneg (by linarith)) (by linarith))
    _ = 2 * Real.log p / p := by ring

/-! ### sums over multiples of a prime:  D m p u := Σ_{N ≤ e^u, p ∣ N} Λ^{∗m}(N)/N -/

/-- Σ_{N≤e^u, p∣N} Λ^{∗m}(N)/N. -/
def Dsum (m p : ℕ) (u : ℝ) : ℝ := SdivP (Λ ^ m) (fun N => p ∣ N) u

/-- the bracket G := u + (m+1)K + 1 used in all the inductions (≥ 1, ≥ u + K, monotone in m and u). -/
def Gb (m : ℕ) (u : ℝ) : ℝ := u + (m + 1) * KM + 1

lemma Gb_ge_one {m : ℕ} {u : ℝ} (hu : 0 ≤ u) : 1 ≤ Gb m u := by
  unfold Gb; nlinarith [KM_nonneg, (by positivity : (0:ℝ) ≤ (m:ℝ) + 1)]

lemma Gb_nonneg {m : ℕ} {u : ℝ} (hu : 0 ≤ u) : 0 ≤ Gb m u := (zero_le_one.trans (Gb_ge_one hu))

lemma Gb_mono_u (m : ℕ) : Monotone (Gb m) := fun a b h => by unfold Gb; linarith

lemma Gb_succ (m : ℕ) (u : ℝ) : Gb (m + 1) u = Gb m u + KM := by unfold Gb; push_cast; ring

lemma u_add_KM_le_Gb (m : ℕ) (u : ℝ) : u + KM ≤ Gb m u := by
  unfold Gb; nlinarith [KM_nonneg, (Nat.cast_nonneg m : (0:ℝ) ≤ m)]

lemma pow_bound_le_Gb_pow {m : ℕ} {u : ℝ} (hu : 0 ≤ u) :
    (u + m * KM) ^ m / m.factorial ≤ Gb m u ^ m := by
  have h0 : 0 ≤ u + m * KM := by nlinarith [KM_nonneg, (Nat.cast_nonneg m : (0:ℝ) ≤ m)]
  exact (div_le_self (pow_nonneg h0 m) (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero m))).trans
    (pow_le_pow_left₀ h0 (by unfold Gb; nlinarith [KM_nonneg]) m)

private lemma Gb_sub_log_pow_le {m d : ℕ} {u : ℝ} (hlog : Real.log d ≤ u) :
    Gb m (u - Real.log d) ^ m ≤ Gb (m + 1) u ^ m :=
  pow_le_pow_left₀ (Gb_nonneg (by linarith))
    ((Gb_mono_u m (by linarith [Real.log_natCast_nonneg d])).trans (by rw [Gb_succ]; linarith [KM_nonneg])) m

private lemma sum_filter_lam_mul_Sdiv_le (m : ℕ) {u : ℝ} (_hu : 0 ≤ u) (Q : ℕ → Prop) [DecidablePred Q] :
    ∑ d ∈ (Ioc 0 ⌊Real.exp u⌋₊).filter Q, Λ d / d * Sdiv (Λ ^ (m + 1)) (u - Real.log d)
      ≤ (∑ d ∈ (Ioc 0 ⌊Real.exp u⌋₊).filter Q, Λ d / d) * Gb (m + 1) u ^ (m + 1) := by
  rw [sum_mul]
  refine sum_le_sum fun d hd => mul_le_mul_of_nonneg_left ?_
    (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg d))
  have hlog : Real.log d ≤ u := log_le_of_mem_Ioc_floor_exp (mem_filter.mp hd).1
  exact ((Sdiv_lamPow_le (m + 1) (by linarith)).trans (pow_bound_le_Gb_pow (by linarith))).trans
    (pow_le_pow_left₀ (Gb_nonneg (by linarith)) (Gb_mono_u _ (by linarith [Real.log_natCast_nonneg d])) _)

/-- **D_{m+1}(p,u) ≤ (m+1)·(2 log p/p)·Gb m u ^ m.** -/
theorem Dsum_le {p : ℕ} (hp : p.Prime) : ∀ (m : ℕ) {u : ℝ}, 0 ≤ u →
    Dsum (m + 1) p u ≤ (m + 1) * (2 * Real.log p / p) * Gb m u ^ m := by
  have hlp : 0 ≤ 2 * Real.log p / p :=
    div_nonneg (mul_nonneg zero_le_two (Real.log_natCast_nonneg p)) (Nat.cast_nonneg p)
  intro m; induction m with
  | zero => intro u _; unfold Dsum SdivP; rw [pow_one]; simpa using sum_dvd_vonMangoldt_div_le hp ⌊Real.exp u⌋₊
  | succ m ih =>
      intro u hu
      have hrec := SdivP_mul_le (g := Λ) (f := Λ ^ (m + 1)) vonMangoldt_nonneg' (lamPow_nonneg (m + 1))
        (fun N => p ∣ N) (fun d => p ∣ d) (fun _ e => p ∣ e)
        (fun d e _ _ h => (Nat.Prime.dvd_mul hp).mp h) u
      rw [← pow_succ'] at hrec
      have hG0 : 0 ≤ Gb (m + 1) u := Gb_nonneg hu
      have h1 := (sum_filter_lam_mul_Sdiv_le m hu (fun d => p ∣ d)).trans
        (mul_le_mul_of_nonneg_right (sum_dvd_vonMangoldt_div_le hp _) (pow_nonneg hG0 _))
      have h2 : ∑ d ∈ Ioc 0 ⌊Real.exp u⌋₊, Λ d / d * SdivP (Λ ^ (m + 1)) (fun e => p ∣ e) (u - Real.log d)
          ≤ Gb (m + 1) u * ((m + 1) * (2 * Real.log p / p) * Gb (m + 1) u ^ m) :=
        ((sum_le_sum (s := Ioc 0 ⌊Real.exp u⌋₊) fun d hd => mul_le_mul_of_nonneg_left
            ((ih (u := u - Real.log d) (by linarith [log_le_of_mem_Ioc_floor_exp hd])).trans
              (mul_le_mul_of_nonneg_left (Gb_sub_log_pow_le (log_le_of_mem_Ioc_floor_exp hd))
                (mul_nonneg (by positivity) hlp)))
            (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg d))).trans_eq
          (by rw [← sum_mul]; rfl)).trans
          (mul_le_mul_of_nonneg_right ((Sdiv_lam_le hu).trans (u_add_KM_le_Gb _ _))
            (mul_nonneg (mul_nonneg (by positivity) hlp) (pow_nonneg hG0 _)))
      exact (hrec.trans (add_le_add h1 h2)).trans_eq (by push_cast; ring)

/-! ### the non-squarefree sums:  Nsf m u := Σ_{N ≤ e^u, N not squarefree} Λ^{∗m}(N)/N -/

/-- Σ_{N≤e^u, ¬Squarefree N} Λ^{∗m}(N)/N. -/
def Nsf (m : ℕ) (u : ℝ) : ℝ := SdivP (Λ ^ m) (fun N => ¬ Squarefree N) u

/-- the splitting: d·e not squarefree, Λ d ≠ 0 ⇒ d not prime ∨ e not squarefree ∨ (d prime ∧ d ∣ e). -/
lemma split_not_squarefree (d e : ℕ) (_hd : Λ d ≠ 0) (h : ¬ Squarefree (d * e)) :
    ¬ d.Prime ∨ (¬ Squarefree e ∨ (d.Prime ∧ d ∣ e)) := by
  by_cases hp : d.Prime; swap; · exact Or.inl hp
  by_cases he : Squarefree e; swap; · exact Or.inr (Or.inl he)
  refine Or.inr (Or.inr ⟨hp, ?_⟩)
  by_contra hnd
  exact h ((Nat.squarefree_mul ((Nat.Prime.coprime_iff_not_dvd hp).mpr hnd)).mpr ⟨hp.prime.squarefree, he⟩)

/-- **Nsf (m+1) u ≤ C_m · Gb m u ^ m**, with an (inexplicit) constant depending on m only. -/
theorem Nsf_le : ∀ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ u : ℝ, 0 ≤ u → Nsf (m + 1) u ≤ C * Gb m u ^ m
  | 0 => ⟨Cdef / Real.log 2, div_nonneg (by unfold Cdef; norm_num) (Real.log_nonneg (by norm_num)),
      fun u _ => by
        unfold Nsf; rw [pow_one, pow_zero, mul_one]
        exact (SdivP_mono_pred vonMangoldt_nonneg' (fun _ => not_prime_of_not_squarefree) u).trans
          (sum_not_prime_vonMangoldt_div_le _)⟩
  | m + 1 => by
      obtain ⟨C, hC0, hC⟩ := Nsf_le m
      have hCdef : (0 : ℝ) ≤ Cdef := by unfold Cdef; norm_num
      have hlog2 : (0 : ℝ) ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      refine ⟨Cdef / Real.log 2 + C + 2 * (m + 1) * Cdef, by positivity, fun u hu => ?_⟩
      have hG0 : 0 ≤ Gb (m + 1) u := Gb_nonneg hu
      have hrec := SdivP_mul_le (g := Λ) (f := Λ ^ (m + 1)) vonMangoldt_nonneg' (lamPow_nonneg (m + 1))
        (fun N => ¬ Squarefree N) (fun d => ¬ d.Prime) (fun d e => ¬ Squarefree e ∨ (d.Prime ∧ d ∣ e))
        (fun d e hd _ h => split_not_squarefree d e hd h) u
      rw [← pow_succ'] at hrec
      unfold Nsf; refine hrec.trans ?_
      have ha := (sum_filter_lam_mul_Sdiv_le m hu (fun d => ¬ d.Prime)).trans
        (mul_le_mul_of_nonneg_right (sum_not_prime_vonMangoldt_div_le _) (pow_nonneg hG0 _))
      have hpt : ∀ d ∈ Ioc 0 ⌊Real.exp u⌋₊, Λ d / d *
            SdivP (Λ ^ (m + 1)) (fun e => ¬ Squarefree e ∨ (d.Prime ∧ d ∣ e)) (u - Real.log d)
          ≤ Λ d / d * (C * Gb (m + 1) u ^ m)
            + (if d.Prime then Real.log d ^ 2 / (d:ℝ) ^ 2 * (2 * (m + 1) * Gb (m + 1) u ^ m) else 0) := fun d hd => by
        have hlog : Real.log d ≤ u := log_le_of_mem_Ioc_floor_exp hd
        have hu' : 0 ≤ u - Real.log d := by linarith
        have hΛd : 0 ≤ Λ d / d := div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg d)
        have hGpow := Gb_sub_log_pow_le (m := m) hlog
        have hN : SdivP (Λ ^ (m + 1)) (fun e => ¬ Squarefree e) (u - Real.log d) ≤ C * Gb (m + 1) u ^ m :=
          (hC (u - Real.log d) hu').trans (mul_le_mul_of_nonneg_left hGpow hC0)
        have hsplit := SdivP_or_le (lamPow_nonneg (m + 1)) (fun e => ¬ Squarefree e)
          (fun e => d.Prime ∧ d ∣ e) (u - Real.log d)
        by_cases hdp : d.Prime
        · rw [if_pos hdp]
          have hD : SdivP (Λ ^ (m + 1)) (fun e => d.Prime ∧ d ∣ e) (u - Real.log d)
              ≤ (m + 1) * (2 * Real.log d / d) * Gb (m + 1) u ^ m :=
            ((SdivP_mono_pred (lamPow_nonneg (m + 1)) (fun _ h => h.2) _).trans (Dsum_le hdp m hu')).trans
              (mul_le_mul_of_nonneg_left hGpow (mul_nonneg (by positivity)
                (div_nonneg (mul_nonneg zero_le_two (Real.log_natCast_nonneg d)) (Nat.cast_nonneg d))))
          exact (mul_le_mul_of_nonneg_left (hsplit.trans (add_le_add hN hD)) hΛd).trans_eq
            (by rw [mul_add, ArithmeticFunction.vonMangoldt_apply_prime hdp]; ring)
        · rw [if_neg hdp, add_zero]
          have hD0 : SdivP (Λ ^ (m + 1)) (fun e => d.Prime ∧ d ∣ e) (u - Real.log d) = 0 :=
            sum_eq_zero fun _ he => absurd (mem_filter.mp he).2.1 hdp
          exact mul_le_mul_of_nonneg_left (hsplit.trans (by rw [hD0, add_zero]; exact hN)) hΛd
      have hb : ∑ d ∈ Ioc 0 ⌊Real.exp u⌋₊, Λ d / d *
            SdivP (Λ ^ (m + 1)) (fun e => ¬ Squarefree e ∨ (d.Prime ∧ d ∣ e)) (u - Real.log d)
          ≤ C * Gb (m + 1) u ^ (m + 1) + 2 * (m + 1) * Cdef * Gb (m + 1) u ^ (m + 1) := by
        have hS := (Sdiv_lam_le hu).trans (u_add_KM_le_Gb (m + 1) u)
        have hP := sum_prime_log_sq_div_sq_le ⌊Real.exp u⌋₊
        have h1 := le_mul_of_one_le_right (pow_nonneg hG0 m) (Gb_ge_one (m := m + 1) hu)
        calc _ ≤ Sdiv Λ u * (C * Gb (m + 1) u ^ m)
              + (∑ p ∈ (Ioc 0 ⌊Real.exp u⌋₊).filter Nat.Prime, Real.log p ^ 2 / (p:ℝ) ^ 2)
                * (2 * (m + 1) * Gb (m + 1) u ^ m) :=
              (sum_le_sum hpt).trans_eq (by rw [sum_add_distrib, ← sum_mul, ← sum_filter, ← sum_mul]; rfl)
          _ ≤ Gb (m + 1) u * (C * Gb (m + 1) u ^ m) + Cdef * (2 * (m + 1) * (Gb (m + 1) u ^ m * Gb (m + 1) u)) := by gcongr
          _ = _ := by ring
      exact (add_le_add ha hb).trans_eq (by ring)

/-- polynomial form: for each m ≥ 1 there is C with  Nsf m u ≤ C·(1+u)^{m−1}  (u ≥ 0). -/
theorem Nsf_le_poly (m : ℕ) (hm : 1 ≤ m) : ∃ C : ℝ, 0 ≤ C ∧ ∀ u : ℝ, 0 ≤ u → Nsf m u ≤ C * (1 + u) ^ (m - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  obtain ⟨C, hC0, hC⟩ := Nsf_le k
  have hKM := KM_nonneg
  refine ⟨C * ((k + 1) * KM + 1) ^ k, by positivity, fun u hu => ?_⟩
  have hG : Gb k u ≤ ((k + 1) * KM + 1) * (1 + u) := by
    unfold Gb; nlinarith [mul_nonneg (mul_nonneg (by positivity : (0:ℝ) ≤ (k:ℝ) + 1) hKM) hu]
  simp only [Nat.add_sub_cancel]
  exact (hC u hu).trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Gb_nonneg hu) hG k) hC0).trans_eq
    (by rw [mul_pow]; ring))

end XiPrime
end Zeta23
