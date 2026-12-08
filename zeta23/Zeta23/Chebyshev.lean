/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/-
Zeta23/Chebyshev.lean — discharge of the Chebyshev-type hypothesis H-cheb.

Paper: "More than two thirds of the zeros of the Riemann zeta function lie on
the critical line", Lemma [lem:cheb], displays [eq:cheb1]–[eq:cheb2]:

  "For x ≥ 2,
     Σ_{n≤x} Λ(n) ≪ x,   Σ_{n≤x} Λ(n)/√n ≤ 3√x  (x ≥ x₀),
     Σ_{n≤x} Λ(n)/(√n log n) ≪ √x/log x,   Σ_{n≤x} Λ(n)² ≪ x log x,    [eq:cheb1]
     Σ_{n≤x} Λ(n)²/n = (log x)²/2 + O(log x),
     Σ_{n≤x} Λ(n)²/n (log x − log n) = (log x)³/6 + O((log x)²).       [eq:cheb2]"

H-cheb is classical [MV07 §2.2].  All sums here run over n ∈ Finset.Ioc 0 ⌊x⌋₊,
matching Mathlib's `Chebyshev.psi`.  The ≪-bounds are stated with explicit
existential constants; the paper's "≤ 3√x eventually" is provided in the robust
∃-constant form (the constant is not load-bearing downstream — [eq:Bdef] only
needs *some* B = l + C√X).

The two [eq:cheb2] asymptotics need Mertens' first theorem
Σ_{n≤x} Λ(n)/n = log x + O(1), which is not in Mathlib; it is supplied by
`mertensFirst` below, via Zeta23/FromPNTPlus/Mertens.lean.

Everything else comes from Mathlib (NumberTheory.Chebyshev ψ-bounds +
elementary induction/splitting arguments).
-/
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.AbelSummation
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Zeta23.FromPNTPlus.Mertens
import Zeta23.Hypotheses

namespace Zeta23
namespace Cheb

open Finset Real Chebyshev
open ArithmeticFunction hiding log
open scoped Nat.Prime

/-! ## [eq:cheb1], first bound: Σ_{n≤x} Λ(n) ≪ x -/

/-- [eq:cheb1].1: Σ_{n≤x} Λ(n) ≪ x, with Mathlib's explicit Chebyshev constant. -/
theorem sum_vonMangoldt_le {x : ℝ} (hx : 0 ≤ x) :
    ∑ n ∈ Ioc 0 ⌊x⌋₊, Λ n ≤ (Real.log 4 + 4) * x :=
  Chebyshev.psi_le_const_mul_self hx

/-! ## [eq:cheb1], second bound: Σ_{n≤x} Λ(n)/√n ≪ √x -/

section Cheb1b

open MeasureTheory intervalIntegral

private lemma sum_Icc_eq_sum_Ioc {c : ℕ → ℝ} (hc : c 0 = 0) (n : ℕ) :
    ∑ k ∈ Icc 0 n, c k = ∑ k ∈ Ioc 0 n, c k := by
  rw [Finset.Icc_eq_cons_Ioc (Nat.zero_le n), Finset.sum_cons, hc, zero_add]

/-- Abel summation specialised to Σ_{n≤x} Λ(n)/√n, in terms of ψ. -/
private lemma abel_sqrt {x : ℝ} (_hx : 1 ≤ x) :
    ∑ n ∈ Ioc 0 ⌊x⌋₊, Λ n / Real.sqrt n
      = x ^ (-(2⁻¹ : ℝ)) * Chebyshev.psi x
        + 2⁻¹ * ∫ t in Set.Ioc 1 x, t ^ (-(2⁻¹ : ℝ) - 1) * Chebyshev.psi t := by
  have hderiv : deriv (fun t : ℝ => t ^ (-(2⁻¹ : ℝ)))
      = fun t : ℝ => -(2⁻¹ : ℝ) * t ^ (-(2⁻¹ : ℝ) - 1) := Real.deriv_rpow_const' _
  have habel := sum_mul_eq_sub_integral_mul₀ (fun n => Λ n) (by simp) x
    (fun t ht => Real.differentiableAt_rpow_const_of_ne _ (by linarith [ht.1] : t ≠ 0))
    (by rw [hderiv]; exact (continuousOn_const.mul fun t ht =>
      (Real.continuousAt_rpow_const t _ (Or.inl (by linarith [ht.1] : t ≠ 0))).continuousWithinAt).integrableOn_Icc)
  have hL : ∑ k ∈ Icc 0 ⌊x⌋₊, (k : ℝ) ^ (-(2⁻¹ : ℝ)) * Λ k = ∑ n ∈ Ioc 0 ⌊x⌋₊, Λ n / Real.sqrt n := by
    rw [sum_Icc_eq_sum_Ioc (by simp) ⌊x⌋₊]
    exact Finset.sum_congr rfl fun k _ => by
      rw [div_eq_mul_inv, mul_comm]; congr 1; rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (Nat.cast_nonneg k)]; norm_num
  have hI : (∫ t in Set.Ioc 1 x, deriv (fun t : ℝ => t ^ (-(2⁻¹ : ℝ))) t * ∑ k ∈ Icc 0 ⌊t⌋₊, Λ k)
      = -(2⁻¹ : ℝ) * ∫ t in Set.Ioc 1 x, t ^ (-(2⁻¹ : ℝ) - 1) * Chebyshev.psi t := by
    rw [← MeasureTheory.integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioc fun t _ => by simp only [hderiv, Chebyshev.psi_eq_sum_Icc t]; ring
  rw [hL, ← Chebyshev.psi_eq_sum_Icc] at habel
  rw [habel, hI]; ring

private lemma continuousOn_inv_Icc {x : ℝ} : ContinuousOn (fun t : ℝ => t⁻¹) (Set.Icc 1 x) :=
  continuousOn_inv₀.mono fun _ ht => by simp only [Set.mem_compl_iff, Set.mem_singleton_iff]; linarith [ht.1]

private lemma continuousOn_log_Icc {x : ℝ} : ContinuousOn Real.log (Set.Icc 1 x) := fun _ ht =>
  (Real.continuousAt_log (by linarith [ht.1])).continuousWithinAt

private lemma integrableOn_inv_mul_log_pow (n : ℕ) {x : ℝ} :
    IntegrableOn (fun t : ℝ => t⁻¹ * Real.log t ^ n) (Set.Ioc 1 x) :=
  (continuousOn_inv_Icc.mul (continuousOn_log_Icc.pow n)).integrableOn_Icc.mono_set
    Set.Ioc_subset_Icc_self

private lemma integral_inv_mul_log_pow (n : ℕ) {x : ℝ} (hx : 1 ≤ x) :
    ∫ t in Set.Ioc 1 x, t⁻¹ * Real.log t ^ n = Real.log x ^ (n + 1) / (n + 1 : ℝ) := by
  rw [← intervalIntegral.integral_of_le hx, intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => Real.log t ^ (n + 1) / (n + 1 : ℝ))]
  · simp [Real.log_one]
  · intro t ht
    rw [Set.uIcc_of_le hx] at ht
    simpa [show t⁻¹ * Real.log t ^ n = ((n + 1 : ℕ) : ℝ) * Real.log t ^ (n + 1 - 1) * t⁻¹ / (n + 1 : ℝ) by
      rw [Nat.add_sub_cancel]; push_cast; field_simp] using
      ((Real.hasDerivAt_log (by linarith [ht.1] : t ≠ 0)).pow (n + 1)).div_const (n + 1 : ℝ)
  · exact (continuousOn_inv_Icc.mul (continuousOn_log_Icc.pow n)).intervalIntegrable_of_Icc hx

/-- The tail integral bound: ∫₁ˣ t^{-3/2} ψ(t) dt ≤ log 4·(2√x − 2) + (log x)². -/
private lemma integral_tail_bound {x : ℝ} (hx : 1 ≤ x) :
    ∫ t in Set.Ioc 1 x, t ^ (-(2⁻¹ : ℝ) - 1) * Chebyshev.psi t
      ≤ Real.log 4 * (2 * Real.sqrt x - 2) + Real.log x ^ 2 := by
  have hx0 : (0 : ℝ) < x := lt_of_lt_of_le one_pos hx
  have hint1 : IntegrableOn (fun t : ℝ => Real.log 4 * t ^ (-(2⁻¹ : ℝ))) (Set.Ioc 1 x) :=
    (continuousOn_const.mul fun t ht =>
      (Real.continuousAt_rpow_const t _ (Or.inl (by linarith [ht.1]))).continuousWithinAt).integrableOn_Icc.mono_set
      Set.Ioc_subset_Icc_self
  have hint2 : IntegrableOn (fun t : ℝ => 2 * (t⁻¹ * Real.log t)) (Set.Ioc 1 x) := by
    simpa only [IntegrableOn, pow_one] using (integrableOn_inv_mul_log_pow 1 (x := x)).const_mul 2
  have hint_f : IntegrableOn (fun t : ℝ => t ^ (-(2⁻¹ : ℝ) - 1) * Chebyshev.psi t) (Set.Ioc 1 x) := by
    refine Integrable.mono' (g := fun _ => (Real.log 4 + 4) * x) (integrableOn_const (by simp))
      ((ContinuousOn.aestronglyMeasurable (fun t ht =>
          (Real.continuousAt_rpow_const t _ (Or.inl (by linarith [ht.1]))).continuousWithinAt)
        measurableSet_Ioc).mul Chebyshev.psi_mono.measurable.aestronglyMeasurable.restrict) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (by linarith [ht.1]) _) (Chebyshev.psi_nonneg t))]
    nlinarith [Real.rpow_le_one_of_one_le_of_nonpos ht.1.le (by norm_num : -(2⁻¹ : ℝ) - 1 ≤ 0),
      Chebyshev.psi_nonneg t, (Chebyshev.psi_mono ht.2).trans (Chebyshev.psi_le_const_mul_self hx0.le)]
  have hpoint : ∀ t ∈ Set.Ioc (1 : ℝ) x,
      t ^ (-(2⁻¹ : ℝ) - 1) * Chebyshev.psi t ≤ Real.log 4 * t ^ (-(2⁻¹ : ℝ)) + 2 * (t⁻¹ * Real.log t) := fun t ht => by
    have ht0 : (0 : ℝ) < t := by linarith [ht.1]
    have e1 : t ^ (-(2⁻¹ : ℝ) - 1) * t = t ^ (-(2⁻¹ : ℝ)) := by rw [← Real.rpow_add_one ht0.ne']; ring_nf
    have e2 : t ^ (-(2⁻¹ : ℝ) - 1) * Real.sqrt t = t⁻¹ := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add ht0, ← Real.rpow_neg_one t]; norm_num
    refine (mul_le_mul_of_nonneg_left (Chebyshev.psi_le ht.1.le) (Real.rpow_nonneg ht0.le _)).trans_eq ?_
    rw [show t ^ (-(2⁻¹ : ℝ) - 1) * (Real.log 4 * t + 2 * Real.sqrt t * Real.log t) =
      Real.log 4 * (t ^ (-(2⁻¹ : ℝ) - 1) * t) + 2 * ((t ^ (-(2⁻¹ : ℝ) - 1) * Real.sqrt t) * Real.log t) by ring, e1, e2]
  refine (setIntegral_mono_on hint_f (hint1.add hint2) measurableSet_Ioc hpoint).trans_eq ?_
  dsimp only [Pi.add_apply]
  rw [MeasureTheory.integral_add hint1 hint2, MeasureTheory.integral_const_mul,
    MeasureTheory.integral_const_mul, ← intervalIntegral.integral_of_le hx,
    integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -(2⁻¹))), Real.one_rpow, Real.sqrt_eq_rpow,
    show ∫ t in Set.Ioc 1 x, t⁻¹ * Real.log t = Real.log x ^ 2 / 2 by
      simpa [pow_one] using (integral_inv_mul_log_pow 1 hx).trans (by norm_num)]
  ring

end Cheb1b

/-- Precise partial-summation bound: Σ_{n≤x} Λ(n)/√n ≤ 2 log 4·√x + 2 log x + (log x)²/2. -/
theorem sum_vonMangoldt_div_sqrt_le_precise {x : ℝ} (hx : 1 ≤ x) :
    ∑ n ∈ Ioc 0 ⌊x⌋₊, Λ n / Real.sqrt n
      ≤ 2 * Real.log 4 * Real.sqrt x + 2 * Real.log x + Real.log x ^ 2 / 2 := by
  have hx0 : (0 : ℝ) < x := lt_of_lt_of_le one_pos hx
  rw [abel_sqrt hx]
  have h1 : x ^ (-(2⁻¹ : ℝ)) * Chebyshev.psi x ≤ Real.log 4 * Real.sqrt x + 2 * Real.log x := by
    refine (mul_le_mul_of_nonneg_left (Chebyshev.psi_le hx) (Real.rpow_nonneg hx0.le _)).trans_eq ?_
    have e1 : x ^ (-(2⁻¹ : ℝ)) * x = Real.sqrt x := by rw [← Real.rpow_add_one hx0.ne', Real.sqrt_eq_rpow]; norm_num
    have e2 : x ^ (-(2⁻¹ : ℝ)) * Real.sqrt x = 1 := by rw [Real.sqrt_eq_rpow, ← Real.rpow_add hx0]; norm_num
    rw [show x ^ (-(2⁻¹ : ℝ)) * (Real.log 4 * x + 2 * Real.sqrt x * Real.log x) =
      Real.log 4 * (x ^ (-(2⁻¹ : ℝ)) * x) + 2 * (x ^ (-(2⁻¹ : ℝ)) * Real.sqrt x) * Real.log x by ring, e1, e2]; ring
  nlinarith [h1, integral_tail_bound hx, Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)]

private lemma rpow_quarter_mul_self {x : ℝ} (hx : 0 < x) :
    x ^ ((4 : ℝ)⁻¹) * x ^ ((4 : ℝ)⁻¹) = Real.sqrt x := by
  rw [← Real.rpow_add hx, Real.sqrt_eq_rpow]; norm_num

private lemma log_le_mul_rpow_inv {x : ℝ} (hx : 0 ≤ x) {k : ℝ} (hk : 0 < k) :
    Real.log x ≤ k * x ^ k⁻¹ := by
  have h := Real.log_le_rpow_div hx (inv_pos.mpr hk)
  rwa [div_eq_mul_inv, inv_inv, mul_comm] at h

private lemma log_sq_le_64_rpow_quarter {x : ℝ} (hx : 1 ≤ x) :
    Real.log x ^ 2 ≤ 64 * x ^ ((4 : ℝ)⁻¹) := by
  have hx0 : (0 : ℝ) < x := lt_of_lt_of_le one_pos hx
  have hlog8 : Real.log x ≤ 8 * x ^ ((8 : ℝ)⁻¹) := log_le_mul_rpow_inv hx0.le (by norm_num)
  have h18nn : (0 : ℝ) ≤ x ^ ((8 : ℝ)⁻¹) := Real.rpow_nonneg hx0.le _
  have hq8 : x ^ ((8 : ℝ)⁻¹) * x ^ ((8 : ℝ)⁻¹) = x ^ ((4 : ℝ)⁻¹) := by
    rw [← Real.rpow_add hx0]; norm_num
  nlinarith [hlog8, Real.log_nonneg hx, hq8, h18nn]

/-- [eq:cheb1].2, all-x form: Σ_{n≤x} Λ(n)/√n ≤ (2 log 4 + 16)·√x for x ≥ 1. -/
theorem sum_vonMangoldt_div_sqrt_le {x : ℝ} (hx : 1 ≤ x) :
    ∑ n ∈ Ioc 0 ⌊x⌋₊, Λ n / Real.sqrt n ≤ (2 * Real.log 4 + 16) * Real.sqrt x := by
  have hx0 : (0 : ℝ) < x := lt_of_lt_of_le one_pos hx
  have h := sum_vonMangoldt_div_sqrt_le_precise hx
  have hq := rpow_quarter_mul_self hx0
  have hlog : Real.log x ≤ 4 * x ^ ((4 : ℝ)⁻¹) := log_le_mul_rpow_inv hx0.le (by norm_num)
  have h14 : x ^ ((4 : ℝ)⁻¹) ≤ Real.sqrt x := by
    rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
  have h14nn : (0 : ℝ) ≤ x ^ ((4 : ℝ)⁻¹) := Real.rpow_nonneg hx0.le _
  nlinarith [h, Real.log_nonneg hx, hq, hlog, h14, h14nn]

/-- [eq:cheb1].2 with the threshold explicit (effective version): the witness of
`sum_vonMangoldt_div_sqrt_le_three` is `x₀ = max 1 ((48/(3 − 2 log 4))⁴)` (≤ 2.0·10⁹). -/
theorem sum_vonMangoldt_div_sqrt_le_three_explicit {x : ℝ}
    (hx : max 1 ((48 / (3 - 2 * Real.log 4)) ^ 4) ≤ x) :
    ∑ n ∈ Ioc 0 ⌊x⌋₊, Λ n / Real.sqrt n ≤ 3 * Real.sqrt x := by
  have hlog4lt : Real.log 4 < 3 / 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; nlinarith [Real.log_two_lt_d9]
  set c : ℝ := 3 - 2 * Real.log 4 with hc
  have hcpos : 0 < c := by linarith
  have hx1 : (1 : ℝ) ≤ x := le_trans (le_max_left _ _) hx
  have hx0 : (0 : ℝ) < x := lt_of_lt_of_le one_pos hx1
  have hbound : 2 * Real.log x + Real.log x ^ 2 / 2 ≤ 48 * x ^ ((4 : ℝ)⁻¹) := by
    nlinarith [log_le_mul_rpow_inv hx0.le (k := 8) (by norm_num), log_sq_le_64_rpow_quarter hx1,
      Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num : (8 : ℝ)⁻¹ ≤ (4 : ℝ)⁻¹)]
  have hx14 : 48 / c ≤ x ^ ((4 : ℝ)⁻¹) := by
    have hmono := Real.rpow_le_rpow (by positivity) (le_trans (le_max_right _ _) hx) (by norm_num : (0 : ℝ) ≤ 4⁻¹)
    rwa [← Real.rpow_natCast (48 / c) 4, ← Real.rpow_mul (by positivity),
      (by norm_num : ((4 : ℕ) : ℝ) * (4 : ℝ)⁻¹ = 1), Real.rpow_one] at hmono
  have hkey : 48 * x ^ ((4 : ℝ)⁻¹) ≤ c * Real.sqrt x := by
    rw [← rpow_quarter_mul_self hx0]
    have h1 : (48 : ℝ) ≤ c * x ^ ((4 : ℝ)⁻¹) := by
      have h2 := mul_le_mul_of_nonneg_left hx14 hcpos.le
      rwa [mul_div_cancel₀ _ hcpos.ne'] at h2
    nlinarith [Real.rpow_nonneg hx0.le (4 : ℝ)⁻¹]
  nlinarith [sum_vonMangoldt_div_sqrt_le_precise hx1, hbound, hkey, hc]

/-- [eq:cheb1].2, the paper's literal form (∃-version; witness = the explicit threshold above). -/
theorem sum_vonMangoldt_div_sqrt_le_three :
    ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → ∑ n ∈ Ioc 0 ⌊x⌋₊, Λ n / Real.sqrt n ≤ 3 * Real.sqrt x :=
  ⟨max 1 ((48 / (3 - 2 * Real.log 4)) ^ 4), fun _ hx => sum_vonMangoldt_div_sqrt_le_three_explicit hx⟩

/-! ## [eq:cheb1], third bound: Σ_{n≤x} Λ(n)/(√n log n) ≪ √x/log x -/

/-- Σ_{n≤N} 1/√n ≤ 2√N (elementary induction). -/
theorem sum_one_div_sqrt_le (N : ℕ) :
    ∑ n ∈ Ioc 0 N, (1 : ℝ) / Real.sqrt n ≤ 2 * Real.sqrt N := by
  induction N with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Ioc_succ_top (Nat.zero_le m)]; push_cast
    have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have key : 1 / Real.sqrt ((m : ℝ) + 1) ≤ 2 * Real.sqrt ((m : ℝ) + 1) - 2 * Real.sqrt (m : ℝ) := by
      rw [div_le_iff₀ (Real.sqrt_pos.mpr hm1)]
      nlinarith [sq_nonneg (Real.sqrt ((m : ℝ) + 1) - Real.sqrt (m : ℝ)),
        Real.sq_sqrt (Nat.cast_nonneg m), Real.sq_sqrt hm1.le,
        Real.sqrt_nonneg (m : ℝ), Real.sqrt_nonneg ((m : ℝ) + 1)]
    linarith

/-- [eq:cheb1].3: Σ_{n≤x} Λ(n)/(√n log n) ≤ C·√x/log x for x ≥ 2.
(The n = 1 summand is 0 in Lean: Λ 1 = 0.) -/
theorem sum_vonMangoldt_div_sqrt_mul_log_le {x : ℝ} (hx : 2 ≤ x) :
    ∑ n ∈ Ioc 0 ⌊x⌋₊, Λ n / (Real.sqrt n * Real.log n) ≤
      (4 * Real.log 4 + 40) * Real.sqrt x / Real.log x := by
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have hx0 : (0 : ℝ) < x := by linarith
  have hlx : (0 : ℝ) < Real.log x := Real.log_pos (by linarith)
  set R : ℕ := ⌊Real.sqrt x⌋₊
  have hRle : R ≤ ⌊x⌋₊ := Nat.floor_le_floor ((Real.sqrt_le_left hx0.le).mpr (by nlinarith))
  rw [← Finset.sum_Ioc_consecutive _ (Nat.zero_le R) hRle]
  have hpart1 : ∑ n ∈ Ioc 0 R, Λ n / (Real.sqrt n * Real.log n) ≤ 2 * Real.sqrt R := by
    refine (Finset.sum_le_sum fun n hn => ?_).trans (sum_one_div_sqrt_le R)
    obtain ⟨hn0, _⟩ := Finset.mem_Ioc.mp hn
    rcases Nat.lt_or_ge n 2 with h2 | h2
    · obtain rfl : n = 1 := by omega
      simp [vonMangoldt_apply_one]
    · have hlogn : 0 < Real.log n := Real.log_pos (by exact_mod_cast h2.trans_lt' one_lt_two)
      have hsn : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by positivity)
      exact (div_le_div_of_nonneg_right vonMangoldt_le_log (by positivity)).trans_eq (by field_simp)
  have hsqR : Real.sqrt R ≤ x ^ ((4 : ℝ)⁻¹) :=
    (Real.sqrt_le_sqrt (Nat.floor_le (Real.sqrt_nonneg x))).trans_eq
      (by rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hx0.le]; norm_num)
  have hpart2 : ∑ n ∈ Ioc R ⌊x⌋₊, Λ n / (Real.sqrt n * Real.log n)
      ≤ 2 / Real.log x * ((2 * Real.log 4 + 16) * Real.sqrt x) := by
    calc ∑ n ∈ Ioc R ⌊x⌋₊, Λ n / (Real.sqrt n * Real.log n)
        ≤ 2 / Real.log x * ∑ n ∈ Ioc R ⌊x⌋₊, Λ n / Real.sqrt n := by
          rw [Finset.mul_sum]; refine Finset.sum_le_sum fun n hn => ?_
          have hsx : Real.sqrt x < (n : ℝ) := by
            have : (R : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp hn).1
            linarith [Nat.lt_floor_add_one (Real.sqrt x)]
          have hlogn : Real.log x / 2 ≤ Real.log n := by
            simpa [Real.log_sqrt hx0.le] using Real.log_le_log (Real.sqrt_pos.mpr hx0) hsx.le
          rw [← div_div, show 2 / Real.log x * (Λ n / Real.sqrt n) = (Λ n / Real.sqrt n) / (Real.log x / 2) by ring]
          exact div_le_div_of_nonneg_left (div_nonneg vonMangoldt_nonneg (Real.sqrt_nonneg _)) (by positivity) hlogn
      _ ≤ 2 / Real.log x * ((2 * Real.log 4 + 16) * Real.sqrt x) := by
          gcongr
          exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ioc_subset_Ioc (Nat.zero_le R) le_rfl)
            fun _ _ _ => div_nonneg vonMangoldt_nonneg (Real.sqrt_nonneg _)).trans (sum_vonMangoldt_div_sqrt_le hx1)
  rw [le_div_iff₀ hlx, add_mul]
  have hp1 : (∑ n ∈ Ioc 0 R, Λ n / (Real.sqrt n * Real.log n)) * Real.log x ≤ 8 * Real.sqrt x := by
    have := mul_le_mul_of_nonneg_right hpart1 hlx.le
    nlinarith [hsqR, log_le_mul_rpow_inv hx0.le (k := 4) (by norm_num), rpow_quarter_mul_self hx0,
      Real.sqrt_nonneg R, Real.rpow_nonneg hx0.le (4 : ℝ)⁻¹]
  have hp2 : (∑ n ∈ Ioc R ⌊x⌋₊, Λ n / (Real.sqrt n * Real.log n)) * Real.log x
      ≤ 2 * ((2 * Real.log 4 + 16) * Real.sqrt x) :=
    (mul_le_mul_of_nonneg_right hpart2 hlx.le).trans_eq (by field_simp)
  linarith

/-! ## [eq:cheb1], fourth bound: Σ_{n≤x} Λ(n)² ≪ x log x -/

/-- [eq:cheb1].4: Σ_{n≤x} Λ(n)² ≤ (log 4 + 4)·x·log x, from Λ(n) ≤ log n ≤ log x. -/
theorem sum_vonMangoldt_sq_le {x : ℝ} (hx : 1 ≤ x) :
    ∑ n ∈ Ioc 0 ⌊x⌋₊, Λ n ^ 2 ≤ (Real.log 4 + 4) * x * Real.log x := by
  have h0 : (0 : ℝ) ≤ x := zero_le_one.trans hx
  calc ∑ n ∈ Ioc 0 ⌊x⌋₊, Λ n ^ 2
      ≤ ∑ n ∈ Ioc 0 ⌊x⌋₊, Λ n * Real.log x := Finset.sum_le_sum fun n hn => by
        obtain ⟨hn0, hnN⟩ := Finset.mem_Ioc.mp hn
        have h1 : Λ n ≤ Real.log x := vonMangoldt_le_log.trans
          (Real.log_le_log (by exact_mod_cast hn0) ((Nat.cast_le.mpr hnN).trans (Nat.floor_le h0)))
        rw [sq]; exact mul_le_mul_of_nonneg_left h1 vonMangoldt_nonneg
    _ = (∑ n ∈ Ioc 0 ⌊x⌋₊, Λ n) * Real.log x := (Finset.sum_mul ..).symm
    _ ≤ ((Real.log 4 + 4) * x) * Real.log x :=
        mul_le_mul_of_nonneg_right (Chebyshev.psi_le_const_mul_self h0) (Real.log_nonneg hx)

/-! ## [eq:cheb2]: the two Mertens-type asymptotics

Mertens' first theorem Σ_{n≤x} Λ(n)/n = log x + O(1) is supplied by
`Mertens.sum_mangoldt_div_eq_log` (see
Zeta23/FromPNTPlus/Mertens.lean), so both [eq:cheb2] bounds are unconditional. -/

section Cheb2

open MeasureTheory

/-- Mertens' first theorem (von Mangoldt form): |Σ_{n≤x} Λ(n)/n − log x| ≤ log 4 + 4
for x ≥ 1.  Paper [lem:cheb] cites it as "Mertens' formula"; classical [MV07 §2.2]. -/
theorem mertensFirst {x : ℝ} (hx : 1 ≤ x) :
    |(∑ n ∈ Ioc 0 ⌊x⌋₊, Λ n / n) - Real.log x| ≤ Real.log 4 + 4 :=
  Mertens.sum_mangoldt_div_eq_log hx

/-- Partial sums in the Icc form produced by Abel summation. -/
private noncomputable def psum (c : ℕ → ℝ) (t : ℝ) : ℝ := ∑ k ∈ Icc 0 ⌊t⌋₊, c k

private lemma psum_eq_Ioc {c : ℕ → ℝ} (hc0 : c 0 = 0) (t : ℝ) :
    psum c t = ∑ k ∈ Ioc 0 ⌊t⌋₊, c k := sum_Icc_eq_sum_Ioc hc0 ⌊t⌋₊

private lemma psum_mono {c : ℕ → ℝ} (hnn : ∀ n, 0 ≤ c n) : Monotone (psum c) := fun _ _ hab =>
  Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.Icc_subset_Icc le_rfl (Nat.floor_le_floor hab)) fun n _ _ => hnn n

private lemma psum_nonneg {c : ℕ → ℝ} (hnn : ∀ n, 0 ≤ c n) (t : ℝ) : 0 ≤ psum c t :=
  Finset.sum_nonneg fun n _ => hnn n

/-- Shared Abel summation with `f = log` for any sequence `c` vanishing at `0`. -/
private lemma abel_log (c : ℕ → ℝ) (hc0 : c 0 = 0) {x : ℝ} (_hx : 1 ≤ x) :
    ∑ n ∈ Ioc 0 ⌊x⌋₊, Real.log n * c n
      = Real.log x * ∑ n ∈ Ioc 0 ⌊x⌋₊, c n
        - ∫ t in Set.Ioc 1 x, t⁻¹ * psum c t := by
  have habel := sum_mul_eq_sub_integral_mul₀ c hc0 x
    (fun t ht => Real.differentiableAt_log (by linarith [ht.1]))
    (Real.deriv_log' ▸ continuousOn_inv_Icc.integrableOn_Icc)
  rw [sum_Icc_eq_sum_Ioc (by simp [hc0]) ⌊x⌋₊, sum_Icc_eq_sum_Ioc hc0 ⌊x⌋₊] at habel
  rw [habel]; congr 1
  exact setIntegral_congr_fun measurableSet_Ioc fun t _ => by rw [Real.deriv_log]; rfl

/-- Integrability of t⁻¹·M on (1, x] for a monotone nonnegative M. -/
private lemma integrableOn_inv_mul_mono {M : ℝ → ℝ} (hmono : Monotone M)
    (hnn : ∀ t, 0 ≤ M t) {x : ℝ} :
    IntegrableOn (fun t : ℝ => t⁻¹ * M t) (Set.Ioc 1 x) := by
  refine Integrable.mono' (g := fun _ => M x) (integrableOn_const (by simp))
    (measurable_inv.mul hmono.measurable).aestronglyMeasurable.restrict ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have ht0 : (0 : ℝ) < t := by linarith [ht.1]
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) (hnn t))]
  exact (mul_le_of_le_one_left (hnn t) (inv_le_one_of_one_le₀ ht.1.le)).trans (hmono ht.2)

/-- Generic Abel-log integral asymptotic: if `M` is monotone nonnegative and
`|M t - a · (log t)^d| ≤ A · (log t)^e + B` on `(1, x]`, then
`∫₁ˣ M(t)/t dt = a · (log x)^(d+1)/(d+1) + O(A · (log x)^(e+1)/(e+1) + B · log x)`. -/
private lemma abel_log_asymptotic {M : ℝ → ℝ} (hmono : Monotone M) (hnn : ∀ t, 0 ≤ M t)
    {x : ℝ} (hx : 1 ≤ x) (d : ℕ) (a : ℝ) (e : ℕ) (A B : ℝ)
    (hM : ∀ t ∈ Set.Ioc (1 : ℝ) x, |M t - a * Real.log t ^ d| ≤ A * Real.log t ^ e + B) :
    |(∫ t in Set.Ioc 1 x, t⁻¹ * M t) - a * (Real.log x ^ (d + 1) / (d + 1 : ℝ))|
      ≤ A * (Real.log x ^ (e + 1) / (e + 1 : ℝ)) + B * Real.log x := by
  have hint_err : IntegrableOn (fun t : ℝ => A * (t⁻¹ * Real.log t ^ e) + B * (t⁻¹ * Real.log t ^ 0)) (Set.Ioc 1 x) :=
    ((integrableOn_inv_mul_log_pow e).const_mul A).add ((integrableOn_inv_mul_log_pow 0).const_mul B)
  have hsub : (∫ t in Set.Ioc 1 x, t⁻¹ * M t) - a * (Real.log x ^ (d + 1) / (d + 1 : ℝ))
      = ∫ t in Set.Ioc 1 x, t⁻¹ * (M t - a * Real.log t ^ d) := by
    rw [← integral_inv_mul_log_pow d hx, ← MeasureTheory.integral_const_mul,
      ← MeasureTheory.integral_sub (integrableOn_inv_mul_mono hmono hnn) ((integrableOn_inv_mul_log_pow d).const_mul a)]
    exact setIntegral_congr_fun measurableSet_Ioc fun t _ => by ring
  rw [hsub, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le hint_err ?_).trans_eq ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have hti : (0 : ℝ) ≤ t⁻¹ := inv_nonneg.mpr (by linarith [ht.1])
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hti, pow_zero, mul_one]
    exact (mul_le_mul_of_nonneg_left (hM t ht) hti).trans_eq (by ring)
  · rw [MeasureTheory.integral_add ((integrableOn_inv_mul_log_pow e).const_mul A)
      ((integrableOn_inv_mul_log_pow 0).const_mul B), MeasureTheory.integral_const_mul,
      MeasureTheory.integral_const_mul, integral_inv_mul_log_pow e hx, integral_inv_mul_log_pow 0 hx]
    norm_num

/-- Partial summation step: Σ_{n≤x} log n · Λ(n)/n = (log x)²/2 + O(log x). -/
private lemma sum_log_mul_vonMangoldt_div_bound {x : ℝ} (hx : 1 ≤ x) :
    |(∑ n ∈ Ioc 0 ⌊x⌋₊, Real.log n * (Λ n / n)) - Real.log x ^ 2 / 2|
      ≤ 2 * (Real.log 4 + 4) * Real.log x := by
  set K : ℝ := Real.log 4 + 4
  have hlx : 0 ≤ Real.log x := Real.log_nonneg hx
  have hnn : ∀ n : ℕ, 0 ≤ Λ n / n := fun n => div_nonneg vonMangoldt_nonneg (Nat.cast_nonneg n)
  have hE : |(∫ t in Set.Ioc 1 x, t⁻¹ * psum (fun n => Λ n / n) t) - Real.log x ^ 2 / 2| ≤ K * Real.log x := by
    have h := abel_log_asymptotic (psum_mono hnn) (psum_nonneg hnn) hx 1 1 0 0 K fun t ht => by
      rw [psum_eq_Ioc (by simp)]; simpa using mertensFirst ht.1.le
    convert h using 2 <;> norm_num
  have h1 : |Real.log x * ((∑ n ∈ Ioc 0 ⌊x⌋₊, Λ n / n) - Real.log x)| ≤ Real.log x * K := by
    rw [abs_mul, abs_of_nonneg hlx]; exact mul_le_mul_of_nonneg_left (mertensFirst hx) hlx
  rw [abel_log (fun n => Λ n / n) (by simp) hx,
    show Real.log x * (∑ n ∈ Ioc 0 ⌊x⌋₊, Λ n / n) - (∫ t in Set.Ioc 1 x, t⁻¹ * psum (fun n => Λ n / n) t) - Real.log x ^ 2 / 2
      = Real.log x * ((∑ n ∈ Ioc 0 ⌊x⌋₊, Λ n / n) - Real.log x)
        - ((∫ t in Set.Ioc 1 x, t⁻¹ * psum (fun n => Λ n / n) t) - Real.log x ^ 2 / 2) by ring]
  linarith [abs_sub (Real.log x * ((∑ n ∈ Ioc 0 ⌊x⌋₊, Λ n / n) - Real.log x))
    ((∫ t in Set.Ioc 1 x, t⁻¹ * psum (fun n => Λ n / n) t) - Real.log x ^ 2 / 2)]

/-! ### The proper-prime-power defect

[lem:cheb] proof: "Σ_{n≤x} Λ(n)²/n = Σ_{n≤x} Λ(n) log n/n + O(1) (the two differ
only at proper prime powers)".  The defect Σ_{n≤x} Λ(n)(log n − Λ(n))/n is
supported on prime powers pᵏ with k ≥ 2, where its value is (k−1)log²p/pᵏ;
summing over all p, k bounds it by an absolute constant. -/

private lemma sum_k_mul_half_pow_aux (K : ℕ) :
    (∑ k ∈ Icc 1 K, (k : ℝ) * (2⁻¹) ^ k) + ((K : ℝ) + 2) * (2⁻¹) ^ K ≤ 2 := by
  induction K with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1)]
    have hp : ((2 : ℝ)⁻¹) ^ (m + 1) = ((2 : ℝ)⁻¹) ^ m * (2 : ℝ)⁻¹ := pow_succ _ _
    push_cast
    nlinarith [ih, hp, pow_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹) m]

private lemma sum_k_mul_half_pow_le (K : ℕ) :
    ∑ k ∈ Icc 1 K, (k : ℝ) * (2⁻¹) ^ k ≤ 2 := by
  have h := sum_k_mul_half_pow_aux K
  nlinarith [h, pow_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹) K,
    (by positivity : (0 : ℝ) ≤ (K : ℝ) + 2)]

/-- log²m/m² ≤ 64·(m^{7/4})⁻¹ for m ≥ 2 (via log m ≤ 8·m^{1/8}). -/
private lemma log_sq_div_sq_le {m : ℕ} (hm : 2 ≤ m) :
    Real.log m ^ 2 / (m : ℝ) ^ 2 ≤ 64 * ((m : ℝ) ^ ((7 : ℝ) / 4))⁻¹ := by
  have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
  have hsq := log_sq_le_64_rpow_quarter hm1
  have e : (m : ℝ) ^ ((4 : ℝ)⁻¹) / (m : ℝ) ^ 2 = ((m : ℝ) ^ ((7 : ℝ) / 4))⁻¹ := by
    rw [← Real.rpow_natCast (m : ℝ) 2, ← Real.rpow_sub hm0, ← Real.rpow_neg hm0.le]
    norm_num
  calc Real.log m ^ 2 / (m : ℝ) ^ 2
      ≤ 64 * (m : ℝ) ^ ((4 : ℝ)⁻¹) / (m : ℝ) ^ 2 := by gcongr
    _ = 64 * ((m : ℝ) ^ ((4 : ℝ)⁻¹) / (m : ℝ) ^ 2) := by ring
    _ = 64 * ((m : ℝ) ^ ((7 : ℝ) / 4))⁻¹ := by rw [e]

/-- Per-term bound for the defect: (k−1)·log²p/pᵏ ≤ 256·k·2⁻ᵏ·(p^{7/4})⁻¹. -/
private lemma defect_term_le {k p : ℕ} (hk : 1 ≤ k) (hp : p.Prime) :
    ((k : ℝ) - 1) * Real.log p ^ 2 / (p : ℝ) ^ k
      ≤ 256 * ((k : ℝ) * (2⁻¹) ^ k) * ((p : ℝ) ^ ((7 : ℝ) / 4))⁻¹ := by
  rcases eq_or_lt_of_le hk with rfl | hk2
  · norm_num; positivity
  · have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
    have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hden : (p : ℝ) ^ 2 * (2 : ℝ) ^ (k - 2) ≤ (p : ℝ) ^ k := by
      rw [show (p : ℝ) ^ k = (p : ℝ) ^ 2 * (p : ℝ) ^ (k - 2) by rw [← pow_add]; congr 1; omega]; gcongr
    have e2 : ((2 : ℝ) ^ (k - 2))⁻¹ = 4 * ((2 : ℝ) ^ k)⁻¹ := by
      have h4 : (2 : ℝ) ^ (k - 2) * 4 = 2 ^ k := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_add]; congr 1; omega
      rw [← h4, mul_inv]; field_simp
    have hnum_nn : (0 : ℝ) ≤ ((k : ℝ) - 1) * Real.log p ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
    have hfac_nn : (0 : ℝ) ≤ ((k : ℝ) - 1) * ((2 : ℝ) ^ (k - 2))⁻¹ := mul_nonneg (by linarith) (by positivity)
    have hAP : (0 : ℝ) ≤ ((2 : ℝ) ^ k)⁻¹ * ((p : ℝ) ^ ((7 : ℝ) / 4))⁻¹ := by positivity
    calc ((k : ℝ) - 1) * Real.log p ^ 2 / (p : ℝ) ^ k
        ≤ ((k : ℝ) - 1) * Real.log p ^ 2 / ((p : ℝ) ^ 2 * (2 : ℝ) ^ (k - 2)) := by gcongr
      _ = (((k : ℝ) - 1) * ((2 : ℝ) ^ (k - 2))⁻¹) * (Real.log p ^ 2 / (p : ℝ) ^ 2) := by field_simp
      _ ≤ (((k : ℝ) - 1) * (4 * ((2 : ℝ) ^ k)⁻¹)) * (64 * ((p : ℝ) ^ ((7 : ℝ) / 4))⁻¹) := by
          rw [← e2]; exact mul_le_mul_of_nonneg_left (log_sq_div_sq_le hp.two_le) hfac_nn
      _ ≤ 256 * ((k : ℝ) * (2⁻¹) ^ k) * ((p : ℝ) ^ ((7 : ℝ) / 4))⁻¹ := by rw [inv_pow]; nlinarith

/-- the telescoping step: for 2 ≤ m, (m^{7/4})⁻¹ ≤ 2(1/√(m−1) − 1/√m). -/
lemma rpow_inv_le_telescope {m : ℕ} (hm : 2 ≤ m) :
    ((m : ℝ) ^ ((7 : ℝ) / 4))⁻¹ ≤ 2 * (1 / Real.sqrt (m - 1) - 1 / Real.sqrt m) := by
  have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  have hm10 : (0 : ℝ) < (m : ℝ) - 1 := by linarith
  have hs : 0 < Real.sqrt ((m : ℝ) - 1) := Real.sqrt_pos.mpr hm10
  have hsm : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm0
  have hprod : (Real.sqrt m - Real.sqrt ((m : ℝ) - 1)) * (Real.sqrt m + Real.sqrt ((m : ℝ) - 1)) = 1 := by
    nlinarith [Real.mul_self_sqrt hm0.le, Real.mul_self_sqrt hm10.le]
  have hdiff : 1 / Real.sqrt ((m : ℝ) - 1) - 1 / Real.sqrt m
      = 1 / (Real.sqrt ((m : ℝ) - 1) * Real.sqrt m * (Real.sqrt m + Real.sqrt ((m : ℝ) - 1))) := by
    rw [div_sub_div _ _ hs.ne' hsm.ne', one_mul, mul_one,
      (eq_div_iff (by positivity)).mpr hprod, div_div]; ring_nf
  have hden : Real.sqrt ((m : ℝ) - 1) * Real.sqrt m * (Real.sqrt m + Real.sqrt ((m : ℝ) - 1))
      ≤ 2 * (m : ℝ) ^ ((3 : ℝ) / 2) := by
    have hmono : Real.sqrt ((m : ℝ) - 1) ≤ Real.sqrt m := Real.sqrt_le_sqrt (by linarith)
    calc _ ≤ Real.sqrt m * Real.sqrt m * (2 * Real.sqrt m) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hmono hsm.le) (by linarith) (by positivity) (by positivity)
      _ = 2 * (m : ℝ) ^ ((3 : ℝ) / 2) := by
          rw [Real.sqrt_eq_rpow, show (m : ℝ) ^ ((1 : ℝ) / 2) * (m : ℝ) ^ ((1 : ℝ) / 2) * (2 * (m : ℝ) ^ ((1 : ℝ) / 2)) =
            2 * ((m : ℝ) ^ ((1 : ℝ) / 2) * (m : ℝ) ^ ((1 : ℝ) / 2) * (m : ℝ) ^ ((1 : ℝ) / 2)) by ring,
            ← Real.rpow_add hm0, ← Real.rpow_add hm0]; norm_num
  rw [hdiff]
  calc ((m : ℝ) ^ ((7 : ℝ) / 4))⁻¹ ≤ ((m : ℝ) ^ ((3 : ℝ) / 2))⁻¹ :=
        inv_anti₀ (by positivity) (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num))
    _ = 2 * (1 / (2 * (m : ℝ) ^ ((3 : ℝ) / 2))) := by field_simp
    _ ≤ 2 * (1 / (Real.sqrt ((m : ℝ) - 1) * Real.sqrt m * (Real.sqrt m + Real.sqrt ((m : ℝ) - 1)))) :=
        mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity) hden) (by norm_num)

/-- partial sums with remainder: Σ_{m ≤ N} (m^{7/4})⁻¹ ≤ 3 − 2/√N for N ≥ 1. -/
lemma sum_range_rpow_inv_le {N : ℕ} (hN : 1 ≤ N) :
    ∑ m ∈ Finset.range (N + 1), ((m : ℝ) ^ ((7 : ℝ) / 4))⁻¹ ≤ 3 - 2 / Real.sqrt N := by
  induction N with
  | zero => omega
  | succ n ih =>
    rcases Nat.eq_or_lt_of_le hN with h1 | h1
    · obtain rfl : n = 0 := by omega
      norm_num [Finset.sum_range_succ, Real.sqrt_one]
    · have htel := rpow_inv_le_telescope (m := n + 1) (by omega)
      rw [show ((n + 1 : ℕ) : ℝ) - 1 = (n : ℝ) by push_cast; ring] at htel
      rw [Finset.sum_range_succ]
      linarith [ih (by omega), htel,
        show 2 * (1 / Real.sqrt n - 1 / Real.sqrt ((n + 1 : ℕ) : ℝ)) = 2 / Real.sqrt n - 2 / Real.sqrt ((n + 1 : ℕ) : ℝ) by ring]

/-- Σ' m⁻⁷ᐟ⁴ ≤ 3. -/
lemma tsum_rpow_neg_seven_quarters_le :
    ∑' m : ℕ, ((m : ℝ) ^ ((7 : ℝ) / 4))⁻¹ ≤ 3 := by
  refine tsum_le_of_sum_range_le (fun _ => by positivity) fun N => ?_
  match N with
  | 0 => simp
  | 1 => norm_num [Finset.sum_range_succ]
  | M + 2 => linarith [sum_range_rpow_inv_le (Nat.succ_pos M), show (0 : ℝ) ≤ 2 / Real.sqrt (M + 1 : ℕ) by positivity]

/-- The defect sum bounded by the explicit numeral 1537 = 512·3 + 1 (effective version;
uses the √-telescoping bound ζ-style Σ' m^{−7/4} ≤ 3 above). -/
lemma defect_bounded_explicit : ∀ x : ℝ,
    ∑ n ∈ Ioc 0 ⌊x⌋₊, Λ n * (Real.log n - Λ n) / n ≤ 1537 := fun x => by
  have hsum74 : Summable (fun m : ℕ => ((m : ℝ) ^ ((7 : ℝ) / 4))⁻¹) :=
    Real.summable_nat_rpow_inv.mpr (by norm_num)
  set B : ℝ := ∑' m : ℕ, ((m : ℝ) ^ ((7 : ℝ) / 4))⁻¹
  rcases lt_or_ge x 0 with hxneg | hx0
  · rw [Nat.floor_of_nonpos hxneg.le]; simp only [Finset.Ioc_self, Finset.sum_empty]; norm_num
  rw [← Finset.sum_filter_of_ne (fun n _ hne => (by by_contra hnot; simp [vonMangoldt_eq_zero_iff.mpr hnot] at hne : IsPrimePow n)),
    Chebyshev.sum_PrimePow_eq_sum_sum (fun n => Λ n * (Real.log n - Λ n) / n) hx0]
  have hinner : ∀ k ∈ Icc 1 ⌊Real.log x / Real.log 2⌋₊,
      (∑ p ∈ Ioc 0 ⌊x ^ ((1 : ℝ) / k)⌋₊ with p.Prime,
        Λ (p ^ k) * (Real.log ((p ^ k : ℕ) : ℝ) - Λ (p ^ k)) / ((p ^ k : ℕ) : ℝ))
        ≤ 256 * B * ((k : ℝ) * (2⁻¹) ^ k) := fun k hk => by
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    calc ∑ p ∈ Ioc 0 ⌊x ^ ((1 : ℝ) / k)⌋₊ with p.Prime,
            Λ (p ^ k) * (Real.log ((p ^ k : ℕ) : ℝ) - Λ (p ^ k)) / ((p ^ k : ℕ) : ℝ)
        ≤ ∑ p ∈ Ioc 0 ⌊x ^ ((1 : ℝ) / k)⌋₊ with p.Prime,
            256 * ((k : ℝ) * (2⁻¹) ^ k) * ((p : ℝ) ^ ((7 : ℝ) / 4))⁻¹ := Finset.sum_le_sum fun p hp => by
          have hpp : p.Prime := (Finset.mem_filter.mp hp).2
          rw [vonMangoldt_apply_pow (by omega), vonMangoldt_apply_prime hpp, Nat.cast_pow, Real.log_pow,
            show Real.log p * ((k : ℝ) * Real.log p - Real.log p) / (p : ℝ) ^ k = ((k : ℝ) - 1) * Real.log p ^ 2 / (p : ℝ) ^ k by ring]
          exact defect_term_le hk1 hpp
      _ ≤ 256 * B * ((k : ℝ) * (2⁻¹) ^ k) := by
          rw [← Finset.mul_sum]
          exact (mul_le_mul_of_nonneg_left (show _ ≤ B from hsum74.sum_le_tsum _ fun _ _ => by positivity) (by positivity)).trans_eq (by ring)
  refine (Finset.sum_le_sum hinner).trans ?_
  rw [← Finset.mul_sum]
  nlinarith [sum_k_mul_half_pow_le ⌊Real.log x / Real.log 2⌋₊,
    show (0 : ℝ) ≤ B from tsum_nonneg fun _ => by positivity,
    show B ≤ 3 from tsum_rpow_neg_seven_quarters_le]

/-- [eq:cheb2].1 with the constant explicit: C2a = 2(log 4 + 4) + 1537/log 2 (≤ 2230). -/
theorem sum_vonMangoldt_sq_div_eq_explicit : ∀ x : ℝ, 2 ≤ x →
    |(∑ n ∈ Ioc 0 ⌊x⌋₊, Λ n ^ 2 / n) - Real.log x ^ 2 / 2|
      ≤ (2 * (Real.log 4 + 4) + 1537 / Real.log 2) * Real.log x := fun x hx => by
  have hlog2pos : (0 : ℝ) < Real.log 2 := Real.log_pos one_lt_two
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have h1 := abs_le.mp (sum_log_mul_vonMangoldt_div_bound hx1)
  have hdiff : (∑ n ∈ Ioc 0 ⌊x⌋₊, Real.log n * (Λ n / n)) - ∑ n ∈ Ioc 0 ⌊x⌋₊, Λ n ^ 2 / n
      = ∑ n ∈ Ioc 0 ⌊x⌋₊, Λ n * (Real.log n - Λ n) / n := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun n _ => by ring
  have hD0 : 0 ≤ ∑ n ∈ Ioc 0 ⌊x⌋₊, Λ n * (Real.log n - Λ n) / n :=
    Finset.sum_nonneg fun n _ => div_nonneg (mul_nonneg vonMangoldt_nonneg (sub_nonneg.mpr vonMangoldt_le_log)) (Nat.cast_nonneg n)
  have hCDlog : (1537 : ℝ) ≤ 1537 / Real.log 2 * Real.log x :=
    (div_mul_cancel₀ _ hlog2pos.ne').symm.trans_le (mul_le_mul_of_nonneg_left (Real.log_le_log two_pos hx) (by positivity))
  rw [abs_le]
  constructor <;> nlinarith [h1.1, h1.2, hdiff, hD0, defect_bounded_explicit x, hCDlog,
    mul_nonneg (by positivity : (0 : ℝ) ≤ 1537 / Real.log 2) (Real.log_nonneg hx1)]

/-- [eq:cheb2].1: Σ_{n≤x} Λ(n)²/n = (log x)²/2 + O(log x).
Paper [lem:cheb]: "Σ_{n≤x} Λ(n)²/n = Σ_{n≤x} Λ(n) log n/n + O(1) ..., and partial
summation from Mertens' formula gives Σ_{n≤x} Λ(n) log n/n = ½log²x + O(log x)."
(From the explicit-constant version.) -/
theorem sum_vonMangoldt_sq_div_eq :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x →
      |(∑ n ∈ Ioc 0 ⌊x⌋₊, Λ n ^ 2 / n) - Real.log x ^ 2 / 2| ≤ C * Real.log x := by
  have := Real.log_pos one_lt_two; have := Real.log_pos (by norm_num : (1 : ℝ) < 4)
  exact ⟨_, by positivity, sum_vonMangoldt_sq_div_eq_explicit⟩

/-- [eq:cheb2].2 with the constant explicit: C2b = C2a/2 + 1/log 2. -/
theorem sum_vonMangoldt_sq_div_mul_log_sub_eq_explicit : ∀ x : ℝ, 2 ≤ x →
    |(∑ n ∈ Ioc 0 ⌊x⌋₊, Λ n ^ 2 / n * (Real.log x - Real.log n)) -
        Real.log x ^ 3 / 6|
      ≤ ((2 * (Real.log 4 + 4) + 1537 / Real.log 2) / 2 + 1 / Real.log 2) * Real.log x ^ 2 := fun x hx => by
  set C2 : ℝ := 2 * (Real.log 4 + 4) + 1537 / Real.log 2
  have hlog2pos : (0 : ℝ) < Real.log 2 := Real.log_pos one_lt_two
  have hC20 : (0 : ℝ) < C2 := by have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4); positivity
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have hlx : (0 : ℝ) < Real.log x := Real.log_pos (by linarith)
  have hnn : ∀ n : ℕ, 0 ≤ Λ n ^ 2 / n := fun n => div_nonneg (sq_nonneg _) (Nat.cast_nonneg n)
  have hident : ∑ n ∈ Ioc 0 ⌊x⌋₊, Λ n ^ 2 / n * (Real.log x - Real.log n)
      = ∫ t in Set.Ioc 1 x, t⁻¹ * psum (fun n => Λ n ^ 2 / n) t := by
    have e1 : ∑ n ∈ Ioc 0 ⌊x⌋₊, Λ n ^ 2 / n * (Real.log x - Real.log n)
        = Real.log x * (∑ n ∈ Ioc 0 ⌊x⌋₊, Λ n ^ 2 / n) - ∑ n ∈ Ioc 0 ⌊x⌋₊, Real.log n * (Λ n ^ 2 / n) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
    linarith [abel_log (fun n => Λ n ^ 2 / n) (by simp) hx1, e1]
  rw [hident]
  have hE := abel_log_asymptotic (psum_mono hnn) (psum_nonneg hnn) hx1 2 (1 / 2) 1 C2 1 fun t ht => by
    have hlt0 : 0 ≤ Real.log t := Real.log_nonneg ht.1.le
    rcases le_or_gt 2 t with h2 | h2
    · rw [psum_eq_Ioc (by simp), show (1 / 2 : ℝ) * Real.log t ^ 2 = Real.log t ^ 2 / 2 by ring, pow_one]
      linarith [sum_vonMangoldt_sq_div_eq_explicit t h2]
    · have hfl : ⌊t⌋₊ = 1 := (Nat.floor_eq_iff (by linarith [ht.1])).mpr ⟨by exact_mod_cast ht.1.le, by exact_mod_cast (by linarith : t < 1 + 1)⟩
      have hM20 : psum (fun n => Λ n ^ 2 / n) t = 0 := by
        rw [psum_eq_Ioc (by simp), hfl, show Finset.Ioc 0 1 = {1} from rfl]; simp [vonMangoldt_apply_one]
      rw [hM20, zero_sub, abs_neg, abs_of_nonneg (by positivity), pow_one]
      have hlt2 : Real.log t ≤ Real.log 2 := Real.log_le_log (by linarith [ht.1]) h2.le
      nlinarith [Real.log_two_lt_d9, mul_nonneg hC20.le hlt0]
  have hlogx2 : Real.log x ≤ Real.log x ^ 2 / Real.log 2 :=
    (le_div_iff₀ hlog2pos).mpr (by nlinarith [Real.log_le_log two_pos hx, hlx])
  have hE' : |(∫ t in Set.Ioc 1 x, t⁻¹ * psum (fun n => Λ n ^ 2 / n) t) - Real.log x ^ 3 / 6|
      ≤ C2 * (Real.log x ^ 2 / 2) + Real.log x := by convert hE using 2 <;> ring
  calc _ ≤ C2 * (Real.log x ^ 2 / 2) + Real.log x ^ 2 / Real.log 2 := by linarith
    _ = (C2 / 2 + 1 / Real.log 2) * Real.log x ^ 2 := by field_simp

/-- [eq:cheb2].2: Σ_{n≤x} (Λ(n)²/n)(log x − log n) = (log x)³/6 + O((log x)²).
Paper [lem:cheb]: "The second formula is ∫₁ˣ (Σ_{n≤t} Λ(n)²/n) dt/t."  (From the explicit-constant version.) -/
theorem sum_vonMangoldt_sq_div_mul_log_sub_eq :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x →
      |(∑ n ∈ Ioc 0 ⌊x⌋₊, Λ n ^ 2 / n * (Real.log x - Real.log n)) -
          Real.log x ^ 3 / 6| ≤ C * Real.log x ^ 2 := by
  have := Real.log_pos one_lt_two; have := Real.log_pos (by norm_num : (1 : ℝ) < 4)
  exact ⟨_, by positivity, sum_vonMangoldt_sq_div_mul_log_sub_eq_explicit⟩

/-- The full H-cheb package [lem:cheb], instantiating the
`Zeta23.ChebyshevMertens` hypothesis structure of Hypotheses.lean.  Everything is
unconditional: Mathlib's Chebyshev ψ-bound + Abel summation + the Mertens
theorem (Zeta23/FromPNTPlus/Mertens.lean). -/
theorem chebyshevMertens : ChebyshevMertens where
  cheb1a := ⟨Real.log 4 + 4, fun x hx => sum_vonMangoldt_le (by linarith)⟩
  cheb1b := sum_vonMangoldt_div_sqrt_le_three
  cheb1c := ⟨4 * Real.log 4 + 40, fun x hx => sum_vonMangoldt_div_sqrt_mul_log_le hx⟩
  cheb1d := ⟨Real.log 4 + 4, fun x hx => sum_vonMangoldt_sq_le (by linarith)⟩
  cheb2a := let ⟨C, _, h⟩ := sum_vonMangoldt_sq_div_eq; ⟨C, h⟩
  cheb2b := let ⟨C, _, h⟩ := sum_vonMangoldt_sq_div_mul_log_sub_eq; ⟨C, h⟩

end Cheb2

end Cheb
end Zeta23
