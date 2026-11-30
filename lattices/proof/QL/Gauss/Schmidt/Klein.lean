/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.Gauss.Schmidt.Law
public import QL.Gauss.Form.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import QL.Num.Logs.Basic
public import QL.Ket.State.Amplitudes
import QL.Gauss.Int.Mass
import QL.Gauss.Int.Tail

/-! # The method of Klein: the classical estimates in the proof of P01 Lemma A.11, Steps 1 and 2 -/

namespace QL

open scoped Real

variable {α : Type*}

/-- If the quotients `p z / q z` lie between `1/γ` and `γ`, the vectors of square roots are within `√γ - 1`. -/
private theorem l2Le_sqrt_sub {p q : PMF α} {γ : ℝ} (hγ : 1 ≤ γ)
    (h : ∀ z, p.real z ≤ γ * q.real z ∧ q.real z ≤ γ * p.real z) :
    L2Le (fun z => √(p.real z) - √(q.real z)) (√γ - 1) := by
  have one_le := Real.one_le_sqrt.2 hγ
  refine .of_le (sub_nonneg.2 one_le) (fun z => ?_) (q.hasSum_real.mul_left ((√γ - 1) ^ 2)) (mul_one _).le
  have upper := Real.sqrt_le_sqrt (h z).1
  have lower := Real.sqrt_le_sqrt (h z).2
  rw [Real.sqrt_mul (by linarith)] at upper lower
  have nonneg := Real.sqrt_nonneg (q.real z)
  rw [Real.norm_eq_abs, sq_abs, ← Real.sq_sqrt (q.real_nonneg z), Real.sqrt_sq nonneg, ← mul_pow]
  refine sq_le_sq' ?_ (by linarith)
  rcases le_total √(p.real z) √(q.real z) with b | b <;> nlinarith

/-- Proof of A.11, Step 1: `γ^(1/2) ≤ e^(1.1 m θ)` for `γ = ((1 + θ)/(1 - θ))^m`, `m θ ≤ 1/10`, … -/
private theorem sqrt_gamma_le {m : ℕ} (hm : 1 ≤ m) {θ : ℝ} (h0 : 0 ≤ θ) (h : m * θ ≤ 1 / 10) :
    √(((1 + θ) / (1 - θ)) ^ m) ≤ Real.exp (1.1 * m * θ) := by
  have hθ : θ ≤ 1 / 10 := by logs
  have factor : (1 + θ) / (1 - θ) ≤ Real.exp (2.2 * θ) := by
    rw [div_le_iff₀ (by linarith)]
    have := Real.quadratic_le_exp_of_nonneg (x := 2.2 * θ) (by positivity)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right this (by linarith))
    nlinarith [mul_nonneg h0 (mul_nonneg h0 (sub_nonneg.2 hθ))]
  exact (Real.sqrt_le_sqrt (pow_le_pow_left₀ (div_nonneg (by linarith) (by linarith)) factor m)).trans (by logs)

/-- … and `e^(1.1 x) - 1 ≤ 2 x` for `x = m θ ≤ 1/10`. -/
private theorem exp_sub_one_le {x : ℝ} (h0 : 0 ≤ x) (h : x ≤ 1 / 10) : Real.exp (1.1 * x) - 1 ≤ 2 * x := by
  have := abs_le.1 (Real.abs_exp_sub_one_sub_id_le (x := 1.1 * x) (by rw [abs_of_nonneg (by positivity)]; linarith))
  nlinarith

/-- Step 1, the numbers: `γ^(1/2) - 1 ≤ 5 m e^(-π a²)` for `γ = ((1 + θ)/(1 - θ))^m`, `θ = 2.01 e^(-π a²)`. -/
private theorem sqrt_gamma_sub_one_le {m : ℕ} {t : ℝ} (ht : 0 ≤ t) (h : t ≤ 1 / (24 * m)) :
    √(((1 + 2.01 * t) / (1 - 2.01 * t)) ^ m) - 1 ≤ 5 * m * t := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  rw [le_div_iff₀ (by positivity)] at h
  have small : m * (2.01 * t) ≤ 1 / 10 := by linarith
  calc _ ≤ Real.exp (1.1 * m * (2.01 * t)) - 1 := sub_le_sub_right (sqrt_gamma_le hm (by positivity) small) 1
    _ ≤ 2 * (m * (2.01 * t)) := mul_assoc (1.1 : ℝ) _ _ ▸ exp_sub_one_le (by positivity) small
    _ ≤ 5 * m * t := by nlinarith [mul_nonneg m.cast_nonneg ht]

/-- The hypothesis `e^(-π a²) ≤ 1/(24 m)` gives `a ≥ 1`. -/
public theorem one_le_of_exp_le {m : ℕ} (hm : 1 ≤ m) {a : ℝ} (ha : 0 < a)
    (h : Real.exp (-π * a ^ 2) ≤ 1 / (24 * m)) : 1 ≤ a := by
  by_contra! lt
  have large : 1 / 24 < Real.exp (-π) := by logs
  have rank : (1 : ℝ) / (24 * m) ≤ 1 / 24 := by gcongr; exact le_mul_of_one_le_right (by norm_num) (mod_cast hm)
  have mono : Real.exp (-π) ≤ Real.exp (-π * a ^ 2) :=
    Real.exp_le_exp.2 (by nlinarith [Real.pi_pos, pow_le_one₀ ha.le lt.le (n := 2)])
  linarith

/-- Proof of A.11, Step 1. The idealized procedure has `p(z) = ρ_s(e_z) / ∏ᵢ 2^kᵢ ρ_{sᵢ'}(ℤ + cᵢ')`, where
`sᵢ = 2^kᵢ sᵢ'`, `sᵢ' ≥ a`, and `cᵢ'` is a function of `z`; `S` is the Gram matrix divided by `s²`. -/
public theorem klein_ideal {m : ℕ} {S : Matrix (Fin m) (Fin m) ℝ} (hS : S.PosDef) {a : ℝ} (ha : 1 ≤ a)
    (h : Real.exp (-π * a ^ 2) ≤ 1 / (24 * m)) {k : Fin m → ℕ} {s' : Fin m → ℝ} (hs' : ∀ i, a ≤ s' i)
    {c' : (Fin m → ℤ) → Fin m → ℝ} {p : PMF (Fin m → ℤ)}
    (hp : ∀ z, p.real z * ∏ i, 2 ^ k i * intMass (s' i) (-c' z i) = Real.exp (-π * quad S fun i => (z i : ℝ))) :
    L2Le (fun z => √(p.real z) - √((formLaw S 0).real z)) (5 * m * Real.exp (-π * a ^ 2)) := by
  have mass (z i) := intMass_mem ha (hs' i) (-c' z i)
  have small := exp_neg_pi_mul_sq_le ha
  have ht := Real.exp_pos (-π * a ^ 2)
  generalize Real.exp (-π * a ^ 2) = t at *
  set θ := 2.01 * t with hθ
  have hγ : 1 ≤ ((1 + θ) / (1 - θ)) ^ m := one_le_pow₀ ((one_le_div (by linarith)).2 (by linarith))
  have close := klein_ratio (gaussSummable_form hS 0) (p := p) (M := fun z i => 2 ^ k i * intMass (s' i) (-c' z i))
    (ε := θ) (by linarith) (fun i => ⟨2 ^ k i * s' i, by positivity [(one_pos.trans_le ha).trans_le (hs' i)],
      fun z => by constructor <;> beta_reduce <;> rw [mul_left_comm] <;> gcongr <;> simp only [mass]⟩)
    (by simpa using hp)
  have lower := close.mul_pmf_real_le
  have upper := (close.symm (pow_ne_zero _ (nearRatio_ne_zero (by positivity) (by linarith)))).mul_pmf_real_le
  simp only [NNReal.coe_pow, coe_nearRatio (ε := θ) (by positivity) (by linarith), ← inv_div (1 + θ), inv_pow,
    inv_mul_le_iff₀ (one_pos.trans_le hγ)] at lower upper
  exact (l2Le_sqrt_sub hγ fun z => ⟨lower z, upper z⟩).mono (sqrt_gamma_sub_one_le ht.le h)

/-- Proof of A.11, Step 2: by A.2 (b) for `ℤ`, the omitted integers have total probability at most `η²/4`. -/
public theorem klein_omitted {a s c η : ℝ} (ha1 : 1 ≤ a) (hs : a ≤ s) (hs2 : s ≤ 2 * a) (hη : 0 < η)
    (hη' : η ≤ 1 / 64) {n₀ : ℕ} (hn : 2 ≤ n₀) (hn₀ : 4 * a ^ 2 * ⌈Real.logb 2 (8 / η ^ 2)⌉ ≤ ((n₀ : ℝ) - 2) ^ 2) :
    (integerGaussianAt s (-c)).prob {y | ¬ (-(n₀ : ℤ) < y + ⌊c⌋ ∧ y + ⌊c⌋ ≤ n₀)} ≤ η ^ 2 / 4 := by
  have small := exp_neg_pi_mul_sq_le ha1
  have hs0 : 0 < s := by linarith
  set x := Real.log (8 / η ^ 2) with hx
  have hx1 : 1 ≤ x := by logs
  have hN : x ≤ ⌈Real.logb 2 (8 / η ^ 2)⌉ := by logs
  have hn' : (2 : ℝ) ≤ n₀ := by exact_mod_cast hn
  have threshold : s ^ 2 / (2 * π) * (1 + √(2 * x)) ^ 2 ≤ ((n₀ : ℝ) - 1) ^ 2 := by
    have factor := Real.one_add_sqrt_sq_le hx1
    calc _ ≤ 4 * a ^ 2 * x := by logs
      _ ≤ ((n₀ : ℝ) - 2) ^ 2 := le_trans (by gcongr) hn₀
      _ ≤ _ := by nlinarith
  refine (PMF.pr_mono _ fun y hy => ?_).trans ((integerGaussianAt_tail hs0 (zero_le_one.trans hx1) (-c)).trans ?_)
  · refine threshold.trans ?_
    have floor_le := Int.floor_le c
    have lt_floor := Int.lt_floor_add_one c
    rcases (show y + ⌊c⌋ ≤ -n₀ ∨ n₀ ≤ y + ⌊c⌋ by have : ¬ _ := hy; omega) with b | b
    · have b' : (y : ℝ) + ⌊c⌋ ≤ -n₀ := by exact_mod_cast b
      nlinarith
    · have b' : (n₀ : ℝ) ≤ y + ⌊c⌋ := by exact_mod_cast b
      nlinarith
  · have masses : intMass s 0 / intMass s (-c) ≤ 2 := by
      rw [div_le_iff₀ (intMass_pos hs0 _)]
      nlinarith [(intMass_mem ha1 hs 0).2, (intMass_mem ha1 hs (-c)).1]
    calc _ ≤ 2 * Real.exp (-x) := by gcongr
      _ = η ^ 2 / 4 := by rw [hx, Real.exp_neg, Real.exp_log (by positivity)]; field

/-- Proof of A.11, Step 2: the state with weights `w` on a finite window `T`, within a factor `1 ± η` of `K q`, is
within `2η` of the state of `q` if `q` has mass at most `η²/4` outside the window. -/
public theorem klein_window (q : PMF α) (T : Finset α) {w : α → ℝ} {K η : ℝ} (hK : 0 < K) (hη : 0 < η)
    (hη' : η ≤ 1 / 64) (hT : q.prob (T : Set α)ᶜ ≤ η ^ 2 / 4)
    (hw : ∀ y ∈ T, (1 - η) * (K * q.real y) ≤ w y ∧ w y ≤ (1 + η) * (K * q.real y)) :
    ∑ y ∈ T, (√(w y / ∑ u ∈ T, w u) - √(q.real y)) ^ 2 + q.prob (T : Set α)ᶜ ≤ (2 * η) ^ 2 := by
  have hP : ∑ y ∈ T, q.real y = 1 - q.prob (T : Set α)ᶜ := by
    rw [q.pr_compl, q.pr_eq_tsum_subtype, Finset.tsum_subtype', sub_sub_cancel]
  have hδ := q.pr_nonneg (T : Set α)ᶜ
  have sum_ge := Finset.sum_le_sum fun y hy => (hw y hy).1
  have sum_le := Finset.sum_le_sum fun y hy => (hw y hy).2
  rw [← Finset.mul_sum, ← Finset.mul_sum, hP] at sum_ge sum_le
  set W := ∑ u ∈ T, w u
  have le_total : (1 - 1.1 * η) * K ≤ W := by logs
  have total_le : W ≤ (1 + η) * K := by logs
  have total_pos : 0 < W := lt_of_lt_of_le (mul_pos (by linarith) hK) le_total
  have term_le : ∀ y ∈ T, (√(w y / W) - √(q.real y)) ^ 2 ≤ (1.5 * η) ^ 2 * q.real y := fun y hy => by
    have hq := q.real_nonneg y
    have lower : (1 - 1.5 * η) ^ 2 * q.real y ≤ w y / W := by logs [(hw y hy).1, (1 - 1.5 * η) ^ 2 * (1 + η) ≤ 1 - η]
    have upper : w y / W ≤ (1 + 1.5 * η) ^ 2 * q.real y := by
      logs [(hw y hy).2, 1 + η ≤ (1 + 1.5 * η) ^ 2 * (1 - 1.1 * η)]
    replace lower := Real.sqrt_le_sqrt lower
    replace upper := Real.sqrt_le_sqrt upper
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith)] at lower upper
    rw [← Real.sq_sqrt hq, Real.sqrt_sq (Real.sqrt_nonneg _), ← mul_pow]
    exact sq_le_sq' (by linarith) (by linarith)
  have inside := Finset.sum_le_sum term_le
  rw [← Finset.mul_sum, hP] at inside
  nlinarith [sq_nonneg η]

end QL
