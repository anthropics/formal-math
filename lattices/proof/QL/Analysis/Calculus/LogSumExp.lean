/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.Order

/-! # A smooth maximum -/

public section

namespace QL

open Real

variable {ι : Type} [Fintype ι] {f d : ι → ℝ} {M : ℝ}

/-- The smooth maximum `log ∑ exp (f i)`. -/
@[expose] noncomputable def logSumExp (f : ι → ℝ) : ℝ := log (∑ i, exp (f i))

/-- The gradient of `logSumExp`, a probability vector. -/
@[expose] noncomputable def softmax (f : ι → ℝ) (i : ι) : ℝ := exp (f i) / ∑ j, exp (f j)

/-- The mean for the probability vector `softmax f`. -/
@[expose] noncomputable def softMean (f : ι → ℝ) : (ι → ℝ) →ₗ[ℝ] ℝ := dotProductBilin ℝ ℝ (softmax f)

theorem softMean_apply (f d : ι → ℝ) : softMean f d = ∑ i, softmax f i * d i := rfl

theorem le_logSumExp (f : ι → ℝ) (i : ι) : f i ≤ logSumExp f := by
  have term_le : exp (f i) ≤ ∑ j, exp (f j) := Finset.single_le_sum (fun j _ => (exp_pos (f j)).le) (Finset.mem_univ i)
  simpa only [log_exp, logSumExp] using log_le_log (exp_pos _) term_le

theorem softmax_nonneg (f : ι → ℝ) (i : ι) : 0 ≤ softmax f i := by
  unfold softmax
  positivity

theorem softMean_nonneg (h : ∀ i, 0 ≤ d i) : 0 ≤ softMean f d :=
  Finset.sum_nonneg fun i _ => mul_nonneg (softmax_nonneg f i) (h i)

variable [Nonempty ι]

theorem sum_exp_pos (f : ι → ℝ) : 0 < ∑ i, exp (f i) :=
  Finset.sum_pos (fun _ _ => exp_pos _) Finset.univ_nonempty

theorem sum_softmax (f : ι → ℝ) : ∑ i, softmax f i = 1 := by
  simp only [softmax, ← Finset.sum_div, div_self (sum_exp_pos f).ne']

theorem softmax_le_one (f : ι → ℝ) (i : ι) : softmax f i ≤ 1 :=
  (Finset.single_le_sum (fun j _ => softmax_nonneg f j) (Finset.mem_univ i)).trans_eq (sum_softmax f)

theorem softMean_const (f : ι → ℝ) (c : ℝ) : softMean f (fun _ => c) = c := by
  rw [softMean_apply, ← Finset.sum_mul, sum_softmax, one_mul]

theorem abs_softMean_le (h : ∀ i, |d i| ≤ M) : |softMean f d| ≤ M :=
  calc |softMean f d| ≤ ∑ i, |softmax f i * d i| := Finset.abs_sum_le_sum_abs ..
    _ = ∑ i, softmax f i * |d i| := by simp only [abs_mul, abs_of_nonneg (softmax_nonneg f _)]
    _ ≤ ∑ i, softmax f i * M := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (softmax_nonneg f i)
    _ = M := softMean_const f M

theorem logSumExp_le (h : ∀ i, f i ≤ M) : logSumExp f ≤ M + log (Fintype.card ι) := by
  rw [logSumExp, log_le_iff_le_exp (sum_exp_pos f), exp_add, exp_log (Nat.cast_pos.2 Fintype.card_pos), mul_comm]
  simpa using! Finset.sum_le_card_nsmul Finset.univ _ _ fun i _ => exp_le_exp.2 (h i)

/-- The smooth maximum of numbers near `β * a i` is near `β * max a`. -/
theorem abs_logSumExp_sub_le {a : ι → ℝ} {β : ℝ} (hβ : 0 ≤ β) (h : ∀ i, |f i - β * a i| ≤ M) :
    |logSumExp f - β * ⨆ i, a i| ≤ M + log (Fintype.card ι) := by
  obtain ⟨i, hi⟩ := exists_eq_ciSup_of_finite (f := a)
  have lower : β * (⨆ i, a i) - M ≤ logSumExp f := by
    rw [← hi]
    linarith [(abs_le.1 (h i)).1, le_logSumExp f i]
  have term_le (j : ι) : f j ≤ β * (⨆ i, a i) + M := by
    have le_max : β * a j ≤ β * ⨆ i, a i := mul_le_mul_of_nonneg_left (le_ciSup (Finite.bddAbove_range a) j) hβ
    linarith [(abs_le.1 (h j)).2]
  rw [abs_le]
  constructor
  · linarith [log_natCast_nonneg (Fintype.card ι)]
  · linarith [logSumExp_le term_le]

theorem abs_logSumExp_le (h : ∀ i, |f i| ≤ M) : |logSumExp f| ≤ M + log (Fintype.card ι) := by
  simpa using abs_logSumExp_sub_le (f := f) (a := 0) le_rfl (by simpa using h)

variable {X : Type} [TopologicalSpace X] {F D : X → ι → ℝ}

@[fun_prop] theorem continuous_logSumExp (h : Continuous F) : Continuous fun x => logSumExp (F x) :=
  .log (by fun_prop) fun x => (sum_exp_pos _).ne'

@[fun_prop] theorem continuous_softmax (h : Continuous F) (i : ι) : Continuous fun x => softmax (F x) i :=
  .div (by fun_prop) (by fun_prop) fun x => (sum_exp_pos _).ne'

@[fun_prop] theorem continuous_softMean (hF : Continuous F) (hD : Continuous D) :
    Continuous fun x => softMean (F x) (D x) := by
  simp only [softMean_apply]
  fun_prop

variable {γ : ℝ → ι → ℝ} {s : ℝ}

theorem hasDerivAt_logSumExp (h : ∀ i, HasDerivAt (γ · i) (d i) s) :
    HasDerivAt (fun s => logSumExp (γ s)) (softMean (γ s) d) s := by
  refine ((HasDerivAt.fun_sum fun i _ => (h i).exp).log (sum_exp_pos _).ne').congr_deriv ?_
  simp only [softMean_apply, softmax, Finset.sum_div, div_mul_eq_mul_div]

theorem hasDerivAt_softmax (h : ∀ i, HasDerivAt (γ · i) (d i) s) (i : ι) :
    HasDerivAt (fun s => softmax (γ s) i) (softmax (γ s) i * (d i - softMean (γ s) d)) s := by
  have softmax_eq (f : ι → ℝ) : softmax f i = exp (f i - logSumExp f) := by
    rw [exp_sub, logSumExp, exp_log (sum_exp_pos f), softmax]
  simpa only [softmax_eq] using ((h i).fun_sub (hasDerivAt_logSumExp h)).exp

end QL
