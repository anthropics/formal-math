/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import QL.Tactic.Small
import Mathlib.Algebra.Order.Chebyshev
import QL.Comb.Sums
import QL.Num.Rat.Denominator
import QL.Num.Field.Inequality

/-! # Norms of combinations of vectors; norms by the coordinates -/

public section

open scoped InnerProductSpace

namespace EuclideanSpace

variable {ι : Type*} [Fintype ι]

theorem inner_eq_dot (x y : EuclideanSpace ℝ ι) : inner ℝ x y = x.ofLp ⬝ᵥ y.ofLp := by
  simp [PiLp.inner_apply, dotProduct, mul_comm]

theorem norm_sq_eq_dot (x : EuclideanSpace ℝ ι) : ‖x‖ ^ 2 = x.ofLp ⬝ᵥ x.ofLp := by
  rw [← inner_eq_dot, real_inner_self_eq_norm_sq]

theorem sum_abs_le (S : Finset ι) (v : EuclideanSpace ℝ ι) :
    ∑ i ∈ S, |v i| ≤ √S.card * ‖v‖ := by
  refine le_of_sq_le_sq ((sq_sum_le_card_mul_sum_sq ..).trans ?_) (by positivity)
  rw [mul_pow, Real.sq_sqrt (by positivity), EuclideanSpace.real_norm_sq_eq]
  simp only [sq_abs]
  gcongr
  exact S.subset_univ

end EuclideanSpace

/-- A vector whose coordinates have norm at most `c` has norm at most `√d c`. -/
theorem PiLp.norm_le_sqrt_card_mul {ι A : Type*} [Fintype ι] [SeminormedAddCommGroup A] {x : PiLp 2 fun _ : ι => A}
    {c : ℝ} (hc : 0 ≤ c) (h : ∀ i, ‖x i‖ ≤ c) : ‖x‖ ≤ √(Fintype.card ι) * c := by
  rw [PiLp.norm_eq_of_L2, ← Real.sqrt_sq hc, ← Real.sqrt_mul (Nat.cast_nonneg _)]
  exact Real.sqrt_le_sqrt (Finset.sum_sq_le_card_mul fun i _ => (abs_norm _).trans_le (h i))

theorem norm_le_norm_zsmul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {a : ℤ} (ha : a ≠ 0) (y : E) :
    ‖y‖ ≤ ‖a • y‖ := by
  rw [← Int.cast_smul_eq_zsmul ℝ, norm_smul]
  exact le_mul_of_one_le_left (norm_nonneg y) (one_le_abs_intCast ha)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The parallelogram law with weights. -/
theorem norm_sq_combo (x y : E) {a b : ℝ} (hab : a + b = 1) :
    ‖a • x + b • y‖ ^ 2 = a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - a * b * ‖x - y‖ ^ 2 := by
  obtain rfl : b = 1 - a := by linarith
  rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul, mul_pow, mul_pow, Real.norm_eq_abs,
    Real.norm_eq_abs, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right]
  ring

/-- The mean of `‖x + ∑ ± w_t‖²` over the signs. -/
theorem sum_norm_add_signs_sq {ι : Type*} [Fintype ι] [DecidableEq ι] (x : E) (w : ι → E) (S : Finset ι) :
    ∑ ς : ι → Bool, ‖x + ∑ t ∈ S, (if ς t then 1 else -1 : ℝ) • w t‖ ^ 2 =
      Fintype.card (ι → Bool) * (‖x‖ ^ 2 + ∑ t ∈ S, ‖w t‖ ^ 2) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert r S hr ih =>
    let flip : Equiv.Perm (ι → Bool) := Function.Involutive.toPerm (fun ς => Function.update ς r !ς r) fun ς => by simp
    have flip_apply (ς) : flip ς = Function.update ς r !ς r := rfl
    set f := fun ς : ι → Bool => ‖x + ∑ t ∈ insert r S, (if ς t then 1 else -1 : ℝ) • w t‖ ^ 2
    have pair (ς) : f (flip ς) + f ς = 2 * (‖x + ∑ t ∈ S, (if ς t then 1 else -1 : ℝ) • w t‖ ^ 2 + ‖w r‖ ^ 2) := by
      have others : ∑ t ∈ S, (if flip ς t then 1 else -1 : ℝ) • w t = ∑ t ∈ S, (if ς t then 1 else -1 : ℝ) • w t :=
        Finset.sum_congr rfl fun t ht => by simp [flip_apply, ne_of_mem_of_not_mem ht hr]
      simp only [f, Finset.sum_insert hr, others, ← parallelogram_law_with_norm ℝ]
      cases h : ς r <;> simp [flip_apply, h, add_left_comm, add_comm, sub_eq_add_neg]
    have pairs := Finset.sum_congr rfl fun ς (_ : ς ∈ Finset.univ) => pair ς
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      Equiv.sum_comp flip f] at pairs
    rw [Finset.sum_insert hr]
    linarith

theorem norm_le_of_inner_self_le {x : E} {c : ℝ} (hc : 0 ≤ c) (h : ⟪x, x⟫_ℝ ≤ c * ‖x‖) : ‖x‖ ≤ c :=
  le_of_mul_self_le_mul hc (real_inner_self_eq_norm_mul_norm x ▸ h)

theorem norm_inv_sq_smul (y : E) : ‖(‖y‖ ^ 2)⁻¹ • y‖ = ‖y‖⁻¹ := by
  rw [norm_smul, norm_inv, norm_pow, norm_norm, sq, inv_mul_eq_div, div_self_mul_self']
