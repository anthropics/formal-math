/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Lattice.Gauss.Mass.Coset
import QL.Gauss.Family.Sum
import QL.Analysis.Calculus.Line

/-! # The first two derivatives of the Poisson summation formula -/

public section

namespace QL

open Euclid Real Submodule
open scoped InnerProductSpace

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {L : Submodule ℤ F}
  {c p q : F} {f : F → ℝ}

/-- The derivative with respect to the shift in the direction `q`, with an affine factor `⟪p, ·⟫ + a`. -/
private theorem hasDerivAt_tsum_gaussianWeight_shift (h : IsDiscreteLattice L) (p q c : F) (a : ℝ) :
    HasDerivAt (fun t : ℝ => ∑' y : L, gaussianWeight 1 (y + (c + t • q)) * (⟪p, y + (c + t • q)⟫_ℝ + a))
      (∑' y : L, gaussianWeight 1 (y + c) * ⟪p, q⟫_ℝ -
        2 * π * ∑' y : L, gaussianWeight 1 (y + c) * (⟪q, y + c⟫_ℝ * (⟪p, y + c⟫_ℝ + a))) 0 := by
  have line (y : F) : HasDerivAt (fun t : ℝ => y + (c + t • q)) q 0 := (hasDerivAt_line c q 0).const_add y
  have factor : IsQuadratic 1 (fun (t : ℝ) (y : F) => ⟪p, y + (c + t • q)⟫_ℝ + a) 0 := by
    simpa using (IsQuadratic.inner (A := fun _ => 0) (c := fun _ => p) (B := fun _ => .id ℝ F)
      (d := fun t : ℝ => c + t • q) contDiffAt_const contDiffAt_const contDiffAt_const (by fun_prop)).add
        (.const contDiffAt_const)
  have termwise := (GaussFamily.normSq (A := fun _ => .id ℝ F) (c := fun t : ℝ => c + t • q) contDiffAt_const
    (by fun_prop) Function.injective_id).hasDerivAt_tsum_mul h.gaussPoints (fun y => (line y).norm_sq) (.const (1 : ℝ))
      factor fun y => (((hasDerivAt_const _ p).inner ℝ (line y)).add_const a)
  simpa [gaussianWeight_one, mul_assoc, mul_left_comm _ (2 : ℝ), tsum_mul_left, real_inner_comm q] using termwise

/-- The derivative of a trigonometric series with Gaussian coefficients. -/
private theorem hasDerivAt_trig (h : IsDiscreteLattice L) (hf : Mild f) (q c : F) (θ : ℝ) :
    HasDerivAt (fun t : ℝ => ∑' w : L, gaussianWeight 1 (w : F) * cos (2 * π * ⟪(w : F), c + t • q⟫_ℝ + θ) * f w)
      (-(2 * π) * ∑' w : L, gaussianWeight 1 (w : F) * (⟪q, w⟫_ℝ * f w * sin (2 * π * ⟪(w : F), c⟫_ℝ + θ))) 0 := by
  have line := hasDerivAt_line c q (0 : ℝ)
  have termwise := (GaussFamily.normSq (A := fun _ : ℝ => .id ℝ F) (c := fun _ => 0) contDiffAt_const contDiffAt_const
    Function.injective_id).hasDerivAt_tsum_cos h.gaussPoints (fun _ => hasDerivAt_const ..) hf
      (.phase (c := fun t : ℝ => c + t • q) (by fun_prop)) θ
      fun w => ((hasDerivAt_const _ w).inner ℝ line).const_mul (2 * π)
  simp only [ContinuousLinearMap.id_apply, add_zero, smul_eq_mul, ← gaussianWeight_one] at termwise
  rw [← tsum_mul_left]
  refine termwise.congr_deriv (tsum_congr fun w => ?_)
  simp [real_inner_comm q]
  ring

/-- The first derivative of the Poisson summation formula (P02, proof of Lemma 5.3, the first identity). -/
theorem tsum_gaussianWeight_mul_inner (h : IsDiscreteLattice L) (hc : c ∈ linearSpan L) (hp : p ∈ linearSpan L) :
    ∑' y : L, gaussianWeight 1 (y + c) * ⟪p, y + c⟫_ℝ =
    (covolume L)⁻¹ * ∑' w : dual L, gaussianWeight 1 (w : F) * (⟪p, w⟫_ℝ * sin (2 * π * ⟪(w : F), c⟫_ℝ)) := by
  have right := (hasDerivAt_trig h.isLat_dual (.const 1) p c 0).const_mul (covolume L)⁻¹
  have same := (hasDerivAt_tsum_gaussianWeight_shift h 0 p c 1).unique
    (right.congr_of_eventuallyEq (.of_forall fun t => by
    simpa [rhoCoset] using rhoCoset_eq_cos h one_pos (add_mem hc (smul_mem _ t hp))))
  simp only [inner_zero_left, mul_zero, tsum_zero, zero_add, mul_one, add_zero] at same
  exact mul_left_cancel₀ two_pi_pos.ne' (by linarith)

/-- The second derivative of the Poisson summation formula (P02, proof of Lemma 5.3, the second identity). -/
theorem tsum_gaussianWeight_mul_inner_mul_inner (h : IsDiscreteLattice L) (hc : c ∈ linearSpan L)
    (hp : p ∈ linearSpan L) (hq : q ∈ linearSpan L) :
    ∑' y : L, gaussianWeight 1 (y + c) * (⟪p, y + c⟫_ℝ * ⟪q, y + c⟫_ℝ - ⟪p, q⟫_ℝ / (2 * π)) =
      -(covolume L)⁻¹ * ∑' w : dual L,
        gaussianWeight 1 (w : F) * (⟪p, w⟫_ℝ * ⟪q, w⟫_ℝ * cos (2 * π * ⟪(w : F), c⟫_ℝ)) := by
  have right :=
    (hasDerivAt_trig (f := fun x => ⟪p, x⟫_ℝ) h.isLat_dual (by fun_prop) q c (-(π / 2))).const_mul (covolume L)⁻¹
  have same := (hasDerivAt_tsum_gaussianWeight_shift h p q c 0).unique
    (right.congr_of_eventuallyEq (.of_forall fun t => by
    simpa [← sub_eq_add_neg, cos_sub_pi_div_two, mul_assoc, mul_comm (sin _)] using
      tsum_gaussianWeight_mul_inner h (add_mem hc (smul_mem _ t hq)) hp))
  simp only [add_zero, ← sub_eq_add_neg, sin_sub_pi_div_two, mul_neg, tsum_neg, mul_comm ⟪q, _⟫_ℝ] at same
  simp only [mul_sub, ← mul_div_assoc]
  rw [((by fun_prop : Mild fun x => ⟪p, x⟫_ℝ * ⟪q, x⟫_ℝ).summable_coset_mul h one_pos c).tsum_sub
    (((summable_rho h one_pos c).mul_right _).div_const _), tsum_div_const, sub_eq_iff_eq_add, ← sub_eq_iff_eq_add',
    eq_div_iff two_pi_pos.ne']
  linarith

end QL
