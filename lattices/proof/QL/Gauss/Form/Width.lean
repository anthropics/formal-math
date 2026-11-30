/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.Gauss.Form.Hyperplane
import QL.Gauss.Form.Tail
public import QLStatement.Base.Lattice.Form
import QL.Num.Logs.Basic
import QL.LinAlg.Positive.Relative
import QL.Gauss.Form.Ball
import QL.Num.Special.Numbers

/-! # Estimates for discrete Gaussians on `L^∨` (P01 Lemma 19.1)

In a basis the lattice `L` is `ℤ^ι`, and the forms are matrices. -/

namespace QL

open scoped Real Matrix MatrixOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {S b : Matrix ι ι ℝ}

/-- PAPER. P01 Lemma 19.1 (a), first sentence, for `L = ℤ^ι` in a basis; the second is
`SamplingInstance.Valid.mass_le`. -/
public theorem widthNorm_mass (hS : S.PosDef) (hb : b.PosDef)
    (hb1 : ∀ w : ι → ℤ, w ≠ 0 → 1 ≤ quad b fun i => (w i : ℝ)) (h : (S⁻¹ * b).trace ≤ 1 / 8) :
    formMass S 0 - 1 ≤ 1 / 100 := by
  have norm_le : ((1 / 8 : ℝ) • S - b).PosSemidef :=
    Matrix.le_iff.1 ((Matrix.le_trace_smul hS hb.posSemidef).trans
      (smul_le_smul_of_nonneg_right h hS.posSemidef.nonneg))
  have below : √(1 / 8) + √(2 * 6 * (1 / 8)) < 1.58 := by interval
  have above : 1.58 < √(2 * π) := by interval
  have small : 2 * Real.exp (-6) < 1 / 100 := by interval
  exact (formMass_sub_one_le (x := 6) (l := 1) hS hb.posSemidef h (by norm_num) norm_le (by norm_num)
    (by simpa using hb1) (by linarith)).trans small.le

/-- Lemma 19.1 (a), for an integral form `b` and the bound of Definition 9.5. -/
public theorem widthNorm_mass_int (hS : S.PosDef) {b : Matrix ι ι ℤ} (hb : (b.map (↑) : Matrix ι ι ℝ).PosDef) {ε : ℝ}
    (hε : ε = 1 / 4 ∨ ε = 1 / 8) (h : (S⁻¹ * (b.map (↑) : Matrix ι ι ℝ)).trace ≤ 1 / (4 * Real.log (2 / ε))) :
    formMass S 0 - 1 ≤ 1 / 100 := by
  have integral (w : ι → ℤ) (hw : w ≠ 0) : 1 ≤ quad (b.map (↑) : Matrix ι ι ℝ) fun i => (w i : ℝ) := by
    have pos := hb.quad_pos (x := fun i => (w i : ℝ)) fun zero =>
      hw (funext fun i => Int.cast_eq_zero.1 (congrFun zero i))
    have cast := quad_map (Int.castRingHom ℝ) b w
    exact cast.ge.trans' (Int.cast_one_le_of_pos (Int.cast_pos.1 (pos.trans_eq cast)))
  refine widthNorm_mass hS hb integral ?_
  calc _ ≤ 1 / (4 * Real.log (2 / ε)) := h
    _ ≤ 1 / (4 * Real.log 8) := by rcases hε with rfl | rfl <;> logs
    _ ≤ 1 / 8 := by interval

/-- PAPER. P01 Lemma 19.1 (b), for `L = ℤ^ι` in a basis. -/
public theorem widthNorm_tail (hS : S.PosDef) (h : formMass S 0 - 1 ≤ 1 / 100) (c z : ι → ℝ) {x : ℝ} (hx : 1 ≤ x) :
    (dualLaw S c).prob {y | ¬ ((fun i => y i - c i) ⬝ᵥ z) ^ 2 ≤ x * quad S z} ≤ 1.03 * Real.exp (-x) := by
  have hSS := Matrix.nonsing_inv_nonsing_inv S hS.isUnit_det
  by_cases hz : z = 0
  · simp [hz, quad_apply]
    positivity
  have hq := hS.quad_pos hz
  have threshold : (1 + √(2 * x)) ^ 2 / (2 * π) ≤ x := (div_le_iff₀' Real.two_pi_pos).2 (Real.one_add_sqrt_sq_le hx)
  have factor : formMass S⁻¹ 0 / formMass S⁻¹ c ≤ 101 / 99 :=
    (((poissonSum_form hS.inv).nearConst (hSS.symm ▸ h :)).div_le (by norm_num) 0 c).trans_eq (by norm_num)
  refine ((PMF.pr_mono _ fun y hy => ?_).trans
    (formLaw_linear_tail hS.inv hq (by rw [hSS]) (by linarith : 0 ≤ x) c)).trans ?_
  · rw [Set.mem_ofPred_eq, dotProduct_comm]
    exact (mul_le_mul_of_nonneg_right threshold hq.le).trans (not_le.1 hy).le
  · exact mul_le_mul_of_nonneg_right (factor.trans (by norm_num)) (Real.exp_pos _).le

/-- PAPER. P01 Lemma 19.1 (c), for `L = ℤ^ι` in a basis. -/
public theorem widthNorm_vanish (hS : S.PosDef) (hb : b.PosDef)
    (hb1 : ∀ w : ι → ℤ, w ≠ 0 → 1 ≤ quad b fun i => (w i : ℝ)) (h : (S⁻¹ * b).trace ≤ 1 / 16) {e : ι → ℝ}
    (he : e ≠ 0) : (dualLaw S 0).prob {χ | (fun i => (χ i : ℝ)) ⬝ᵥ e = 0} ≤ 3 / 4 := by
  have hA := posDef_stretchForm (w := e) hS.inv one_le_two
  have trace := Matrix.trace_mul_mono (stretchForm_le (w := e) hS.inv one_le_two) hb.posSemidef
  rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, ← Matrix.nonsing_inv_nonsing_inv _ hA.isUnit_det] at trace
  have mass := widthNorm_mass hA.inv hb hb1 (by linarith)
  calc _ ≤ formMass (stretchForm S⁻¹ e 2)⁻¹ 0 / √2 := by
        simpa only [dotProduct_comm e] using! formLaw_hyperplane hS.inv he one_le_two
    _ ≤ 1.01 / √2 := by gcongr; linarith
    _ ≤ 3 / 4 := by interval

end QL
