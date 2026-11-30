/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.LinAlg.Positive.Order
public import QL.LinAlg.Form.Stretch
import QL.LinAlg.Matrix.Inverse

/-! # Forms of rank one beside a definite form; a form that is stretched in one direction -/

public section

namespace QL

open Matrix LinearMap.BilinForm
open scoped MatrixOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A G S : Matrix ι ι ℝ} {w : ι → ℝ} {α θ : ℝ}

theorem det_add_smul_vecMulVec (h : IsUnit A.det) (c : ℝ) (w : ι → ℝ) :
    (A + c • vecMulVec w w).det = A.det * (1 + c * quad A⁻¹ w) := by
  rw [← smul_vecMulVec, vecMulVec_eq Unit, det_add_replicateCol_mul_replicateRow h, det_unique (n := Unit),
    Matrix.mul_assoc, ← replicateCol_mulVec]
  simp [quad_apply, mulVec_smul]

/-- P01, proof of Lemma 17.2 (e): the trace is `x / (1 + c x)`, for `x = G⁻¹(y, y)`. -/
private theorem trace_rank_one_eq (hG : G.PosDef) (y : ι → ℝ) {c : ℝ} (hc : 0 < c) :
    ((G + c • vecMulVec y y)⁻¹ * vecMulVec y y).trace = quad G⁻¹ y / (1 + c * quad G⁻¹ y) := by
  have nonneg := hG.inv.quad_nonneg y
  have sum_pos : (G + c • vecMulVec y y).PosDef := hG.add_posSemidef ((posSemidef_vecMulVec_self y).smul hc.le)
  have eigen : (G + c • vecMulVec y y) *ᵥ G⁻¹ *ᵥ y = (1 + c * quad G⁻¹ y) • y := by
    rw [add_mulVec, mulVec_inv_cancel G hG.isUnit_det, smul_mulVec, vecMulVec_mulVec,
      op_smul_eq_smul, smul_smul, add_smul, one_smul, quad_apply]
  have paired := congrArg (y ⬝ᵥ (G + c • vecMulVec y y)⁻¹ *ᵥ ·) eigen
  simp only [inv_mulVec_cancel _ sum_pos.isUnit_det, mulVec_smul, dotProduct_smul] at paired
  rw [trace_mul_vecMulVec, eq_div_iff (by positivity), mul_comm]
  exact paired.symm

/-- P01 Lemma 17.2 (e), first assertion, at one place: `Tr((G + c y²)⁻¹ y²) ≤ 1/c`. -/
theorem _root_.Matrix.trace_rank_one_le (hG : G.PosDef) (y : ι → ℝ) {c : ℝ} (hc : 0 < c) :
    ((G + c • vecMulVec y y)⁻¹ * vecMulVec y y).trace ≤ 1 / c := by
  have nonneg := hG.inv.quad_nonneg y
  rw [trace_rank_one_eq hG y hc, div_le_div_iff₀ (by positivity) hc]
  linarith

/-- P01 Remark A.3, second sentence: the operator `y ↦ ⟨v, y⟩ v` has norm `‖v‖²` (for the trace see
`trace_mul_vecMulVec`). It belongs to the form `(w ⬝ᵥ y)²` for `w = S v`, and `‖v‖² = S⁻¹(w, w)`. -/
theorem vecMulVec_le_smul_iff (hS : S.PosDef) (hα : 0 ≤ α) : vecMulVec w w ≤ α • S ↔ quad S⁻¹ w ≤ α := by
  simp only [le_iff_quad (posSemidef_vecMulVec_self w).isSymm (hS.isSymm.smul α), quad_vecMulVec, map_smul,
    Pi.smul_apply, smul_eq_mul]
  exact ⟨quad_inv_le_of_forall hS hα, fun h x =>
    (dotProduct_sq_le hS w x).trans (mul_le_mul_of_nonneg_right h (hS.quad_nonneg x))⟩

/-! ## Stretching -/

/-- The form `S` made `θ` times larger in the direction dual to `w`. -/
noncomputable abbrev stretchForm (S : Matrix ι ι ℝ) (w : ι → ℝ) (θ : ℝ) : Matrix ι ι ℝ :=
  S + ((θ - 1) / quad S⁻¹ w) • vecMulVec w w

theorem quad_stretchForm (y : ι → ℝ) :
    quad (stretchForm S w θ) y = quad S y + (θ - 1) / quad S⁻¹ w * (w ⬝ᵥ y) ^ 2 := by
  simp [quad_vecMulVec]

theorem posDef_stretchForm (hS : S.PosDef) (hθ : 1 ≤ θ) : (stretchForm S w θ).PosDef :=
  hS.add_posSemidef (.smul (posSemidef_vecMulVec_self w)
    (div_nonneg (sub_nonneg.2 hθ) (hS.inv.quad_nonneg w)))

theorem det_stretchForm (hS : S.PosDef) (hw : w ≠ 0) : (stretchForm S w θ).det = θ * S.det := by
  have hq := hS.inv.quad_pos hw
  rw [det_add_smul_vecMulVec hS.isUnit_det, div_mul_cancel₀ _ hq.ne', add_sub_cancel, mul_comm]

theorem trace_stretchForm (hS : S.PosDef) (hw : w ≠ 0) :
    (stretchForm S w θ * S⁻¹).trace = Fintype.card ι + (θ - 1) := by
  have hq := hS.inv.quad_pos hw
  rw [trace_mul_comm, mul_add, nonsing_inv_mul S hS.isUnit_det, Matrix.mul_smul,
    trace_add, trace_one, trace_smul, trace_mul_vecMulVec, smul_eq_mul, div_mul_cancel₀ _ hq.ne']

/-- `stretchForm` is the matrix of the stretched form. -/
theorem bilin_stretchForm (hS : S.PosDef) : (stretchForm S w θ).bilin = S.bilin.stretched (S⁻¹ *ᵥ w) (θ - 1) := by
  have dual : dualCoords S.bilin (Pi.single · 1) (S⁻¹ *ᵥ w) = w := by
    ext
    simp [bilin_apply, mulVec_inv_cancel S hS.isUnit_det]
  have gram := gramOn_stretched (S⁻¹ *ᵥ w) (θ - 1) hS.isSymm.bilin_comm (Pi.single · 1)
  rw [gramOn_bilin_single, dual, bilin_self, quad_inv_mulVec_self hS] at gram
  rw [stretchForm, ← gram, bilin_gramOn_single]

theorem stretchForm_le (hS : S.PosDef) (hθ : 1 ≤ θ) : stretchForm S w θ ≤ θ • S :=
  le_of_quad (posDef_stretchForm hS hθ).isSymm (hS.isSymm.smul θ) fun x => by
    have bound := stretched_le (a := S⁻¹ *ᵥ w) hS.isInner (sub_nonneg.2 hθ) x
    rw [← bilin_stretchForm hS, add_sub_cancel, bilin_self, bilin_self] at bound
    exact bound.trans_eq (by simp)

theorem smul_inv_le_inv_stretchForm (hS : S.PosDef) (hθ : 1 ≤ θ) : θ⁻¹ • S⁻¹ ≤ (stretchForm S w θ)⁻¹ :=
  inv_smul_of_ne (zero_lt_one.trans_le hθ).ne' S ▸ inv_anti (posDef_stretchForm hS hθ) (stretchForm_le hS hθ)

/-- Completing the square: `S(y, y) + k (w y - t)² ≥ T(y', y')` for the stretched form `T` and a shift `y'` of `y`; for
`t = 0` there is no shift (P02, proof of Lemma 5.3 (c)). -/
theorem quad_stretchForm_sub_le (hS : S.PosDef) (hw : w ≠ 0) (hθ : 1 ≤ θ) (t : ℝ) (y : ι → ℝ) :
    quad (stretchForm S w θ) (y - ((θ - 1) / quad S⁻¹ w * t / θ) • S⁻¹ *ᵥ w) ≤
      quad S y + (θ - 1) / quad S⁻¹ w * (w ⬝ᵥ y - t) ^ 2 := by
  have hq := hS.inv.quad_pos hw
  have rest : 0 ≤ (θ - 1) / quad S⁻¹ w * t ^ 2 / θ := by have := sub_nonneg.2 hθ; positivity
  rw [quad_stretchForm, quad_sub_smul_inv_mulVec hS, dotProduct_sub, dotProduct_smul, ← quad_apply,
    smul_eq_mul]
  exact (le_add_of_nonneg_right rest).trans_eq (by field)

end QL
