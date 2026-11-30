/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Analysis.Operator.Order
import QL.Analysis.Operator.Dictionary
import QL.LinAlg.Positive.Relative
public import QL.Algebra.Ring.Inverse
public import PaperDetails.Common.Gram

/-! # Positive definite operators; inverses -/

public section

namespace QL.Operator

open Module Set Filter Topology InnerProductSpace Euclid
open scoped ContDiff

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {A B X Y : Op V} {x : V} {c : ℝ}

theorem IsPositiveDefinite.symm (h : IsPositiveDefinite X) : X.IsSymmetric := isSymm_form.1 ⟨h.1⟩

theorem IsPositiveDefinite.qf_pos (h : IsPositiveDefinite X) (hx : x ≠ 0) : 0 < qf X x := h.2 x hx

theorem IsPositiveDefinite.of_qf (symm : X.IsSymmetric) (pos : ∀ x, x ≠ 0 → 0 < qf X x) : IsPositiveDefinite X :=
  ⟨(isSymm_form.2 symm).eq, pos⟩

theorem IsPositiveDefinite.qf_nonneg (h : IsPositiveDefinite X) (x : V) : 0 ≤ qf X x := IsInner.nonneg h x

theorem IsPositiveDefinite.nonneg (h : IsPositiveDefinite X) : 0 ≤ X := nonneg_of_qf h.symm h.qf_nonneg

theorem pos_one : IsPositiveDefinite (1 : Op V) := .of_qf .id fun x hx => by rw [qf_one]; positivity

theorem IsPositiveDefinite.smul (h : IsPositiveDefinite X) (hc : 0 < c) : IsPositiveDefinite (c • X) :=
  .of_qf (smul_symm h.symm c) fun x hx => by simpa using mul_pos hc (h.qf_pos hx)

theorem pos_smul_one (hc : 0 < c) : IsPositiveDefinite (c • (1 : Op V)) := pos_one.smul hc

theorem pos_sq_smul_one (hc : c ≠ 0) : IsPositiveDefinite (c ^ 2 • (1 : Op V)) := pos_smul_one (by positivity)

theorem IsPositiveDefinite.of_le (h : IsPositiveDefinite X) (hle : X ≤ Y) : IsPositiveDefinite Y :=
  .of_qf (symm_of_le h.symm hle) fun x hx => (h.qf_pos hx).trans_le (qf_mono hle x)

theorem IsPositiveDefinite.add (h : IsPositiveDefinite X) (hY : 0 ≤ Y) : IsPositiveDefinite (X + Y) :=
  h.of_le (le_add_of_nonneg_right hY)

variable [FiniteDimensional ℝ V]

theorem IsPositiveDefinite.exists_smul_one_le (h : IsPositiveDefinite X) : ∃ δ : ℝ, 0 < δ ∧ δ • (1 : Op V) ≤ X := by
  obtain ⟨δ, hδ, le⟩ := Matrix.exists_smul_le ((posDef_matOf onb).2 h) .one
  exact ⟨δ, hδ, (matOf_le_iff onb).1 (by simpa using! le)⟩

protected theorem IsPositiveDefinite.conj {V' : Type} [NormedAddCommGroup V'] [InnerProductSpace ℝ V']
    [FiniteDimensional ℝ V'] (h : IsPositiveDefinite X) {P : V' →L[ℝ] V} (inj : Function.Injective P) :
    IsPositiveDefinite (conj P X) :=
  .of_qf (conj_symm P h.symm) fun _ hx => qf_conj P X _ ▸ h.qf_pos ((map_ne_zero_iff _ inj).2 hx)

/-! ## Inverses -/

instance : IsDedekindFiniteMonoid (Op V) := .of_injective (matOf onb) (matOf onb).injective

theorem IsPositiveDefinite.isUnit (h : IsPositiveDefinite X) : IsUnit X :=
  (MulEquiv.isUnit_map (matOf (V := V) onb)).1 ((posDef_matOf onb).2 h).isUnit

theorem pos_of_isUnit (h : 0 ≤ X) (unit : IsUnit X) : IsPositiveDefinite X :=
  .of_qf (symm_of_nonneg h) fun x hx => (qf_nonneg h x).lt_of_ne' fun zero => hx
    ((map_eq_zero_iff _ (ContinuousLinearMap.isUnit_iff_bijective.1 unit).1).1 (apply_eq_zero_of_qf h zero))

theorem IsPositiveDefinite.mul_inv (h : IsPositiveDefinite X) : X * inv X = 1 := Ring.mul_inverse_cancel _ h.isUnit

theorem IsPositiveDefinite.inv_mul (h : IsPositiveDefinite X) : inv X * X = 1 := Ring.inverse_mul_cancel _ h.isUnit

theorem IsPositiveDefinite.apply_inv (h : IsPositiveDefinite X) (x : V) : X (inv X x) = x := congr($h.mul_inv x)

theorem IsPositiveDefinite.inv_apply (h : IsPositiveDefinite X) (x : V) : inv X (X x) = x := congr($h.inv_mul x)

theorem IsPositiveDefinite.inv_inv (h : IsPositiveDefinite X) : inv (inv X) = X := Ring.inverse_inverse h.isUnit

theorem IsPositiveDefinite.qf_inv_apply (h : IsPositiveDefinite X) (x : V) : qf X (inv X x) = qf (inv X) x := by
  rw [qf_eq, qf_eq, h.apply_inv, real_inner_comm]

protected theorem IsPositiveDefinite.inv (h : IsPositiveDefinite X) : IsPositiveDefinite (inv X) :=
  (posDef_matOf onb).1 (matOf_inv onb X ▸ ((posDef_matOf onb).2 h).inv)

theorem inv_smul (h : IsUnit X) (hc : c ≠ 0) : inv (c • X) = c⁻¹ • inv X :=
  Ring.inverse_eq_of_mul_eq_one (by rw [smul_mul_smul_comm, mul_inv_cancel₀ hc, Ring.mul_inverse_cancel _ h, one_smul])

theorem inv_smul_one (hc : c ≠ 0) : inv (c • (1 : Op V)) = c⁻¹ • (1 : Op V) := by
  rw [inv_smul isUnit_one hc, inv, Ring.inverse_one]

/-- `2⟨x, y⟩ ≤ xᵀX⁻¹x + yᵀXy` -/
theorem IsPositiveDefinite.two_inner_le (h : IsPositiveDefinite X) (x y : V) :
    2 * ⟪x, y⟫_ℝ ≤ qf (inv X) x + qf X y := by
  let b := finBasis ℝ V
  have := two_mul_dotProduct_sub_le ((posDef_gramOp b).2 h) (dualCoords (innerₗ V) b x) (b.repr y)
  rw [quad_gramOp, quad_apply, ← inner_inverse, dotProduct_comm, ← inner_eq_dot_dualCoords,
    real_inner_comm] at this
  exact sub_le_iff_le_add.1 this

theorem IsPositiveDefinite.inv_anti (h : IsPositiveDefinite X) (hle : X ≤ Y) : inv Y ≤ inv X := by
  simpa only [← matOf_inv, matOf_le_iff] using Matrix.inv_anti ((posDef_matOf onb).2 h) ((matOf_le_iff onb).2 hle)

theorem smul_one_le_inv (hX : IsPositiveDefinite X) (hc : 0 < c) (h : X ≤ c • (1 : Op V)) : c⁻¹ • (1 : Op V) ≤ inv X :=
  inv_smul_one (V := V) hc.ne' ▸ hX.inv_anti h

theorem IsPositiveDefinite.contDiffAt_inv (h : IsPositiveDefinite X) : ContDiffAt ℝ ∞ (inv : Op V → Op V) X :=
  contDiffAt_ringInverse ℝ h.isUnit.unit

end QL.Operator
