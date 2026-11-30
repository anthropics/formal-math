/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.LinAlg.Form.Definite
import QL.LinAlg.Matrix.Inverse

/-! # The Cauchy-Schwarz inequality for a semidefinite matrix over an ordered field; the dual form -/

public section

namespace QL

open Matrix

variable {ι F : Type*} [Fintype ι] [Field F] [LinearOrder F] [IsStrictOrderedRing F] [StarRing F] [TrivialStar F]
  {H : Matrix ι ι F}

/-- Cauchy-Schwarz for a positive semidefinite form, over `ℚ` and `ℝ`. -/
theorem bilin_sq_le {B : Matrix ι ι F} (hB : B.PosSemidef) (x v : ι → F) :
    B.bilin x v ^ 2 ≤ quad B x * quad B v :=
  B.bilin.apply_sq_le_of_symm hB.quad_nonneg ⟨hB.isSymm.bilin_comm⟩ x v

/-- The entries are bounded by the diagonal. -/
theorem _root_.Matrix.PosSemidef.abs_apply_le (h : H.PosSemidef) {c : F} (hc : ∀ i, H i i ≤ c) (i j : ι) :
    |H i j| ≤ c := by
  classical
  have schwarz : H i j ^ 2 ≤ H i i * H j j := by
    simpa [bilin_apply, quad_apply] using bilin_sq_le h (Pi.single i 1) (Pi.single j 1)
  have nonneg := h.diag_nonneg.trans (hc i)
  exact abs_le_of_sq_le_sq (schwarz.trans (sq c ▸ mul_le_mul (hc i) (hc j) h.diag_nonneg nonneg)) nonneg

variable [DecidableEq ι]

/-! ## The dual form -/

omit [IsStrictOrderedRing F] in
/-- Completing the square. -/
theorem quad_sub_smul_inv_mulVec (hH : H.PosDef) (a : F) (w x : ι → F) :
    quad H (x - a • H⁻¹ *ᵥ w) = quad H x - 2 * a * (w ⬝ᵥ x) + a ^ 2 * quad H⁻¹ w := by
  rw [quad_sub hH.isSymm, map_smul, smul_eq_mul, quad_smul_vec, quad_inv_mulVec_self hH, bilin_apply,
    mulVec_inv_cancel H hH.isUnit_det, dotProduct_comm, mul_assoc]

/-- Completing the square: `2 w·x - xᵀHx ≤ wᵀH⁻¹w` for positive definite `H`. -/
theorem two_mul_dotProduct_sub_le (hH : H.PosDef) (w x : ι → F) :
    2 * (w ⬝ᵥ x) - quad H x ≤ quad H⁻¹ w := by
  linarith [quad_sub_smul_inv_mulVec hH 1 w x ▸ hH.quad_nonneg _]

/-- The Cauchy-Schwarz inequality for positive definite `H`: `(w·x)² ≤ (wᵀH⁻¹w)(xᵀHx)`. -/
theorem dotProduct_sq_le (hH : H.PosDef) (w x : ι → F) :
    (w ⬝ᵥ x) ^ 2 ≤ quad H⁻¹ w * quad H x := by
  have h := bilin_sq_le hH.posSemidef x (H⁻¹ *ᵥ w)
  rwa [quad_inv_mulVec_self hH, bilin_apply, mulVec_inv_cancel H hH.isUnit_det, dotProduct_comm, mul_comm] at h

/-- Cauchy-Schwarz at a coordinate: `xᵢ² ≤ (H⁻¹)ᵢᵢ ‖x‖²`. -/
theorem coord_sq_le (hH : H.PosDef) (x : ι → F) (i : ι) : x i ^ 2 ≤ H⁻¹ i i * quad H x := by
  simpa [quad_apply] using dotProduct_sq_le hH (Pi.single i 1) x

theorem coord_sq_le_mul (hH : H.PosDef) {x : ι → F} {i : ι} {a b : F} (ha : H⁻¹ i i ≤ a) (hb : quad H x ≤ b) :
    x i ^ 2 ≤ a * b :=
  (coord_sq_le hH x i).trans (mul_le_mul ha hb (hH.quad_nonneg x) (hH.inv.diag_pos.le.trans ha))

/-- An integer coordinate is at most a diagonal entry of `H⁻¹` times the value of the form. -/
theorem abs_intCast_le_mul (hH : H.PosDef) {z : ι → ℤ} {i : ι} {a b : F} (ha : H⁻¹ i i ≤ a)
    (hb : quad H (castVec (Int.castRingHom F) z) ≤ b) : |(z i : F)| ≤ a * b :=
  le_trans (b := (z i : F) ^ 2) (mod_cast (Int.le_self_sq |z i|).trans_eq (sq_abs _)) (coord_sq_le_mul hH ha hb)

omit [TrivialStar F] in
/-- A linear form bounded by the norm has dual norm at most `q`. -/
theorem quad_inv_le_of_forall {A : Matrix ι ι F} (hA : A.PosDef) {w : ι → F} {q : F} (hq0 : 0 ≤ q)
    (h : ∀ x, (w ⬝ᵥ x) ^ 2 ≤ q * quad A x) : quad A⁻¹ w ≤ q := by
  have at_inverse := h (A⁻¹ *ᵥ w)
  rw [quad_inv_mulVec_self hA, ← quad_apply, sq] at at_inverse
  by_contra! lt
  exact lt.not_ge (le_of_mul_le_mul_right at_inverse (hq0.trans_lt lt))

/-- The inverse reverses the order: `H ≤ G` gives `wᵀG⁻¹w ≤ wᵀH⁻¹w`. -/
theorem quad_inv_anti {G : Matrix ι ι F} (hG : G.PosDef) (hH : H.PosDef) (h : ∀ x, quad H x ≤ quad G x) (w : ι → F) :
    quad G⁻¹ w ≤ quad H⁻¹ w :=
  quad_inv_le_of_forall hG (hH.inv.quad_nonneg w) fun x =>
    (dotProduct_sq_le hH w x).trans (mul_le_mul_of_nonneg_left (h x) (hH.inv.quad_nonneg w))

end QL
