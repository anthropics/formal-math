/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.LinAlg.Positive.Spectral
public import QL.LinAlg.Positive.NormLe
import QL.LinAlg.Positive.Interlacing
public import QL.Analysis.Matrix.OpNorm
import QL.LinAlg.Euclid.Norm
import QL.Num.Field.Inequality

/-! # Norms of a real symmetric matrix by its eigenvalues -/

public section

open Matrix QL
open scoped Norms.L2Operator MatrixOrder

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] {A : Matrix ι ι ℝ}
  {O : Matrix ι κ ℝ} {d : κ → ℝ} {c : ℝ}

namespace QL.Spectral

variable (h : Spectral A O d)
include h

theorem frob_sq : frob A ^ 2 = ∑ i, d i ^ 2 := by rw [h.eq, frob_conj h.left, frob_diagonal_sq]

theorem norm_eq : ‖A‖ = ‖d‖ := by rw [h.eq, l2_opNorm_orth_mul_mul h.left h.left, l2_opNorm_diagonal]

theorem norm_le_iff (hc : 0 ≤ c) : ‖A‖ ≤ c ↔ ∀ i, |d i| ≤ c := by rw [h.norm_eq, pi_norm_le_iff_of_nonneg hc]; rfl

theorem abs_le (i : κ) : |d i| ≤ ‖A‖ := (h.norm_le_iff (norm_nonneg _)).1 le_rfl i

end QL.Spectral

namespace Matrix

/-- The norm relative to the standard form is the operator norm. -/
theorem normLe_one_iff (hc : 0 ≤ c) : NormLe 1 A c ↔ ‖A‖ ≤ c := by
  simp only [NormLe, bilin_apply, quad_one, ← norm₂_eq_sqrt_dot, mul_assoc]
  refine ⟨fun h => (l2_opNorm_le_iff_norm₂ hc).2 fun y => ?_, fun h x y => by grw [abs_dot_mulVec_le, h]⟩
  have := h (A *ᵥ y) y
  rw [← norm₂_sq, abs_sq, sq] at this
  exact le_of_mul_self_le_mul (mul_nonneg hc (norm_nonneg _)) (this.trans_eq (by ring))

theorem IsSymm.norm_le_iff (h : A.IsSymm) (hc : 0 ≤ c) : ‖A‖ ≤ c ↔ -(c • 1) ≤ A ∧ A ≤ c • 1 := by
  rw [← normLe_one_iff hc, normLe_iff .one h, and_comm, neg_le]

theorem PosSemidef.norm_le_iff (h : A.PosSemidef) (hc : 0 ≤ c) : ‖A‖ ≤ c ↔ A ≤ c • 1 :=
  (h.isSymm.norm_le_iff hc).trans (and_iff_right ((neg_nonpos.2 (PosSemidef.one.smul hc).nonneg).trans h.nonneg))

/-- PAPER. P04 Section A.1: `‖S - T‖² ≤ ‖S² - T²‖`. For an eigenvalue `a` of `S - T` with unit vector `z`:
`zᵀ (S² - T²) z = a zᵀ (S + T) z`, `zᵀ (S + T) z ≥ |a|`. -/
theorem norm_sub_sq_le {ι : Type*} [Fintype ι] [DecidableEq ι] {S T : Matrix ι ι ℝ} (hS : S.PosSemidef)
    (hT : T.PosSemidef) : ‖S - T‖ ^ 2 ≤ ‖S * S - T * T‖ := by
  obtain ⟨O, a, s⟩ := (hS.isSymm.sub hT.isSymm).exists_spectral
  rw [← Real.le_sqrt (norm_nonneg _) (norm_nonneg _), s.norm_le_iff (Real.sqrt_nonneg _)]
  refine fun i => Real.abs_le_sqrt ?_
  have diff : quad S (O.col i) - quad T (O.col i) = a i := by simpa using s.quad_col i
  have prod : quad (S * S - T * T) (O.col i) = a i * (quad S (O.col i) + quad T (O.col i)) := by
    have factor : S * S - T * T = S * (S - T) + (S - T)ᵀ * T := by rw [s.isSymm.eq]; noncomm_ring
    rw [factor, map_add, Pi.add_apply, quad_apply, quad_apply, ← mulVec_mulVec, ← mulVec_mulVec,
      dotProduct_mulVec _ (S - T)ᵀ, vecMul_transpose, s.mulVec_col, mulVec_smul, dotProduct_smul,
      smul_dotProduct, mul_add]
    rfl
  have bound := abs_quad_le (S * S - T * T) (O.col i)
  have hS := hS.quad_nonneg (O.col i)
  have hT := hT.quad_nonneg (O.col i)
  rw [col_dotProduct_self s.left, mul_one, prod, abs_mul, abs_of_nonneg (add_nonneg hS hT)] at bound
  refine le_trans ?_ bound
  rw [← sq_abs, sq]
  exact mul_le_mul_of_nonneg_left (abs_le.2 ⟨by linarith, by linarith⟩) (abs_nonneg _)

end Matrix
