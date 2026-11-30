/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.LinAlg.Form.Definite
import QL.LinAlg.Gram.Definite
import QL.LinAlg.Span.Rows

/-! # Hadamard's inequality -/

public section

namespace Matrix

open Finset QL

variable {ι κ F : Type*} [Fintype ι] [DecidableEq ι] [Field F] [LinearOrder F] [IsStrictOrderedRing F] [StarRing F]
  [TrivialStar F]

theorem PosSemidef.det_mem_Icc {G : Matrix ι ι F} (hG : G.PosSemidef) : G.det ∈ Set.Icc 0 (∏ i, G i i) := by
  obtain zero | ne := eq_or_ne G.det 0
  · exact ⟨zero.ge, zero.trans_le (prod_nonneg fun _ _ => hG.diag_nonneg)⟩
  let e := (Fintype.equivFin ι).symm
  have pos := (hG.posDef_of_det_ne_zero ne).submatrix e.injective
  rw [← det_submatrix_equiv_self e, det_eq_prod_gsSq (gsSq_ne_zero pos), ← e.prod_comp]
  exact ⟨prod_nonneg fun i _ => (gsSq_pos pos i).le,
    prod_le_prod₀ (fun i _ => (gsSq_pos pos i).le) fun i _ => gsSq_le_diag pos i⟩

theorem PosSemidef.det_le_prod_diag {G : Matrix ι ι F} (hG : G.PosSemidef) : G.det ≤ ∏ i, G i i := hG.det_mem_Icc.2

section
omit [IsStrictOrderedRing F]
variable [IsOrderedRing F] [StarOrderedRing F]

/-- Hadamard's inequality for the Gram matrix of the rows. -/
theorem det_mul_transpose_mem_Icc [Fintype κ] (B : Matrix ι κ F) : (B * Bᵀ).det ∈ Set.Icc 0 (∏ i, ∑ j, B i j ^ 2) := by
  simpa [mul_apply, sq] using (posSemidef_mul_transpose B).det_mem_Icc

end

/-! ## Integer matrices -/

variable [Fintype κ]

theorem int_det_mul_transpose_mem_Icc (B : Matrix ι κ ℤ) : (B * Bᵀ).det ∈ Set.Icc 0 (∏ i, ∑ j, B i j ^ 2) := by
  have h := (B.map (Int.castRingHom ℚ)).det_mul_transpose_mem_Icc
  rw [← transpose_map, ← Matrix.map_mul, det_map_ringHom] at h
  simp only [map_apply, Set.mem_Icc, eq_intCast] at h
  exact_mod_cast h

/-- The Gram determinant does not drop under a nonsingular change of the rows. -/
theorem int_det_mul_transpose_le_mul {U : Matrix ι ι ℤ} (hU : U.det ≠ 0) (B : Matrix ι κ ℤ) :
    (B * Bᵀ).det ≤ (U * B * (U * B)ᵀ).det :=
  det_mul_mul_transpose U B ▸ le_mul_of_one_le_left B.int_det_mul_transpose_mem_Icc.1
    ((one_le_sq_iff_one_le_abs _).2 (Int.one_le_abs hU))

/-- Independent vectors of a lattice bound the Gram determinant of its generators. -/
theorem int_det_mul_transpose_le_prod {T N : Matrix ι κ ℤ} (indep : LinearIndependent ℤ N.row)
    (le : Submodule.span ℤ (Set.range N.row) ≤ Submodule.span ℤ (Set.range T.row)) :
    (T * Tᵀ).det ≤ ∏ i, ∑ j, N i j ^ 2 := by
  obtain ⟨U, rfl⟩ := span_row_le_iff.1 le
  exact (int_det_mul_transpose_le_mul (det_ne_zero_of_linearIndependent_comb (comb_row U T ▸ indep)) T).trans
    (int_det_mul_transpose_mem_Icc _).2

end Matrix
