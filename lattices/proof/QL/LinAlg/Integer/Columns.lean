/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.LinAlg.Integer.Basis
public import QL.LinAlg.Matrix.Cast
public import PaperDetails.Common.Linear
public import QLStatement.Base.Math.Vectors
import QL.LinAlg.Matrix.Inverse

/-! # The group that the columns of a matrix generate -/

public section

namespace QL

open Matrix Submodule

variable {R m k l : Type} [CommRing R] {A : Matrix m k R} {y : m → R}

theorem spannedLattice_col_mul [Fintype m] (B : Matrix l m R) (A : Matrix m k R) :
    spannedLattice (B * A).col = linearImage B.mulVecLin (spannedLattice A.col) := by
  rw [linearImage_spannedLattice]
  rfl

variable [Fintype k]

theorem latticePoint_col (A : Matrix m k R) (z : k → ℤ) :
    latticePoint A.col z = A *ᵥ castVec (Int.castRingHom R) z := by
  ext i; simp [latticePoint_apply, mulVec, dotProduct, mul_comm]

theorem mem_spannedLattice_col : y ∈ spannedLattice A.col ↔ ∃ z : k → ℤ, A *ᵥ castVec (Int.castRingHom R) z = y :=
  mem_span_iff_latticePoint.trans (by simp only [latticePoint_col])

private theorem transpose_comb_col_cast (N : Matrix k l ℤ) : Nᵀ.comb A.col = (A * N.map (Int.castRingHom R)).col := by
  rw [← Matrix.transpose_comb_col, ← transpose_map, map_intCast_comb]

theorem spannedLattice_col_le_iff {A' : Matrix m l R} :
    spannedLattice A'.col ≤ spannedLattice A.col ↔ ∃ N : Matrix k l ℤ, A' = A * N.map (Int.castRingHom R) := by
  have columns (N : Matrix k l ℤ) : Nᵀ.comb A.col = A'.col ↔ A' = A * N.map (Int.castRingHom R) := by
    rw [transpose_comb_col_cast, eq_comm]
    exact transpose_inj
  rw [spannedLattice, spannedLattice, span_le_span_iff_comb]
  exact ⟨fun ⟨U, h⟩ => ⟨Uᵀ, (columns _).1 h⟩, fun ⟨N, h⟩ => ⟨Nᵀ, (columns N).2 h⟩⟩

/-- A unimodular change of the generators keeps the group. -/
theorem spannedLattice_col_mul_unit [DecidableEq k] (A : Matrix m k R) {U : Matrix k k ℤ} (hU : IsUnit U.det) :
    spannedLattice (A * U.map (Int.castRingHom R)).col = spannedLattice A.col :=
  transpose_comb_col_cast (A := A) U ▸ span_comb_of_isUnit (isUnit_det_transpose U hU) A.col

theorem latCoef_mulVec {n : ℕ} {B : Matrix (Fin n) (Fin n) ℚ} (hB : IsUnit B.det) (z : Fin n → ℤ) :
    latCoef B (B *ᵥ ratV z) = z := by
  funext i
  rw [latCoef, inv_mulVec_cancel B hB]
  exact Rat.num_intCast _

end QL
