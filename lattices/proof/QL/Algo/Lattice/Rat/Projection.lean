/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Algo.Lattice.Rat.Basic
import QL.LinAlg.Gram.Schur
import QL.Lattice.Euclid.Flag.Basic

/-! # The projection along a sublattice of `ℤⁿ`, from any basis; Gram matrices of projected vectors -/

public section

namespace QL.RatLat

open Matrix Submodule Euclid

variable {n k m : ℕ} {G : Matrix (Fin n) (Fin n) ℚ} {W : Submodule ℤ (Fin n → ℤ)} {Y : Matrix (Fin k) (Fin n) ℤ}
  (hG : G.PosDef) (indep : LinearIndependent ℤ Y.row) (spans : span ℤ (Set.range Y.row) = W)
include hG indep spans

theorem projMat_eq_of_basis : projMat G W = 1 - onto G (ratM Y) := by
  obtain ⟨e, f, h⟩ := exists_emb (Fin n → ℤ) hG
  refine ext_of_mulVec_single fun j => h.rat.injective ?_
  rw [h.map_projMat (Submodule.FG.of_finite), sub_mulVec, one_mulVec, map_sub,
    h.map_onto (V := ratM Y) ((linearIndependent_toQ (v := Y.row)).2 indep), ← spans, map_span, ← Set.range_comp,
    Function.comp_def, funext h.eq, ← starProjection_orthogonal_val, ← linearSpan_spannedLattice (K := ℝ)]
  rfl

/-- The Gram matrix of the projections of the rows of `C` along `W` is a Schur complement. -/
theorem gramQ_projQ (C : Matrix (Fin m) (Fin n) ℤ) :
    gramQ G (of fun i => projQ G W (C i)) = schurComplement (rowsGram G (fromRows Y C)) := by
  have basis : (gramQ G (ratM Y)).PosDef := posDef_rowsGram_of_indep hG indep
  have projected : (of fun i => projQ G W (C i)) = ratM C * (1 - onto G (ratM Y))ᵀ :=
    projMat_eq_of_basis hG indep spans ▸ Matrix.ext fun j k => dotProduct_comm (projMat G W k) _
  rw [projected, rowsGram, fromRows_map]
  refine .trans (congrArg _ ?_) (gramQ_sub_eq_schurComplement hG.isSymm basis.isUnit_det (ratM C))
  simp [onto, dualRows, Matrix.mul_sub, Matrix.mul_assoc, hG.isSymm.eq, basis.inv.isSymm.eq]

end QL.RatLat
