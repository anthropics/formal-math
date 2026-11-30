/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.Algo.Lattice.Basis.Poly
import QL.Algo.Lattice.Rat.Chol
public import QLStatement.Base.Routines.Bases
public import QLStatement.Base.Tie.Run.Trace
public import QL.Text.Alg.Value.Always
public import QL.Run.Short.Basic
import QL.LinAlg.Positive.Factor
import QL.Data.Matrix.Det
public import QL.Lattice.Euclid.Image
import QL.Lattice.Euclid.Sub.Primitive
import QL.LinAlg.Euclid.Numbers

/-! # From a lattice of full rank back to a lattice of rank `n` in `ℚ^d` -/

public section

namespace QL.Common

open Matrix
open Euclid (FamilyDistorts)

variable {d n : ℕ} {B : RatMatrix d n}

/-! ## A square matrix `M` whose columns are bi-Lipschitz to those of `B`; the way back is `B M⁻¹` -/

section
variable {M : RatMatrix n n} {a b : ℝ}

theorem HasIndependentColumns.back_mem (hM : HasIndependentColumns M) {v : RatVector n}
    (hv : toSpace v ∈ latticeOf M) :
    toSpace (B *ᵥ M⁻¹ *ᵥ v) ∈ latticeOf B := by
  obtain ⟨z, rfl⟩ := mem_latP.1 hv
  rw [mulVec_mulVec _ M⁻¹, nonsing_inv_mul _ hM.det_ne_zero.isUnit, one_mulVec]
  exact mulVec_mem_latP B z

theorem HasIndependentColumns.back_injective (hM : HasIndependentColumns M) (hB : HasIndependentColumns B) :
    Function.Injective fun v => B *ᵥ M⁻¹ *ᵥ v :=
  (mulVec_injective_iff.2 hB).comp
    (mulVec_injective_of_det_ne_zero (isUnit_nonsing_inv_det _ hM.det_ne_zero.isUnit).ne_zero)

theorem HasIndependentColumns.isFull_back (hM : HasIndependentColumns M) (hB : HasIndependentColumns B)
    {v : Fin n → RatVector n} (hv : AreIndependentLatticeVectors M v) :
    AreIndependentLatticeVectors B fun i => B *ᵥ M⁻¹ *ᵥ v i :=
  ⟨fun i => hM.back_mem (hv.1 i),
    hv.2.map' (B.mulVecLin ∘ₗ M⁻¹.mulVecLin) (LinearMap.ker_eq_bot.2 (hM.back_injective hB))⟩

theorem HasIndependentColumns.norm_back_le (hM : HasIndependentColumns M)
    (h : FamilyDistorts a b (fun j => toSpace (B.col j)) fun j => toSpace (M.col j))
    (v : RatVector n) : ‖toSpace (B *ᵥ M⁻¹ *ᵥ v)‖ ≤ a⁻¹ * ‖toSpace v‖ := by
  have := FamilyDistorts.upper h.symm fun j => (M⁻¹ *ᵥ v) j
  rwa [← pt_mulVec, ← pt_mulVec, mulVec_mulVec _ M, mul_nonsing_inv _ hM.det_ne_zero.isUnit, one_mulVec] at this

end

end QL.Common
