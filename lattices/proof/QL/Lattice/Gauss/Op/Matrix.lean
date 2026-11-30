/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Lattice.Gauss.Op.Basic
import QL.Gauss.Continuous.Coord
import QL.LinAlg.Euclid.Norm

/-! # Gaussian masses whose width is a positive definite matrix -/

public section

namespace QL

section
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The Gaussian function `ρ_Σ(x) = exp(-π xᵀ Σ⁻¹ x)` (`rhoOp_op`). -/
noncomputable abbrev rhoMat (S : Matrix ι ι ℝ) : EuclideanSpace ℝ ι → ℝ := rhoOp S.op

/-- The Gaussian mass `ρ_Σ(Z)`. -/
@[expose] noncomputable def rhoMatSet (S : Matrix ι ι ℝ) (Z : Set (EuclideanSpace ℝ ι)) : ℝ := ∑' y : Z, rhoMat S y

end

open Euclid Matrix MeasureTheory
open scoped Real InnerProductSpace

variable {ι : Type} [Fintype ι] [DecidableEq ι]

variable {Λ : Submodule ℤ (EuclideanSpace ℝ ι)} {S : Matrix ι ι ℝ}

theorem det_op (S : Matrix ι ι ℝ) : (op S).det = S.det := det_lin S

theorem summable_rhoMat_subset (h : IsDiscreteLattice Λ) (hS : S.PosDef) {Z : Set (EuclideanSpace ℝ ι)} (hZ : Z ⊆ Λ) :
    Summable fun y : Z => rhoMat S y := by
  simpa using! (summable_rhoOp h hS.pos_op 0).comp_injective (Set.inclusion_injective hZ)

theorem rhoMatSet_diff_zero (h : IsDiscreteLattice Λ) (hS : S.PosDef) :
    rhoMatSet S ((Λ : Set _) \ {0}) = rhoMatSet S Λ - 1 :=
  gaussianSum_diff (q := Operator.qf (Operator.inv S.op)) (summable_rhoMat_subset h hS subset_rfl) Λ.zero_mem
    (by simp)

end QL
