/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDefs.Common.Lattices
public import PaperDetails.Common.Saturated
public import QLStatement.Base.Math.Positive
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Transfer

/-! TRUSTED; no machine here. Beyond `Base/Math/Positive`: matrices, forms, traces and functions of operators,
compressions, the trace norm. -/

public noncomputable section

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

namespace QL.Euclid

/-- The matrix of an operator in an orthonormal basis. -/
@[expose] def matOf {ι : Type} [Fintype ι] [DecidableEq ι] (o : OrthonormalBasis ι ℝ V) :
    Operator.Op V ≃⋆ₐ[ℝ] Matrix ι ι ℝ :=
  let e := (Module.End.toContinuousLinearMap V).symm.trans (LinearMap.toMatrixAlgEquiv o.toBasis)
  { e with
    map_star' X := LinearMap.toMatrix_adjoint o o X.toLinearMap
    map_smul' := map_smul e }

/-- An orthonormal basis. -/
abbrev onb : OrthonormalBasis (Fin (Module.finrank ℝ V)) ℝ V := stdOrthonormalBasis ℝ V

end QL.Euclid

namespace QL.Operator

open Euclid

/-- `xᵀ X x` -/
@[expose] def qf (X : Op V) (x : V) : ℝ := form X x x

/-- The inverse. -/
abbrev inv (X : Op V) : Op V := Ring.inverse X

/-- The trace. -/
@[expose] def tr : Op V →L[ℝ] ℝ := (LinearMap.trace ℝ V ∘ₗ ContinuousLinearMap.coeLM ℝ).toContinuousLinearMap

/-- Symmetric operators have a functional calculus: `f(X)` is `cfc f X`. -/
instance : ContinuousFunctionalCalculus ℝ (Op V) IsSelfAdjoint :=
  .transfer (matOf onb).symm (LinearMap.continuous_of_finiteDimensional (.ofClass (matOf onb).symm))
    fun _ => ⟨fun h => h.map _, fun h => by simpa using h.map (matOf onb)⟩

/-- The same calculus, named so that it is found at once. -/
instance : NonUnitalContinuousFunctionalCalculus ℝ (Op V) IsSelfAdjoint := ContinuousFunctionalCalculus.toNonUnital

/-- With this, `X^{1/2}` is `CFC.sqrt X`. -/
instance : StarOrderedRing (Op V) := ContinuousLinearMap.instStarOrderedRingRCLike

/-- `X ↦ Pᵀ X P` -/
@[expose] def conj {V' : Type} [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] [FiniteDimensional ℝ V']
    (P : V' →L[ℝ] V) : Op V →L[ℝ] Op V' :=
  .compL ℝ V' V V' P.adjoint ∘L (ContinuousLinearMap.compL ℝ V' V V).flip P

/-- The compression `X_U = jᵀ X j = Π_U X|_U`, for the inclusion `j` of `U`. -/
abbrev compress (U : Submodule ℝ V) : Op V →L[ℝ] Op U := conj U.subtypeL

/-- `j Z jᵀ`: an operator on `U`, extended by zero on the orthogonal complement. -/
abbrev extend (U : Submodule ℝ V) : Op U →L[ℝ] Op V := conj U.orthogonalProjectionOnto

/-- The trace norm of a self-adjoint map: the sum of the absolute values of its eigenvalues. -/
@[expose] def _root_.QL.traceNorm {T : V →ₗ[ℝ] V} (h : T.IsSymmetric) : ℝ :=
  ∑ i, |h.eigenvalues rfl i|

end QL.Operator
