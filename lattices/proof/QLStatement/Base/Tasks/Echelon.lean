/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.LinearAlgebra.Matrix.Echelon.Basic
public import QLStatement.Base.Math.Perp

/-! TRUSTED; no machine here. Reduced row echelon forms; the data determine them. Readings in textbook form:
`QL/Algo/Readings`. -/

public section

namespace QL

open Matrix Submodule

variable {K : Type*} [Field K] {D m : ℕ}

/-- The matrix in reduced row echelon form with the row space of `A` (`isReducedRowEchelon_echelonForm`,
`span_echelonForm`). -/
@[expose] noncomputable def echelonForm (A : Matrix (Fin m) (Fin D) K) : Matrix (Fin m) (Fin D) K :=
  Classical.epsilon fun R => R.IsReducedRowEchelon ∧ span K (Set.range R) = span K (Set.range A)

/-- The members of `B` are the rows of a matrix in reduced row echelon form, and none is zero. -/
structure IsReducedList {ι : Type*} [LinearOrder ι] (B : List (ι → K)) : Prop where
  echelon : (of B.get).IsReducedRowEchelon
  zero_notMem : 0 ∉ B

/-- The basis in reduced row echelon form of the space of the vectors orthogonal to all members of `o`
(`isReducedList_perpBasis`, `span_perpBasis`). -/
@[expose] noncomputable def perpBasis (D : ℕ) (o : List (Fin D → K)) : List (Fin D → K) :=
  Classical.epsilon fun B => IsReducedList B ∧ span K {b | b ∈ B} = (span K {u | u ∈ o}).perp

end QL
