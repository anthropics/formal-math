/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Tasks.Linear

/-! TRUSTED; no machine here. Hermite normal forms of bases that are the columns of a matrix. Readings in textbook form:
`QL/Algo/Readings`. -/

public section

namespace QL

open Matrix

variable {n : ℕ}

/-- The matrix in the row convention: transposed, with the rows and the columns in the reverse order. -/
@[expose] def rowForm {α : Type} (H : Matrix (Fin n) (Fin n) α) : Matrix (Fin n) (Fin n) α :=
  (H.submatrix Fin.rev Fin.rev)ᵀ

/-- The Hermite normal form of the lattice that the columns of a nonsingular matrix generate: `hnf`, with the
coordinates and the basis vectors in the reverse order (`Consistency.hnfCols_eq_iff`, `Consistency.isHermite_iff`). -/
@[expose] noncomputable def hnfCols (N : Matrix (Fin n) (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℤ :=
  rowForm (hnf (rowForm N))

end QL
