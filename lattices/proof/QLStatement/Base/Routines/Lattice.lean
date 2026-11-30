/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Lattice.Basic
public import QLStatement.Base.Routines.Reduce
public import QLStatement.Base.Tasks.Linear
public import PaperDetails.Common.RatLattice

/-! TRUSTED; no machine here. Rational lattices as the texts of algorithms hold them: subgroups of `ℤ^ι` or `ℚ^ι` with a
form. The operations are computed by Hermite normal forms. Readings in textbook form: `QL/Algo/Readings`. The marks
`[0, 1, ·]` count the two steps in the proof of Lemma A.1 of paper 1. -/

public section

namespace QL

open Matrix Module Submodule

/-- P01 Lemma A.1, proof: the basis is computed by Hermite normal forms; then size reduction. -/
@[expose]
noncomputable def basisOfFullRankText {S : Interface} {n : ℕ} (G : Matrix (Fin n) (Fin n) ℚ)
    (V : Matrix (Fin n) (Fin n) ℤ) :
    Alg S (Matrix (Fin n) (Fin n) ℤ) := do
  let E ← .step [0, 1, 1] (flagBasis V)
  let N ← sizeRedText (rowsGram G E)
  .step [0, 1, 2] (N * E)

/-! ## Subgroups with a form `G`; families of vectors are the rows of matrices -/

namespace RatLat

variable {ι κ M : Type} [Fintype ι] [AddCommGroup M] {k : ℕ}

/-- A group of rational vectors. -/
class QVecs (M : Type) [AddCommGroup M] (ι : outParam Type) where
  toQ : M →ₗ[ℤ] ι → ℚ
  toQ_injective : Function.Injective toQ

export QVecs (toQ toQ_injective)

instance : QVecs (ι → ℚ) ι := ⟨.id, fun _ _ => id⟩

noncomputable instance : QVecs (Fin k → ℤ) (Fin k) :=
  ⟨ratV, fun _ _ h => funext fun j => Int.cast_injective (congrFun h j)⟩

section
variable (G : Matrix ι ι ℚ) (V : Matrix κ ι ℚ) [Fintype κ] [DecidableEq κ]

/-- The dual basis. -/
@[expose] noncomputable def dualRows : Matrix κ ι ℚ := (gramQ G V)⁻¹ * V

/-- The orthogonal projection onto the span of the rows; `dualRows G V * G` gives the coordinates
(`Consistency.onto_spec`). -/
@[expose] noncomputable def onto : Matrix ι ι ℚ := Vᵀ * (dualRows G V * G)

end

/-- The unimodular matrix `U` in the proof of [Mic08, Lemma 1]: the right factor that brings `C` into Smith normal form,
with the columns that belong to the zero entries first (`Consistency.kerFirst_spec`). -/
@[expose] noncomputable def kerFirst {h n : ℕ} [(smithTask h n).Method] (C : Matrix (Fin h) (Fin n) ℚ) :
    Matrix (Fin n) (Fin n) ℤ :=
  let V := ((smithTask h n).run C.num).2.2
  (V.det • V.adjugate).submatrix id Fin.revPerm

variable [QVecs M ι]

variable [ZGen M] (G : Matrix ι ι ℚ) (W N : Submodule ℤ M)

/-- The canonical basis, as rows. -/
@[expose] def rows : Matrix (Fin (finrank ℤ N)) ι ℚ := of fun i => toQ (zgen N i)

/-- The Gram matrix of the canonical basis. -/
@[expose] noncomputable def gramOf : Matrix (Fin (finrank ℤ N)) (Fin (finrank ℤ N)) ℚ := gramQ G (rows N)

/-- `N^*`, by the dual basis (`Consistency.mem_dualQ_iff`). -/
@[expose] noncomputable def dualQ : Submodule ℤ (ι → ℚ) := span ℤ (Set.range (dualRows G (rows N)).row)

variable [DecidableEq ι]

/-- The matrix of the projection along `W`. -/
@[expose] noncomputable def projMat : Matrix ι ι ℚ := 1 - onto G (rows W)

/-- The projection along `W`. -/
@[expose] noncomputable def projQ : M →ₗ[ℤ] ι → ℚ := (projMat G W).mulVecLin.restrictScalars ℤ ∘ₗ toQ

end RatLat

end QL
