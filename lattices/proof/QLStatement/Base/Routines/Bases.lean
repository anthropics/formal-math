/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Lattice.Problems
public import QLStatement.Base.Routines.Reduce
public import QLStatement.Base.Tasks.Linear
public import PaperDetails.Common.Bases

/-! TRUSTED; no machine here. Beyond `PaperDetails/Common/Bases`: operations on rational vectors and on bases that are
the columns of a matrix. `QL/Algo/Readings` states what they are, in textbook form. -/

public section

namespace QL.Common

open Matrix Module Submodule

variable {d n m q : ℕ}

/-- The coordinates of a lattice vector, as integers. -/
@[expose] noncomputable def icoords (B : RatMatrix d n) (v : RatVector d) : Fin n → ℤ := fun j => (coords B v j).num

/-- The basis that the LLL algorithm (factor `3/4`) returns. -/
@[expose] noncomputable def lllOf (B : RatMatrix d n) : RatMatrix d n := B * (lllRat (colGram B))ᵀ.map (↑)

/-- The lattice vector that the nearest plane algorithm returns for the basis `B` as it is. -/
@[expose] noncomputable def babai (B : RatMatrix d n) (t : RatVector d) : RatVector d :=
  B *ᵥ ratV (nearestPlane (colGram B) (coords B t))

/-- The lattice as a group of rational vectors; `latticeOf` is its image under `toSpace` (`mem_latP_iff_qlat`). -/
@[expose] def qlat (B : RatMatrix d n) : Submodule ℤ (RatVector d) := spannedLattice B.col

/-- The rational span of the columns. -/
@[expose] def qsub (B : RatMatrix d n) : Submodule ℚ (RatVector d) := span ℚ (Set.range B.col)

/-- The HNF basis of a finitely generated group `X` of rank `k`, as columns (zero if the rank is another). -/
@[expose] noncomputable def basisMat (k : ℕ) (X : Submodule ℤ (RatVector d)) : RatMatrix d k :=
  .of fun i j => if h : k = finrank ℤ X then zBasis X (j.cast h) i else 0

/-- The orthogonal projection along the subspace `W`, that is, to `W^⊥`. -/
@[expose] noncomputable def projAlong (W : Submodule ℚ (RatVector d)) : RatMatrix d d := 1 - projOf W

/-- The first `j` columns. -/
@[expose] def headOf (B : RatMatrix d n) (j : ℕ) (h : j ≤ n) : RatMatrix d j := B.submatrix id (Fin.castLE h)

/-- The span of the first `j` columns. -/
@[expose] def headSub (B : RatMatrix d n) (j : ℕ) : Submodule ℚ (RatVector d) := span ℚ (B.col '' {i | i.1 < j})

/-- The matrix `(A₁ | A₂)`. -/
@[expose] def beside {R : Type} {l : ℕ} (A₁ : Matrix (Fin n) (Fin m) R) (A₂ : Matrix (Fin n) (Fin l) R) :
    Matrix (Fin n) (Fin (m + l)) R :=
  .of fun i => Fin.append (A₁ i) (A₂ i)

/-- The basis with the `i`-th vector multiplied by `c`. -/
@[expose] def GMSS99.scaleCol (B : RatMatrix d n) (i : Fin n) (c : ℚ) : RatMatrix d n :=
  .of fun r j => (if j = i then c else 1) * B r j

/-- The basis in Hermite normal form of the lattice of relations among the `a j`. -/
@[expose] noncomputable def relBasis {G : Type} [AddCommGroup G] (a : Fin d → G) : RatMatrix d d :=
  ((hnfBasis d (relations a)).map (↑))ᵀ

/-- The basis of `Λ^⊥(A)` in Hermite normal form. -/
noncomputable abbrev kernelBasis (A : Matrix (Fin n) (Fin m) (ZMod q)) : RatMatrix m m := relBasis A.col

end QL.Common
