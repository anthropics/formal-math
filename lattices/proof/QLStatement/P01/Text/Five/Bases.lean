/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Routines.Lattice
public import QLStatement.P01.Text.Five.Pairs

/-! TRUSTED; no machine here. Paper 1, Sections 33 and 34: Gram data, and the bases that Lemma A.1 computes. -/

public section

namespace QL.Pair

open Matrix

variable {r : ℕ} {ι : Type} [Fintype ι]

/-- `Gram_ω(B)` -/
@[expose] def gramOp (S ω : Matrix ι ι ℚ) (B : Fin r → ι → ℚ) : Matrix (Fin r) (Fin r) ℚ :=
  of fun i j => S.bilin (B i) (ω *ᵥ B j)

/-- The second entry of `Gram_Ω(B)`. -/
@[expose]
def gramSets (S : Matrix ι ι ℚ) (Ω : EndStr ι) (B : Fin r → ι → ℚ) : List (Finset (Matrix (Fin r) (Fin r) ℚ)) :=
  Ω.map (Finset.image (gramOp S · B))

/-- The first step of Lemma A.1, for the basis `e` and the full-rank set `v`: a basis in coordinates. -/
@[expose]
noncomputable def flagFrom (e v : Fin r → ι → ℚ) : Matrix (Fin r) (Fin r) ℤ := flagBasis (of fun k => intSolve e (v k))

/-- The second step, size reduction: the vectors that the matrix `N` makes of the basis with the coordinates `F`. -/
@[expose]
def reducedFrom (e : Fin r → ι → ℚ) (F N : Matrix (Fin r) (Fin r) ℤ) (i : Fin r) : ι → ℚ := latticePoint e ((N * F) i)

/-- The Gram matrix of `(e_i)`, and the matrix that takes a vector to its coordinates with respect to `(e_i)`. -/
@[expose] noncomputable def forms (S : Matrix ι ι ℚ) (e : Fin r → ι → ℚ) :
    Matrix (Fin r) (Fin r) ℚ × Matrix (Fin r) ι ℚ :=
  (gramOn S.bilin e, (gramOn S.bilin e)⁻¹ * (of e * S))

/-- What the circuits hold of the bases. -/
structure Bases (ι : Type) (r : ℕ) : Type where
  /-- `(e_i)` -/
  e : Fin r → ι → ℚ
  /-- `(ẽ'_i)` and `(n_l)` -/
  planes : Planes ι r
  /-- the two matrices `forms` -/
  forms : Matrix (Fin r) (Fin r) ℚ × Matrix (Fin r) ι ℚ

/-- The coordinates of a vector of `L`. -/
@[expose] def Bases.coords (b : Bases ι r) (y : ι → ℚ) (i : Fin r) : ℤ := ((b.forms.2 *ᵥ y) i).num

variable (D : Input ι r) (u : Fin r → ι → ℚ)

/-- The first step, for `(v_i)` and the given basis of `L`, and for `(v'_i)` and the basis `u` of `M^♯` that is dual to
the given basis of `M`. -/
@[expose] noncomputable def Input.flags : Matrix (Fin r) (Fin r) ℤ × Matrix (Fin r) (Fin r) ℤ :=
  (flagFrom D.b D.v, flagFrom u D.v')

/-- The Gram-Schmidt coefficients of the results `F` of the first step. -/
@[expose] noncomputable def Input.coefficients (F : Matrix (Fin r) (Fin r) ℤ × Matrix (Fin r) (Fin r) ℤ) :
    Matrix (Fin r) (Fin r) ℚ × Matrix (Fin r) (Fin r) ℚ :=
  (of (gsMu (rowsGram (gramOn D.S.bilin D.b) F.1)), of (gsMu (rowsGram (gramOn D.S.bilin u) F.2)))

/-- The results `(e_i)` and `(e'_i)` of the second step, from `F` and the matrices `N` of size reduction. -/
@[expose] def Input.bases (F N : Matrix (Fin r) (Fin r) ℤ × Matrix (Fin r) (Fin r) ℤ) :
    (Fin r → ι → ℚ) × (Fin r → ι → ℚ) :=
  (reducedFrom D.b F.1 N.1, reducedFrom u F.2 N.2)

end QL.Pair
