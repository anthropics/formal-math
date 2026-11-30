/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDetails.Common.Vectors
public import PaperDefs.Common.Lattices
public import PaperDetails.Common.Tasks
public import Mathlib.Algebra.Ring.IsFormallyReal
public import Mathlib.Data.Rat.Floor
public import Mathlib.Data.Nat.NthRoot.Defs

/-! The linear algebra that the texts of algorithms read: Hermite normal forms, how a subgroup is written, integer
solutions of linear systems. -/

@[expose] public section

namespace QL

open Matrix Module

variable {r ν n : ℕ}

section
variable {ι κ : Type*}

/-- An integer matrix as a rational matrix. -/
abbrev ratM (M : Matrix ι κ ℤ) : Matrix ι κ ℚ := M.map (Int.castRingHom ℚ)

/-- An integer vector as a rational vector. -/
abbrev ratV : (ι → ℤ) →ₗ[ℤ] ι → ℚ := castVec (Int.castRingHom ℚ)

end

/-! ## Hermite normal forms; vectors are rows -/

/-- The subgroup of `ℤ^ν` spanned by the rows of `M`. -/
abbrev rowSpan {ι κ : Type} (M : Matrix ι κ ℤ) : Submodule ℤ (κ → ℤ) := spannedLattice M.row

open Classical in
/-- The HNF basis of a subgroup `P` of rank `r` (paper 1, Section C.1); `0` if the rank is another. -/
noncomputable def hnfBasis (r : ℕ) (P : Submodule ℤ (Fin ν → ℤ)) : Matrix (Fin r) (Fin ν) ℤ :=
  if h : ∃ T : Matrix (Fin r) (Fin ν) ℤ, IsHNF T ∧ rowSpan T = P then h.choose else 0

/-- The Hermite normal form of a matrix of rank `r`. -/
noncomputable def hnf (M : Matrix (Fin r) (Fin ν) ℤ) : Matrix (Fin r) (Fin ν) ℤ :=
  hnfBasis r (rowSpan M)

open Classical in
/-- The matrix `U` with `M = U * hnf M`. -/
noncomputable def hnfTransform (M : Matrix (Fin r) (Fin ν) ℤ) : Matrix (Fin r) (Fin r) ℤ :=
  if h : ∃ U, M = U * hnf M then h.choose else 1

/-! ## Finitely generated subgroups -/

/-- An abelian group with a family `zgen X` for every subgroup `X`, by which `X` is written. -/
class ZGen (M : Type) [AddCommGroup M] where
  /-- the canonical basis -/
  zgen : (X : Submodule ℤ M) → Fin (finrank ℤ X) → M

export ZGen (zgen)

/-- In `ℤ^r` it is the HNF basis. -/
noncomputable instance : ZGen (Fin r → ℤ) := ⟨fun X => hnfBasis _ X⟩

variable {M M' : Type} [AddCommGroup M] [AddCommGroup M']

/-- A finitely generated subgroup is written by its canonical basis. -/
noncomputable instance [ZGen M] [Enc M] : Enc (Submodule ℤ M) :=
  ⟨fun X => enc ((0 : M), List.ofFn (zgen X))⟩

/-- Integers `z` with `∑ z k • g k = b`, if there are such. -/
noncomputable def intSolve (g : Fin n → M) (b : M) : Fin n → ℤ :=
  let K := relations (Fin.cons (-b) g : Fin (n + 1) → M)
  Fin.tail (latticePoint (zgen K) fun l => zgen K l 0)

variable [ZGen M]

/-- An element `x` of `X` with `f x = b`, if there is one. -/
noncomputable def zSolve (X : Submodule ℤ M) (f : M →ₗ[ℤ] M') (b : M') : M :=
  latticePoint (zgen X) (intSolve (fun j => f (zgen X j)) b)

/-- Preimages in `X` of the canonical basis of `f X`. -/
noncomputable def zLift [ZGen M'] (X : Submodule ℤ M) (f : M →ₗ[ℤ] M') (j : Fin (finrank ℤ (X.map f))) : M :=
  zSolve X f (zgen (X.map f) j)

end QL
