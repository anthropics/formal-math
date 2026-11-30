/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.LinearAlgebra.Span.Defs
public import Mathlib.Algebra.Field.Rat
public import Mathlib.LinearAlgebra.Matrix.Defs
public import PaperDefs.Common.Lattices

/-! Bases of lattices; flags of families; bases chosen from lists of vectors. -/

@[expose] public section

namespace QL

/-- `b` is a basis of the lattice `L`. -/
structure IsBasis {ι E : Type} [AddCommGroup E] (b : ι → E) (L : Submodule ℤ E)
    (K : Type := ℝ) [Ring K] [Module K E] : Prop where
  indep : LinearIndependent K b
  spannedLattice_eq : spannedLattice b = L

/-- The term `ℤ b₁ + … + ℤ b_r` of the flag of a family. -/
def flag {E : Type} [AddCommGroup E] {k : ℕ} (b : Fin k → E) (r : ℕ) : Submodule ℤ E :=
  .span ℤ (b '' {i | (i : ℕ) < r})

open Classical in
/-- The members of the list whose vectors do not lie in the span of the vectors of the preceding ones. -/
noncomputable def keepIndep (K : Type) {V κ : Type} [Field K] [AddCommGroup V] [Module K V] (v : κ → V) (l : List κ) :
    List κ :=
  l.foldl (fun L j => if v j ∈ Submodule.span K (v '' {k | k ∈ L}) then L else L ++ [j]) []

/-- The members of the list that do not lie in the span of the preceding ones. -/
noncomputable abbrev pickBasis {V : Type} [AddCommGroup V] [Module ℚ V] (Δ : List V) : List V := keepIndep ℚ id Δ

end QL
