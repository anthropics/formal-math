/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDefs.P01.PartThree
public import PaperDetails.Common.IndexTypes
public import PaperDetails.P01.FlagVectors

/-! # Paper 1, Part 3: the submodule that a list of rows writes (Definition C.2) -/

@[expose] public section

namespace QL.P01

open NumberField Module

variable {N δ : ℕ} {E : Type} [Field E] [NumberField E] (θ : Basis (Fin N) ℚ E) (x : WrittenLattice N δ)

noncomputable instance {ν : Fin δ → ℕ} : Enumeration (SemistandardTableau ν) := inferInstance

/-- The saturated submodule of `U` that the vectors with these coordinates span over `E`. -/
noncomputable def submoduleOfRows (U : HermitianLattice E (Fin δ)) (rows : List (List ℤ)) : U.Saturated :=
  U.saturatedCut (.span E {y | y ∈ rows.map (rowVector θ x)})

/-- Definition C.2: the rows are the HNF basis of this submodule. -/
def IsHNFBasis (U : HermitianLattice E (Fin δ)) (rows : List (List ℤ)) : Prop :=
  AreHNFRows (δ * N) rows ∧ Generate θ x rows (submoduleOfRows θ x U rows)

end QL.P01
