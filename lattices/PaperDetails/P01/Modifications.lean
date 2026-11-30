/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDetails.Common.Metrics
public import PaperDetails.Common.ResidueSpaces

/-! # Paper 1, Part 3: elementary modifications of a lattice (Definition 24.2, Theorem 24.5) -/

@[expose] public section

namespace QL.P01

open NumberField

variable {E 𝕜 ι : Type} [Field E] [NumberField E] [RCLike 𝕜] (U : HermitianLattice E ι 𝕜) (p : Ideal (𝓞 E))

/-- The lattice `U_S`: the preimage in `U` of a subspace `S` of `U/𝔭U`, with the metric of `U`. -/
def modification (S : Submodule (𝓞 E ⧸ p) (Residue p U.carrierModule)) : HermitianLattice E ι 𝕜 :=
  U.sublattice (Residue.preimage p U.carrierModule S) Residue.preimage_le

/-- The candidates: `0`, `U` and the `U ∩ E X` for the members `X` of the sets `𝒲 S`, `0 ≠ S ⊊ U/𝔭U`. -/
def candidates (𝒲 : ∀ S, Finset (modification U p S).Saturated) : Set U.Saturated :=
  {Y | Y = ⊥ ∨ Y = ⊤ ∨ ∃ S, S ≠ ⊥ ∧ S ≠ ⊤ ∧ ∃ X ∈ 𝒲 S, Y = U.saturationOf X.1}

end QL.P01
