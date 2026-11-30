/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDetails.Common.HermitianLattices

/-! TRUSTED; no machine here. Saturated submodules of a lattice over a ring of integers. -/

@[expose] public section

namespace QL.HermitianLattice

open NumberField

variable {E 𝕜 : Type} [Field E] [RCLike 𝕜] {ι : Type} (M : HermitianLattice E ι 𝕜)

/-- `W` is a saturated submodule of `M` (Definition 10.3): `W = M ∩ W_E`. -/
abbrev IsSaturated (W : Submodule (𝓞 E) (ι → E)) : Prop := QL.IsSaturated W M.carrierModule E

end QL.HermitianLattice
