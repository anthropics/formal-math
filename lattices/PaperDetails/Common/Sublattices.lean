/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDefs.Common.Lattices
public import Mathlib.Analysis.Normed.Group.Basic

/-! Sublattices that are given by modules of coordinates. -/

@[expose] public section

namespace QL

variable {ι F : Type} [Fintype ι] [NormedAddCommGroup F]

/-- The sublattice whose vectors have the coordinates `W` in the basis `b`. -/
def latOf (b : ι → F) (W : Submodule ℤ (ι → ℤ)) : Submodule ℤ F := W.map (latticePoint b)

end QL
