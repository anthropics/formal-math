/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Lattice.Basic
public import QLStatement.Base.Number.Modules

/-! TRUSTED; no machine here. The plot of ranks and degrees of a Euclidean lattice (paper 1, Section 10); hulls are in
`PaperDetails/Common/Slopes`. -/

public section

namespace QL

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The point `(rk W, -log covol W)` of `W`. -/
@[expose] noncomputable def Euclid.plotPoint (W : Submodule ℤ F) : ℝ × ℝ := (latticeRank W, -Real.log (covolume W))

/-- The same point if the logarithm is taken to base `2`, as in Figure 10.1. -/
@[expose] noncomputable def Euclid.plotted (W : Submodule ℤ F) : ℝ × ℝ := (latticeRank W, -Real.logb 2 (covolume W))

/-- The points of all sublattices of `X`. -/
@[expose] def Euclid.plot (X : Submodule ℤ F) : Set (ℝ × ℝ) := plotPoint '' {W | W ≤ X}

end QL
