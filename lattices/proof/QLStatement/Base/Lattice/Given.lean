/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Algebra.Polynomial.OfFn
public import Mathlib.Data.ZMod.ValMinAbs
public import Mathlib.LinearAlgebra.BilinearForm.DualLattice
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Probability.Distributions.Gaussian.Real

/-! TRUSTED; no machine here. The length of certificates in paper 1. Lattices as inputs are in
`PaperDefs/Common/Lattices` and `PaperDefs/P01/Notions`. -/

public section

namespace QL.ModuleLattices

/-- `(2kn)^(C k²) β^C` for an input of `κ` words. -/
@[expose] def certBits (C n k κ : ℕ) : ℕ := (2 * k * n) ^ (C * k ^ 2) * (64 * κ) ^ C

end QL.ModuleLattices
