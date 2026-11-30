/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
public import PaperDefs.P01.PartOne
import QL.Papers.P01.Widths
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.BilinearForm.DualLattice
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.InnerProductSpace.Positive

/-! # Paper 1: the conditions on the width for a scalar -/

public section

namespace QL.P01

theorem remark_1_6b : Remark_1_6b := fun _ hm _ _ _ _ hG pos hw => isWide_scalar_iff hm hG pos hw

end QL.P01
