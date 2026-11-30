/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.Distributions.Gaussian.Real
public import PaperDetails.Common.Vectors

/-! # The largest entry of a vector, in absolute value -/

public section

namespace QL

theorem natAbs_le_supNorm {ι : Type} [Fintype ι] (z : ι → ℤ) (i) : (z i).natAbs ≤ supNorm z :=
  Finset.le_sup (f := fun i => (z i).natAbs) (Finset.mem_univ i)

end QL
