/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Math.Measure
public import QLStatement.Base.Math.Operator
public import Mathlib.Analysis.Convex.Extreme

/-! TRUSTED; no machine here. The distribution function of `ν_1`. -/

public noncomputable section

namespace QL

namespace Draw

/-- The distribution function of `ν_1` on `ℝ`. -/
@[expose] def cdf (x : ℝ) : ℝ := (gaussianMeasure ℝ 1).real (.Iic x)

end Draw

end QL
