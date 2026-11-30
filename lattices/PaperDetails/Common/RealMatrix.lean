/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-! The Euclidean norm of a real vector. -/

@[expose] public section

namespace QL

variable {ι : Type*} [Fintype ι]

/-- The Euclidean norm of a vector. -/
noncomputable abbrev norm₂ (x : ι → ℝ) : ℝ := ‖WithLp.toLp 2 x‖

end QL
