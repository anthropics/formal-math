/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDetails.Common.Alg.Mean
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

/-! Expectations for texts that draw real numbers are `t.mean E 0 f` with upper integrals `E q`
over the answers. No measurability is asked of a text: an upper bound bounds the expectation, if that exists. -/

@[expose] public section

open scoped ENNReal

namespace QL.Alg

open MeasureTheory

variable {α : Type}

/-- The upper integral. -/
noncomputable def upper [MeasurableSpace α] (ν : Measure α) (f : α → ℝ≥0∞) : ℝ≥0∞ :=
  ⨅ (g : α → ℝ≥0∞) (_ : Measurable g) (_ : f ≤ᵐ[ν] g), ∫⁻ a, g a ∂ν

end QL.Alg
