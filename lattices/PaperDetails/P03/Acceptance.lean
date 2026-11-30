/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-! Paper 3: acceptance functions. -/

@[expose] public section

namespace QL

/-- Paper 3, Definition 6.1: an acceptance function, a Borel function with values in `[0, 1]`. It stands
for an algorithm with binary output, as the probability that it accepts. -/
structure IsAcceptanceFunction {V : Type} [MeasurableSpace V] (f : V → ℝ) : Prop where
  measurable : Measurable f
  nonneg : ∀ x, 0 ≤ f x
  le_one : ∀ x, f x ≤ 1

end QL
