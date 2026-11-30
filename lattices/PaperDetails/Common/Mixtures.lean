/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Probability.ProbabilityMassFunction.Basic

/-! Mixtures of measures and their statistical distance. -/

@[expose] public section

namespace PMF

variable {α β : Type*}

open MeasureTheory in
/-- The mixture `∑ₐ μ(a) K(a)`: first `a` is drawn from `μ`, then a point from `K a`. -/
noncomputable def mix [MeasurableSpace β] (μ : PMF α) (K : α → Measure β) : Measure β :=
  Measure.sum fun a => μ a • K a

end PMF

namespace MeasureTheory.Measure

variable {α : Type*} [MeasurableSpace α]

/-- The total variation distance `sup_B |μ(B) - ν(B)|`, over the measurable sets `B`, of finite measures. -/
noncomputable def totalVariation (μ ν : Measure α) : ℝ := ⨆ B : {B : Set α // MeasurableSet B}, |μ.real B - ν.real B|

end MeasureTheory.Measure
