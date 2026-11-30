/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.MeasureTheory.Measure.Real

/-! TRUSTED; no machine here. Couplings of measures up to an error. -/

public section

namespace MeasureTheory.Measure

variable {α β : Type} [MeasurableSpace α] [MeasurableSpace β]

/-- Variables `X ∼ μ`, `Y ∼ ν` on one probability space with `R X Y`, except with probability `ε`. -/
@[expose] def Coupled (R : α → β → Prop) (μ : Measure α) (ν : Measure β) (ε : ℝ) : Prop :=
  ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P) (X : Ω → α) (Y : Ω → β),
    MeasurePreserving X P μ ∧ MeasurePreserving Y P ν ∧ P.real {ω | ¬R (X ω) (Y ω)} ≤ ε

end MeasureTheory.Measure
