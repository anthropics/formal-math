/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.Probability.Distributions.Uniform

/-! TRUSTED; no machine here. Mixtures of discrete laws over a measure. -/

public section

open MeasureTheory

open Classical in
/-- First `x` is drawn from the probability measure `ν`, then the output from `K x`, which depends measurably on `x`
(`PMF.avg_apply`). Where the integrals do not add up to `1`, the value is arbitrary. -/
@[expose] noncomputable def PMF.avg {X α : Type} [MeasurableSpace X] [Nonempty α] (ν : Measure X)
    (K : X → PMF α) : PMF α :=
  if h : HasSum (fun a => ∫⁻ x, K x a ∂ν) 1 then ⟨_, h⟩ else .pure (Classical.arbitrary α)
