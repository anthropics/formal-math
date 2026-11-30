/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import QL.Tactic.Small

/-! # Haar measures of real vector spaces: scaling, balls -/

public section

namespace QL

open MeasureTheory Module Set
open scoped ENNReal Pointwise

section Haar

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure] {c : ℝ}

theorem measureReal_smul (hc : 0 ≤ c) (S : Set E) : μ.real (c • S) = c ^ finrank ℝ E * μ.real S := by
  rw [measureReal_def, μ.addHaar_smul_of_nonneg hc, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
    measureReal_def]

theorem measureReal_ball (x : E) {r : ℝ} (hr : 0 < r) :
    μ.real (Metric.ball x r) = r ^ finrank ℝ E * μ.real (Metric.ball 0 1) := by
  rw [μ.addHaar_real_ball_center, ← measureReal_smul μ hr.le, smul_unitBall_of_pos hr]

end Haar

end QL
