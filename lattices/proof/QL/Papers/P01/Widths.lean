/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDetails.P01.PartFour
import QL.P01.Ball.Claims
import QL.Papers.P01.Hermite
public import Mathlib.Analysis.InnerProductSpace.Positive

/-! # Paper 1: the text on widths after Theorem 26.1 -/

public section

namespace QL.P01

open Matrix Real

/-- For `Σ = s²` the condition on the width is a lower bound for `s`. -/
theorem isWide_scalar_iff {m : ℕ} (hm : 1 ≤ m) {G : Square m} (hG : IsGramMatrix G) {widthSquared : ℚ}
    (pos : 0 < widthSquared) {a w : ℝ} (hw : 0 < w) :
    IsWide G (widthSquared • 1) a w ↔ (√m + √a) / w ≤ √widthSquared := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have cast : ((widthSquared • 1 : Square m ℚ).map (↑) : Square m ℝ) = √widthSquared ^ 2 • 1 := by
    ext i j
    by_cases same : i = j <;> simp [same, sq_sqrt (Rat.cast_pos.2 pos).le]
  have definite : (G.map Int.cast * (widthSquared • 1 : Square m ℚ)).PosDef := by
    rw [Matrix.mul_smul, Matrix.mul_one]
    exact PosDef.smul hG pos
  rw [IsWide, cast, and_iff_right definite, Sampler.scalar_le_iff (by positivity) hw, Fintype.card_fin]

theorem statement_after_26_1 : Statement_after_26_1 :=
  ⟨fun _ hm _ _ _ hG pos => ⟨by rw [HasWidthForRadius, one_mul, isWide_scalar_iff hm hG pos (by positivity)],
      isWide_scalar_iff hm hG pos (by positivity)⟩,
    fun _ pos small =>
      have ⟨constant, half⟩ := Ball.tendsto_leastWidthOne pos small
      ⟨constant, Part1.tendsto_leastWidth pos small, half⟩,
    Ball.eventually_leastWidth_lt⟩

end QL.P01
