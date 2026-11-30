/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import QL.Tactic.Small
import QL.Analysis.Metric.Packing

/-! # Nets of the unit sphere -/

public section

namespace QL

open Metric Module

/-- The unit sphere has a `δ`-net with at most `(1 + 2/δ)^n` points. -/
theorem exists_sphere_net {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {δ : ℝ}
    (hδ : 0 < δ) : ∃ E : Finset F, (E.card : ℝ) ≤ (1 + 2 / δ) ^ finrank ℝ F ∧
    (∀ b ∈ E, ‖b‖ = 1) ∧ ∀ x : F, ‖x‖ = 1 → ∃ b ∈ E, ‖x - b‖ ≤ δ := by
  classical
  let S := {E : Finset F | (∀ b ∈ E, ‖b‖ = 1) ∧ ∀ x ∈ E, ∀ y ∈ E, x ≠ y → δ ≤ ‖x - y‖}
  have hS (E) (hE : E ∈ S) : (E.card : ℝ) ≤ (1 + 2 / δ) ^ finrank ℝ F := by
    simpa using card_le_of_separated_top E 0 zero_le_one hδ (fun x hx => by simp [hE.1 x hx]) hE.2
  obtain ⟨E, hE, hm⟩ :=
    Set.Finite.exists_maximalFor' Finset.card S ((Set.finite_Iic ⌊(1 + 2 / δ) ^ finrank ℝ F⌋₊).subset
    (by rintro _ ⟨E, hE, rfl⟩; exact Nat.le_floor (hS E hE))) ⟨∅, by simp [S]⟩
  refine ⟨E, hS E hE, hE.1, fun x hx => by_contra fun hn => ?_⟩
  simp only [not_exists, not_and, not_le] at hn
  have hx' : x ∉ E := fun e => by linarith [hn x e, (by simp : ‖x - x‖ = 0)]
  have := hm (j := insert x E) ⟨by simpa [hx] using hE.1, ?_⟩ (Finset.card_le_card (Finset.subset_insert _ _))
  · simp [hx'] at this
  · simp only [Finset.forall_mem_insert]
    exact ⟨⟨fun e => absurd rfl e, fun y hy _ => (hn y hy).le⟩,
      fun y hy => ⟨fun _ => norm_sub_rev x y ▸ (hn y hy).le, hE.2 y hy⟩⟩

end QL
