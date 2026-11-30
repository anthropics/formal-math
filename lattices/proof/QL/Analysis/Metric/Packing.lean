/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import QL.Analysis.Measure.Euclidean
import Mathlib.MeasureTheory.Measure.Real
public import QL.Tactic.Small

/-! # Packing of balls -/

public section

namespace QL

open Metric Module MeasureTheory

/-- Points of a ball of radius `ϱ` at mutual distances at least `δ`: at most `(1 + 2ϱ/δ)^dim`. -/
theorem card_le_of_separated_top {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (s : Finset V) (c : V) {ϱ δ : ℝ} (hϱ : 0 ≤ ϱ) (hδ : 0 < δ) (hs : ∀ x ∈ s, ‖c - x‖ ≤ ϱ)
    (h : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → δ ≤ ‖x - y‖) : (s.card : ℝ) ≤ (1 + 2 * ϱ / δ) ^ finrank ℝ V := by
  borelize V
  let μ : Measure V := Measure.addHaar
  have disjoint : (s : Set V).PairwiseDisjoint fun x => ball x (δ / 2) := fun x hx y hy hxy =>
    ball_disjoint_ball (by rw [dist_eq_norm]; linarith [h x hx y hy hxy])
  have subset : ⋃ x ∈ s, ball x (δ / 2) ⊆ ball c (ϱ + δ / 2) := Set.iUnion₂_subset fun x hx =>
    ball_subset_ball' (by rw [dist_comm, dist_eq_norm]; linarith [hs x hx])
  have volumes := measureReal_mono (μ := μ) subset measure_ball_lt_top.ne
  have pos : 0 < μ.real (ball (0 : V) 1) :=
    ENNReal.toReal_pos (measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne
  rw [measureReal_biUnion_finset disjoint (fun _ _ => measurableSet_ball) (fun _ _ => measure_ball_lt_top.ne),
    Finset.sum_congr rfl fun x _ => measureReal_ball μ x (half_pos hδ), measureReal_ball μ c (by positivity),
    Finset.sum_const, nsmul_eq_mul, ← mul_assoc, mul_le_mul_iff_left₀ pos, ← le_div_iff₀ (by positivity),
    ← div_pow] at volumes
  exact volumes.trans_eq (by congr 1; field_simp; ring)

/-- Step 5 of the proof of P01 Theorem 11.14: points within `ϱ` of `c`, in a coset of a subspace `V` and at mutual
distances at least `δ`, are at most `(1 + 2ϱ/δ)^(dim V)` in number. -/
theorem card_le_of_separated {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] (V : Submodule ℝ F)
    [FiniteDimensional ℝ V] (s : Finset F) (c : F) {ϱ δ : ℝ} (hϱ : 0 ≤ ϱ) (hδ : 0 < δ) (hs : ∀ x ∈ s, ‖c - x‖ ≤ ϱ)
    (hV : ∀ x ∈ s, ∀ y ∈ s, x - y ∈ V) (h : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → δ ≤ ‖x - y‖) :
    (s.card : ℝ) ≤ (1 + 2 * ϱ / δ) ^ finrank ℝ V := by
  classical
  let p := V.orthogonalProjectionOnto
  have isometric (x) (hx : x ∈ s) (y) (hy : y ∈ s) : ‖p x - p y‖ = ‖x - y‖ := by
    rw [← map_sub]
    exact congrArg norm (V.orthogonalProjectionOnto_mem_subspace_eq_self ⟨_, hV x hx y hy⟩)
  have injective : Set.InjOn p s := fun x hx y hy e => by
    rw [← sub_eq_zero, ← norm_eq_zero, ← isometric x hx y hy, e, sub_self, norm_zero]
  rw [← Finset.card_image_of_injOn injective]
  refine card_le_of_separated_top _ (p c) hϱ hδ ?_ ?_
  · simp only [Finset.forall_mem_image, ← map_sub]
    exact fun x hx => (V.norm_orthogonalProjectionOnto_apply_le _).trans (hs x hx)
  · simp only [Finset.forall_mem_image]
    exact fun x hx y hy e => isometric x hx y hy ▸ h x hx y hy fun e' => e (e' ▸ rfl)

end QL
