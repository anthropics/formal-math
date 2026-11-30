/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
public import QL.Tactic.Small

/-! # Two linear maps whose values have comparable norms -/

public section

namespace QL.Euclid

variable {C D E E' : Type} [AddCommGroup C] [Module ℝ C] [AddCommGroup D] [Module ℝ D] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E'] {a b : ℝ} {g : D →ₗ[ℝ] E} {f : D →ₗ[ℝ] E'}
  {V W : Submodule ℝ D}

/-- On `V`, the norm of `f x` is between `a` and `b` times the norm of `g x`. -/
structure NormRatio (a b : ℝ) (g : D →ₗ[ℝ] E) (f : D →ₗ[ℝ] E') (V : Submodule ℝ D) : Prop where
  lower_pos : 0 < a
  upper_pos : 0 < b
  lower : ∀ x ∈ V, a * ‖g x‖ ≤ ‖f x‖
  upper : ∀ x ∈ V, ‖f x‖ ≤ b * ‖g x‖

namespace NormRatio

theorem iff_sq (ha : 0 < a) (hb : 0 < b) :
    NormRatio a b g f V ↔ ∀ x ∈ V, a ^ 2 * ‖g x‖ ^ 2 ≤ ‖f x‖ ^ 2 ∧ ‖f x‖ ^ 2 ≤ b ^ 2 * ‖g x‖ ^ 2 := by
  simp only [← mul_pow, sq_le_sq₀ (mul_nonneg ha.le (norm_nonneg _)) (norm_nonneg _),
    sq_le_sq₀ (norm_nonneg _) (mul_nonneg hb.le (norm_nonneg _))]
  exact ⟨fun h x hx => ⟨h.lower x hx, h.upper x hx⟩, fun h => ⟨ha, hb, fun x hx => (h x hx).1, fun x hx => (h x hx).2⟩⟩

theorem map_iff {e : C →ₗ[ℝ] D} {U : Submodule ℝ C} : NormRatio a b g f (U.map e) ↔ NormRatio a b (g ∘ₗ e) (f ∘ₗ e) U :=
  ⟨fun h => ⟨h.1, h.2, fun x hx => h.lower _ ⟨x, hx, rfl⟩, fun x hx => h.upper _ ⟨x, hx, rfl⟩⟩,
    fun h => ⟨h.1, h.2, Set.forall_mem_image.2 h.lower, Set.forall_mem_image.2 h.upper⟩⟩

variable (h : NormRatio a b g f V)
include h

theorem congr {F F' : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup F'] [NormedSpace ℝ F']
    {g' : D →ₗ[ℝ] F} {f' : D →ₗ[ℝ] F'} (hg : ∀ x ∈ V, ‖g x‖ = ‖g' x‖) (hf : ∀ x ∈ V, ‖f x‖ = ‖f' x‖) :
    NormRatio a b g' f' V :=
  ⟨h.1, h.2, fun x hx => hg x hx ▸ hf x hx ▸ h.lower x hx, fun x hx => hg x hx ▸ hf x hx ▸ h.upper x hx⟩

theorem mono (le : W ≤ V) : NormRatio a b g f W :=
  ⟨h.1, h.2, fun x hx => h.lower x (le hx), fun x hx => h.upper x (le hx)⟩

theorem symm : NormRatio b⁻¹ a⁻¹ f g V :=
  ⟨inv_pos.2 h.2, inv_pos.2 h.1, fun x hx => (inv_mul_le_iff₀ h.2).2 (h.upper x hx),
    fun x hx => (le_inv_mul_iff₀ h.1).2 (h.lower x hx)⟩

theorem disjoint_ker (hg : Disjoint V (LinearMap.ker g)) : Disjoint V (LinearMap.ker f) :=
  Submodule.disjoint_def.2 fun x hx zero => Submodule.disjoint_def.1 hg x hx <| norm_le_zero_iff.1 <|
    nonpos_of_mul_nonpos_right ((h.lower x hx).trans_eq (norm_eq_zero.2 zero)) h.1

end NormRatio

end QL.Euclid
