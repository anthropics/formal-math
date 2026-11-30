/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDetails.Common.Orthogonal
public import QL.Analysis.Distort.Ratio
public import QLStatement.Base.Math.RealMatrix
import QL.Analysis.Matrix.Lin
import QL.LinAlg.Euclid.ProjAlong

/-! # Linear maps that multiply norms by factors between `a` and `b` -/

public section

namespace QL.Euclid

open Submodule
open scoped RealInnerProductSpace

section Normed

variable {E E' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {a b : ℝ} {f : E →ₗ[ℝ] E'} {g : E' →ₗ[ℝ] E} {V : Submodule ℝ E}

/-- The map `f` is bi-Lipschitz on `V`: it multiplies norms by factors between `a` and `b`. -/
abbrev Distorts (a b : ℝ) (f : E →ₗ[ℝ] E') (V : Submodule ℝ E) : Prop := NormRatio a b .id f V

namespace Distorts

theorem lower (h : Distorts a b f V) : ∀ x ∈ V, a * ‖x‖ ≤ ‖f x‖ := NormRatio.lower h

theorem upper (h : Distorts a b f V) : ∀ x ∈ V, ‖f x‖ ≤ b * ‖x‖ := NormRatio.upper h

theorem of_norm_eq (ha : 0 < a) (h : ∀ x ∈ V, ‖f x‖ = a * ‖x‖) : Distorts a a f V :=
  ⟨ha, ha, fun x hx => (h x hx).ge, fun x hx => (h x hx).le⟩

theorem disjoint_ker (h : Distorts a b f V) : Disjoint V (LinearMap.ker f) :=
  NormRatio.disjoint_ker h (by simp)

theorem symm (h : Distorts a b f V) (back : ∀ x ∈ V, g (f x) = x) : Distorts b⁻¹ a⁻¹ g (V.map f) :=
  NormRatio.map_iff.2 ((NormRatio.symm h).congr (fun _ _ => rfl) fun x hx => congrArg _ (back x hx).symm)

/-- A lower bound alone is enough. -/
theorem exists_of_lower [FiniteDimensional ℝ E] (ha : 0 < a) (lower : ∀ x ∈ V, a * ‖x‖ ≤ ‖f x‖) :
    ∃ b, Distorts a b f V :=
  have ⟨b, hb, upper⟩ := f.toContinuousLinearMap.bound
  ⟨b, ha, hb, lower, fun x _ => upper x⟩

end Distorts

theorem disjoint_ker_of_norm_eq (hf : ∀ x ∈ V, ‖f x‖ = ‖x‖) : Disjoint V (LinearMap.ker f) :=
  (Distorts.of_norm_eq one_pos (by simpa using hf)).disjoint_ker

end Normed

variable {E E' : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup E'] [InnerProductSpace ℝ E']
  {a b : ℝ} {f : E →ₗ[ℝ] E'} {V W : Submodule ℝ E} {y : E}

/-- PAPER. P03, proof of Lemma B.3 (a): the norm of `y ∈ V` is the maximum of `|⟪y, x⟫| / ‖x‖` over `x ∈ V ∖ {0}`. -/
theorem isGreatest_inner_div (hy : y ∈ V) (hV : ∃ x ∈ V, x ≠ 0) :
    IsGreatest {t | ∃ x ∈ V, x ≠ 0 ∧ |⟪y, x⟫| / ‖x‖ = t} ‖y‖ := by
  constructor
  · obtain rfl | ne := eq_or_ne y 0
    · exact hV.imp fun x hx => ⟨hx.1, hx.2, by simp⟩
    · exact ⟨y, hy, ne, by rw [real_inner_self_eq_norm_mul_norm, abs_mul_self, mul_div_cancel_right₀ _ (by simpa)]⟩
  · rintro _ ⟨x, -, ne, rfl⟩
    exact div_le_of_le_mul₀ (norm_nonneg x) (norm_nonneg y) (abs_real_inner_le_norm ..)

/-- The adjoint of a map on `V` has the same upper bound: both norms are maxima. -/
theorem Distorts.norm_le_of_inner (h : Distorts a b f V) (hy : y ∈ V) {z : E'} (adj : ∀ x ∈ V, ⟪y, x⟫ = ⟪z, f x⟫) :
    ‖y‖ ≤ b * ‖z‖ := by
  obtain rfl | ne := eq_or_ne y 0
  · simpa using mul_nonneg h.upper_pos.le (norm_nonneg z)
  obtain ⟨x, hx, x_ne, attained⟩ := (isGreatest_inner_div hy ⟨y, hy, ne⟩).1
  have image_ne : f x ≠ 0 := fun e => x_ne (disjoint_def.1 h.disjoint_ker x hx e)
  calc ‖y‖ = ‖f x‖ / ‖x‖ * (|⟪z, f x⟫| / ‖f x‖) := by rw [← attained, adj x hx]; field_simp
    _ ≤ b * ‖z‖ := mul_le_mul (div_le_of_le_mul₀ (norm_nonneg x) h.upper_pos.le (h.upper x hx))
      ((isGreatest_inner_div mem_top ⟨_, mem_top, image_ne⟩).2 ⟨_, mem_top, image_ne, rfl⟩) (by positivity)
      h.upper_pos.le

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']

omit [FiniteDimensional ℝ E'] in
/-- The norm in the quotient is the minimum of `‖x + x'‖` over `x' ∈ W` (P03, proof of Lemma B.3 (a)). -/
theorem isLeast_norm_add (W : Submodule ℝ E) (x : E) : IsLeast {t | ∃ x' ∈ W, ‖x + x'‖ = t} ‖Wᗮ.starProjection x‖ := by
  constructor
  · refine ⟨-W.starProjection x, neg_mem (W.starProjection_apply_mem x), ?_⟩
    rw [starProjection_orthogonal_val, sub_eq_add_neg]
  · rintro _ ⟨x', hx', rfl⟩
    rw [← add_zero (Wᗮ.starProjection x), ← starProjection_orthogonal_apply_eq_zero hx', ← map_add]
    exact norm_starProjection_apply_le ..

/-- The map of the quotients by `W` and `f W`. -/
theorem Distorts.quot (h : Distorts a b f V) (le : W ≤ V) :
    Distorts a b (((W.map f)ᗮ.starProjection : E' →ₗ[ℝ] E') ∘ₗ f) (V ⊓ Wᗮ) := by
  refine ⟨h.lower_pos, h.upper_pos, fun z hz => ?_, fun z hz => ?_⟩
  · obtain ⟨⟨_, ⟨w, hw, rfl⟩, attained⟩, -⟩ := isLeast_norm_add (W.map f) (f z)
    calc a * ‖z‖ = a * ‖Wᗮ.starProjection z‖ := by rw [starProjection_eq_self_iff.2 hz.2]
      _ ≤ a * ‖z + w‖ := mul_le_mul_of_nonneg_left ((isLeast_norm_add W z).2 ⟨w, hw, rfl⟩) h.lower_pos.le
      _ ≤ ‖f (z + w)‖ := h.lower _ (add_mem hz.1 (le hw))
      _ = _ := by rw [map_add, attained]; rfl
  · exact ((isLeast_norm_add (W.map f) (f z)).2 ⟨0, zero_mem _, by simp⟩).trans (h.upper z hz.1)

end QL.Euclid
