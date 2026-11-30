/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Number.Forms
public import QL.LinAlg.Positive.Order
import QL.Comb.Sums
public import QLStatement.Base.Math.Blocks

/-! # The operator norm of a real bilinear form

`NormLe T F ρ` bounds the operator norm of `F` for the metric `T` (P01 Definition 19.4). -/

public section

namespace QL

open Matrix
open scoped MatrixOrder

variable {ι : Type*} [Fintype ι] {T F G : Matrix ι ι ℝ} {ρ σ : ℝ}

theorem NormLe.zero (T : Matrix ι ι ℝ) : NormLe T 0 0 := fun x y => by simp

theorem NormLe.mono (h : NormLe T F ρ) (hρ : ρ ≤ σ) : NormLe T F σ := fun x y => (h x y).trans (by gcongr)

theorem NormLe.add (h : NormLe T F ρ) (h' : NormLe T G σ) : NormLe T (F + G) (ρ + σ) := fun x y => by
  rw [map_add, LinearMap.add_apply, LinearMap.add_apply]
  linarith [abs_add_le (F.bilin x y) (G.bilin x y), h x y, h' x y]

theorem NormLe.smul (h : NormLe T F ρ) (c : ℝ) : NormLe T (c • F) (|c| * ρ) := fun x y => by
  rw [map_smul, LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul, abs_mul, mul_assoc, mul_assoc, ← mul_assoc ρ]
  exact mul_le_mul_of_nonneg_left (h x y) (abs_nonneg c)

theorem NormLe.sum {α : Type*} (s : Finset α) {F : α → Matrix ι ι ℝ} {ρ : α → ℝ} (h : ∀ a ∈ s, NormLe T (F a) (ρ a)) :
    NormLe T (∑ a ∈ s, F a) (∑ a ∈ s, ρ a) :=
  Finset.sum_rel (NormLe T) (.zero T) .add h

/-- On the diagonal: `|F(x, x)| ≤ ρ T(x, x)`. -/
theorem NormLe.abs_le (h : NormLe T F ρ) (hT : T.PosSemidef) (x : ι → ℝ) : |quad F x| ≤ ρ * quad T x := by
  have diag := h x x
  rwa [mul_assoc, Real.mul_self_sqrt (hT.quad_nonneg x)] at diag

/-- The norm bound without square roots. -/
theorem normLe_iff_two_mul (hT : T.PosSemidef) :
    NormLe T F ρ ↔ ∀ x y, 2 * F.bilin x y ≤ ρ * (quad T x + quad T y) := by
  have pos := hT.quad_nonneg
  have zero (hρ : ρ < 0) {x} (h : 0 ≤ ρ * quad T x) : quad T x = 0 := le_antisymm (by nlinarith) (pos x)
  refine ⟨fun h x y => ?_, fun h x y => ?_⟩
  · have bound := (le_abs_self _).trans (h x y)
    obtain hρ | hρ := lt_or_ge ρ 0
    · simp only [zero hρ ((abs_nonneg _).trans (h.abs_le hT _))] at bound ⊢
      linarith [Real.sqrt_zero ▸ bound]
    · nlinarith [mul_nonneg hρ (sq_nonneg (√(quad T x) - √(quad T y))), Real.sq_sqrt (pos x), Real.sq_sqrt (pos y)]
  · have quadratic (t : ℝ) : 0 ≤ ρ * quad T y * (t * t) + -2 * F.bilin x y * t + ρ * quad T x := by
      have bound := h x (t • y)
      rw [map_smul, smul_eq_mul, quad_smul_vec] at bound
      linarith
    have discriminant := discrim_le_zero quadratic
    rw [discrim] at discriminant
    obtain hρ | hρ := lt_or_ge ρ 0
    · rw [zero hρ (x := x) (by simpa using quadratic 0)] at discriminant ⊢
      simpa using pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith) (sq_nonneg (F.bilin x y)))
    · refine abs_le_of_sq_le_sq ?_ (by positivity)
      rw [mul_pow, mul_pow, Real.sq_sqrt (pos x), Real.sq_sqrt (pos y)]
      linarith

/-- PAPER. P01 Convention 21.12, forms: for a symmetric form, `‖F‖ ≤ ρ` means `±F ≤ ρ T`. -/
theorem normLe_iff (hT : T.PosDef) (hF : F.IsSymm) : NormLe T F ρ ↔ F ≤ ρ • T ∧ -F ≤ ρ • T := by
  have hT' := hT.isSymm.smul ρ
  simp only [le_iff_quad hF hT', le_iff_quad hF.neg hT', map_smul, map_neg, Pi.smul_apply, Pi.neg_apply,
    smul_eq_mul]
  refine ⟨fun h => ⟨fun x => (le_abs_self _).trans (h.abs_le hT.posSemidef x),
    fun x => (neg_le_abs _).trans (h.abs_le hT.posSemidef x)⟩,
      fun h => (normLe_iff_two_mul hT.posSemidef).2 fun x y => ?_⟩
  have at_sum := h.1 (x + y)
  have at_diff := h.2 (x - y)
  rw [quad_add hF] at at_sum
  rw [quad_sub hF] at at_diff
  linarith [congrArg (ρ * ·) (quad_add_add_quad_sub T x y)]

/-- `‖F‖ ≤ ρ` is equivalent to `±F̂ ≤ ρ (T ⊕ T)` (P01, proof of Lemma 19.5). -/
theorem normLe_iff_dilation (hT : T.PosDef) :
    NormLe T F ρ ↔ F.dilation ≤ ρ • fromBlocks T 0 0 T ∧ -F.dilation ≤ ρ • fromBlocks T 0 0 T := by
  have hT' : (ρ • fromBlocks T 0 0 T).IsSymm := (IsSymm.fromBlocks hT.isSymm (by simp) hT.isSymm).smul ρ
  have hF : F.dilation.IsSymm := .fromBlocks isSymm_zero rfl isSymm_zero
  have value (x y : ι → ℝ) : quad F.dilation (Sum.elim x y) = 2 * F.bilin x y := by
    simp [quad_apply, dilation, fromBlocks_mulVec, bilin_apply, two_mul, dotProduct_mulVec y, vecMul_transpose,
      dotProduct_comm _ x]
  have split (p : (ι ⊕ ι → ℝ) → Prop) : (∀ z, p z) ↔ ∀ x y, p (Sum.elim x y) :=
    ⟨fun h _ _ => h _, fun h z => Sum.elim_comp_inl_inr z ▸ h _ _⟩
  rw [normLe_iff_two_mul hT.posSemidef, le_iff_quad hF hT', le_iff_quad hF.neg hT']
  simp only [split, map_neg, map_smul, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, quad_fromBlocks, value,
    Sum.elim_comp_inl, Sum.elim_comp_inr]
  exact ⟨fun h => ⟨h, fun x y => by simpa [quad_neg] using h x (-y)⟩, fun h => h.1⟩

end QL
