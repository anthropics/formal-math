/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Lattice.Gauss.Mass.Basic
import QL.Gauss.Form.Tail
import QL.Analysis.Operator.Compress
import QL.Analysis.Operator.Order
import QL.Lattice.Gauss.Tail.Subgauss
import QL.LinAlg.Matrix.Inverse
import QL.Num.Real.Root

/-! # Tails of quadratic and linear forms in a discrete Gaussian (P01, A.2 (b), A.4) -/

public section

namespace QL

open Euclid Module

open scoped Real InnerProductSpace Matrix

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {L : Submodule ℤ F} {s x : ℝ}
  {c : F}

/-- The events `⟨y - c, A (y - c)⟩ ≥ s² θ` in the coordinates of a basis of `L`. -/
private theorem exists_form (h : IsDiscreteLattice L) (hs : 0 < s) (hc : c ∈ linearSpan L) {A : F →L[ℝ] F}
    (hA : A.IsPositive) :
    ∃ (n : ℕ) (S B : Matrix (Fin n) (Fin n) ℝ) (t : Fin n → ℝ), S.PosDef ∧ B.PosSemidef ∧
      (S⁻¹ * B).trace ≤ LinearMap.trace ℝ F A ∧ (‖A‖ • S - B).PosSemidef ∧
      gaussianMass s (L : Set F) / rhoCoset s L (-c) = formMass S 0 / formMass S t ∧
      ∀ θ, (latticeGaussian L s c).prob {y | s ^ 2 * θ ≤ ⟪(y : F) - c, A (y - c)⟫_ℝ} =
        (formLaw S t).prob {z | θ ≤ quad B fun i => z i - t i} := by
  obtain ⟨b, hb⟩ := exists_isBasis h
  obtain ⟨t, rfl⟩ := hb.exists_coords hc
  have scale_pos : 0 < (s ^ 2)⁻¹ := by positivity
  have nonneg := ContinuousLinearMap.nonneg_iff_isPositive.2 hA
  obtain ⟨hτ, hα⟩ := Operator.gramOp_le hb.indep nonneg
  refine ⟨_, _, _, t, hb.posDef_gramWidth hs, (posSemidef_gramOp nonneg b).smul scale_pos.le, ?_, ?_, ?_, fun θ => ?_⟩
  · rwa [Matrix.inv_smul_of_ne scale_pos.ne', Matrix.smul_mul, Matrix.mul_smul, inv_smul_smul₀ scale_pos.ne']
  · rw [smul_comm, ← smul_sub]
    exact hα.smul scale_pos.le
  · rw [hb.gaussianMass_eq_formMass, hb.rhoCoset_eq_formMass]
  · rw [hb.pr_latticeGaussian hs t fun y => _ ≤ ⟪y, A y⟫_ℝ]
    simp only [map_smul, Pi.smul_apply, smul_eq_mul, quad_gramOp_sum, Operator.qf_eq, le_inv_mul_iff₀ (pow_pos hs 2)]

/-- PAPER. P01 Lemma A.2 (b), without coordinates: `formLaw_quad_tail`. The printed case is `F = L_ℝ`; in a larger space
`F` the operator acts on `F`. -/
theorem latticeLaw_quad_tail (h : IsDiscreteLattice L) (hs : 0 < s) (hc : c ∈ linearSpan L) {A : F →L[ℝ] F}
    (hA : A.IsPositive) (hA0 : A ≠ 0) (hx : 0 ≤ x) :
    (latticeGaussian L s c).prob {y | s ^ 2 / (2 * π) * (√(LinearMap.trace ℝ F A) + √(2 * x * ‖A‖)) ^ 2 ≤
      ⟪(y : F) - c, A (y - c)⟫_ℝ} ≤ gaussianMass s (L : Set F) / rhoCoset s L (-c) * Real.exp (-x) := by
  obtain ⟨n, S, B, t, hS, hB, trace, norm, masses, event⟩ := exists_form h hs hc hA
  rw [div_mul_eq_mul_div, mul_div_assoc, event, masses]
  exact formLaw_quad_tail hS hB trace (norm_pos_iff.2 hA0) norm hx t

/-- PAPER. P01 Remark A.3, first sentence, without coordinates: `formLaw_quad_tail_weak`. -/
theorem latticeLaw_quad_tail' (h : IsDiscreteLattice L) (hs : 0 < s) (hc : c ∈ linearSpan L) {A : F →L[ℝ] F}
    (hA : A.IsPositive) (hA0 : A ≠ 0) (hx : 0 ≤ x) :
    (latticeGaussian L s c).prob {y | s ^ 2 / π * (LinearMap.trace ℝ F A + 2 * x * ‖A‖) ≤ ⟪(y : F) - c, A (y - c)⟫_ℝ} ≤
      gaussianMass s (L : Set F) / rhoCoset s L (-c) * Real.exp (-x) := by
  obtain ⟨n, S, B, t, hS, hB, trace, norm, masses, event⟩ := exists_form h hs hc hA
  rw [div_mul_eq_mul_div, mul_div_assoc, event, masses]
  exact formLaw_quad_tail_weak hS hB trace (norm_pos_iff.2 hA0) norm hx t

/-- A.2 (b) for the identity of `L_ℝ`. -/
theorem latticeGaussian_norm_tail (h : IsDiscreteLattice L) (hs : 0 < s) (hc : c ∈ linearSpan L) (hx : 0 ≤ x) :
    (latticeGaussian L s c).prob {y | s ^ 2 / (2 * π) * (√(latticeRank L) + √(2 * x)) ^ 2 ≤ ‖(y : F) - c‖ ^ 2} ≤
      gaussianMass s (L : Set F) / rhoCoset s L (-c) * Real.exp (-x) := by
  obtain ⟨b, hb⟩ := exists_isBasis h
  obtain ⟨t, rfl⟩ := hb.exists_coords hc
  rw [hb.pr_latticeGaussian hs t (fun y => _ ≤ ‖y‖ ^ 2), hb.gaussianMass_eq_formMass, hb.rhoCoset_eq_formMass]
  refine (PMF.pr_mono _ fun z hz => ?_).trans (formLaw_norm_tail (hb.posDef_gramWidth hs) hx t)
  rw [Set.mem_ofPred_eq, quad_gramWidth, le_div_iff₀ (by positivity), Fintype.card_fin]
  exact le_of_eq_of_le (by ring) hz

/-- `formLaw_linear_tail_weak` (A.2 (b) in the form of A.3 for the operator `y ↦ ⟨v, y⟩ v`) without coordinates. -/
theorem latticeGaussian_inner_tail (h : IsDiscreteLattice L) (hs : 0 < s) (hc : c ∈ linearSpan L) {v : F} (hv : v ≠ 0)
    (hx : 0 ≤ x) :
    (latticeGaussian L s c).prob {y | s ^ 2 / π * (‖v‖ ^ 2 + 2 * x * ‖v‖ ^ 2) ≤ ⟪v, (y : F) - c⟫_ℝ ^ 2} ≤
      gaussianMass s (L : Set F) / rhoCoset s L (-c) * Real.exp (-x) := by
  obtain ⟨b, hb⟩ := exists_isBasis h
  obtain ⟨t, rfl⟩ := hb.exists_coords hc
  rw [hb.pr_latticeGaussian hs t (fun y => _ ≤ ⟪v, y⟫_ℝ ^ 2), hb.gaussianMass_eq_formMass, hb.rhoCoset_eq_formMass]
  refine (PMF.pr_mono _ fun z hz => ?_).trans
    (formLaw_linear_tail_weak (hb.posDef_gramWidth hs) (by positivity) (hb.quad_inv_inner_le hs v) hx t)
  rw [Set.mem_ofPred_eq, ← inner_sum_smul]
  exact le_of_eq_of_le (by ring) hz

/-- PAPER. P01 Lemma A.4. -/
theorem latticeLaw_ex_exp (h : IsDiscreteLattice L) (hs : 0 < s) (_hc : c ∈ linearSpan L) {v : F}
    (_hv : v ∈ linearSpan L) :
    (Summable fun y : L => (latticeGaussian L s c).real y * Real.exp ⟪v, (y : F) - c⟫_ℝ) ∧
    (latticeGaussian L s c).expectation (fun y => Real.exp ⟪v, (y : F) - c⟫_ℝ) ≤
      Real.exp (s ^ 2 * ‖v‖ ^ 2 / (4 * π)) * gaussianMass s (L : Set F) / rhoCoset s L (-c) := by
  have sum := hasSum_cosetLaw_exp h hs (-c) ((s / (2 * π)) • v)
  have form (x : F) : 2 * π * ⟪x, (s / (2 * π)) • v⟫_ℝ / s = ⟪v, x⟫_ℝ := by
    rw [real_inner_smul_right, real_inner_comm]; field
  have square : π * ‖(s / (2 * π)) • v‖ ^ 2 = s ^ 2 * ‖v‖ ^ 2 / (4 * π) := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]; field
  simp only [form, square, cosetLaw, neg_neg, ← sub_eq_add_neg] at sum
  refine ⟨(PMF.HasEx.map_iff (f := fun x => Real.exp ⟪v, x⟫_ℝ)).1 sum.summable,
    (PMF.ex_map_eq _ _ fun x => Real.exp ⟪v, x⟫_ℝ).ge.trans (sum.tsum_eq.trans_le ?_)⟩
  gcongr
  exact rhoCoset_le_rhoSet h hs _

end QL
