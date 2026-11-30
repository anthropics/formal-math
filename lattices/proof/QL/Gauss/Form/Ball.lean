/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Gauss.Form.Basic
import QL.Gauss.Form.Tail
import QL.LinAlg.Positive.Factor
import QL.Num.Logs.Basic
import QL.LinAlg.Matrix.Inverse

/-! # The Gaussian mass outside a ball, in coordinates (P01 A.5) -/

namespace QL

open scoped Real Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {S B : Matrix ι ι ℝ} {α τ x : ℝ}

private theorem ball_tail_one (hS : S.PosDef) (hB : B.PosSemidef) (hτ : (S⁻¹ * B).trace ≤ τ) (hα0 : 0 < α)
    (hα : (α • S - B).PosSemidef) (hx : 0 ≤ x) {l : ℝ} (h : √τ + √(2 * x * α) ≤ √(2 * π) * l) :
    (formLaw S 0).prob {z | l ^ 2 ≤ quad B fun i => (z i : ℝ)} ≤ Real.exp (-x) := by
  have hl : (√τ + √(2 * x * α)) ^ 2 / (2 * π) ≤ l ^ 2 := by
    rw [div_le_iff₀' (by positivity), ← Real.sq_sqrt (by positivity : 0 ≤ 2 * π), ← mul_pow]
    gcongr
  have := formLaw_quad_tail hS hB hτ hα0 hα hx 0
  rw [div_self (formMass_pos hS 0).ne', one_mul] at this
  exact (PMF.pr_mono _ fun z hz => by simpa using hl.trans hz).trans this

/-- PAPER. P01 Lemma A.5, second sentence of the proof, in coordinates: `Pr[B(z, z) ≥ ς² λ₀²] ≤ e^(-x)` for
`z ∼ D_{L,ς}` in `(L_ℝ, S)`. `B` is the Gram matrix of `b`; `τ` and `α` bound `Tr(S⁻¹b)` and `‖S⁻¹b‖`. The printed form
of the lemma is `Part1.AppA.conc`. -/
public theorem formLaw_ball_tail (hS : S.PosDef) (hB : B.PosSemidef) (hτ : (S⁻¹ * B).trace ≤ τ) (hα0 : 0 < α)
    (hα : (α • S - B).PosSemidef) (hx : 0 ≤ x) {l : ℝ} (h : √τ + √(2 * x * α) ≤ √(2 * π) * l) {ς : ℝ} (hς : 0 < ς) :
    (formLaw ((ς ^ 2)⁻¹ • S) 0).prob {z | (ς * l) ^ 2 ≤ quad B fun i => (z i : ℝ)} ≤ Real.exp (-x) := by
  have h0 : 0 < (ς ^ 2)⁻¹ := by positivity
  refine (PMF.pr_mono _ fun z hz => ?_).trans (ball_tail_one (hS.smul h0) (hB.smul h0.le) ?_ hα0 ?_ hx h)
  · change _ ≤ _
    rw [map_smul, Pi.smul_apply, smul_eq_mul, le_inv_mul_iff₀ (by positivity), ← mul_pow]
    exact hz
  · rwa [Matrix.inv_smul_of_ne h0.ne', Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ h0.ne', one_smul]
  · rw [smul_comm, ← smul_sub]
    exact hα.smul h0.le

/-- PAPER. P01 Lemma A.5, second assertion, in coordinates (printed form: `Part1.AppA.conc`):
`ρ_{4S}({z ∈ L : ‖z‖ ≥ λ₀/2}) ≤ e^(-x) ρ_{4S}(L)`. -/
public theorem gaussMass_ball_le (hS : S.PosDef) (hB : B.PosSemidef) (hτ : (S⁻¹ * B).trace ≤ τ) (hα0 : 0 < α)
    (hα : (α • S - B).PosSemidef) (hx : 0 ≤ x) {l : ℝ} (h : √τ + √(2 * x * α) ≤ √(2 * π) * l) :
    (gaussianSum fun z : {z : ι → ℤ | (l / 2) ^ 2 ≤ quad B fun i => (z i : ℝ)} =>
      quad ((4 : ℝ) • S) fun i => (z.1 i : ℝ)) ≤
      Real.exp (-x) * formMass ((4 : ℝ) • S) 0 := by
  have h4 := hS.smul (show (0 : ℝ) < 4 by norm_num)
  have tail := formLaw_ball_tail hS hB hτ hα0 hα hx h (ς := 1 / 2) (by norm_num)
  rw [show ((1 / 2 : ℝ) ^ 2)⁻¹ = 4 by norm_num, show 1 / 2 * l = l / 2 by ring, formLaw,
    pr_gaussianLaw (gaussSummable_form h4 0)] at tail
  simpa only [Pi.zero_apply, sub_zero] using (div_le_iff₀ (formMass_pos h4 0)).1 tail

/-- PAPER. P01 Lemma A.5, first assertion, in coordinates (printed form: `Part1.AppA.conc`); the nonzero points of `Λ`
have `B`-norm at least `λ₀`, and the point `0` has the mass `1`. -/
public theorem formMass_sub_one_le (hS : S.PosDef) (hB : B.PosSemidef) (hτ : (S⁻¹ * B).trace ≤ τ) (hα0 : 0 < α)
    (hα : (α • S - B).PosSemidef) (hx : 1 ≤ x) {l : ℝ} (hl : ∀ z : ι → ℤ, z ≠ 0 → l ^ 2 ≤ quad B fun i => (z i : ℝ))
    (h : √τ + √(2 * x * α) ≤ √(2 * π) * l) : formMass S 0 - 1 ≤ 2 * Real.exp (-x) := by
  have mass_pos := formMass_pos hS 0
  have tail := formLaw_ball_tail hS hB hτ hα0 hα (zero_le_one.trans hx) h one_pos
  rw [one_pow, inv_one, one_smul, one_mul] at tail
  have outside : (formLaw S 0).prob {0}ᶜ ≤ Real.exp (-x) := (PMF.pr_mono _ hl).trans tail
  rw [formLaw, pr_gaussianLaw_compl (gaussSummable_form hS 0) (by simp [quad_apply]), ← formMass,
    div_le_iff₀ mass_pos] at outside
  have self_bound : formMass S 0 - 1 ≤ Real.exp (-x) * (1 + (formMass S 0 - 1)) := by linarith
  have small : Real.exp (-x) ≤ 1 / 2 := by logs
  calc _ ≤ Real.exp (-x) / (1 - Real.exp (-x)) := by rw [le_div_iff₀ (by linarith)]; linarith only [self_bound]
    _ ≤ 2 * Real.exp (-x) := by rw [div_le_iff₀ (by linarith)]; nlinarith [Real.exp_pos (-x)]

end QL
