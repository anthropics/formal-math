/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Gauss.Form.Basic
import QL.LinAlg.Form.Schwarz

/-! # The exponential moment of a linear form of a discrete Gaussian, in coordinates (P01 A.4) -/

namespace QL

open scoped Real Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {S : Matrix ι ι ℝ}

/-- Completing the square in the exponent (proof of A.4). -/
private theorem exp_quad_mul_exp (hS : S.PosDef) (w y : ι → ℝ) :
    Real.exp (-π * quad S y) * Real.exp (w ⬝ᵥ y) =
      Real.exp (quad S⁻¹ w / (4 * π)) * Real.exp (-π * quad S (y - (2 * π)⁻¹ • S⁻¹ *ᵥ w)) := by
  rw [quad_sub_smul_inv_mulVec hS, ← Real.exp_add, ← Real.exp_add]
  congr 1
  field_simp
  ring

/-- Lemma A.4 for the functional `w = ⟨v, ·⟩`: the series converges, and the bound. -/
public theorem formLaw_ex_exp (hS : S.PosDef) (w c : ι → ℝ) :
    (Summable fun z : ι → ℤ => (formLaw S c).real z * Real.exp (w ⬝ᵥ fun i => z i - c i)) ∧
    (formLaw S c).expectation (fun z => Real.exp (w ⬝ᵥ fun i => z i - c i)) ≤
      Real.exp (quad S⁻¹ w / (4 * π)) * formMass S 0 / formMass S c := by
  have e (z : ι → ℤ) : (formLaw S c).real z * Real.exp (w ⬝ᵥ fun i => z i - c i) =
      Real.exp (quad S⁻¹ w / (4 * π)) *
        Real.exp (-π * quad S fun i => z i - (c + (2 * π)⁻¹ • S⁻¹ *ᵥ w) i) / formMass S c := by
    rw [formLaw_real hS, div_mul_eq_mul_div, exp_quad_mul_exp hS]
    simp only [← Pi.sub_def, sub_sub]
  simp only [PMF.expectation, e]
  refine ⟨((gaussSummable_form hS _).mul_left _).div_const _, ?_⟩
  rw [tsum_div_const, tsum_mul_left]
  gcongr
  exact formMass_le_zero hS _

end QL
