/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Gauss.Int.Law
import QL.Gauss.Form.Tail
public import QL.Gauss.Subgauss.Discrete

/-! # The tail of `D_(ℤ,s,c)` -/

public section

namespace QL

open Real

variable {s x : ℝ}

/-- P01 A.2 (b) for the lattice `ℤ`. -/
theorem integerGaussianAt_tail (hs : 0 < s) (hx : 0 ≤ x) (c : ℝ) :
    (integerGaussianAt s c).prob {z | s ^ 2 / (2 * π) * (1 + √(2 * x)) ^ 2 ≤ (z - c) ^ 2} ≤
      intMass s 0 / intMass s c * exp (-x) := by
  have h := formLaw_norm_tail (posDef_oneForm hs) hx fun _ => c
  rw [intMass_eq_formMass, intMass_eq_formMass, integerGaussianAt_eq hs,
    pr_gaussianLaw_equiv (Equiv.funUnique (Fin 1) ℤ) (gaussSummable_int hs c), ← oneForm_fun]
  refine (PMF.pr_mono _ fun z hz => ?_).trans h
  simp only [Set.mem_ofPred_eq, quad_oneForm, Fintype.card_fin, Nat.cast_one, sqrt_one]
  rw [le_div_iff₀ (by positivity)]
  exact le_of_eq_of_le (by ring) hz

/-- Completing the square: the factor is a bound for the ratio of the masses of two cosets. -/
theorem subgaussUpTo_integerGaussianAt (hs : 0 < s) {c B : ℝ} (ratio : ∀ c', intMass s c' ≤ B * intMass s c) :
    PSubgaussUpTo B (integerGaussianAt s c) (fun z => (z : ℝ) - c) s := .of_hasSum fun a => by
  refine ⟨_, ?_, (hasSum_integerGaussianAt_exp hs c (s * a)).congr_fun fun z => ?_⟩
  · rw [div_le_iff₀ (intMass_pos hs c), mul_pow, norm_eq_abs, sq_abs, mul_assoc π, mul_comm B, mul_assoc (exp _)]
    exact mul_le_mul_of_nonneg_left (ratio _) (exp_pos _).le
  · congr 2
    simp only [RCLike.inner_apply, conj_trivial]
    field_simp

end QL
