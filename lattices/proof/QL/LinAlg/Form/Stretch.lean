/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.LinAlg.Form.Inner

/-! # The form that is stretched in one direction -/

public section

namespace LinearMap.BilinForm

open QL Matrix

variable {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V] (B : LinearMap.BilinForm K V) (a : V) (μ : K)

/-- The form `B + μ B(a, ·)² / B(a, a)`: it is `1 + μ` times `B` at `a`, and `B` at the vectors orthogonal to `a`. -/
@[expose] def stretched : LinearMap.BilinForm K V := B + (μ / B a a) • linMulLin (B a) (B a)

theorem stretched_apply (x y : V) : B.stretched a μ x y = B x y + μ / B a a * (B a x * B a y) := rfl

variable {B} in
theorem gramOn_stretched (symm : ∀ x y, B x y = B y x) (e : ι → V) : gramOn (B.stretched a μ) e =
    gramOn B e + (μ / B a a) • vecMulVec (dualCoords B e a) (dualCoords B e a) := by
  ext
  simp [stretched_apply, vecMulVec_apply, symm a]

variable [LinearOrder K] [IsStrictOrderedRing K] {B a μ} (hB : IsInner B) (hμ : 0 ≤ μ) (x : V)
include hB hμ

theorem le_stretched : B x x ≤ B.stretched a μ x x :=
  le_add_of_nonneg_right (mul_nonneg (div_nonneg hμ (hB.nonneg a)) (mul_self_nonneg _))

theorem stretched_le : B.stretched a μ x x ≤ (1 + μ) * B x x := by
  rw [stretched_apply, add_mul, one_mul, div_mul_eq_mul_div, mul_div_assoc, ← sq]
  gcongr
  exact div_le_of_le_mul₀ (hB.nonneg a) (hB.nonneg x) ((hB.sq_le a x).trans_eq (mul_comm ..))

end LinearMap.BilinForm
