/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.LinearAlgebra.BilinearForm.Basic
public import QL.Tactic.Small
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The values `B x x` of a bilinear form at sums and multiples -/

public section

namespace LinearMap.BilinForm

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V] (B : LinearMap.BilinForm R V) (x y : V)

theorem self_smul (c : R) : B (c • x) (c • x) = c ^ 2 * B x x := by simp [sq, mul_assoc]

theorem self_neg : B (-x) (-x) = B x x := by simp

/-- The parallelogram law. -/
theorem self_add_add_self_sub : B (x + y) (x + y) + B (x - y) (x - y) = 2 * B x x + 2 * B y y := by
  simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply]
  ring

variable {B x y}

theorem self_add (symm : B y x = B x y) : B (x + y) (x + y) = B x x + 2 * B x y + B y y := by
  simp only [map_add, LinearMap.add_apply, symm]
  ring

theorem self_sub (symm : B y x = B x y) : B (x - y) (x - y) = B x x - 2 * B x y + B y y := by
  simp only [map_sub, LinearMap.sub_apply, symm]
  ring

theorem self_add_le [LinearOrder R] [IsStrictOrderedRing R] (nonneg : 0 ≤ B (x - y) (x - y)) :
    B (x + y) (x + y) ≤ 2 * B x x + 2 * B y y := by
  linarith [B.self_add_add_self_sub x y]

end LinearMap.BilinForm
