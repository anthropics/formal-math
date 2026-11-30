/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Math.Places
public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.Analysis.Complex.Basic

/-! TRUSTED; no machine here. Complex numbers with rational real and imaginary parts. -/

public section

namespace QL

/-- The field `ℚ(i)`. -/
abbrev QI : Type := QuadraticAlgebra ℚ (-1) 0

instance : Fact (∀ r : ℚ, r ^ 2 ≠ -1 + 0 * r) := ⟨fun r h => by nlinarith [sq_nonneg r]⟩

/-- The complex number `x + y i`. -/
@[expose] noncomputable def QI.toC : QI →+* ℂ where
  toFun w := ⟨w.re, w.im⟩
  map_one' := Complex.ext Rat.cast_one Rat.cast_zero
  map_mul' _ _ := Complex.ext (by simp; ring) (by simp)
  map_zero' := Complex.ext (by simp) (by simp)
  map_add' _ _ := Complex.ext (by simp) (by simp)

/-- The square of the absolute value. -/
@[expose] def QI.sq (w : QI) : ℚ := w.re ^ 2 + w.im ^ 2

/-- `z` is rounded down to `t` binary places. -/
@[expose] def QI.round (t : ℕ) (z : QI) : QI := ⟨toPlaces t z.re, toPlaces t z.im⟩

end QL
