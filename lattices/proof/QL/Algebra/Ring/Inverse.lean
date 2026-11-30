/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.Data.Rat.Cast.OfScientific

/-! # The inverse that is zero at non-units -/

public section

variable {M : Type*} [MonoidWithZero M] {x y : M}

/-- Where one-sided inverses are two-sided, a right inverse is the inverse. -/
theorem Ring.inverse_eq_of_mul_eq_one [IsDedekindFiniteMonoid M] (h : x * y = 1) : Ring.inverse x = y :=
  Ring.inverse_unit ⟨x, y, h, mul_eq_one_comm.1 h⟩
