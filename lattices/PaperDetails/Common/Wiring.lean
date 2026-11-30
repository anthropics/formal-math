/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.Algebra.Group.Nat.Defs
public import Mathlib.Data.Nat.Log
public import Mathlib.Probability.Distributions.Uniform
public import Batteries.Data.BitVec.Basic
public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Data.FinEnum
public import PaperDetails.Common.Circuit

/-! The wire of an input of a circuit. -/

@[expose] public section

namespace QL

namespace Circuit

/-- The input `i` of `n`, or the constant 0. -/
def slot (n i : ℕ) : Wire := if i < n then .input i else .const false

end Circuit

end QL
