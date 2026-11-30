/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.Algebra.Order.Ring.Rat
public import Mathlib.Data.List.Sort

/-! TRUSTED; no machine here. The median. -/

public section

/-- The median of a list of rational numbers. -/
@[expose] def QL.median (l : List ℚ) : ℚ := (l.insertionSort (· ≤ ·)).getD (l.length / 2) 0
