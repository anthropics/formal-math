/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Analysis.Growth.Basic
public import QL.Analysis.Growth.Search
public import Mathlib.Tactic.Positivity
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-! # The tactic `growth` -/

public section

namespace QL

attribute [growth] ExpEq.self ExpLe.const ExpLe.add ExpLe.mul
 ExpLe.pow
 ExpEq.two_npow
 Slope.self

macro_rules
  | `(tactic| growth_exp) => `(tactic| first
    | rfl | linarith
    | (simp only [max_self, add_zero, zero_add, mul_zero, zero_mul, mul_one, sub_zero]; first | done | grind)
    | grind)

/-- `growth [h₁, ..]` proves `ExpLe`, `ExpGe`, `ExpEq`, `Slope`, `∀ᶠ x in l, f x ≤ 2 ^ (c * E x)`,
the reverse inequality, `∀ᶠ x in l, f x ≤ g x` or `∃ γ > 0, ∀ᶠ x in l, f x ≤ 2 ^ (-γ * E x)`,
from the rules, the hypotheses and the facts `hᵢ`. -/
syntax "growth" (" [" term,* "]")? : tactic

macro_rules
  | `(tactic| growth) => `(tactic| growth [])
  | `(tactic| growth [$hs,*]) => `(tactic| (
    try simp only [push_cast, real_cast]
    growth_core [$hs,*]))

end QL
