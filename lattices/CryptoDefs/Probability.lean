/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators

/-! Finite probability: rational-mass distributions, expectations `Ex`, `Pr`, `uniform`. Every draw
in this folder is `uniform`; masses need not be, so that a proof outside it can form the law of a function of a uniform
draw and prove that law uniform where it is. -/

namespace Crypto

open Finset

/-- A distribution on a finite type: a nonnegative rational mass on each point, summing to 1. -/
public structure Distribution (α : Type) [Fintype α] : Type where
  /-- The probability of the point `a`. -/
  mass : α → ℚ
  mass_nonneg (a : α) : 0 ≤ mass a
  sum_mass : ∑ a, mass a = 1

/-- `Ex μ f`: the expectation of `f` under `μ` in a characteristic-0 field (`ℚ`, `ℝ`). -/
@[expose] public def Ex {α : Type} [Fintype α] {K : Type} [Field K] [CharZero K] (μ : Distribution α) (f : α → K) : K :=
  ∑ a, (μ.mass a : K) * f a

/-- `Pr μ E`: the probability under `μ` of the event `E` — the expectation of its indicator. -/
@[expose] public def Pr {α : Type} [Fintype α] (μ : Distribution α) (E : α → Prop) [DecidablePred E] : ℚ :=
  Ex μ fun a => if E a then 1 else 0

/-- The uniform distribution: each point has mass `1 / |α|`. -/
@[expose] public def uniform (α : Type) [Fintype α] [Nonempty α] : Distribution α where
  mass _ := 1 / Fintype.card α
  mass_nonneg _ := div_nonneg zero_le_one (Nat.cast_nonneg _)
  sum_mass := by simp [Finset.card_univ]

end Crypto
