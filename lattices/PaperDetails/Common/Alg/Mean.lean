/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDetails.Common.Alg.Basic
public import Mathlib.Basic.ENNReal.Basic

/-! The mean value of a text: the expected prices of its calls and rounds plus the expectation of a function of the
output, if the calls are valued as `E` says. Values `V` are numbers, or numbers that depend on a state. -/

@[expose] public section

open scoped ENNReal

namespace QL

variable {S : Interface} {V : Type}

/-- For each query, a bound for (the price of the call) + (the expectation of a function of the answer). -/
abbrev Fn (S : Interface) (V : Type := ℝ≥0∞) : Type := ∀ q, (S.Answer q → V) → V

variable [CompleteLattice V] [HAdd ℝ≥0∞ V V]

/-- The bound for the expected cost plus the expectation of `f` at the output; a round of a loop costs `τ`, a record
nothing. A loop has the least value that covers one round and what follows it, so an execution that does not end
contributes its cost only, which is nothing for `τ = 0`: that a text ends is said beside a bound for its mean. -/
noncomputable def Alg.mean (E : Fn S V) (τ : ℝ≥0∞) : {α : Type} → Alg S α → (α → V) → V
  | _, pure a, f => f a
  | _, note _, f => f ()
  | _, ask q, f => E q f
  | _, bind t k, f => t.mean E τ fun a => (k a).mean E τ f
  | _, loop b s, f => ⨅ (X : _ → V) (_ : ∀ s, τ + (b s).mean E τ (Sum.elim X f) ≤ X s), X s

end QL
