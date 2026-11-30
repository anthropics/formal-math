/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Tie.Text.Chance

/-! TRUSTED; no machine here. Numbers of calls; expected numbers of calls and rounds, conditionally on the history. -/

public section

open scoped ENNReal

namespace QL

variable {S : Interface} {α : Type}

/-- The prices of the calls and rounds up to the end `x`, and `f` at the output. -/
@[expose] noncomputable def Run.cost (p : S.Query → ℝ≥0∞) (τ : ℝ≥0∞) (f : α → ℝ≥0∞) (x : Run S α) : ℝ≥0∞ :=
  (x.history.map fun e => p e.1).sum + x.rounds * τ + x.out.elim 0 f

/-- For every oracle whose answers have laws in `L`, and after every history, the expectation of (the prices `p` of the
calls of `t`) + `τ` · (the rounds of its loops) + `f` (output) is at most `T`, wherever the execution is cut.
Here and below nothing is said if some query has no law, or no answer. -/
@[expose] def Alg.Expects (L : Laws S) (p : S.Query → ℝ≥0∞) (τ : ℝ≥0∞) (t : Alg S α) (f : α → ℝ≥0∞) (T : ℝ≥0∞) : Prop :=
  ∀ O : S.Oracle, (∀ h q, O h q ∈ L q) → ∀ n h r,
    ∑' x, t.run O n h r x * x.cost p τ f ≤ (h.map fun e => p e.1).sum + r * τ + T

/-- With every oracle whose answers lie in `ans`, the algorithm makes at most `N` calls, all of them `ok`. -/
@[expose] def Alg.CallsAtMost (t : Alg S α) (ans : AllowedAnswers S) (N : ℕ) (ok : S.Query → Prop) : Prop :=
  ∀ O : S.Oracle, (∀ h q, ∀ a ∈ (O h q).support, ans q a) → ∀ n, ∀ x ∈ (t.run O n [] 0).support,
    x.history.length ≤ N ∧ ∀ e ∈ x.history, ok e.1

end QL
