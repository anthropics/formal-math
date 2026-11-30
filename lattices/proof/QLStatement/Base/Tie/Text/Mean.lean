/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Tie.Text.Basic
public import PaperDetails.Common.Alg.Mean

/-! TRUSTED; no machine here. Beyond `PaperDetails/Common/Alg/Mean`: values that depend on a state, monotone values. -/

public section

open scoped ENNReal

namespace QL

variable {S : Interface} {ω V : Type}

/-- A price is added to a value that depends on a state. -/
instance instAddPrice [HAdd ℝ≥0∞ V V] : HAdd ℝ≥0∞ (ω → V) (ω → V) := ⟨fun x f m => x + f m⟩

/-- `Fn` for oracles with a state, which each call changes. -/
abbrev FnT (S : Interface) (ω : Type) : Type := Fn S (ω → ℝ≥0∞)

variable [CompleteLattice V] [HAdd ℝ≥0∞ V V]

/-- If `f` exceeds `g` by at most `c` on the answers in `ans`, then so does its value. In particular `E q` is monotone
and sees these answers only. -/
structure Fn.Good (E : Fn S V) (ans : AllowedAnswers S) : Prop where
  le : ∀ q (f g : S.Answer q → V) (c : ℝ≥0∞), (∀ a, ans q a → f a ≤ c + g a) → E q f ≤ c + E q g

end QL
