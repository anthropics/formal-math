/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Tie.Text.Basic

/-! TRUSTED; no machine here. Outputs, calls and records of all executions of a text; "for every oracle" is `ans =
⊤`. -/

public section

namespace QL.Alg

variable {S : Interface} {α σ : Type}

/-- The state `s'` is reached from `s` by rounds of `b`. -/
abbrev Reach (ans : AllowedAnswers S) (b : σ → Alg S (σ ⊕ α)) : σ → σ → Prop :=
  Relation.ReflTransGen fun s s' => (b s).Out ans (.inl s')

/-- Some execution with answers in `ans` makes the call `q`. -/
@[expose] def Asked (ans : AllowedAnswers S) (q : S.Query) : {α : Type} → Alg S α → Prop
  | _, pure _ => False
  | _, note _ => False
  | _, ask q' => q = q'
  | _, bind t k => t.Asked ans q ∨ ∃ a, t.Out ans a ∧ (k a).Asked ans q
  | _, loop b s => ∃ s', Reach ans b s s' ∧ (b s').Asked ans q

/-- In every execution with answers in `ans`, every output satisfies `P`. -/
@[expose] def Sure (ans : AllowedAnswers S) (t : Alg S α) (P : α → Prop) : Prop := ∀ a, t.Out ans a → P a

/-- In every execution with answers in `ans`, every call is made on a query that satisfies `ok`. -/
@[expose] def Asks (ans : AllowedAnswers S) (t : Alg S α) (ok : S.Query → Prop) : Prop := ∀ q, t.Asked ans q → ok q

/-- Some execution with answers in `ans` records the value `v`. -/
@[expose] def Noted (ans : AllowedAnswers S) (v : BinaryTree) : {α : Type} → Alg S α → Prop
  | _, pure _ => False
  | _, note v' => v = v'
  | _, ask _ => False
  | _, bind t k => t.Noted ans v ∨ ∃ a, t.Out ans a ∧ (k a).Noted ans v
  | _, loop b s => ∃ s', Reach ans b s s' ∧ (b s').Noted ans v

/-- In every execution with answers in `ans`, every value that is recorded satisfies `P`. -/
@[expose] def Notes (ans : AllowedAnswers S) (t : Alg S α) (P : BinaryTree → Prop) : Prop := ∀ v, t.Noted ans v → P v

end QL.Alg
