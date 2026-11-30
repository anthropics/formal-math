/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Tie.Text.Calls

/-! TRUSTED; no machine here. A loop of a text is named by its position. The log of an execution, or of an initial part
of one, records when a loop is entered and when a round of it ends without an output, so that another round follows. -/

public section

namespace QL.Alg

/-- A step into a text: to the first statement, to the rest after it, to the body of a loop. -/
inductive Dir : Type
  | first | rest | body
deriving @[expose] DecidableEq

/-- What is recorded of a loop: it is entered; a round ends and another one follows. -/
inductive Mark : Type
  | enter | again
deriving @[expose] DecidableEq

/-- An entry of a log: the position of a loop, and what happens to it. -/
abbrev Entry : Type := List Dir × Mark

/-- The log of a part of a text, as a log of the text. -/
@[expose] def under (d : Dir) (l : List Entry) : List Entry := l.map fun e => (d :: e.1, e.2)

variable {S : Interface} {α σ : Type}

/-- The rounds of a loop from the state `s` on, if `R s l o` describes the executions of the body (`Behavior.Rounds`
with the places of the records). -/
inductive LogRounds (R : σ → List Entry → Option (σ ⊕ α) → Prop) : σ → List Entry → Option α → Prop
  | within {s l} : R s l none → LogRounds R s (under .body l) none
  | stop {s l a} : R s l (some (.inr a)) → LogRounds R s (under .body l) (some a)
  | more {s l s' l' o} : R s l (some (.inl s')) → LogRounds R s' l' o →
      LogRounds R s (under .body l ++ ([], .again) :: l') o

/-- `t.Logs ans l o`: `l` is the log of an execution of `t` with answers in `ans` that returns `a` (`o = some a`), or of
an initial part of an execution, terminating or not (`o = none`). -/
@[expose] def Logs (ans : AllowedAnswers S) : {α : Type} → Alg S α → List Entry → Option α → Prop
  | _, pure a, l, o => l = [] ∧ ∀ b, o = some b → b = a
  | _, note _, l, o => l = [] ∧ ∀ b, o = some b → b = ()
  | _, ask q, l, o => l = [] ∧ ∀ b, o = some b → ans q b
  | _, bind t k, l, o => (∃ l₁, t.Logs ans l₁ none ∧ l = under .first l₁ ∧ o = none) ∨
      ∃ l₁ a l₂, t.Logs ans l₁ (some a) ∧ (k a).Logs ans l₂ o ∧ l = under .first l₁ ++ under .rest l₂
  | _, loop b s, l, o => ∃ l', LogRounds (fun s => (b s).Logs ans) s l' o ∧ l = ([], .enter) :: l'

/-- `t.Part ans p u`: in some execution with answers in `ans` the text `u` is executed at the position `p` of `t`. -/
@[expose] def Part (ans : AllowedAnswers S) : {α : Type} → Alg S α → List Dir → (Σ β, Alg S β) → Prop
  | _, t, [], u => u = ⟨_, t⟩
  | _, bind t _, .first :: p, u => t.Part ans p u
  | _, bind t k, .rest :: p, u => ∃ a, t.Out ans a ∧ (k a).Part ans p u
  | _, loop b s, .body :: p, u => ∃ s', Reach ans b s s' ∧ (b s').Part ans p u
  | _, _, _, _ => False

end QL.Alg
