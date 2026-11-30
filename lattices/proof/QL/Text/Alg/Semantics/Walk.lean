/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Text.Walk.Derive
public import QL.Text.Alg.Semantics.Rules

/-! # The rules of `walk` for outputs and queries

The property of the output is passed down the text; a call is passed by a fact on it, else `Out ans u y` is kept. Loops
that need an invariant are left as goals. -/

public section

namespace QL.Alg

variable {S : Interface} {α β : Type} {ans : AllowedAnswers S} {t : Alg S α} {k : α → Alg S β} {P : α → Prop}
  {ok : S.Query → Prop} {c : Prop} {_ : Decidable c}

attribute [text_type] Alg
attribute [text_unfold] AllowedAnswers.add
attribute [text_simp] decide_eq_true_eq
attribute [text_mono] Sure.mono Asks.mono Abides.imp
attribute [text_lift] Sure.of_top Asks.of_top Abides.sure Abides.asks

@[text_rule] theorem Sure.of_out (h : ∀ a, t.Out ans a → P a) : Sure ans t P := h

attribute [text_rule] Sure.ask Asks.loop_forall Asks.note Sure.pure Sure.step Sure.inl Asks.pure Asks.step Asks.tick
  Asks.ask Asks.retry Asks.inl

@[text_rule] theorem Sure.bind' {R : β → Prop} (h : Sure ans t fun a => Sure ans (k a) R) : Sure ans (.bind t k) R :=
  h.bind fun _ => id

attribute [text_rule] Sure.ite Sure.dite

@[text_rule] theorem Sure.pure_ite {a a' : α} (h : c → Sure ans (.pure a) P) (h' : ¬c → Sure ans (.pure a') P) :
    Sure ans (.pure (if c then a else a')) P := by split <;> simp_all

@[text_rule]
theorem Sure.retry' {t : Alg S (Option α)} (h : Sure ans t fun o => o.elim True P) : Sure ans (.retry t) P :=
  .retry fun _ o => h _ o

@[text_rule]
theorem Asks.bind' (h : Asks ans t ok) (h' : Sure ans t fun a => Asks ans (k a) ok) : Asks ans (.bind t k) ok :=
  h.bind h'

attribute [text_rule] Sure.inr Asks.ite Asks.inr

attribute [text_rule] Abides.mk Abides.pure Abides.step Abides.ite Abides.retry Abides.inl Abides.inr

end QL.Alg
