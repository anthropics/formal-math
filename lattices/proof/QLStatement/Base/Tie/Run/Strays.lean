/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Tie.Run.Trace

/-! TRUSTED. Executions of texts whose calls may go wrong. -/

public section

namespace QL

open Crypto

variable {S : Interface} {E α σ : Type}

/-- The calls whose answers lie in `ans`. -/
@[expose] def Display.within (D : Display S E) (ans : AllowedAnswers S) : Display S E :=
  ⟨fun q l o => D.call q l o ∧ ∀ a ∈ o, ans q a, D.note⟩

/-- Complete rounds of a loop, then events in `Z`. -/
inductive Behavior.After (B : σ → Behavior E (σ ⊕ α)) (Z : σ → List E → Prop) : σ → List E → Prop
  | here {s l} : Z s l → After B Z s l
  | more {s l s' l'} : B s l (some (.inl s')) → After B Z s' l' → After B Z s (l ++ l')

/-- An execution with allowed answers, up to a call whose events are `bad`. -/
@[expose]
def Alg.Strays (D : Display S E) (ans : AllowedAnswers S) (bad : S.Query → List E → Prop) :
    {α : Type} → Alg S α → List E → Prop
  | _, pure _, _ | _, note _, _ => False
  | _, ask q, l => bad q l
  | _, bind t k, l => t.Strays D ans bad l ∨
      ∃ l₁ a l₂, t.Shown (D.within ans) l₁ (some a) ∧ (k a).Strays D ans bad l₂ ∧ l = l₁ ++ l₂
  | _, loop b s, l => Behavior.After (fun s => (b s).Shown (D.within ans)) (fun s => (b s).Strays D ans bad) s l

variable {Ω : Type} {ar : Arity Ω Empty}

/-- The exchanges among events. -/
@[expose]
def Machine.exchanges (es : List (Event ar)) : Transcript ar := es.filterMap fun | .call e => some e | _ => none

/-- As `B`; or the exchanges are `Z`, and then nothing else is asked (the output `none`). -/
@[expose] def Behavior.unless (B : Behavior (Sight ar) α) (Z : Transcript ar → Prop) : Behavior (Sight ar) (Option α) :=
  fun l o => (∃ y, o = some (some y) ∧ B l (some y)) ∨ o = some none ∧ Z (Machine.exchanges (l.map (·.1)))

/-- The exchanges among the events `μ` are the first ones of `goal`. -/
@[expose]
def Toward (goal : Transcript ar) (μ : List (Sight ar)) : Prop := Machine.exchanges (μ.map (·.1)) <+: goal

/-- On the first exchanges of `goal`, which are fair, a call of `t` shows `bad` events. -/
@[expose] def Misled (fair : Exchange ar.inLen ar.outLen → Prop) (D : Display S (Sight ar)) (ans : AllowedAnswers S)
    (bad : S.Query → List (Sight ar) → Prop) (t : Alg S α) (goal : Transcript ar) : Prop :=
  (∀ e ∈ goal, fair e) ∧ ∃ l, t.Strays D ans bad l ∧ Toward goal l

end QL
