/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.Data.Nat.Notation

/-! # Structured commands over any actions

One language (`Cmd`) serves two layers (`Layer`): numbers and tables above, push and pop below. The control that
tests read may be any type; it has to be finite only where a command becomes a machine. -/

namespace Crypto.Complexity.Commands

/-- Commands with actions `A` and tests on a control `σ`. -/
public inductive Cmd (A σ : Type) : Type where
  | skip
  | act (a : A)
  | seq (c d : Cmd A σ)
  | ite (t : σ → Bool) (c d : Cmd A σ)
  | loop (t : σ → Bool) (c : Cmd A σ)

@[inherit_doc] scoped infixr:60 " ;; " => Cmd.seq

/-- A layer: what tests read of a state, and what actions do to it. -/
public structure Layer (A σ S : Type) : Type where
  ctl : S → σ
  step : A → S → S

variable {A A' σ σ' S : Type}

namespace Cmd

/-- One command after the other. -/
@[expose] public def seqs : List (Cmd A σ) → Cmd A σ
  | [] => skip
  | c :: cs => seq c (seqs cs)

/-- The command for the value of `key`, among the values `l`. -/
@[expose] public def cases {X : Type} [DecidableEq X] (key : σ → X) (code : X → Cmd A σ) : List X → Cmd A σ
  | [] => skip
  | x :: l => ite (key · = x) (code x) (cases key code l)

/-- The length: one for each action, test and skip. -/
@[expose] public def len : Cmd A σ → ℕ
  | skip | act _ => 1
  | seq c d => c.len + d.len
  | ite _ c d => c.len + d.len + 1
  | loop _ c => c.len + 1

/-- The actions that occur in a command. -/
@[expose] public def acts : Cmd A σ → List A
  | skip => []
  | act a => [a]
  | seq c d | ite _ c d => c.acts ++ d.acts
  | loop _ c => c.acts

/-- Each action replaced by a command of a lower layer, whose control `π` reads as this one's. -/
@[expose] public def bind (π : σ' → σ) (f : A → Cmd A' σ') : Cmd A σ → Cmd A' σ'
  | skip => skip
  | act a => f a
  | seq c d => seq (c.bind π f) (d.bind π f)
  | ite t c d => ite (t ∘ π) (c.bind π f) (d.bind π f)
  | loop t c => loop (t ∘ π) (c.bind π f)

/-- The command has no loop: it is a line, possibly with branches. -/
@[expose] public def loopFree : Cmd A σ → Bool
  | skip | act _ => true
  | seq c d | ite _ c d => c.loopFree && d.loopFree
  | loop .. => false

/-- The effect of a command without loops. -/
@[expose] public def eval (M : Layer A σ S) : Cmd A σ → S → S
  | skip, s | loop .., s => s
  | act a, s => M.step a s
  | seq c d, s => d.eval M (c.eval M s)
  | ite t c d, s => if t (M.ctl s) then c.eval M s else d.eval M s

/-- A sequence is a line if its members are. -/
@[simp] public theorem loopFree_seqs {cs : List (Cmd A σ)} : (seqs cs).loopFree = cs.all loopFree := by
  induction cs <;> simp [seqs, loopFree, *]

end Cmd

end Crypto.Complexity.Commands
