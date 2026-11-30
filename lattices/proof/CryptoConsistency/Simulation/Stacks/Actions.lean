/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import CryptoConsistency.Simulation.Commands.Growth
public import CryptoConsistency.Simulation.Requests
public import Mathlib.Logic.Function.Basic

/-! # The lowest layer: push and pop

A control `σ` over stacks `K` of letters `G`, with an input and an output of bits (`StackOp`, `StackState`, `pushPop`).
The operands of a request to the bank are heights of stacks. Control, stacks and letters have to be finite only where a
command becomes a machine. -/

namespace Crypto.Complexity.Stacks

open Function Commands Requests

/-- Actions on stacks. -/
public inductive StackOp (K G σ : Type) : Type where
  /-- change the control -/
  | load (f : σ → σ)
  /-- put a letter on `k` -/
  | push (k : K) (g : σ → G)
  /-- take the top of `k` (`none` if it is empty) into the control -/
  | pop (k : K) (f : σ → Option G → σ)
  /-- take the next input bit into the control -/
  | read (f : σ → Option Bool → σ)
  /-- put a bit in front of the output -/
  | write (b : σ → Bool)
  /-- ask the bank, operand `j` being the height of `ks j`; the control learns the reply -/
  | ask (ks : Fin 3 → K) (ρ : σ → Request (Fin 3)) (f : σ → Bool → σ)

/-- The control, the stacks (top first), the input left, the output so far (latest bit first), and the dialogue with
the bank. -/
@[ext] public structure StackState (K G σ : Type) : Type where
  v : σ
  stk : K → List G
  inp : List Bool
  out : List Bool
  talk : Dialogue := {}

variable {K G σ : Type}

/-- No stack, nor the input or the output, is higher than `h`. -/
@[expose] public def StackState.HeightLe (h : ℕ) (s : StackState K G σ) : Prop :=
  (∀ k, (s.stk k).length ≤ h) ∧ s.inp.length ≤ h ∧ s.out.length ≤ h

/-- The bound may be raised. -/
public theorem StackState.HeightLe.mono {h h' : ℕ} {s : StackState K G σ} (low : s.HeightLe h) (le : h ≤ h') :
    s.HeightLe h' :=
  ⟨fun k => (low.1 k).trans le, low.2.1.trans le, low.2.2.trans le⟩

variable [DecidableEq K]

/-- What the actions do. -/
@[expose, simp] public def StackOp.step : StackOp K G σ → StackState K G σ → StackState K G σ
  | .load f, s => { s with v := f s.v }
  | .push k g, s => { s with stk := update s.stk k (g s.v :: s.stk k) }
  | .pop k f, s => { s with v := f s.v (s.stk k).head?, stk := update s.stk k (s.stk k).tail }
  | .read f, s => { s with v := f s.v s.inp.head?, inp := s.inp.tail }
  | .write b, s => { s with out := b s.v :: s.out }
  | .ask ks ρ f, s => { s with
      v := f s.v (s.talk.reply (ρ s.v)), talk := s.talk.ask ((ρ s.v).map fun j => (s.stk (ks j)).length) }

/-- The layer of stacks. -/
public abbrev pushPop : Layer (StackOp K G σ) σ (StackState K G σ) := ⟨StackState.v, StackOp.step⟩

/-- An action raises the height by at most one. -/
public theorem StackState.HeightLe.step (a : StackOp K G σ) (h : ℕ) (s : StackState K G σ) (low : s.HeightLe h) :
    (a.step s).HeightLe (h + 1) := by
  obtain ⟨stk, inp, out⟩ := low
  cases a <;> refine ⟨fun k => ?_, ?_, ?_⟩ <;> simp only [StackOp.step, update_apply] <;> grind

/-- The height of the stacks, as a size. -/
public abbrev stackHeight : Size (pushPop (K := K) (G := G) (σ := σ)) :=
  ⟨StackState.HeightLe, StackState.HeightLe.mono, StackState.HeightLe.step⟩

end Crypto.Complexity.Stacks
