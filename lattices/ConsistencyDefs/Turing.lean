/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import CryptoDefs.Notions
public import Mathlib.Computability.Language
public import Mathlib.Computability.TuringMachine.Computable

/-! # The textbook classes on Turing machines

The machines are Mathlib's multi-stack machines (`TM2`); strings of bits are given to them as they are. -/

namespace Crypto.Complexity.TM2

open Turing Classical

/-- A Turing machine computes `f` in polynomial time. -/
@[expose] public def PolyTimeStr (f : List Bool → List Bool) : Prop :=
  Nonempty (TM2ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool) f)

/-- On the input `x` the Turing machine prints `y` within `T` steps, and no stack is ever higher than `S`. -/
public structure Outputs (A : TM2ComputableAux Bool Bool) (x y : List Bool) (T S : ℕ) : Prop where
  halts : Nonempty (TM2OutputsInTime A.tm (x.map A.inputAlphabet.symm) (some (y.map A.outputAlphabet.symm)) T)
  low : ∀ cfg, StateTransition.Reaches A.tm.step (initList A.tm (x.map A.inputAlphabet.symm)) cfg →
    ∀ k, (cfg.stk k).length ≤ S

/-- A Turing machine computes `f`, and its stacks (so its output too) stay polynomially short; the time is free. -/
@[expose] public def PolySpaceStr (f : List Bool → List Bool) : Prop :=
  ∃ (A : TM2ComputableAux Bool Bool) (c : ℕ), ∀ x : List Bool, ∃ T, Outputs A x (f x) T (poly c x.length)

/-- P: the machine prints in polynomial time the one bit that says whether the input is in the language. -/
@[expose] public def P : Set (Language Bool) := {L | PolyTimeStr fun x => [decide (x ∈ L)]}

/-- BPP: a language in P, asked about the input followed by polynomially many random bits, is right with
probability ⅔. -/
@[expose] public def BPP : Set (Language Bool) :=
  {L | ∃ K ∈ P, ∃ c, ∀ x : List Bool,
    2 / 3 ≤ Pr (uniform (Fin (poly c x.length) → Bool)) fun r => x ++ List.ofFn r ∈ K ↔ x ∈ L}

/-- PSPACE: as P, in polynomial space. -/
@[expose] public def PSPACE : Set (Language Bool) := {L | PolySpaceStr fun x => [decide (x ∈ L)]}

end Crypto.Complexity.TM2
