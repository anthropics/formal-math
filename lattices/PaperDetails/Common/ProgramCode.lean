/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDetails.Common.ProgramTable
public import PaperDetails.Common.Gates

/-! How the description of a program is written, so that it can be the input of another program. `DescribesAt T num P k`
says that the list number `k` of the table `T` describes `P`. -/

@[expose] public section

namespace QL

open Crypto Prog

/-! A word is written as a number; an operation and a kind of instruction as their numbers in unary. -/

instance instEncBitVec {n : ℕ} : Enc (BitVec n) := ⟨fun x => enc x.toNat⟩
instance instEncOp : Enc Op := ⟨fun f => enc (unary f.ctorIdx)⟩

namespace ProgramTable

instance instEncKind : Enc Kind := ⟨fun t => enc (unary t.ctorIdx)⟩

/-- The tuple of the fields. -/
instance encPort : Enc Port := ⟨fun x => enc (x.queryWidth, x.answerWidth, x.text, x.pass)⟩

/-- The tuple of the fields. -/
instance encIns : Enc Instruction :=
  ⟨fun x => enc (x.kind, x.a, x.b, x.c, x.d, x.e, x.f, x.word, x.op, x.ports, x.gate, x.registers)⟩

/-- The list number `k` describes `P`; only some oracles have numbers. -/
def IsListed (T : Table) {Ω Ξ : Type} (num : Ω ⊕ Ξ → Option ℕ) (P : Prog Ω Ξ) (k : ℕ) : Prop :=
  ∃ l, T[k]? = some l ∧ Describes T num P l

/-- The list number `k` of the table describes the program `P`. -/
def DescribesAt (T : Table) {Ω : Type} (num : Ω → ℕ) (P : Prog Ω Empty) (k : ℕ) : Prop := IsListed T (numbers num) P k

end ProgramTable

end QL
