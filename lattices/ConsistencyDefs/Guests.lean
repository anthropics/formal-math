/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import CryptoDefs.Foundations

/-! # A guest seen alone -/

namespace Crypto.Complexity

open Prog

variable {Ω Ξ : Type}

/-- The next instruction calls an oracle of the run, classically or coherently; a coherent call may be ill-formed. -/
@[expose] public def AtOracleCall {χ : Type} (c : Control Ω Ξ χ) : Prop :=
  (∃ o r o', c.a.prog.at? c.a.pc = some (.call (.name o) r) ∧ c.a.names o = .oracle o') ∨
    ∃ o r o', c.a.prog.at? c.a.pc = some (.qcall o r) ∧ c.a.qnames o = .oracle o'

/-- Run as the outermost program, from the store `G` and `k` fresh qubits, `A` halts or comes to a call of an oracle
within `T` transitions, along every branch `s`. -/
@[expose] public def HaltsOrAsks [DecidableEq Ω] [DecidableEq Ξ] (A : Prog Ω Ξ) (k : ℕ) (G : Store) (T : ℕ) : Prop :=
  ∀ (ar : Arity Ω Ξ) (O : Oracle ar) (R : QOracle ar) (s : ℕ → Cfg Ω Ξ (Transcript ar)),
    s 0 = ⟨⟨⟨A, 0, id, k, 0, .oracle, .oracle⟩, [], [G], []⟩, ⟨k, .basis 0⟩⟩ →
      (∀ i, s (i + 1) ∈ (step ar O R (s i)).map (·.1)) → ∃ i ≤ T, (s i).Final ∨ AtOracleCall (s i).toControl

end Crypto.Complexity
