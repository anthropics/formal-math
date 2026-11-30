/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Machine.Program
public import Mathlib.NumberTheory.Zsqrtd.GaussianInt

/-! TRUSTED. Beyond `PaperDefs/Common/Programs` and `PaperDefs/P01/Notions`: further bounds for steps and qubits
that depend on the input. -/

public section

namespace QL

open Crypto

/-! ## Bounds that depend on the input

Bounds for the steps and for the quantum space (paper 1, Definition 32.1, on the machine: the largest number of qubits
that are held at one time) that depend on the input. -/

section

variable (A : Prog Empty Empty) (ps : List ℕ) (input : List Word)

/-- On `input` no execution that occurs (a branch of positive weight) ever holds more than `s` qubits. -/
@[expose] def QubitsUsed (s : ℝ) : Prop :=
  ∀ fuel, ∀ r ∈ Prog.exec Arity.empty nofun nofun fuel
    (A.atStart ps input),
    r.1.bank.qs.trace.re ≠ 0 → r.1.bank.W ≤ s

/-- MONTE CARLO: at most `N` steps, quantum space at most `s`; the output is `ok` with probability one and `good` with
probability at least `1 - ε`. -/
@[expose] def MonteCarlo (N s : ℝ) (ε : ℚ) {m : ℕ} (ok good : BitVec m → Prop) : Prop :=
  Within A ps input N s fun p => p ok = 1 ∧ 1 - (ε : ℝ) ≤ p good

/-- The number `β` of bits of an input. -/
abbrev bits : ℕ := wordBits * input.length

end

end QL
