/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Tie.Run.Trace

/-! TRUSTED. The number of qubits of a quantum algorithm in the sense of paper 1, Definition A.8: the largest number of
qubits of the circuits that it executes, each on fresh qubits, no qubit being used again. -/

public section

namespace QL

open Crypto

/-- A circuit begins when the machine, holding no qubit, takes some. Its qubits are all those that are taken until the
next one begins, and one more for each measurement, since a measured qubit that is used again counts as a new one. The
largest number, if `n` have been counted for the circuit that is under way. -/
@[expose] def circuitQubits {Ω : Type} {ar : Arity Ω Empty} : (n : ℕ) → List (Event ar) → ℕ
  | n, [] => n
  | n, .act (.fresh 0 k) :: l => max n (circuitQubits k l)
  | n, .act (.fresh _ k) :: l => circuitQubits (n + k) l
  | n, .act (.read ..) :: l => circuitQubits (n + 1) l
  | n, _ :: l => circuitQubits n l

/-- Told `ps` and given `input`, on every branch that occurs, `P` executes circuits of at most `s` qubits. -/
@[expose] def CircuitQubits (P : Prog Empty Empty) (ps : List ℕ) (input : List Word) (s : ℝ) : Prop :=
  ∀ P', silence P' = P → ∀ O (r : BitVec 0) es, Occurs .empty ⊤ ps input P' O r es → circuitQubits 0 es ≤ s

end QL
