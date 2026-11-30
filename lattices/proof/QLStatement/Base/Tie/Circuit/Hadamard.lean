/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Registers.Qubits
public import QLStatement.Base.Tie.Circuit.Computed

/-! TRUSTED; no machine here. Paper 1: the controlled Hadamard gate in printed circuits (proofs of Lemmas A.11 and
32.2). -/

public section

namespace QL.Staged

/-- The controlled Hadamard gate of Definition A.8 (`mat_controlledHadamard`), on a control and a target qubit. -/
@[expose] noncomputable def controlledHadamard : Staged (Bool × ZMod 2) (Bool × ZMod 2) :=
  tidy (step (Ket.ctl fun c => if c then Ket.had else 1))

/-- A Hadamard gate that is applied if `c` holds: the bit `c` is computed into a fresh qubit, which is the control of a
controlled Hadamard gate, is still held after it, and is uncomputed. -/
@[expose] noncomputable def hadamardIf (c : Bool) : Staged (ZMod 2) (ZMod 2) :=
  through (c, ·) (holds (enc ·.1) ⨾ controlledHadamard ⨾ holds (enc ·.1))

end QL.Staged
