/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDefs.Common.Circuits

/-! The gates of the machine as a set of gates. -/

@[expose] public section

namespace QL

open Crypto Matrix

/-- The gates of the machine; a phase gate (S, T) counts as controlled by its qubit. -/
@[default_instance] instance Gates.machine : Gates Gate where
  arity := Gate.numQubits
  control
    | .x, _ | .h, _ => false
    | .s, _ | .t, _ => true
    | .cnot, j => j.1 < 1
    | .ccx, j => j.1 < 2

/-- Their matrices. -/
noncomputable instance Gates.matMachine : Gates.Matrices Gate := ⟨Gate.mat⟩

/-- The number of a gate of the machine. -/
def Gates.number : Gate → ℕ
  | .x => 0 | .h => 1 | .s => 2 | .t => 3 | .cnot => 4 | .ccx => 5

/-- A gate of the machine is written as its number. -/
instance Gates.encMachine : Enc Gate := ⟨fun g => enc (number g)⟩

end QL
