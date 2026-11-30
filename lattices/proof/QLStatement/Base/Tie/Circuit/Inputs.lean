/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Tie.Circuit.Stages

/-! TRUSTED; no machine here. Circuits that take an input. -/

public section

namespace QL

/-- A circuit that takes an input: on the input `x`, which is given by the bits `bits x`, it is the circuit `R x`. It is
to be run on `input`. -/
structure InputTrial (Y : Type) : Type 1 where
  X : Type
  bits : X → List Bool
  R : X → Trial Y
  input : X
  /-- what is computed on the way is to be erased from the qubits that remain at the end -/
  erases : Prop

variable {α X Y Z : Type}

/-- A circuit without input; nothing is asked of what it leaves on the qubits that remain at the end. -/
@[expose] def Trial.closed (R : Trial Y) : InputTrial Y := ⟨Unit, fun _ => [], fun _ => R, (), False⟩

/-- The circuit for the parameters `p`, whose inputs form the type `X`, on the input `x`; the register holds the
parameters and the input. -/
@[expose] def InputTrial.of [Enc α] [Enc X] (p : α) (R : X → Trial Y) (x : X) : InputTrial Y :=
  ⟨X, fun x => (enc (p, x)).prefixCode, R, x, True⟩

/-- A classical step on the output. -/
@[expose] def InputTrial.map (F : InputTrial Y) (f : Y → Z) : InputTrial Z := { F with R x := (F.R x).map f }

/-- If the circuit erases, then at the end, for all inputs and outcomes, a qubit holds a bit of the input or one of the
bits that are kept, always the same one, or a constant. In every circuit, each of the qubits `gone` that have been
discarded on the way holds one of the bits that are kept, always the same one, or a constant. -/
@[expose] def InputTrial.Erased (F : InputTrial Y) {Λ ι κ : Type} (bit : Λ → ι → Bool) (gone : Λ → κ → Bool)
    (lay : Layout Λ fun x => (F.R x).T) : Prop :=
  let kept (t : Σ x, (F.R x).T) := (F.R t.1).kept t.2
  (F.erases → Only bit (fun t => Trial.both ((F.bits t.1).getD ·.2 false) (kept t)) ⊤ lay) ∧ Only gone kept ⊤ lay

/-- At the end the input is where it was written: `bit s k` is the qubit of the input register with the number `k`. -/
@[expose] def InputTrial.Stays (F : InputTrial Y) {Λ : Type} (bit : Λ → ℕ → Bool) (lay : Layout Λ fun x => (F.R x).T) :
    Prop := ∀ t, ∀ s ∈ lay t, ∀ k < (F.bits t.1).length, bit s k = (F.bits t.1).getD k false

end QL
