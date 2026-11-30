/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import ConsistencyDefs.Circuits
import CryptoConsistency.MachineToTuring.Programs
import CryptoConsistency.Models.Circuits
import CryptoConsistency.TuringToMachine.InTime

/-! # Uniform families of circuits are those whose descriptions the machine prints -/

namespace Crypto.Complexity.TM2.Uniform

variable {C : ℕ → QCirc}

/-- It is enough that the machine computes the description from any input of length `n`. -/
public theorem of_length (h : Machine.PolyTimeStr fun x => (C x.length).descBits) : Uniform C :=
  have ⟨A⟩ := MachineToTuring.polyTimeStr h
  ⟨{ A.toTM2ComputableAux with
    time := A.time
    outputsFun n := by simpa only [id, List.length_replicate] using A.outputsFun (.replicate n true) }⟩

/-- A polynomial-time string function of the machine maps `1ⁿ` to the description of `C n`. -/
public theorem exists_printer (h : Uniform C) :
    ∃ f, Machine.PolyTimeStr f ∧ ∀ n, f (List.replicate n true) = (C n).descBits :=
  have ⟨A⟩ := h
  have ⟨c, halts⟩ := exists_exponent A
  (TuringToMachine.exists_stopped A.toTM2ComputableAux c).imp fun _ => .imp_right fun same n => same _ _ (halts n)

/-- The descriptions are polynomially long, and so the circuits small. -/
public theorem exists_size_le (h : Uniform C) : ∃ c, ∀ n, (C n).size ≤ poly c n :=
  have ⟨_, ⟨_, c, _, _, out⟩, desc⟩ := h.exists_printer
  ⟨c, fun n => (C n).size_le_length_descBits.trans <| by
    simpa only [desc, List.length_replicate] using (out (.replicate n true)).short⟩

end Crypto.Complexity.TM2.Uniform
