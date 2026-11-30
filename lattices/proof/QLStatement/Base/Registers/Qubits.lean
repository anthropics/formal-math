/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDetails.Common.Qubits

/-! TRUSTED; no machine here. Beyond `PaperDetails/Common/Qubits`: contents of registers, the Hadamard gate,
rotations. -/

public section

namespace QL

open Matrix

/-- The lowest `g` binary digits. -/
@[expose] def Bits.ofNat (g t : ℕ) : Bits g := fun b => if t.testBit b then 1 else 0

/-- The content of a register as a string of Booleans. -/
@[expose] def Bits.toBools {g : ℕ} (x : Bits g) (b : Fin g) : Bool := x b = 1

/-- The content that a string of Booleans spells. -/
@[expose] def Bits.ofBools {g : ℕ} (y : Fin g → Bool) : Bits g := fun b => if y b then 1 else 0

/-- The Hadamard gate. -/
@[expose] noncomputable def Ket.had : Matrix (ZMod 2) (ZMod 2) ℂ := .of fun x y => (√2 : ℂ)⁻¹ * F2.sgn (x * y)

/-- The rotation of a qubit with the cosine `c` and the sine `s`. -/
@[expose] def Ket.rot (c s : ℝ) : Matrix (ZMod 2) (ZMod 2) ℂ :=
  .of fun x y => if x = y then c else if x = 1 then s else -s

end QL
