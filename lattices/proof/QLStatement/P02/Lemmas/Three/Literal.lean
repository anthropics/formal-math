/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Routines.Chain

/-! TRUSTED; no machine here. Paper 2, Definition 19.3 and step 2 of Algorithm 19.5 with an output register whose basis
is `𝔾`. The qubits of this register hold an element of `O`, which `pt` identifies with a point of `𝔾`; `W` is the work
register. States are given by their amplitudes. -/

public section

namespace QL.P02

namespace Decoder

open Matrix

variable {k l : ℕ} {O W : Type}

/-- The basis states of the error, input, output and work registers. -/
abbrev Full (k l : ℕ) (W : Type) : Type := Coefficients k × Coset k l × Coefficients k × W

/-- A classical reversible gate: `|x⟩ ↦ |e x⟩`. -/
@[expose] def gate (e : Equiv.Perm (Full k l W)) (f : Full k l W → ℂ) : Full k l W → ℂ := f ∘ e.symm

variable (x₀ : Coefficients k)

/-- The coset `x₀ + X^*` is added to the input. -/
@[expose] def addInput : Equiv.Perm (Full k l W) := (Equiv.refl _).prodCongr (move x₀)

/-- `x₀` is subtracted from the output. -/
@[expose] def subOutput : Equiv.Perm (Full k l W) :=
  (Equiv.refl _).prodCongr ((Equiv.refl _).prodCongr ((Equiv.subRight x₀).prodCongr (.refl W)))

/-- The output register is subtracted from the error register. -/
@[expose] def subError : Equiv.Perm (Full k l W) where
  toFun x := (x.1 - x.2.2.1, x.2)
  invFun x := (x.1 + x.2.2.1, x.2)
  left_inv _ := by simp
  right_inv _ := by simp

variable (pt : O → Coefficients k)

/-- The basis state in which the qubits of the output register hold `x.2.1`. -/
@[expose] def place (x : Coset k l × O × W) : Coset k l × Coefficients k × W := (x.1, pt x.2.1, x.2.2)

/-- The state with the amplitudes `g` on the points that the qubits can hold, and `0` outside. -/
@[expose] noncomputable def spread (g : Coefficients k → Coset k l × O × W → ℂ) : Full k l W → ℂ := fun x =>
  Function.extend (place pt) (g x.1) 0 x.2

variable [Fintype O] [Fintype W]

/-- The circuit `M` acts as the identity if the output register holds a point outside the range of `pt`. -/
@[expose] noncomputable def onFull (M : Matrix (Coset k l × O × W) (Coset k l × O × W) ℂ) (f : Full k l W → ℂ) :
    Full k l W → ℂ := fun x => Function.extend (place pt) (M *ᵥ fun y => f (x.1, place pt y)) (fun y => f (x.1, y)) x.2

variable [DecidableEq O] [DecidableEq W] (D : Decoder k l (O × W))

/-- The map `U_(x₀)` of Algorithm 19.5. -/
@[expose] noncomputable def shifted (f : Full k l W → ℂ) : Full k l W → ℂ :=
  gate (addInput x₀).symm (gate (subOutput x₀) (onFull pt D.U (gate (addInput x₀) f)))

/-- Its inverse. -/
@[expose] noncomputable def shiftedInv (f : Full k l W → ℂ) : Full k l W → ℂ :=
  gate (addInput x₀).symm (onFull pt D.Uᴴ (gate (subOutput x₀).symm (gate (addInput x₀) f)))

end Decoder

end QL.P02
