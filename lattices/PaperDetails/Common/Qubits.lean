/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Group.AddChar
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-! Registers of qubits, vectors over `𝔽₂`, Hadamard gates. -/

@[expose] public section

namespace QL

open Matrix

/-- A register of `n` qubits. -/
abbrev Bits (n : ℕ) : Type := Fin n → ZMod 2

/-- The number whose binary digits, the lowest first, a register holds. -/
def Bits.val {g : ℕ} (x : Bits g) : ℕ := ∑ b, (x b).val * 2 ^ (b : ℕ)

namespace F2

/-- Vectors of length `D` over the field with two elements: the contents of a register of `D` qubits. -/
abbrev V (D : ℕ) : Type := Bits D

/-- The sign `(-1)^b` of a bit. -/
def sgn : AddChar (ZMod 2) ℤ where
  toFun b := if b = 0 then 1 else -1
  map_zero_eq_one' := rfl
  map_add_eq_mul' := by decide

/-- The vectors that pair to zero with every member of a family. -/
def orth {ι : Type} {D : ℕ} (y : ι → V D) : Submodule (ZMod 2) (V D) := LinearMap.ker (Matrix.of y).mulVecLin

/-- Hadamard gates on `n` qubits. -/
noncomputable def walsh (n : ℕ) : Matrix (V n) (V n) ℂ := .of fun x y => (√2 : ℂ)⁻¹ ^ n * sgn (x ⬝ᵥ y)

end F2

end QL
