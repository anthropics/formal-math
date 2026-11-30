/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.Data.Nat.Notation

/-! # Oracle interfaces: the widths of classical and coherent names, and their prices apart -/

namespace Crypto

/-- The widths in bits of classical names `Ω` and coherent names `Ξ`. -/
public structure QSig (Ω Ξ : Type) : Type where
  /-- a classical name's query width … -/
  inW : Ω → ℕ
  /-- … and answer width -/
  outW : Ω → ℕ
  /-- a coherent name's input width … -/
  a : Ξ → ℕ
  /-- … and output width -/
  b : Ξ → ℕ

/-- How many qubits a coherent query `x ‖ y` takes. -/
public abbrev QSig.block {Ω Ξ : Type} (Θ : QSig Ω Ξ) (o : Ξ) : ℕ := Θ.a o + Θ.b o

/-- A function for each coherent name. -/
public abbrev QSig.QOracle {Ω Ξ : Type} (Θ : QSig Ω Ξ) : Type := (o : Ξ) → BitVec (Θ.a o) → BitVec (Θ.b o)

/-- Prices of oracle names. -/
public abbrev Prices (Ω Ξ : Type) : Type := Ω ⊕ Ξ → ℕ

/-- A width-preserving map of names. -/
public structure QSig.Hom {Ω Ξ Ω' Ξ' : Type} (Θ : QSig Ω Ξ) (Θ' : QSig Ω' Ξ') : Type where
  call : Ω → Ω'
  qcall : Ξ → Ξ'
  inW_eq : ∀ o, Θ.inW o = Θ'.inW (call o) := by intro; rfl
  outW_eq : ∀ o, Θ.outW o = Θ'.outW (call o) := by intro; rfl
  a_eq : ∀ o, Θ.a o = Θ'.a (qcall o) := by intro; rfl
  b_eq : ∀ o, Θ.b o = Θ'.b (qcall o) := by intro; rfl

public theorem QSig.Hom.block_eq {Ω Ξ Ω' Ξ' : Type} {Θ : QSig Ω Ξ} {Θ' : QSig Ω' Ξ'} (φ : Θ.Hom Θ') (o : Ξ) :
    Θ.block o = Θ'.block (φ.qcall o) := by
  rw [block, φ.a_eq, φ.b_eq]

end Crypto
