/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDefs.Common.Circuits
public import CryptoDefs.Problem
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Nat.Bitwise
public import Mathlib.RingTheory.Algebraic.Defs
public import Mathlib.LinearAlgebra.UnitaryGroup

/-! # Paper 1: a set of gates with one further gate -/

@[expose] public section

namespace QL.GateSet

open Crypto Matrix

variable (𝒢 : GateSet) {l : ℕ} (V : unitaryGroup (BitVec l) ℂ)

/-- The gate `V` (number 0), its inverse (number 1), and the gates of `𝒢`. -/
def adjoin : GateSet where
  card := 𝒢.card + 2
  arity
    | ⟨0, _⟩ | ⟨1, _⟩ => l
    | ⟨g + 2, h⟩ => 𝒢.arity ⟨g, Nat.lt_of_add_lt_add_right h⟩
  mat
    | ⟨0, _⟩ => V.1
    | ⟨1, _⟩ => (star V).1
    | ⟨_ + 2, _⟩ => 𝒢.mat _
  unitary
    | ⟨0, _⟩ => V.2
    | ⟨1, _⟩ => (star V).2
    | ⟨_ + 2, _⟩ => 𝒢.unitary _

variable {𝒢} in
/-- A gate of `𝒢` as a gate of the larger set. -/
def old {n : ℕ} (p : Placed n 𝒢.Gate) : Placed n (𝒢.adjoin V).Gate :=
  ⟨⟨p.gate.1 + 2, Nat.add_lt_add_right p.gate.2 2⟩, p.qubit, p.distinct⟩

end QL.GateSet
