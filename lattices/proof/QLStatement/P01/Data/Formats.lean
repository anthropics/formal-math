/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Number.NumberField
public import QLStatement.Base.Lattice.Coordinates
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import QLStatement.Base.Machine.Program
public import QLStatement.Base.Lattice.Given

/-! TRUSTED. Paper 1: number fields as tables. -/

public section

namespace QL.NumberFields

open Crypto NumberField Module

variable {n k : ℕ} {K : Type} [Field K] [NumberField K]

/-- A number field: the `n` matrices of the multiplication table, the `k` matrices of the complex conjugations. -/
abbrev Tables (n k : ℕ) : Type := (Fin n → Matrix (Fin n) (Fin n) ℤ) × (Fin k → Matrix (Fin n) (Fin n) ℤ)

/-- The tables give `K`, with the basis `o` of its ring of integers and the list `c` of its complex conjugations. -/
abbrev Tables.Gives (x : Tables n k) (o : Basis (Fin n) ℤ (𝓞 K)) (c : Fin k ≃ Conjugation K) :
    Prop := IsGiven o c x.1 x.2

/-- Classes of number fields. -/
abbrev Fields : Type 1 := ∀ (K : Type) [Field K] [NumberField K], Prop

end QL.NumberFields
