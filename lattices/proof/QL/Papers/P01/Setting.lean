/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.Eight.Isometry.SharpTexts
import QL.P01.Eight.End

/-! # Paper 1: the setting of Part 5 exists -/

/-- A program for sums of four squares, and the circuits of Part 5. -/
public theorem QL.Sharp.exists_good : ∃ (_ : Lagrange.Program) (𝒞 : Circuits), 𝒞.Good :=
  have ⟨s, e, C, runs⟩ := Lagrange.exists_program
  ⟨⟨s.oracle, e, C, runs⟩, exists_circuits (F := ⟨s.oracle, e, C, runs⟩) s e C rfl rfl rfl⟩
