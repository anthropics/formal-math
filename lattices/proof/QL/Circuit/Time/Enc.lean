/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Data.Read.Decode
public import QL.Poly.Tactic.Enc.Derive
public import PaperDetails.Common.Calls
public import PaperDetails.Common.Circuit

/-! # Circuits as data -/

public section

namespace QL

derive_enc Circuit.Wire Circuit

variable {Γ : Ctx} {G : Γ.ι → Type} [∀ i, Enc (G i)] {C : ∀ i, Circuit (G i)}

@[poly] theorem Poly.circuit_inputs (hC : Poly Γ C) : Poly Γ fun i => (C i).inputs := (Circuit.polyU_inputs hC).toPoly

theorem Poly.un_circuit_card (hC : Poly Γ C) : PolyU Γ fun i => (C i).card := (Circuit.poly_gates hC).un_length

end QL
