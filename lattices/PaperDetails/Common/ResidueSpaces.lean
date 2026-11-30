/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.Data.Matrix.Basic

/-! # Residue spaces of modules (paper 1) -/

@[expose] public section

namespace QL

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V] (q : Ideal R) (U : Submodule R V)

/-- The space `U/𝔭U` over `𝒪/𝔭`, for the ideal `𝔭 = q`. -/
abbrev Residue : Type _ := U ⧸ q • (⊤ : Submodule R U)

/-- For Definition 24.2: the preimage `U_S` in `U` of a subspace `S` of `U/𝔭U`, as a module. -/
def Residue.preimage (S : Submodule (R ⧸ q) (Residue q U)) : Submodule R V :=
  ((S.restrictScalars R).comap (q • (⊤ : Submodule R U)).mkQ).map U.subtype

namespace Residue

variable {q U} {S : Submodule (R ⧸ q) (Residue q U)}

/-- The members of `U_S` are the members of `U` whose classes lie in `S`. -/
theorem mem_preimage {x : V} : x ∈ preimage q U S ↔ ∃ h : x ∈ U, Submodule.Quotient.mk ⟨x, h⟩ ∈ S :=
  ⟨fun ⟨y, hy, e⟩ => e ▸ ⟨y.2, hy⟩, fun ⟨h, hx⟩ => ⟨⟨x, h⟩, hx, rfl⟩⟩

/-- `U_S` lies in `U`. -/
theorem preimage_le : preimage q U S ≤ U := fun _ hx => (mem_preimage.1 hx).1

end Residue

end QL
