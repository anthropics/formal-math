/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Data.ZModule.Subgroup

/-! # Small subgroups -/

public section

namespace QL

open Module Matrix

variable {Γ : Ctx} {V : Γ.ι → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module ℚ (V i)] [∀ i, QCoord (V i)]
  [∀ i, Enc (V i)] {b c m : Γ.ι → ℕ} {X : ∀ i, Submodule ℤ (V i)}

variable [PCoord V] (h0 : Poly Γ fun i => (0 : V i)) (hd : PBd Γ fun i => QCoord.dim (V i))
include h0 hd

/-- A group with a small denominator whose space is spanned by short vectors of the group is small. -/
theorem Small.subgroup (hb : PBd Γ b) (hc : PBd Γ c) : Small Γ (fun i => Submodule ℤ (V i)) fun i X =>
    X.FG ∧ zDen X ≤ 2 ^ b i ∧ ∃ s : Set (V i), s ⊆ X ∧ (X : Set (V i)) ⊆ Submodule.span ℚ s ∧
      ∀ x ∈ s, ∀ j, |qcoord x j| ≤ 2 ^ c i :=
  (of_zBasis h0 hd hb (by poly)).mono fun _ _ ⟨hX, hb, _, hs, h, hc⟩ => ⟨hX, hb, abs_zBasis_le_of_span hX hb hs h hc⟩

end QL
