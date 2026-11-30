/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Poly.Basic

/-! # Objects that are known but hidden from the program -/

public section

namespace QL

/-- An object that is known but not given to the program. -/
structure Hid (α : Type) : Type where
  val : α

instance {α : Type} : Enc (Hid α) := ⟨fun _ => .nil⟩

/-- One more object, of which `P` is known and which the program is not given. -/
abbrev Ctx.hid (Γ : Ctx) (α : Γ.ι → Type) (P : ∀ i, α i → Prop) : Ctx := Γ.ext (fun i => Hid (α i)) fun i x => P i x.val

variable {Γ Δ : Ctx} {α : Γ.ι → Type} {P : ∀ i, α i → Prop}

theorem Poly.hid {a : ∀ i, Hid (α i)} : Poly Γ a := PolyT.const .nil

/-- The hidden object is known. -/
theorem Ctx.Le.hide {φ : Δ.ι → Γ.ι} (hφ : Δ.Le Γ φ) (x : ∀ j, α (φ j)) (h : ∀ j, P (φ j) (x j)) :
    Δ.Le (Γ.hid α P) fun j => ⟨φ j, ⟨x j⟩, h j⟩ :=
  hφ.cut (α := fun i => Hid (α i)) (x := fun j => ⟨x j⟩) .hid h

theorem Small.hid {P : ∀ i, Hid (α i) → Prop} : Small Γ (fun i => Hid (α i)) P := ⟨_, .const 1, fun _ _ _ => le_rfl⟩

/-- A bound does not depend on a hidden object. -/
theorem PBd.of_hid {n : (Γ.hid α P).ι → ℕ} (h : PBd (Γ.hid α P) n) : Γ.Bdd fun i m => ∀ a ha, n ⟨i, ⟨a⟩, ha⟩ ≤ m :=
  (h.of_ext .hid).imp fun _ _ le a => le ⟨a⟩

end QL
