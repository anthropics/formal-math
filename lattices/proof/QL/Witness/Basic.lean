/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Tactic.Small

/-! # Witnesses that are data -/

public section

namespace QL

/-- There is a witness that is DATA (a program, a constant): the command `extract` reads it off the proof. -/
inductive DEx {α : Type} (p : α → Prop) : Prop
  | intro (w : α) (h : p w) : DEx p

@[inherit_doc DEx] notation3 "∃ᵈ "(...)", "r:(scoped p => DEx p) => r

theorem DEx.imp {α : Type} {p q : α → Prop} (h : ∀ a, p a → q a) : DEx p → DEx q := fun ⟨w, hw⟩ => ⟨w, h w hw⟩

theorem DEx.exists {α : Type} {p : α → Prop} : DEx p → ∃ a, p a := fun ⟨w, hw⟩ => ⟨w, hw⟩

end QL
