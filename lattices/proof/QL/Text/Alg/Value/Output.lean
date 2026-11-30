/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Text.Alg.Value.Det
import QL.Text.Alg.Value.Always
import QL.Text.Alg.Loops.Tab
public import QL.Text.Alg.Semantics.Walk

/-! # The output of a text that halts and calls nothing -/

public section

namespace QL.Alg

variable {α : Type} {t : Alg noInterface α} {a x : α}

/-- The text halts. -/
class Halts (t : Alg noInterface α) : Prop where
  out : ∃ a, t.Out ⊤ a

theorem Out.val_eq [Nonempty α] {ans} (h : t.Out ans a) : t.val = a := (h.mono nofun).value_eq

theorem out_iff [Nonempty α] [h : Halts t] : t.Out ⊤ x ↔ x = t.val :=
  ⟨fun o => o.val_eq.symm, fun e => h.out.elim fun _ o => e ▸ o.val_eq ▸ o⟩

theorem Halts.of_ne_top (h : t.events (.on ⊤) ≠ ⊤) : Halts t := ⟨exists_out_on one_ne_zero nofun h⟩

theorem Halts.of_events {E : ℕ} (h : t.events (.on ⊤) ≤ E) : Halts t :=
  .of_ne_top (h.trans_lt (ENNReal.natCast_lt_top E)).ne

theorem Halts.out_val [Nonempty α] (h : Halts t) : t.Out ⊤ t.val := out_iff.2 rfl

theorem out_val [Nonempty α] (t : Alg noInterface α) [h : Halts t] : t.Out ⊤ t.val := h.out_val

theorem sure_val [Nonempty α] {ans} (t : Alg noInterface α) : t.Sure ans (· = t.val) := fun _ o => o.val_eq.symm

theorem Sure.val [Nonempty α] [Halts t] {P : α → Prop} (h : t.Sure ⊤ P) : P t.val := h _ (out_val t)

end QL.Alg
