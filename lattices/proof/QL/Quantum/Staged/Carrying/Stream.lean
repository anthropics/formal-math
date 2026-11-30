/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Stages.Rules.OnInput
public import QL.Quantum.Stream.Term.Basic

/-! # Words on the tapes of long circuits -/

public section

namespace QL

/-- The wires on which measurements are marked. -/
abbrev Site.kept (s : Site) : Prop := s.1.1 = .trash

/-- The positions `a`, `a + d`, … of the local tape `t` hold the bits `l`; all other wires are blank. -/
@[expose] noncomputable def Site.word (t a d : ℕ) (l : List Bool) (s : Site) : Bool :=
  decide (s.1 = (.loc, t)) && strided a d l s.2

theorem Site.word_iff {t a d l s} : word t a d l s ↔ ∃ i, ((.loc, t), i) = s ∧ strided a d l i := by
  obtain ⟨cell, k⟩ := s
  simp [word, eq_comm (a := cell)]

theorem Site.word_nil {t a d} : word t a d [] = fun _ => false := funext fun _ => by simp [word]

/-- The content of the trash. -/
abbrev Site.trashed (y : Ops.Place Unit Site) (s : ℕ × ℕ) : Bool := y.2 ((.trash, s.1), s.2)

end QL
