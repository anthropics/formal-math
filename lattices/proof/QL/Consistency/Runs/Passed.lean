/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Given.Interp.Passage
public import QL.Gauss.Form.SamplingInstance
public import QL.Close.Long.Hosted
public import QL.Machine.Text.Tail
public import QL.Run.Party.Runs.Until
import QL.Given.Interp.Coin
import QL.Machine.Table.Cost
import Crypto.Machine.Paths
import QL.Text.Party.Laws
import Crypto.Machine.Sober
import Crypto.Machine.Space
import QL.Run.Long.Rules.Shared
import QL.Run.Long.Rules.Trees
import QL.Run.Long.Library.Lists.Tables
import QL.Run.Long.Library.Prefix
import QL.Run.Long.Library.Rulers
import QL.Run.Long.Library.Beads.Sort

/-! # What the clauses on given programs refuse -/

public section

section

namespace QL.ProgramTable

open Crypto Prog ITree Cryptography Machine Alg

section

variable {I : Type} {A : I → Type} {ans : ∀ x, A x → Prop} {l}

/-- CONSISTENCY. A text that returns a value at once is the run of no program. -/
theorem _root_.QL.Common.PolyOracleProgram.not_runBy_pure [Enc I] {γ : Type} {P : Common.PolyOracleProgram}
    {κ u input write spells} (y : γ) :
    ¬P.RunBy κ u input write ans spells (.pure y) := fun h => by
  obtain ⟨_, passage, -⟩ := h [] y (shown_pure.2 ⟨rfl, rfl⟩)
  cases passage

/-- CONSISTENCY. A text that returns a value and records no state is not the run of a program. -/
theorem _root_.QL.Common.PolyOracleProgram.not_runPlain_pure [Enc I] [∀ x, Enc (A x)] {α γ : Type} [Enc α] [Enc γ]
    {P : Common.PolyOracleProgram} {u} {x : α} {B} (y : γ) : ¬P.RunPlain (O := A) u x B (.pure y) := fun h => by
  obtain ⟨_, passage, -⟩ := h.2 [] y (shown_pure.2 ⟨rfl, rfl⟩)
  cases passage

/-- CONSISTENCY. A text that puts a query and does not go on is not the run of a program. -/
theorem _root_.QL.Common.PolyOracleProgram.not_runPlain_stuck [Enc I] [∀ x, Enc (A x)] [∀ x, Nonempty (A x)]
    {α γ : Type} [Enc α] [Enc γ] {P : Common.PolyOracleProgram} {u} {x : α} {B} (q : I) :
    ¬P.RunPlain (O := A) (γ := γ) u x B ((Alg.ask (S := ⟨I, A⟩) q).bind fun _ => .stuck) := fun h => by
  obtain ⟨_, _, -, _, -, ⟨⟩⟩ := h.1 fun _ => Classical.arbitrary _

end

end QL.ProgramTable

end

section

namespace QL.Cryptography

open QL.BinaryTree

open scoped ENNReal

namespace Process

variable {S : Interface} {α : Type} {ans : AllowedAnswers S}

namespace Outlasts

/-- Consistency: a party that returns something else does not outlast. -/
theorem not_ret {a b : α} (ne : a ≠ b) : ¬(ret (some a)).Outlasts ans (ret (some b)) := fun h =>
  ne (Option.some.inj ((h.near nofun).out _ rfl))

end Outlasts

end Process

end QL.Cryptography

end
