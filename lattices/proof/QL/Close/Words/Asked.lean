/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Text.Alg.Records.Lists
import QL.Close.Words.Classical
import QL.Machine.Recorded.TraceSide
public import QLStatement.Base.Tie.Run.Strays

/-! # The queries of a program that executes a text -/

public section

namespace QL

namespace Common

variable {α β I : Type} {O : I → Type} [Enc I] [∀ x, Enc (O x)]

variable [Enc α] [Enc β] {P : PolyOracleProgram} {u : ℕ} {x : α} {bd : I → ℕ} {t : Alg (Ask I O) (Option β)}
  (executes : P.Executes u x bd t) (halts : P.Halts u x)
include executes halts

/-- The output and the queries of a program that executes a text are those of an execution of the text. -/
theorem PolyOracleProgram.Executes.jointly {E : Option β → List I → Prop}
    (seen : ∀ qs o, t.Shown (.queries ⊤) qs (some o) → E o (qs.filterMap Sum.getRight?).reverse)
    {κ input} (given : Gives κ input x) (K : AnswerLaw (P.width κ u)) :
    P.prob u input K (fun r => ∃ o, orFailure Says r.out o ∧ QueriesIn (E o) r.side.base.log) = 1 :=
  prob_eq_one_of_fair (fair := ⊤) (halts κ input given) (fun _ _ _ _ _ => trivial) fun _ _ hr fair =>
    have ⟨o, qs, out, shown, _, _, queries, e⟩ := Executes.seen (ans := ⊤) ((executes κ input given).mono
      fun _ o _ run out =>
        ⟨o, Behavior.to_loose (run.mono (fun _ _ _ h => ⟨h, fun _ _ => trivial⟩) fun _ _ _ => id), out⟩)
      (halts κ input given) hr fair
    ⟨o, out, _, queries, e ▸ seen qs o shown⟩

/-- A program that executes a text with a fixed list of queries asks these queries and no others. -/
theorem PolyOracleProgram.Executes.asks {xs : List I} (lists : t.Lists (xs.map .inr)) (L : OracleClass I O) :
    P.Asks u x L (· = xs.reverse) := fun _ _ given K _ =>
  Tape.prob_eq_one_of_imp (PolyOracleProgram.Executes.jointly executes halts (E := fun _ => (· = xs.reverse))
    (fun _ _ shown => by simp [lists _ _ shown, List.filterMap_map, Function.comp_def]) given K)
      fun _ ⟨_, _, asked⟩ => asked

end Common

end QL
