/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public meta import Lean.Elab.Tactic.ElabTerm
public import Mathlib.Tactic.FailIfNoProgress

/-! # What a tactic does first with its arguments and its goal -/

public meta section

namespace QL

open Lean Meta Elab Tactic

/-- What an argument `h` in `tac [h]` stands for. -/
inductive Argument
  | definition (e : Expr)
  | statement (e : Expr)
  | fact (e : Expr)

/-- Reads an argument; a name is not applied to its implicit arguments. -/
def readArgument (h : Term) : TacticM Argument := withMainContext do
  let e ← Term.withoutErrToSorry (elabTermForApply h <|> elabTerm h none)
  if ← isProof e then return .fact e
  return if !e.isConst && (← isProp e) then .statement e else .definition e

/-- Adds the facts `hs` to the context. -/
def noteAll (hs : Option (Syntax.TSepArray `term ",")) : TacticM Unit :=
  (hs.elim #[] (·.getElems)).forM fun h => do evalTactic (← `(tactic| have := $h))

/-- Introduces what the goal assumes and splits it by `split` as far as possible; `k` runs on each part. -/
def onParts (split : TSyntax ``Parser.Tactic.tacticSeq) (k : TacticM Unit) : TacticM Unit := do
  evalTactic (← `(tactic| repeat' first | with_reducible $split | fail_if_no_progress intros))
  for g in ← getGoals do
    setGoals [g]
    k

end QL
