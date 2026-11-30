/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public meta import Lean.LabelAttribute
public meta import QLMeta.Rule
public meta import QLMeta.Run
public import QL.Tactic.Small

/-! # The search behind the tactic `growth`

`Terms.instantiate` over the hypotheses and the rules marked `@[growth]`, with the search itself for the premises. -/

public meta section

/-- A rule of the tactic `growth`: it concludes `ExpLe`, `ExpGe`, `ExpEq` or `Slope`. -/
register_label_attr growth

namespace QL.Growth

open Lean Meta Elab Tactic Terms

/-- The side conditions of the rules of `growth`; extend it by `macro_rules`. -/
syntax "growth_side" : tactic

/-- The comparison of two exponents. -/
syntax "growth_exp" : tactic

/-- The judgment at the head of a statement. -/
def judgment? (t : Expr) : Option Name :=
  t.getAppFn.constName?.filter fun n => n == `QL.ExpLe || n == `QL.ExpGe || n == `QL.ExpEq || n == `QL.Slope

/-- `pf` as a proof of `t`: directly, or moved along a map into its filter; returns what is left to prove. -/
def fit (pf t : Expr) (head : Name) : MetaM (Option (Expr × List MVarId)) := do
  let ty ← whnfR (← instantiateMVars (← inferType pf))
  if ← withReducible (isDefEq ty t) then return some (pf, [])
  if (ty.getArg! 1).getAppFn.isMVar then return none
  let comp ← openedConst (head ++ `comp)
  unless ← isDefEq comp.explicit[0]! pf <&&> withReducible (isDefEq comp.concl t) do return none
  return some (comp.proof, [comp.args.back!.mvarId!])

/-- If the judgment `t` leaves the scale open, the first instance for its filter is taken. -/
def findScale (t : Expr) : MetaM Unit := do
  unless (t.getArg! 2).isMVar do return
  let wanted := mkApp3 (← mkConstWithFreshMVarLevels `QL.Scale) (t.getArg! 0) (t.getArg! 1) (t.getArg! 2)
  let global := (← (← getGlobalInstancesIndex).getUnify wanted).filterMap (·.globalName?)
  for e in (← getLocalInstances).map (·.fvar) ++ (← global.mapM (mkConstWithFreshMVarLevels ·)) do
    if ← isDefEq (← opened e).concl wanted then return

/-- Applies `rule`, whose premises are judgments with exponents that are to be found, and a comparison of exponents. -/
def compare (search : MVarId → TacticM Unit) (g : MVarId) (rule : Name) : TacticM Unit := do
  let goals ← g.apply (← mkConstWithFreshMVarLevels rule) { newGoals := .nonDependentOnly }
  findScale (← instantiateMVars (← goals.head!.getType))
  goals.dropLast.forM search
  closeBy goals.getLast! (← `(tactic| growth_exp))

/-- Proves the goal by the first fact or rule that fits and whose premises are proved in the same way. -/
partial def search (facts : Array Expr) (g : MVarId) : TacticM Unit := g.withContext do
  let t ← whnfR (← instantiateMVars (← g.getType))
  let some head := judgment? t
    | match ← facts.findM? fun e => do withReducible (isDefEq (← inferType e) t) with
      | some e => g.assign e
      | none => closeBy g (← `(tactic| growth_side))
  unless t.appArg!.getAppFn.isMVar do
    return ← compare (search facts) g (head ++ if head == `QL.ExpLe || head == `QL.ExpGe then `mono else `cast)
  let hyps := (← instantiateLCtxMVars (← getLCtx)).foldl (init := #[]) fun a d =>
    if !d.isImplementationDetail && d.type.getForallBody.getAppFn.isConst then a.push d.toExpr else a
  let mut why := m!"growth: no rule for{indentExpr t}"
  for e in hyps ++ facts ++ (← (← labelled `growth).mapM (mkConstWithFreshMVarLevels ·)) do
    let s ← saveState
    let found ← IO.mkRef none
    try
      discard <| instantiate e (side := search facts) fun r => do
        let part := judgment? (← whnfR r.concl)
        guard (part == head || part == `QL.ExpEq && head != `QL.Slope)
        let pf := if part == head then r.proof else .proj `QL.ExpEq (if head == `QL.ExpLe then 0 else 1) r.proof
        found.set (← fit pf t head)
        let some (_, left) ← found.get | failure
        left.forM (search facts)
      let some (pf, _) ← found.get | failure
      return ← g.assign pf
    catch ex =>
      if (← found.get).isSome then why ← addMessageContext ex.toMessageData
      s.restore
  throwError why

/-- Proves a judgment, or an inequality that follows from one. -/
elab "growth_core" "[" hs:term,* "]" : tactic => withMainContext do
  let facts ← hs.getElems.mapM (elabTerm · none)
  let g ← getMainGoal
  if (judgment? (← whnfR (← instantiateMVars (← g.getType)))).isSome then return ← search facts g
  for rule in [`QL.ExpLe.lt, `QL.ExpGe.lt, `QL.ExpLe.eventually_le, `QL.ExpLe.tiny] do
    let e ← mkConstWithFreshMVarLevels rule
    if ← withoutModifyingState (try discard (g.apply e); pure true catch _ => pure false) then
      return ← compare (search facts) g rule
  throwError "growth: the goal is not a bound of exponential growth"

end QL.Growth
