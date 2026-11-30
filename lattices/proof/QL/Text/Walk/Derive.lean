/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Text.Walk.Basic
public import QLMeta.Rule

/-! # The command `derive_text`, which declares the judgments that `walk` finds -/

public meta section

open Lean Meta Elab Tactic

namespace QL.Walk

open Terms

/-- A judgment that `derive_text` derives, with its name; `def` makes its first result a definition. -/
syntax derived := " (" ("def ")? ident " : " term ")"

/-- The argument for a binder of a definition: the variable of the section whose name and type agree, else a new one. -/
def sectionVariable {α : Type} (vars : Array Expr) (n : Name) (d : Expr) (i : BinderInfo) (next : Expr → TermElabM α) :
    TermElabM α := do
  let known ← vars.findM? fun v => do
    let decl ← v.fvarId!.getDecl
    return (decl.userName == n || i.isInstImplicit) && (← withReducible (isDefEq decl.type d))
  known.elim (withLocalDecl n i d next) next

/-- The brackets of the binders of a type. -/
def brackets : Expr → List BinderInfo
  | .forallE _ _ b i => i :: brackets b
  | _ => []

/-- The explicit arguments among `xs` and those on which they or `e` depend, with their brackets in `ty`. -/
def needed (ty : Expr) (xs : Array Expr) (e : Expr) : MetaM (Array (Expr × BinderInfo)) := do
  let mut kept := #[]
  let mut terms := #[← instantiateMVars e, ← instantiateMVars (← inferType e)]
  for (x, i) in (xs.zip (brackets ty).toArray).reverse do
    if i.isExplicit || terms.any (·.containsFVar x.fvarId!) then
      kept := kept.push (x, i)
      terms := terms.push (← instantiateMVars (← inferType x))
  return kept.reverse

/-- Runs `k` with variables in place of the unknowns `ys`. -/
def withVariables {α : Type} (ys : List Expr) (zs : Array Expr) (k : Array Expr → TermElabM α) : TermElabM α := do
  let y :: ys := ys | k zs
  let d ← y.mvarId!.getDecl
  withLocalDecl (if d.userName.isAnonymous then `x else d.userName) .implicit (← instantiateMVars d.type) fun z => do
    y.mvarId!.assign z
    withVariables ys (zs.push z) k

/-- Declares `name` with the value `e`, a function of the arguments `xs` of `info`; returns it at these arguments. -/
def declareResult (info : ConstantInfo) (name : Name) (xs : Array Expr) (e : Expr) : TermElabM Expr := do
  let xs ← needed info.type xs e
  let value ← instantiateMVars (← xs.foldrM (init := e) fun (x, i) e => do
    let .lam n d b _ ← mkLambdaFVars #[x] e | unreachable!
    return .lam n d b i)
  if value.hasFVar then throwError "derive_text {info.name}: the result depends on the judgment"
  addDecl (forceExpose := true) <| .defnDecl <| mkDefinitionValEx name info.levelParams
    (← instantiateMVars (← inferType value)) value (.regular (getMaxHeight (← getEnv) value + 1)) .safe [name]
  modifyEnv (addNoncomputable · name)
  enableRealizationsForConst name
  return mkAppN (mkConst name (info.levelParams.map .param)) (xs.map (·.1))

/-- Declares the rule `name`, for the variables `xs` and those of `vars` that occur. -/
def declareRule (name : Name) (levelParams : List Name) (vars xs : Array Expr) (statement proof : Expr) :
    TermElabM Unit := do
  let proof ← instantiateMVars proof
  let used := vars.filter fun v => statement.containsFVar v.fvarId! || proof.containsFVar v.fvarId!
  let binders := (← sortFVarIds ((used ++ xs).map (·.fvarId!)).toList.eraseDups.toArray).map .fvar
  addThm name levelParams binders statement proof
  Attribute.add name `text_rule .missing

/-- Derive the judgment `j` for the text `f`; this fails if a goal remains. -/
def derive (f : Name) (vars : Array Expr) (hs : Array Term) (asDef : Bool) (name : Name) (j : Term) :
    TermElabM Unit := do
  let info ← getConstInfo f
  let defName := match f with
    | .str (.str ns "Text") s => ns.str s
    | _ => f ++ name
  Terms.withArguments info.type (sectionVariable vars) fun xs => do
  let text := mkAppN (mkConst f (info.levelParams.map .param)) xs
  let J ← Term.elabTerm j none
  let (ys, _, _) ← forallMetaTelescopeReducing (← inferType J)
  let some place ← ys.findIdxM? (isText (← labelled `text_type) ·) | throwError "not a judgment on texts: {J}"
  unless ← isDefEq ys[place]! text do throwError "{J} does not apply to {text}"
  Term.synthesizeSyntheticMVarsNoPostponing
  let free ← (ys[:place] : Array Expr).filterM fun y => return !(← y.mvarId!.isAssigned)
  withVariables free.toList #[] fun zs => do
  let outs ← ys[place + 1:].toArray.mapM fun y => do
    let out ← mkFreshExprMVar (← instantiateMVars (← inferType y))
    y.mvarId!.assign out
    return out
  let goal ← mkFreshExprSyntheticOpaqueMVar (← instantiateMVars (mkAppN J ys))
  let left ← Tactic.run goal.mvarId! do
    let cx ← withoutModifyingState (context hs)
    replaceMainGoal (← walk { cx with defs := cx.defs.insert f } (← getMainGoal))
  unless left.isEmpty do throwError "derive_text {f}: goals remain{indentD (goalsToMessageData left)}"
  let mut proof ← instantiateMVars goal
  let stated := (← instantiateMVars (mkAppN J (ys[:place + 1] : Array Expr))).headBeta
  let mut results := #[]
  for out in outs, i in [:outs.size] do
    let r ← normalize out
    let result ← if asDef && i == 0 then declareResult info defName xs r.expr else pure r.expr
    let motive ← withLocalDeclD `r (← inferType out) fun r => do
      mkLambdaFVars #[r] (mkAppN (mkAppN stated results) (#[r] ++ (← outs[i + 1:].toArray.mapM instantiateMVars)))
    proof ← mkEqNDRec motive proof (← r.getProof' (← instantiateMVars out))
    results := results.push result
  declareRule (if asDef then f ++ name.appendAfter "_spec" else f ++ name) info.levelParams vars (xs ++ zs)
    (mkAppN stated results).headBeta proof

/-- `derive_text f [d, h, …] (def value : J) (costs : J')` adds `f.value`, `f.value_spec` and `f.costs` for the text
`f`; for a text `Text.f` the definition is called `f`. -/
syntax (name := deriveText) "derive_text " ident+ (" [" term,* "]")? derived+ : command

elab_rules : command
  | `(command| derive_text $fs* $[[$hs,*]]? $ds*) => do
    for f in fs do
      for d in ds do
        Command.runTermElabM fun vars => do
          derive (← realizeGlobalConstNoOverloadWithInfo f) vars ((hs.map (·.getElems)).getD #[])
            (!d.raw[1].isNone) d.raw[2].getId ⟨d.raw[4]⟩

end QL.Walk
