/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public meta import Lean.Elab.PreDefinition.Structural.Eqns
public import Lean.Meta.Constructions.SparseCasesOn
public meta import Mathlib.Tactic.Eqns

/-! # Definitions for the kernel

`by_recursor def f …` makes `f` one application of a recursor, ten times faster to evaluate than structural recursion
(and on indexed families faster to elaborate), with an equation `f.eq_c` for each constructor `c`. `eager_def` and
`by_recursor eager` are for functions that drop types: comparing their arguments first would fail, slowly, where the
results agree. -/

namespace Crypto

open Lean Meta Elab Command

/-- A definition by cases or structural recursion on one argument, through its recursor. -/
scoped syntax (name := byRecursor) "by_recursor " (&"eager ")? command : command

/-- The name of the equation of `f` for the constructor `c`. -/
public meta def eqnName (f c : Name) : Name := f ++ .mkSimple ("eq_" ++ c.getString!)

/-- The argument that `f` is defined by cases on: the first, or one that others index. -/
meta def majorPos (f : Name) (xs : Array Expr) : MetaM Nat := do
  if let some info := Structural.eqnInfoExt.find? (← getEnv) f then return info.recArgPos
  let some m ← matchMatcherApp? ((← getConstInfoDefn f).value.beta xs) | throwError "{f} is not defined by cases"
  let indexed ← m.discrs.findM? fun d => do
    let type ← inferType d
    return m.discrs.any (type.containsFVar ·.fvarId!)
  return xs.idxOf (indexed.getD m.discrs[0]!)

/-- The major argument of `f`, its value by the recursor, its equation for each constructor. -/
meta def toRecursor (f : Name) : MetaM (Nat × Expr × Array (Name × Expr)) := do
  let info ← getConstInfoDefn f
  let fn := mkConst f (info.levelParams.map mkLevelParam)
  forallTelescope info.type fun xs result => do
    let major := xs[← majorPos f xs]!
    let type ← whnfD (← inferType major)
    let .const ind us := type.getAppFn | throwError "inductive type expected"
    let recInfo ← getConstInfoRec (mkRecName ind)
    let params := type.getAppArgs.extract 0 recInfo.numParams
    let targets := (type.getAppArgs.extract recInfo.numParams).push major
    let fixed := (← collectFVars {} (mkAppN (mkConst ind us) params) |>.addDependencies).fvarSet
    let later := xs.filter fun x => !targets.contains x && !fixed.contains x.fvarId!
    let motive ← mkLambdaFVars targets (← mkForallFVars later result)
    let head := mkAppN (mkConst recInfo.name ((← getLevel (← mkForallFVars later result)) :: us)) params
    let call ← mkLambdaFVars (targets ++ later) (mkAppN fn xs)
    forallBoundedTelescope (← inferType head) (some (recInfo.numMinors + 1)) fun minors _ => do
      let cases ← (minors.extract 1).mapM fun minor => do
        forallTelescope (← inferType minor) fun vars goal => do
          let ihs ← vars.filterM fun v => do
            forallTelescope (← v.fvarId!.getType) fun _ t => return t.getAppFn == minors[0]!
          let fields := vars.filter (!ihs.contains ·)
          let ts := goal.getAppArgs
          forallBoundedTelescope (motive.beta ts) later.size fun ys _ => do
            let lhs := call.beta (ts ++ ys)
            let some e ← unfoldDefinition? lhs | throwError "cannot unfold{indentExpr lhs}"
            let rhs ← match ← reduceMatcher? e.headBeta with
              | .reduced e => pure e.headBeta
              | _ => pure e.headBeta
            let body ← transform rhs (pre := fun e => do
              unless e.isAppOf f do return .continue
              if e.getAppNumArgs < xs.size then return .visit (← etaExpand e)
              let as := e.getAppArgs
              let sub := as[xs.idxOf major]!
              let some ih ← ihs.findM? fun ih => do
                  forallTelescope (← ih.fvarId!.getType) fun _ t => return t.appArg!.getAppFn == sub.getAppFn
                | throwError "not a structural call{indentExpr e}"
              return .visit (mkAppN ih (sub.getAppArgs ++ later.map (as[xs.idxOf ·]!) ++ as.extract xs.size)))
            let eqn ← mkForallFVars (xs.filter (fixed.contains ·.fvarId!) ++ fields ++ ys) (← mkEq lhs rhs)
            let minor := (← mkLambdaFVars (#[minors[0]!] ++ vars ++ ys) body).beta #[motive]
            return (minor, ts.back!.getAppFn.constName!, eqn)
      let value ← mkLambdaFVars xs (mkAppN head (#[motive] ++ cases.map (·.1) ++ targets ++ later))
      return (xs.idxOf major, ← instantiateMVars value, cases.map (·.2))

/-- `e` in the current environment, its auxiliary proofs and matchers being taken from `old`. -/
meta partial def transport (f : Name) (old : Environment) (e : Expr) :
    StateT (NameMap (List Level → Expr)) MetaM Expr := do
  for c in e.getUsedConstants do
    let known := ((← getEnv).setExporting false).contains c
    let moved := (← get).contains c
    unless c == f || known || moved do
      let some info := old.find? c | throwError "unknown constant {c}"
      if let some s := getSparseCasesOnInfoCore old c then
        let c' ← withDeclNameForAuxNaming f (mkSparseCasesOn s.indName s.insterestingCtors)
        modify (NameMap.insert · c (mkConst c' ·))
      else
        let (type, value) := (← transport f old info.type, ← transport f old (info.value! (allowOpaque := true)))
        if let some m := Match.Extension.getMatcherInfo? old c then
          let (e, add) ← Match.mkMatcherAuxDefinition c type value false
          if let some add := add then add m
          modify (NameMap.insert · c (e.instantiateLevelParams info.levelParams))
        else if let (.defnInfo tactic, true) := (info, type.isConstOf ``Syntax) then
          modifyEnv (markMeta · c) -- the tactic of a default argument
          addAndCompile (.defnDecl tactic)
        else
          let .thmInfo info := info | throwError "{f} uses the auxiliary definition {c}"
          addDecl (.thmDecl { info with type, value })
  let map ← get
  return e.replace fun | .const c us => (map.find? c).map (· us) | _ => none

@[command_elab byRecursor, inherit_doc byRecursor] public meta def elabByRecursor : CommandElab := fun stx => do
  let sets := (← simpExtensionMapRef.get).keys
  let isSimp (attr : Syntax) := attr.isOfKind ``Parser.Term.attrInstance &&
    sets.contains (if attr[1][0].isIdent then attr[1][0].getId else attr[1][0].getAtomVal.toName)
  let simps := (stx[2][0].find? (·.isOfKind ``Parser.Term.attributes)).elim #[] (·[1].getSepArgs.filter isSimp)
  let decl := stx[2].modifyArg 0 fun mods => mods.rewriteBottomUp fun s =>
    if s.isOfKind nullKind && s.getArgs.any isSimp then
      mkNullNode (mkSepArray (s.getSepArgs.filter (!isSimp ·)) (mkAtom ","))
    else s
  let saved ← get
  elabCommand decl
  if (← get).messages.hasErrors then return
  let f ← liftCoreM (realizeGlobalConstNoOverload decl[1][1][0])
  let info ← getConstInfoDefn f
  let (major, value, eqns) ← withExporting <| liftTermElabM (toRecursor f)
  let unfolding := (← getEnv).find? (mkSmartUnfoldingNameFor f)
  let source := ((Structural.eqnInfoExt.find? (← getEnv) f).map (·.value)).getD info.value
  let old := (← getEnv).setExporting false
  let doc ← findDocString? (← getEnv) f
  let reducibility := getReducibilityStatusCore (← getEnv) f
  let computable := !isNoncomputable (← getEnv) f
  let ranges ← findDeclarationRanges? f
  modify fun s => { saved with messages := s.messages, infoState := s.infoState }
  withExporting <| liftTermElabM do
    let move (e : Expr) := (transport f old e).run' {}
    let value ← move value
    let height := getMaxHeight (← getEnv) value + 1
    let hints := if stx[1].isNone then .regular height else .abbrev
    addDecl (.defnDecl { info with value, hints, all := [f] }) (forceExpose := true)
    if let some doc := doc then addDocStringCore f doc
    if let some ranges := ranges then addDeclarationRanges f ranges
    let source ← move source
    if computable then
      let name := Compiler.mkUnsafeRecName f
      let value := source.replace fun | .const c us => if c == f then mkConst name us else none | _ => none
      addAndCompile (.mutualDefnDecl [{ info with name, value, hints := .opaque, safety := .partial, all := [name] }])
    else modifyEnv (addNoncomputable · f)
    markAsRecursive f
    setReducibilityStatus f reducibility
    if let some (.defnInfo u) := unfolding then
      addDecl (.defnDecl { u with value := ← move u.value }) (forceExpose := true)
    let type ← lambdaTelescope source fun xs b => do
      mkForallFVars xs (← mkEq (mkAppN (mkConst f (info.levelParams.map .param)) xs) b)
    let proof ← mkFreshExprMVar type
    let (xs, goal) ← proof.mvarId!.intros
    for g in ← goal.cases xs[major]! do
      g.mvarId.withContext do g.mvarId.assign (← mkEqRefl (← g.mvarId.getType).appFn!.appArg!)
    let value ← instantiateMVars proof
    addDecl <| .thmDecl { name := f ++ `eq_def, levelParams := info.levelParams, type, value }
    for (c, type) in eqns do
      let type ← move type
      let name := eqnName f c
      let value ← forallTelescope type fun xs e => do mkLambdaFVars xs (← mkEqRefl e.appFn!.appArg!)
      addDecl <| .thmDecl { name, levelParams := info.levelParams, type, value }
      defeqAttr.setTag name
  let names := eqns.map fun (c, _) => mkCIdent (eqnName f c)
  elabCommand (← `(attribute [eqns $names*] $(mkCIdent f)))
  for attr in simps do elabCommand (← `(attribute [$(⟨attr⟩):attrInstance] $(mkCIdent f)))

/-- An exposed definition whose applications are compared by unfolding, not by their arguments. -/
scoped syntax (name := eagerDef) "eager_def " command : command

@[command_elab eagerDef, inherit_doc eagerDef] public meta def elabEager : CommandElab := fun stx => do
  let d := stx[1][1]
  let decl := stx[1].modifyArg 0 (·.setArg 1 mkNullNode)
  elabCommand (decl.setArg 1 (mkNode ``Parser.Command.abbrev #[mkAtomFrom d[0] "abbrev", d[1], d[2], d[3]]))
  setReducibilityStatus (← liftCoreM (realizeGlobalConstNoOverload d[1][0])) .semireducible

end Crypto
