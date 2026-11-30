/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public meta import Crypto.Util.ByRecursor
public meta import CryptoMeta.Fields
public meta import Lean.LabelAttribute
public meta import Lean.Meta.Tactic.Simp.Attr
public import Lean.Meta.CollectFVars
public meta import Lean.Elab.Tactic.Basic

/-! # The simp sets and attributes of the language, helpers of its tactics, and `kernel_rfl` -/

namespace Crypto.Lang

open Lean Meta Elab Tactic

/-- Registers the simp set `den`. -/
meta def initDen : IO SimpExtension :=
  registerSimpAttr `den "forward evaluation of the meaning of a statement" (ref := `Crypto.Lang.denExt)

@[inherit_doc initDen, init initDen] public meta opaque denExt : SimpExtension

/-- The simp set that evaluates the meaning of a statement from its first instruction on. -/
scoped syntax (name := Parser.Attr.den) "den" (Parser.Tactic.simpPre <|> Parser.Tactic.simpPost)?
  patternIgnore("← " <|> "<- ")? (prio)? : attr

/-- Registers the simplification procedures of the set `den`. -/
meta def initDenProc : IO Simp.SimprocExtension :=
  Simp.registerSimprocAttr `den_proc "forward evaluation of the meaning of a statement" none
    (name := `Crypto.Lang.denProcExt)

@[inherit_doc initDenProc, init initDenProc] meta opaque denProcExt : Simp.SimprocExtension

/-- The simplification procedures of the set `den`. -/
scoped syntax (name := Parser.Attr.den_proc) "den_proc" (Parser.Tactic.simpPre <|> Parser.Tactic.simpPost)? : attr

/-- Registers the simp set `side`. -/
meta def initSide : IO SimpExtension :=
  registerSimpAttr `side "side conditions of statements as arithmetic" (ref := `Crypto.Lang.sideExt)

@[inherit_doc initSide, init initSide] meta opaque sideExt : SimpExtension

/-- The simp set that turns apartness of arguments and bounds on indices into arithmetic. -/
scoped syntax (name := Parser.Attr.side) "side" (Parser.Tactic.simpPre <|> Parser.Tactic.simpPost)?
  patternIgnore("← " <|> "<- ")? (prio)? : attr

/-- Registers the simp set `static`. -/
meta def initStatic : IO SimpExtension :=
  registerSimpAttr `static "static measures of statements in closed form" (ref := `Crypto.Lang.staticExt)

@[inherit_doc initStatic, init initStatic] meta opaque staticExt : SimpExtension

/-- The simp set that evaluates `ops`, `copies`, `peak`, `calls`, `stack`, `ancillas` and `hosted`. -/
scoped syntax (name := Parser.Attr.static) "static" (Parser.Tactic.simpPre <|> Parser.Tactic.simpPost)?
  patternIgnore("← " <|> "<- ")? (prio)? : attr

/-- Registers the simplification procedures of the set `static`. -/
meta def initStaticProc : IO Simp.SimprocExtension :=
  Simp.registerSimprocAttr `static_proc "static measures of statements in closed form" none
    (name := `Crypto.Lang.staticProcExt)

@[inherit_doc initStaticProc, init initStaticProc] meta opaque staticProcExt : Simp.SimprocExtension

/-- The simplification procedures of the set `static`. -/
scoped syntax (name := Parser.Attr.static_proc) "static_proc" (Parser.Tactic.simpPre <|> Parser.Tactic.simpPost)? : attr

/-- Registers the attribute `code_rule`. -/
meta def initCodeRule : IO LabelExtension :=
  registerLabelAttr `code_rule "two applications of a function have one code" (ref := `Crypto.Lang.codeRuleExt)

/-- The theorems `(f …).code = (f …).code` that `same_code` applies. -/
@[init initCodeRule] public meta opaque codeRuleExt : LabelExtension

/-- Registers the table of variable names. -/
meta def initVarNames : IO (MapDeclarationExtension (Array (Array Name))) :=
  mkMapDeclarationExtension `Crypto.Lang.varNamesExt

/-- The variable names of a `context`, or of a procedure's `R` and `W`; sizes have none. -/
@[init initVarNames] public meta opaque varNamesExt : MapDeclarationExtension (Array (Array Name))

/-- Obtains a size from the sizes in a context, for each oracle name if the goal is quantified. -/
scoped syntax (name := sizeArgTac) "size_arg" : tactic

/-- `whnfCore`, also reading the fields of the structures that satisfy `read`. -/
public meta partial def whnfFields (e : Expr) (read : Expr → MetaM Bool := fun _ => pure true) : MetaM Expr := do
  let e ← whnfCore e
  let some e ← readField? e fun x => do if ← read x then whnfD x else pure none | return e
  whnfFields e read

/-- Unfolds `f … S`, for `f` defined `by_recursor` on a constructor application `S`. -/
public meta def unfoldAtConstructor (e : Expr) (inner := false) : MetaM Expr := do
  let major (e : Expr) := if inner then e.appFn!.appArg! else e.appArg!
  let S := major e
  let eqn := (← getConstInfo (eqnName e.getAppFn.constName! S.getAppFn.constName!)).type
  let bind (l r : Expr) (xs : Array Expr) : Array Expr :=
    (l.getAppArgs.zip r.getAppArgs).foldl (fun xs (a, b) => if let .bvar i := a then xs.set! i b else xs) xs
  let l := eqn.getForallBody.appFn!.appArg!
  let xs := bind (major l) S (bind l e (.replicate eqn.getForallArity default))
  return (eqn.getForallBody.appArg!.instantiate xs).headBeta

/-- `mkAuxLemma`, except that a rejected lemma is not kept as an axiom. -/
public meta def mkCheckedLemma (us : List Name) (type value : Expr) : MetaM Name := do
  let env ← getEnv
  tryCatchRuntimeEx (mkAuxLemma us type value) fun e => do setEnv env; throw e

/-- Closes `g` by `proof`, which the kernel alone checks, for all values of the variables that the goal reads. -/
public meta def closeChecked (g : MVarId) (proof : Expr) : MetaM Unit := g.withContext do
  let goal ← instantiateMVars (← g.getType)
  let used ← (collectFVars {} goal).addDependencies
  let xs := (← getLCtx).getFVars.filter (used.fvarSet.contains ·.fvarId!)
  let t ← instantiateMVars (← mkForallFVars xs goal)
  if t.hasExprMVar then throwError "the goal has metavariables"
  let us := (collectLevelParams {} t).params.toList
  let args ← xs.filterM fun x => return !(← x.fvarId!.getDecl).isLet
  g.assign (mkAppN (mkConst (← mkCheckedLemma us t (← mkLambdaFVars xs proof)) (us.map .param)) args)

/-- Closes `a = b` by `Eq.refl a`, checked by the kernel alone. -/
scoped syntax (name := kernelRfl) "kernel_rfl" : tactic

@[tactic kernelRfl, inherit_doc kernelRfl] public meta def evalKernelRfl : Tactic := fun _ => do
  let g ← getMainGoal
  g.withContext do
    closeChecked g <| ← forallTelescope (← instantiateMVars (← g.getType)) fun ys b => do
      let some (_, l, _) := (← zetaReduce b).consumeMData.eq? | throwError "kernel_rfl: the goal is not an equation"
      mkLambdaFVars ys (← mkEqRefl l)
  replaceMainGoal []

end Crypto.Lang
