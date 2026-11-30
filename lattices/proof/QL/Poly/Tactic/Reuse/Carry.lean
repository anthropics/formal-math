/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Poly.Tactic.Engine

/-! # Hypotheses and goals pass to another context -/

public meta section

namespace QL.PolyTac

open Lean Meta Elab Tactic Terms

/-- The statement `old` on `Γ`, known as `h`, in the form `new` that it has in the situations of `along : Δ.Le Γ π`. -/
def lifted (g : MVarId) (along h old new : Expr) : TacticM (Option Expr) := g.withContext do
  let fits (e : Expr) : MetaM Expr := do if ← isDefEq (← inferType e) new then instantiateMVars e else failure
  if ← same old new then return some h
  if let .forallE _ d _ _ ← whnfR old then
    if d.isAppOf ``Ctx.ι then
      let .forallE n d' _ bi ← whnfR new | return none
      return ← observing? (m := MetaM) (fits (.lam n d' (mkApp h (← tidy (mkApp (← mapOf along) (.bvar 0)))) bi))
  if (← isClass? new).isSome then if let some e ← observing? (m := MetaM) (synthInstance new) then return some e
  unless ← isProp new do return none
  let head := headName (← judgment old)
  for rule in [head ++ `weaken, head ++ `ext] do
    if let some rule ← visible rule then
      let proved ← observing? (m := MetaM) do
        let r ← openedConst rule
        let some premise ← r.args.findM? fun m => return (← inferType m).isAppOf head | failure
        unless ← isDefEq (← inferType premise) old <&&> isDefEq premise h <&&> isDefEq r.concl new do failure
        for m in r.args do unless ← m.mvarId!.isAssigned do m.mvarId!.assumption
        instantiateMVars r.proof
      if proved.isSome then return proved
  let passed := if head == ``Ctx.Le then mkAppM ``Ctx.Le.trans #[along, h] else do
    mkAppM (← (← visible (head ++ `le)).getDM failure) #[h, along]
  if let some e ← observing? (m := MetaM) (passed >>= fits) then return some e
  let goal ← mkFreshExprSyntheticOpaqueMVar new
  if ← briefly briefHeartbeats do closeBy goal.mvarId! (← `(tactic| poly)) then instantiateMVars goal
  else return none

/-- The statement `ty` on a context with situations `ι`, for the situations `π j` of `Θ`. -/
def restate (ty Θ π : Expr) : MetaM Expr := do
  let ι := situations Θ
  if let .forallE n _ b bi := ty then
    return ← withLocalDecl n bi ι fun j => do mkForallFVars #[j] (← contract (b.instantiate1 (mkApp π j)))
  let target ← whnfR (← withLocalDeclD `j ι fun j => inferType (mkApp π j))
  mkAppN ty.getAppFn <$> ty.getAppArgs.mapM fun e => do
    let type ← whnfR (← inferType e)
    if type.isConstOf ``Ctx then return if ← isDefEq (situations e) target then Θ else e
    let .forallE _ d _ _ := type | return e
    unless ← isDefEq d target do return e
    return (← family Θ fun j => contract (mkApp e (mkApp π j))).eta

/-- `e`, which reads only `p.1`, as a function of the situation of `Γ`. -/
def below (Γ e : Expr) : MetaM Expr := do
  let .forallE _ d _ _ ← whnfR (← inferType e) | return e
  unless (← whnfR d).isAppOf ``Sigma do return e
  withLocalDeclD `p d fun p => Expr.eta <$> family Γ fun i => do
    let b := (← Core.betaReduce (mkApp e p)).replace fun e => if isFst p e then some i else none
    if p.occurs b then throwError "the new object is read in{indentExpr b}"
    Core.betaReduce b

/-- The goal `g` on `Γ.ext α P` follows from `target` on the variable `Γ`, for all `Γ` with the same local facts and the
new hypotheses `news`, which hold on `Γ.ext α P` by `proofs`. The hypotheses `kept` are proved by `value`, and what was
proved from them is proved again. -/
def generalizeCtx (g : MVarId) (Γ Δ target : Expr) (kept : Array FVarId) (value : Expr) (news proofs : Array Expr) :
    TacticM MVarId := do
  let along ← over Δ Γ
  let mut olds := #[Γ]
  let mut vals := #[Δ]
  let mut decls := #[← Γ.fvarId!.getDecl]
  let mut lost := #[]
  for d in ← getLCtx do
    let d := d.setType (← instantiateMVars d.type)
    let v? ← (d.value? (allowNondep := true)).mapM instantiateMVars
    let moved := olds ++ lost
    unless d.toExpr != Γ && (reads moved d.type || v?.any (reads moved)) do continue
    if d.isImplementationDetail || (news ++ #[value, Δ.appArg!]).contains d.toExpr || reads lost d.type then
      lost := lost.push d.toExpr; continue
    let move (e : Expr) : MetaM Expr := Core.betaReduce (e.replaceFVars olds vals)
    let hypothesis := LocalDecl.cdecl d.index d.fvarId d.userName d.type d.binderInfo d.kind
    let found ← if kept.contains d.fvarId then pure (some (value, hypothesis)) else
      match v?.filter fun v => !reads lost v && !v.hasExprMVar with
      | some v => pure (some (← move v, d.setValue v))
      | none => if d.isLet then pure none else
        (·.map (·, hypothesis)) <$> lifted g along d.toExpr d.type (← move d.type)
    match found with
    | some (e, d) => (olds, vals, decls) := (olds.push d.toExpr, vals.push e, decls.push d)
    | none => lost := lost.push d.toExpr
  if let some x := lost.find? fun x => !news.contains x && x.occurs target then
    throwError "{x} is not carried over to the extended context"
  decls := decls ++ (← news.mapM (·.fvarId!.getDecl))
  let lctx := (decls.map (·.fvarId) ++ lost.map (·.fvarId!)).foldl (·.erase ·) (← getLCtx)
  let lctx := decls.foldl (init := lctx) fun lctx d => lctx.addDecl (d.setIndex lctx.numIndices)
  let rest ← mkFreshExprMVarAt lctx ((← getLocalInstances).filter (lctx.contains ·.fvar.fvarId!)) target
    .syntheticOpaque (← g.getTag)
  let proof ← withLCtx' lctx (elimMVarDeps (olds ++ news) rest)
  let expected ← Core.betaReduce (target.replaceFVars (olds ++ news) (vals ++ proofs))
  let goal ← instantiateMVars (← g.getType)
  unless ← (pure !goal.hasExprMVar <&&> isDefEq (slim goal) (slim expected)) <||> isDefEq goal expected do
    throwError "the goal is not carried over{indentExpr target}"
  let named ← withLetDecl `Γ (← inferType Γ) Δ fun Θ => do
    let args := (vals ++ proofs).map (·.replace fun e => if e == Δ then some Θ else none)
    mkLetFVars #[Θ] (proof.replaceFVars (olds ++ news) args)
  g.assign named
  return rest.mvarId!

/-- The facts of `g` on a context that `Δ` extends pass to the next context; the hypotheses `kept` are proved by
`value`, and what was proved from them goes. -/
def shiftFacts (g : MVarId) (Δ : Expr) (kept : Array FVarId) (value : Expr) : TacticM MVarId := g.withContext do
  let steps ← layers Δ
  let mut g := g
  let mut stale := kept.map Expr.fvar
  let mut old := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail || d.toExpr == value || !(← isProp d.type) || (← isClass? d.type).isSome then continue
    let ty ← instantiateMVars d.type
    if (← (d.value? (allowNondep := true)).mapM instantiateMVars).any (reads stale) then
      unless kept.contains d.fvarId do (stale, old) := (stale.push d.toExpr, old.push d.fvarId); continue
    let some Γ ← (do
      if let .forallE _ ι _ _ := ty then return if ι.isAppOfArity ``Ctx.ι 1 then some ι.appArg! else none
      let j ← judgment ty
      return if ← isJudgment j then some (j.getArg! 0) else none) | continue
    let some (_, next) ← steps.findM? fun s => withReducible (isDefEq s.1 Γ) | continue
    let along ← over next Γ
    let new ← restate ty next (← mapOf along)
    let some proof ← lifted g along d.toExpr ty new | continue
    g := (← (← g.assert d.userName new (if kept.contains d.fvarId then value else proof)).intro1P).2
    old := old.push d.fvarId
  g.tryClearMany old

end QL.PolyTac
