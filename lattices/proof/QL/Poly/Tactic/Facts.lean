/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Poly.Tactic.Rules
public import QL.Poly.Tactic.Code
import PaperDefs.Common.Encodings
public import PaperDetails.Common.Interface

/-! # What `poly` knows at a goal: the facts that hypotheses, variables and contexts give -/

public meta section

namespace QL.PolyTac

open Lean Meta Elab Tactic Terms

/-! ## The limits of the search -/

/-- How deep structures of propositions are opened into their fields. -/
def bundleDepth : Nat := 4

/-- How deep computed objects are taken apart into their components. -/
def partDepth : Nat := 8

/-- How many rules `@[poly_fwd]` in a row are applied to a fact. -/
def forwardDepth : Nat := 3

/-! ## Terms and rules -/

/-- Whether `e` is the first projection of `x`. -/
def isFst (x e : Expr) : Bool :=
  ((e.isAppOfArity ``Sigma.fst 3 || e.isAppOfArity ``Subtype.val 3) && e.appArg! == x) ||
    (match e with | .proj _ 0 s => s == x | _ => false)

/-- The implicit arguments of the subjects are unified: the types of the explicit ones may depend on them. -/
def unifyImplicit (ty goal : Expr) : MetaM Unit := do
  let ty ← judgment ty
  let goal ← judgment (← instantiateMVars goal)
  unless ty.getAppFn == goal.getAppFn && ty.getAppNumArgs == goal.getAppNumArgs && ty.getAppNumArgs ≥ 2 do return
  unless ty.appArg!.isLambda && goal.appArg!.isLambda do return
  unless ← isDefEq (ty.getArg! 0) (goal.getArg! 0) do return
  withLocalDeclD `i goal.appArg!.bindingDomain! fun x => do
    let strip (e : Expr) : Expr := (number (e.bindingBody!.instantiate1 x).headBeta.cleanupAnnotations).headBeta
    let a := strip (← instantiateMVars ty.appArg!)
    let b := strip goal.appArg!
    unless a.getAppFn.isConst && headName a == headName b && a.getAppNumArgs == b.getAppNumArgs do return
    let info ← getFunInfoNArgs b.getAppFn b.getAppNumArgs
    for u in a.getAppArgs, v in b.getAppArgs, p in info.paramInfo do
      if p.binderInfo.isImplicit && u.getAppFn.isMVar then discard (isDefEq u v)

/-- `applyUnified` for the classes that the judgments read. -/
def applyRule (g : MVarId) (e : Expr) (given? : Option (Name × Expr) := none)
    (prepare : Expr → Expr → MetaM Unit := unifyImplicit) : MetaM (List MVarId) :=
  applyUnified [``Decidable, ``DecidableEq, ``DecidablePred, ``DecidableRel, ``Fintype, ``Enc, ``Enumeration,
    ``InterfaceCode] g e given? prepare

/-- Applies the rule `n` with some of its arguments given by name. -/
def applyWith (g : MVarId) (n : Name) (given : Array (Name × Expr)) : TacticM (Option (List MVarId)) := do
  unless (← getEnv).contains n do return none
  observing? <| Tactic.run g <| withoutRecover do
    let args ← given.mapM fun (x, v) => do `(Parser.Term.namedArgument| ($(mkIdent x) := $(← Term.exprToSyntax v)))
    evalTactic (← `(tactic| apply $(mkIdent n) $args:namedArgument*))

/-- Equality as the rules see it. -/
def same (a b : Expr) : MetaM Bool := withAssignableSyntheticOpaque (withReducibleAndInstances (isDefEq a b))

/-- The head of the family `e`, if no unification of the rules can change it. -/
def rigidHead? (e : Expr) : MetaM (Option Expr) := do
  let f := e.getLambdaBody.cleanupAnnotations.getAppFn
  match f with
  | .forallE .. => return some (.sort 0)
  | .fvar x => return if ← x.isLetVar then none else some f
  | .const n _ =>
    let env ← getEnv
    let plain := match env.find? n with
      | some (.inductInfo _) => true
      | some (.defnInfo _) =>
        n.getRoot != ``Nat && !env.isProjectionFn n && !isAuxRecursor env n && !isMatcherCore env n
      | _ => false
    let folded := [.semireducible, .irreducible].contains (← getReducibilityStatus n)
    return if plain && folded then some (.const n []) else none
  | _ => return none

/-- Whether the types of the family `α` are `Unit`, all of whose objects are equal. -/
def isUnit (α : Expr) : Bool := [``Unit, ``PUnit].any α.getLambdaBody.isAppOf

/-- Whether two judgments `Poly` speak of types or objects with different heads. -/
def apart (a b : Expr) : MetaM Bool := do
  unless a.isAppOfArity ``Poly 4 && b.isAppOfArity ``Poly 4 do return false
  let differ (x y : Expr) : MetaM Bool := do
    let (some u, some v) := (← rigidHead? x, ← rigidHead? y) | return false
    return u != v
  differ (a.getArg! 1) (b.getArg! 1) <||> (pure !isUnit (a.getArg! 1) <&&> differ a.appArg! b.appArg!)

/-- A goal in the context of `g`. -/
def fresh (g : MVarId) (ty : Expr) : MetaM Expr :=
  g.withContext do mkFreshExprSyntheticOpaqueMVar (← instantiateMVars ty)

/-- An unknown element of the type, pairs being pairs of unknowns. -/
partial def unknown (α : Expr) : MetaM Expr := do
  let α ← whnfR α
  if α.isAppOfArity ``Prod 2 then mkAppM ``Prod.mk #[← unknown α.appFn!.appArg!, ← unknown α.appArg!]
  else if α.isConstOf ``UnaryNumber then inUnary <$> mkFreshExprMVar (mkConst ``Nat)
  else mkFreshExprMVar α

/-- The local context without `Γ` and what depends on it. -/
def without (Γ : Expr) : MetaM LocalContext := do
  let mut lctx ← getLCtx
  let mut gone := #[Γ]
  for d in ← getLCtx do
    if d.toExpr == Γ || reads gone (← instantiateMVars d.type) || d.value?.any (reads gone) then
      gone := gone.push d.toExpr
      lctx := lctx.erase d.fvarId
  return lctx

/-! ## Facts -/

/-- Something that is known: a hypothesis, a field of one, or a part of a computed object. -/
structure Fact where
  pf : Expr
  ty : Expr
  head : Name
  /-- It serves only as the hypothesis of a rule `@[poly_fwd]`. -/
  part : Bool := false
  deriving Inhabited

/-- The definitions and equations that may be used. -/
structure Cfg where
  /-- results are marked for `sized`, which the caller runs -/
  marks : Bool := false
  defs : NameSet := {}
  eqns : Array (Name × Expr) := #[]
  /-- inside an attempt that is dropped if judgments are left -/
  trial : Bool := false
  /-- a height is sought: only values at hand are measured, none is computed anew -/
  atHand : Bool := false
  /-- the arguments of the rule for whose value a height is sought, with the variables that they read -/
  args : Array (Fact × Array FVarId) := #[]
  /-- the functions that are being computed from their values -/
  tabulated : NameSet := {}

/-- The goals met so far, and what the hypotheses give. -/
structure St where
  /-- the goals that were treated, with their proofs; `none` if no stage applied -/
  seen : Std.HashMap Expr (Option Expr) := {}
  /-- the goals in work, with their depth -/
  open_ : Std.HashMap Expr Nat := {}
  /-- the least depth of a goal in work that was met again -/
  low : Option Nat := none
  /-- the goals that are known to leave judgments -/
  failed : Std.HashSet Expr := {}
  /-- the side conditions that were tried -/
  hard : Std.HashSet MVarId := {}
  /-- the values of `known` for each hypothesis -/
  facts : Std.HashMap FVarId (Array Fact) := {}
  /-- the same with all parts -/
  parts : Std.HashMap FVarId (Array Fact) := {}
  /-- the values of `givenBy`; the tactic `long` keeps its own lists of facts here too -/
  given : Std.HashMap Expr (Array Fact) := {}

/-- The monad of `poly`. -/
abbrev PolyM := ReaderT Cfg (StateRefT St TacticM)

/-- The step back to the present state, with the goals that were treated so far. -/
def checkpoint : PolyM (PolyM Unit) := do
  let (saved, seen) := (← Tactic.saveState, (← get).seen)
  return do saved.restore; modify ({ · with seen })

/-- Whether `ty` is a structure of propositions whose fields count. -/
def isBundle (ty : Expr) : MetaM Bool := do
  let some n := ty.getAppFn.constName? | return false
  let env ← getEnv
  return isStructure env n && ![``PolyT, ``Ctx.Le, ``Iff].contains n && !atomAttr.hasTag env n &&
    (n == ``And || ours n)

/-- The fields of `pf`, a proof of a structure with the head `S`, that can be read. -/
def readable (S : Name) (pf : Expr) : MetaM (Array Expr) := do
  (getStructureFields (← getEnv) S).filterMapM fun a => observing? (mkProjection pf a)

/-- The parts of the object of which `f` speaks, with the proofs that they are computed. -/
def components (f : Fact) : MetaM (Array Fact) := do
  unless f.head == ``Poly && f.ty.isAppOfArity ``Poly 4 do return #[]
  let .forallE _ dom _ _ ← whnf (← inferType f.ty.appArg!) | return #[]
  withLocalDeclD `i dom fun x => do
    let s ← tidy (mkApp f.ty.appArg! x)
    let α ← whnfR (mkApp (f.ty.getArg! 1) x).headBeta
    let some n := α.getAppFn.constName? | return #[]
    unless isStructure (← getEnv) n && n != ``UnaryNumber do return #[]
    let e := mkEnc ((f.ty.getArg! 1).beta #[x]) ((f.ty.getArg! 2).beta #[x]) s
    let lam (b : Expr) := Expr.lam `i dom (b.abstract #[x]) .default
    let shown ← isConstructorApp s
    (getStructureFields (← getEnv) n).filterMapM fun a => observing? do
      let y ← mkProjection s a
      if ← isProof y <||> isType y then failure
      let some p ← findPath e (← mkAppM ``Enc.enc #[y]) true | failure
      let pf ← follow p (f.ty.getArg! 0) (lam e) f.pf
      let ty ← mkAppOptM ``Poly #[f.ty.getArg! 0, none, none, lam (← tidy y)]
      return { pf := ← mkExpectedTypeHint pf ty, ty, head := ``Poly, part := f.part || !shown }

/-- The fact with what it contains: fields of bundles, and parts of objects (`deep`: of all objects). -/
partial def closure (pf : Expr) (deep : Bool) (fuel := bundleDepth) : MetaM (Array Fact) := do
  let ty ← instantiateMVars (← inferType pf)
  if [``Poly.Constant, ``PolyU.Constant, ``PBd.Constant].any ty.isAppOf then
    return ← closure (← mkExpectedTypeHint pf (← unfoldDefinition ty)) deep fuel
  let ty := if ty.isAppOfArity `QL.Known 2 then ty.appFn!.appArg! else ty
  let body ← Core.betaReduce (← judgment ty.getForallBody)
  let f : Fact := { pf, ty := if ty.isForall then ty else body, head := headName body }
  if ty.isForall || fuel == 0 then return #[f]
  if ← isBundle body then
    let pf ← if body == ty then pure pf else mkExpectedTypeHint pf body
    return #[f] ++ (← (← readable f.head pf).flatMapM (closure · deep (fuel - 1)))
  let rec parts (f : Fact) (k : Nat) : MetaM (Array Fact) := do
    if k == 0 || !f.ty.isAppOfArity ``Poly 4 then return #[f]
    unless deep || (← getEnv).isConstructor (headName f.ty.appArg!.getLambdaBody) do return #[f]
    return #[f] ++ (← (← components f).flatMapM (parts · (k - 1)))
  if f.head == ``Poly then parts f partDepth else return #[f]

/-- The facts of the local context; `deep`: with the variables of the contexts and all parts. -/
def known (deep := false) : PolyM (Array Fact) := do
  let mut out := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let st ← get
    if let some fs := (if deep then st.parts else st.facts)[d.fvarId]? then out := out ++ fs; continue
    let ty ← instantiateMVars d.type
    let fs ← if ty.isConstOf ``Ctx then
        let Γ ← showCtx d.toExpr
        if deep && Γ.isAppOf ``Ctx.ext then
          let v ← mkAppOptM ``Poly.var (Γ.getAppArgs.map some)
          let v ← mkExpectedTypeHint v (slim ((← inferType v).setArg 0 d.toExpr))
          pure ((← closure v true).map ({ · with part := true }))
        else pure #[]
      else if ← isProp ty then closure d.toExpr deep else pure #[]
    unless ty.hasExprMVar do
      modify fun s => if deep then { s with parts := s.parts.insert d.fvarId fs }
        else { s with facts := s.facts.insert d.fvarId fs }
    out := out ++ fs
  let lctx ← getLCtx
  return out ++ (← read).args.filterMap fun (f, xs) => if xs.all lctx.contains then some f else none

/-- What the context `Γ` gives by its definition: the rules `@[poly_fwd]` without hypotheses, with their parts. -/
def givenBy (Γ : Expr) : PolyM (Array Fact) := do
  if Γ.isFVar then return #[]
  if let some fs := (← get).given[Γ]? then return fs
  let fs ← (baseExt.getState (← getEnv)).flatMapM fun n => return (← observing? (m := MetaM) do
    let r ← openedConst n
    unless ← withReducibleAndInstances (isDefEq (r.concl.getArg! 0) Γ) do failure
    let c ← instantiateMVars r.concl
    closure (← mkExpectedTypeHint (← instantiateMVars r.proof) (c.setArg 0 Γ)) true).getD #[]
  modify fun s => { s with given := s.given.insert Γ fs }
  return fs

/-- The rules of a table for the subject of `ty`. -/
def lookup {α : Type} (d : DiscrTree α) (ty : Expr) : MetaM (Array α) := do
  let .forallE _ dom _ _ ← whnf (← inferType ty.appArg!) | return #[]
  withLocalDeclD `i dom fun x => do
    let t := (slim (← Core.betaReduce (mkApp ty.appArg! x))).cleanupAnnotations
    if t.getAppFn.isMVar then return #[]
    withReducible (d.getMatch (mkApp (.const ty.getAppFn.constName! []) t))

/-- A proof of `ty` from a fact by rules `@[poly_fwd]`, with the goals that it leaves; an unknown object is looked for
among the oldest facts first, which are the smallest. -/
partial def readOff (fs : Bool → PolyM (Array Fact)) (ty : Expr) (fuel : Nat) (top := false) :
    PolyM (Option (Expr × List MVarId)) := do
  let ty ← judgment (← instantiateMVars ty)
  unless top do
    let unknown := ty.appArg!.eta.getAppFn.isMVar
    let facts ← fs unknown
    for f in if unknown then facts.reverse else facts do
      if ty.isAppOf f.head && !f.ty.isForall then
        if ← notM (apart f.ty ty) <&&> same f.ty ty then return some (f.pf, [])
  if fuel == 0 then return none
  for n in ← lookup (fwdExt.getState (← getEnv)) ty do
    let saved ← Meta.saveState
    try
      let r ← openedConst n
      unless ← same r.concl ty do failure
      let mut gs := []
      if let some m ← r.args.findM? fun m => do isJudgment (← judgment (← instantiateMVars (← inferType m))) then
        let some (p, l) ← readOff fs (← inferType m) (fuel - 1) | failure
        m.mvarId!.assign p; gs := l
      return some (r.proof, gs ++ (← r.rest).toList)
    catch _ => saved.restore
  return none

end QL.PolyTac
