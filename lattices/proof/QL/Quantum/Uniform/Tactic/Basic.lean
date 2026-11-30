/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Uniform.Rules
import QL.Data.Matrix.Basic
public import QL.Quantum.Uniform.Tactic.Attr

/-! # The tactic `staged`

It is `poly` with a first walk through judgments over a context `Q : QCtx` of a circuit: `Q.Ok`, registers, circuits.
What these ask of classical computations is left to the engine of `poly`. -/

/-- What holds all members holds some. -/
public theorem QL.Small.of_all {Γ : Ctx} {α : Γ.ι → Type} [∀ i, Enc (α i)] {P : ∀ i, α i → Prop}
    (h : Small Γ α fun _ _ => True) : Small Γ α P := h.mono fun _ _ _ => trivial

public meta section

namespace QL.PolyTac

open Lean Meta Elab Tactic Terms

/-- The fields of abbreviations, such as contexts that are built from others, are read off. -/
def flat (e : Expr) : MetaM Expr := do
  tidy (← Meta.transform (← instantiateMVars e) (pre := fun e => do
    let some n := e.getAppFn.constName? | return .continue
    if n == ``QCtx.on then return .visit ((← unfoldDefinition? e).getD e)
    let some p ← getProjectionFnInfo? n | return .continue
    let some s := e.getAppArgs[p.numParams]? | return .continue
    unless ← pure (!p.fromClass && n.getRoot == `QL && p.ctorName != ``Ctx.mk) <&&> s.getAppFn.constName?.elim
      (pure s.isFVar) isReducible do return .continue
    let s ← whnfR s
    unless s.isAppOf p.ctorName do return .continue
    return .visit ((s.getArg! (p.numParams + p.i)).beta (e.getAppArgs.extract (p.numParams + 1)))))

/-- The context of the circuit of which a judgment speaks. -/
def circuitCtx? (ty : Expr) : MetaM (Option Expr) := do
  if ty.isAppOf ``Small then
    let Γ := ty.getArg! 0
    return if Γ.isAppOfArity ``QCtx.all 1 then Γ.appArg! else mkApp (.const ``QCtx.of []) Γ
  ty.getAppArgs.findM? fun a => return (← instantiateMVars (← inferType a)).isConstOf ``QCtx

/-- `t` as a function of the parameters `i`, which are `p` in the situation `x`. -/
partial def ofParameters (x p i t : Expr) : MetaM Expr := do
  let rec pieces (p i : Expr) : List (Expr × Expr) :=
    if p.isAppOfArity ``Sigma.mk 4 then
      pieces p.appFn!.appArg! (.proj ``Sigma 0 i) ++ pieces p.appArg! (.proj ``Sigma 1 i)
    else if p.isAppOfArity ``Subtype.mk 4 then pieces p.appFn!.appArg! (.proj ``Subtype 0 i)
    else [(p, i)]
  let t := t.replace fun e => (pieces p i).lookup e
  if x.occurs t then failure else return t

/-- Where the rule applies an unknown family to the parameters `p` or to parts of variables, it is read off the goal. -/
partial def readFamilies (x p : Expr) (a b : Expr) : MetaM Unit := do
  let a := (← instantiateMVars a).headBeta
  unless a.hasExprMVar do return
  if a.getAppFn.isMVar then
    let some y := a.getAppArgs[0]? | return
    if a.getAppArgs.all (·.isFVar) then discard (isDefEq a b); return
    if y != p && y != x then return
    discard <| observing? <| forallBoundedTelescope (← inferType a.getAppFn) a.getAppNumArgs fun zs _ => do
      let b := b.replace fun e => ((a.getAppArgs.zip zs).toList.drop 1).lookup e
      let f ← mkLambdaFVars zs (← if y == x then pure (b.replaceFVar x zs[0]!) else ofParameters x p zs[0]! b)
      unless ← isDefEq a.getAppFn f do failure
    return
  match a, b with
  | .lam n d u _, .lam _ d' v _ | .forallE n d u _, .forallE _ d' v _ =>
    readFamilies x p d d'
    withLocalDeclD n d' fun y => readFamilies x p (u.instantiate1 y) (v.instantiate1 y)
  | .proj _ _ u, .proj _ _ v => readFamilies x p u v
  | _, _ =>
    if a.getAppFn == b.getAppFn || a.getAppFn.isConst && a.getAppFn.constName? == b.getAppFn.constName? then
      for u in a.getAppArgs, v in b.getAppArgs do readFamilies x p u v
    else
      let a' ← whnfR a
      let b' ← whnfR b
      if a' != a || b' != b then readFamilies x p a' b'

/-- Components of pairs without their type arguments. -/
partial def bare (e : Expr) : Expr := e.replace fun e =>
  if e.isAppOfArity ``Prod.fst 3 then some (.proj ``Prod 0 (bare e.appArg!))
  else if e.isAppOfArity ``Prod.snd 3 then some (.proj ``Prod 1 (bare e.appArg!))
  else none

/-- The context of the rule is that of the goal, and so are the families over the parameters. -/
def unifyFamilies (ty goal : Expr) : MetaM Unit := do
  let ty ← judgment ty
  let goal ← judgment (← instantiateMVars goal)
  unless ty.getAppFn == goal.getAppFn && ty.getAppNumArgs == goal.getAppNumArgs do return
  let ctx (e : Expr) : MetaM (Option Expr) :=
    if (e.getArg! 0).isAppOf ``QCtx.all then pure (e.getArg! 0).appArg! else circuitCtx? e
  let (some Q', some Q) := (← ctx ty, ← ctx goal) | return
  unless ← isDefEq Q' Q do return
  withLocalDeclD `j (mkApp (.const ``Ctx.ι []) (← flat (mkApp (.const ``QCtx.all []) Q))) fun x => do
    let p ← flat (mkApp2 (.const ``QCtx.π []) Q x)
    for u in ty.getAppArgs, v in goal.getAppArgs do
      let .forallE _ d _ _ ← whnfR (← inferType v) | continue
      if ← isDefEq d (← inferType x) then readFamilies x p (bare (← flat (mkApp u x))) (bare (← flat (mkApp v x)))

/-- The premises of the rule `e`. A rule from the list is also used if it fits after unfolding definitions. -/
def useRule (g : MVarId) (e : Expr) : MetaM (List MVarId) :=
  applyRule g e (prepare := unifyFamilies) <|> do
    guard e.isFVar
    let (_, _, ty) ← forallMetaTelescope (← inferType e)
    let goal ← g.getType
    withAssignableSyntheticOpaque do
      withReducibleAndInstances (unifyFamilies ty goal)
      let (some a, some b) := (← topic? (← judgment ty), ← topic? (← judgment goal)) | failure
      unless ← isDefEq a b <&&> isDefEq ty goal do failure
    applyRule (← g.replaceTargetDefEq (← instantiateMVars ty)) e (prepare := unifyFamilies)

/-- The situation `z`, which has unknowns, is `t`, up to proofs. -/
partial def meet (z t : Expr) : MetaM Bool := do
  if z.isAppOfArity ``Sigma.mk 4 then
    meet z.appFn!.appArg! (← tidy (.proj ``Sigma 0 t)) <&&> meet z.appArg! (← tidy (.proj ``Sigma 1 t))
  else if z.isAppOfArity ``Subtype.mk 4 then meet z.appFn!.appArg! (← tidy (.proj ``Subtype 0 t))
  else same z t

/-- The proof of `Q.Hom Q' φ₀ φ`, where `o : Q.all.Le Q'.all φ` takes `x` to `z`. -/
def homOver (g : MVarId) (facts : Array Fact) (Q Q' x z o : Expr) : MetaM (Expr × List MVarId) := do
  let field (n : Name) (Q : Expr) := flat (mkApp (.const n []) Q)
  let par ← field ``QCtx.par Q
  withLocalDeclD `i (mkApp (.const ``Ctx.ι []) par) fun i => do
    let image ← flat (mkApp2 (.const ``QCtx.π []) Q' z)
    let t ← ofParameters x (← flat (mkApp2 (.const ``QCtx.π []) Q x)) i image
    for m in ← reach g facts par i (← field ``QCtx.par Q') do
      let r ← observing? do
        let (z₀, k) ← m
        unless ← meet z₀ t do failure
        let (o₀, gs) ← k
        let map (o : Expr) : MetaM Expr := return (← whnfR (← inferType o)).appArg!
        let comm ← mkLambdaFVars #[x] (← mkEqRefl (mkApp2 (.const ``QCtx.π []) Q' (mkApp (← map o) x)))
        return (← mkAppOptM ``QCtx.Hom.mk #[Q, Q', ← map o₀, ← map o, comm, o₀, o], gs)
      if let some r := r then return r
    failure

/-- The rule `n` with the premises `given`. -/
def applyTo (g : MVarId) (n : Name) (given : List Expr) : MetaM (List MVarId) := do
  let goal ← judgment (← instantiateMVars (← g.getType))
  let c ← mkConstWithFreshMVarLevels n
  let (ms, bs, ty) ← forallMetaTelescope (← inferType c)
  let ty ← judgment ty
  let ctx (e : Expr) :
      MetaM Expr := do if e.isAppOf ``Small then pure (e.getArg! 0) else (← circuitCtx? e).getDM failure
  unless ← isDefEq (← ctx ty) (← ctx goal) do failure
  for h in given do
    let t ← judgment (← instantiateMVars (← inferType h))
    let some m ← ms.findM? fun m => return (← judgment (← inferType m)).getAppFn == t.getAppFn | failure
    unless ← isDefEq m h do failure
  unless ← withAssignableSyntheticOpaque (isDefEq ty goal) do failure
  for m in ms, b in bs do
    if b.isInstImplicit && !(← m.mvarId!.isAssigned) then m.mvarId!.assign (← synthInstance (← inferType m))
  g.assign (mkAppN c ms)
  let gs ← ms.toList.filterM fun m => notM m.mvarId!.isAssigned
  gs.mapM fun m => do m.mvarId!.setKind .syntheticOpaque; return m.mvarId!

/-- The value of an abbreviation. -/
def unfolded? (Q : Expr) : MetaM (Option Expr) := do
  return (← if Q.isFVar then Q.fvarId!.getValue? else withReducible (unfoldDefinition? Q)).map (·.headBeta)

/-- Whether only side conditions are left. -/
def onlySide (gs : List MVarId) : MetaM Bool := gs.allM fun g => g.withContext do
  if ← g.isAssigned then return true
  let t ← judgment (← instantiateMVars (← g.getType))
  return !(← isProp t) || t.getAppFn.constName?.all fun n => (privateToUserName n).getRoot != `QL

section
variable (walk : MVarId → PolyM (List MVarId)) (g : MVarId) (ty : Expr) (facts : Array Fact)

/-- An attempt that is kept only if it leaves side conditions alone; circuits are treated first, since they say which
basis states occur. -/
def attempt (x : MetaM (List MVarId)) (kept : List MVarId → MetaM Bool := onlySide) : PolyM (Option (List MVarId)) :=
  keptIf walk (kept ·) do
    let some gs ← observing? (m := MetaM) x | return none
    let (registers, rest) ← gs.partitionM fun g => do
      let t ← judgment (← instantiateMVars (← g.getType))
      return [``Small, `QL.QCtx.Occ].any t.isAppOf || (← topic? t).isNone || (← isJudgment t)
    return some (rest ++ registers)

/-- A property of the context follows its construction: the rule `J.ext` for `J (Q.ext ..)`. -/
partial def byConstruction (Q : Expr) : PolyM (Option (List MVarId)) := do
  if let .const n _ := Q.getAppFn then
    let rule := ty.getAppFn.constName! ++ .mkSimple n.getString!
    if (← getEnv).contains rule then
      let g ← g.replaceTargetDefEq (mkApp ty.appFn! Q)
      return ← on walk (← observing? (m := MetaM) do applyRule g (← mkConstWithFreshMVarLevels rule))
  let some Q ← unfolded? Q | return none
  byConstruction Q

/-- A fact on another context is carried over; types of registers are compared with abbreviations unfolded. -/
def byCarrying (Q topic x : Expr) : PolyM (Option (List MVarId)) := do
  let env ← getEnv
  let head := ty.getAppFn.constName!
  let all (Q : Expr) := flat (mkApp (.const ``QCtx.all []) Q)
  let t ← flat (mkApp topic x)
  for f in facts do
    if f.head != head || f.ty.isForall then continue
    let (some Q', some s) := (← circuitCtx? f.ty, ← topic? f.ty) | continue
    let s' ← flat (mkApp s (← mkFreshExprMVar (← inferType s).bindingDomain!))
    let opened (e : Expr) : MetaM Expr := if head == ``Small then whnfR e else pure e
    unless headKey env (← opened s') == headKey env (← opened t) || !s.isLambda do continue
    for m in ← reach g facts (← all Q) x (← all Q') do
      let r ← attempt walk do
        let (z, k) ← m
        unless ← same (← flat (mkApp s z)) t do failure
        let (o, gs) ← k
        if head == ``Small || !env.contains (head ++ `via) then return gs ++ (← applyTo g (head ++ `le) [f.pf, o])
        let (hom, gs') ← homOver g facts Q Q' x z o
        return gs ++ gs' ++ (← applyTo g (head ++ `via) [f.pf, hom])
      if r.isSome then return r
  return none

/-- The rules in the list and the rules `@[staged]`: the first that closes the goal, else the first that applies. -/
def byStagedRule (topic x : Expr) : PolyM (Option (List MVarId)) := do
  let head := ty.getAppFn.constName!
  let t ← flat (mkApp topic x)
  let found ← withReducible ((polyExt.getState (← getEnv)).getMatch (stagedKey head t))
  let heads := [circuitOf t, ← whnfR (circuitOf t)].map (·.getAppFn.constName?)
  let about (f : Fact) : Bool :=
    let s := (circuitOf f.ty.getForallBody.appArg!.getLambdaBody).getAppFn
    !s.isConst || s.isConstOf ``True || s.isConstOf ``Top.top || heads.contains s.constName?
  let rules := (facts.filter fun f => f.head == head && f.ty.isForall && about f).map (·.pf) ++
    (← (found.qsort fun a b => a.2 > b.2).mapM fun r => mkConstWithFreshMVarLevels r.1)
  let rules ← rules.filterM fun e => (withoutModifyingState do
    return (← observing? (useRule g e)).isSome : MetaM Bool)
  if rules.size > 1 || head == ``Small then
    if let some gs ← rules.findSomeM? fun e => attempt walk (useRule g e) then return gs
  if head == ``Small then return none
  rules[0]?.bindM fun e => attempt walk (useRule g e) fun _ => pure true

/-- A register whose type does not depend on the newest variable is one of the older context. -/
partial def byOlderRegister (Q x : Expr) : PolyM (Option (List MVarId)) := do
  unless ty.isAppOf ``Small do return none
  unless [``QCtx.ext, ``QCtx.extPar, ``QCtx.sub].any Q.isAppOf do
    let some Q ← unfolded? Q | return none
    return ← byOlderRegister Q x
  let ty ← flat ty
  attempt walk do
    let c := { g, ty, head := ``Small, facts, dom := ← inferType x, x, t := x }
    let some h ← older c (ty.getArg! 0) | failure
    let t ← h.getType
    return [← h.replaceTargetDefEq
      (mkAppN t.getAppFn (t.getAppArgs.set! 0 (mkApp (.const ``QCtx.all []) (Q.getArg! 0))))]

/-- A circuit that can be inverted serves where less is asked; `next` goes on with it. -/
def byOneWay (next : MVarId → PolyM (Option (List MVarId))) : PolyM (Option (List MVarId)) := do
  let rule := ty.getAppFn.constName! ++ `oneWay
  unless (← getEnv).contains rule && !ty.getAppArgs.any (·.isConstOf ``True) do return none
  keptIf (pure [·]) (onlySide ·) do
    let some [h] ← observing? (m := MetaM) do applyRule g (← mkConstWithFreshMVarLevels rule) | return none
    next h

/-- If nothing says which basis states occur, all do; `early`: only where no rule could say it. -/
def byAllStates (early : Bool) : PolyM (Option (List MVarId)) := do
  let unknown ← ty.getAppArgs.filterM fun a => do
    pure (a.getLambdaBody.getAppFn.isMVar && !(early && a.eta.isMVar)) <&&>
      forallTelescopeReducing (← inferType a) fun xs b => pure (b.isProp && xs.size > 1)
  if unknown.isEmpty then return none
  for a in unknown do
    let P ← instantiateMVars a.getLambdaBody.getAppFn
    if P.isMVar then P.mvarId!.assign (← mkAppOptM ``Top.top #[← inferType P, none])
  walk g

/-- What depends on the parameters only is computed from them. -/
def byParameters : PolyM (Option (List MVarId)) := do
  let ty ← whnfR ty
  let some (_, rule) := [(``Poly, ``QCtx.Ok.poly), (``PBd, ``QCtx.Ok.pbd)].find? (ty.isAppOf ·.1) | return none
  unless (ty.getArg! 0).isAppOf ``QCtx.all && ty.appArg!.eta.getLambdaBody.hasLooseBVars do return none
  keptIf (pure [·]) (pure ·.isEmpty) do
    let some gs ← observing? (m := MetaM) do
        applyRule (← g.replaceTargetDefEq ty) (.const rule []) (prepare := unifyFamilies)
      | return none
    gs.flatMapM walk

/-- A listed definition is unfolded. -/
def byListed (topic x : Expr) : PolyM (Option (List MVarId)) := do
  let some t ← unfoldListed (← read).defs (← flat (mkApp topic x)) | return none
  let new ← mkLambdaFVars #[x] t
  walk (← g.replaceTargetDefEq (mkAppN ty.getAppFn (ty.getAppArgs.map fun a => if a == topic then new else a)))

end

/-- The goals that `staged` leaves of `g`. -/
partial def walk (g : MVarId) : PolyM (List MVarId) := withIncRecDepth <| g.withContext do
  if ← g.isAssigned then return []
  let ty ← Core.betaReduce (← judgment (← instantiateMVars (← g.getType)))
  unless ← isProp ty do return [g]
  if ty.isForall && ty.getForallBody.getAppArgs.any (·.isAppOf ``QCtx.ext) then return ← walk (← g.intros).2
  let some Q ← circuitCtx? ty | do
    if let some gs ← byParameters walk g ty then return gs
    let gs ← go (← g.replaceTargetDefEq (← flat ty))
    gs.flatMapM fun g => do if (← g.getType).isAppOf ``Small then walk g else pure [g]
  checkSystem "staged"
  trace[poly] "{ty}"
  let facts ← known
  for f in facts do
    if ty.isAppOf f.head && !f.ty.isForall then if ← same f.ty ty then g.assign f.pf; return []
  if let some (some (.mvar h)) := (← get).seen[ty]? then
    if (← h.getDecl).lctx.isSubPrefixOf (← getLCtx) then g.assign (.mvar h); return []
  let gs ← enter g ty Q facts
  unless gs.contains g || ty.hasExprMVar do modify fun s => { s with seen := s.seen.insert ty (some (.mvar g)) }
  return gs
where enter (g : MVarId) (ty Q : Expr) (facts : Array Fact) : PolyM (List MVarId) := do
  let parts : PolyM (Option (List MVarId)) := do
    if ← pure (!ty.isAppOf `QL.QCtx.Occ) <&&> isBundle ty then attempt walk g.constructor else pure none
  let some topic ← topic? ty | return (← [byConstruction walk g ty Q, parts].findSomeM? id).getD [g]
  let r ← withLocalDeclD `j (mkApp (.const ``Ctx.ι []) (← flat (mkApp (.const ``QCtx.all []) Q))) fun x => do
    let every : PolyM (Option (List MVarId)) := do
      unless ty.isAppOf ``Small && !ty.appArg!.getLambdaBody.isConstOf ``True do return none
      attempt walk (applyRule g (.const ``Small.of_all []))
    let register := [``Small, `QL.QCtx.Occ].any ty.isAppOf
    [byAllStates walk g ty true, byCarrying walk g ty facts Q topic x,
      byOneWay g ty fun h => do byCarrying walk h (← instantiateMVars (← h.getType)) facts Q topic x,
      if register then byAllStates walk g ty false else pure none, byOlderRegister walk g ty facts Q x,
      byStagedRule walk g ty facts topic x, byListed walk g ty topic x, byOneWay g ty (walk ·), every, parts,
      byAllStates walk g ty false].findSomeM? id
  if ty.isAppOf ``Small && r.isNone then return [← g.replaceTargetDefEq (← flat ty)]
  return r.getD [g]

/-- Names of contexts are replaced by their values, and the hypotheses are read in the same way as the goals. -/
def walkFrom (g : MVarId) : PolyM (List MVarId) := g.withContext do
  let named ← (← getLCtx).getFVarIds.filterM fun x => do
    return (← x.getDecl).isLet && (← instantiateMVars (← x.getType)).isConstOf ``QCtx
  let mut g ← g.replaceTargetDefEq (← zetaDeltaFVars (← instantiateMVars (← g.getType)) named)
  for d in ← getLCtx do
    if d.isImplementationDetail || d.isLet then continue
    let ty ← instantiateMVars d.type
    if ← pure (!ty.isForall) <&&> isProp ty then
      let ty' ← flat (← zetaDeltaFVars ty named)
      if ty' != ty then g ← g.replaceLocalDeclDefEq d.fvarId ty'
  walk g

/-- `staged [f, e, h]` proves that a context is sound, that a register is held by polynomially many qubits, or that a
uniform circuit carries out a text; the list is that of `poly`, rules for circuits being facts. -/
syntax (name := stagedTac) "staged" (" [" term,* "]")? : tactic

elab_rules : tactic
  | `(tactic| staged $[[$ts,*]]?) => run (ts.map (·.getElems) |>.getD #[]) walkFrom

end QL.PolyTac

end

public section

namespace QL

@[staged high] theorem QCtx.Reg.finPi {Q : QCtx} {A : Q.all.ι → Type} [∀ j, Enc (A j)] {n : Q.all.ι → ℕ}
    (hn : PBd Q.all n) (hA : Q.Reg A) : Q.Reg fun j => Fin (n j) → A j :=
  (Small.finPi hn hA).mono fun _ _ _ _ => trivial

attribute [staged] QCtx.Reg.prod QCtx.Reg.pi QCtx.Reg.unit QCtx.Reg.bool Small.zmod Poly.small
attribute [staged high + 1] Small.residue Small.bits
attribute [staged low] PolyEnum.small
attribute [staged] QOp.ctl QOp.kronecker QOp.had QOp.walsh QOp.kron_had
 QState.ket QState.mulVec
attribute [staged high] QOp.kronecker_one

end QL
