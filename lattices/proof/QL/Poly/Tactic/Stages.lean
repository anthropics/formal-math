/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Poly.Tactic.Side
public import QL.Poly.Tactic.SizeAttr
import PaperDefs.Common.Encodings

/-! # The attempts of `poly` at a goal; their order is the list in `step` and `stages` -/

/-- The statement of `fallback`, which the situation may know with better bounds. If its judgment has a rule `better`,
the bounds are compared. -/
@[extract_unfold] public abbrev QL.Known {q : Prop} (_fallback : q) : Prop := q

public meta section

namespace QL.PolyTac

open Lean Meta Elab Tactic Terms

/-- Numerals in unary below this bound are written into the program. -/
def smallNumeral : Nat := 64

/-- Whether only sizes and side conditions are left. -/
def settled (gs : List MVarId) : MetaM Bool := gs.allM fun g => g.withContext do
  if ← g.isAssigned then return true
  let t ← judgment (← instantiateMVars (← g.getType))
  return t.isAppOf ``Small || !(← isJudgment t)

/-- The depth of a context without a name above which no bound through types is looked for. -/
def unnamedDepth : UInt32 := 6

/-- Whether objects of type `α` are compound and have a size that the type bounds. -/
def boundedType (α : Expr) : MetaM Bool := do
  let α ← whnfR α
  if [``Bool, ``Fin, ``PUnit, `ZMod].any α.isAppOf || α.isSort || α.hasExprMVar then return false
  unless (← getEnv).contains `Finite do return false
  return (← observing? (synthInstance (mkApp (.const `Finite [1]) α))).isSome

/-- The name of the note that a result has a type of bounded size, where this is not to be used. -/
def unsized : Name := `unsized

/-- The goal `g` again; if its result has a type of bounded size, `sized` may improve the bound for the size later. -/
def marked (g : MVarId) : MetaM MVarId := g.withContext do
  let ty ← judgment (← instantiateMVars (← g.getType))
  let some head := ty.getAppFn.constName? | return g
  unless (← getEnv).contains (head ++ `byType) && SizeTac.size.calls.get (← getOptions) == 0 do return g
  -- a nested context that has no name yet makes every search through the type exponential
  if (ty.getArg! 0).approxDepth > unnamedDepth then return g
  let .forallE _ dom b _ ← whnf (← inferType ty.appArg!) | return g
  let bounded ← withLocalDeclD `i dom fun x => do
    let α := slim (← Core.betaReduce (b.instantiate1 x))
    if head == ``Poly then boundedType α else
      let β ← whnfR α
      pure β.isApp <&&> boundedType β.appArg!
  unless bounded do return g
  unless SizeTac.poly.sized.get (← getOptions) do
    discard <| mkFreshExprMVar (mkConst ``True) (userName := unsized)
    return g
  let f ← mkFreshExprSyntheticOpaqueMVar (← mkArrow ty ty) `byType
  let h ← mkFreshExprSyntheticOpaqueMVar ty (← g.getTag)
  g.assign (mkApp f h)
  return h.mvarId!

/-- The goal with its subject `t` rewritten by the equation `e`. -/
def rewrite (g : MVarId) (ty x t e : Expr) : MetaM (Option (List MVarId)) := observing? do
  let rule ← if e.isConst then openedConst e.constName! else opened e
  let pf ← if rule.concl.isAppOf ``Iff then mkPropExt rule.proof else pure rule.proof
  let some (_, l, r) := (← inferType pf).eq? | failure
  unless ← same l t do failure
  let dom ← inferType x
  let gs ← (← rule.rest).toList.mapM fun m => do
    let h ← fresh g (.forallE `i dom ((← instantiateMVars (← m.getType)).abstract #[x]) .default)
    m.assign (mkApp h x)
    return h.mvarId!
  let lam (b : Expr) : MetaM Expr := return .lam `i dom ((← instantiateMVars b).abstract #[x]) .default
  let h ← fresh g (mkApp ty.appFn! (← lam r))
  g.assign (← mkEqMPR
    (← mkCongrArg ty.appFn! (← mkExpectedTypeHint (← mkFunExt (← lam pf)) (← mkEq ty.appArg! (← lam r)))) h)
  return h.mvarId! :: gs

/-- `t` with a listed definition unfolded: at the head, or below `UnaryNumber.mk`, a projection or a coercion to a
function. -/
partial def unfoldListed (defs : NameSet) (t : Expr) : MetaM (Option Expr) := do
  let inside (s : Expr) (put : Expr → Expr) :
      MetaM (Option Expr) := do (← unfoldListed defs s).mapM fun s => tidy (put s)
  match t.getAppFn with
  | .proj n i s => inside s fun s => mkAppN (.proj n i s) t.getAppArgs
  | .const f _ =>
    if defs.contains f then return (← delta? t).map (·.headBeta)
    let k ← if f == ``UnaryNumber.mk then pure 0 else if f == ``DFunLike.coe then pure 4 else
      match ← getProjectionFnInfo? f with
      | some p => if p.fromClass then return none else pure p.numParams
      | none => return none
    let some s := t.getAppArgs[k]? | return none
    inside s (t.setArg k)
  | _ => return none

/-- A goal `J Γ .. fun i => t` with its subject `t` in the situation `x`. -/
structure Goal where
  g : MVarId
  ty : Expr
  head : Name
  facts : Array Fact
  dom : Expr
  x : Expr
  t : Expr

/-- An attempt at a goal; if it applies, it returns the goals that are left in the end. -/
abbrev Stage := Goal → PolyM (Option (List MVarId))

namespace Goal

variable (c : Goal)

/-- The context of the goal. -/
def ctx : Expr := c.ty.getArg! 0

/-- The constant at the head of the subject. -/
def fn : Name := headName c.t

/-- The number below `UnaryNumber.mk`, or the subject. -/
def inner : Expr := number c.t

/-- `UnaryNumber.mk` is put back. -/
def wrap (e : Expr) : Expr := if (unary? c.t).isSome then inUnary e else e

/-- The function of the situation. -/
def lam (b : Expr) : MetaM Expr := return .lam `i c.dom ((← instantiateMVars b).abstract #[c.x]) .default

/-- The goal with the subject written as `b`. -/
def change (b : Expr) : MetaM MVarId := c.g.withContext do c.g.replaceTargetDefEq (mkApp c.ty.appFn! (← c.lam b))

/-- The structure of which the subject is a field. -/
def whole? : MetaM (Option Expr) := return (field? (← getEnv) c.t).map (·.1)

/-- Whether rules build the subject: a list of an index type, a number in unary, a numeral. -/
def built : Bool := c.t.isAppOf ``Enumeration.list || c.inner != c.t || c.t.isAppOf ``OfNat.ofNat

/-- The premises of the rule `n`, if it exists and applies. -/
def rule (n : Name) : MetaM (Option (List MVarId)) := do
  unless (← getEnv).contains n do return none
  observing? (applyRule c.g (← mkConstWithFreshMVarLevels n))

/-- The premises of the rule `n` on the context of the goal, some arguments being given by name. -/
def ruleWith (n : Name) (given : Array (Name × Expr)) : TacticM (Option (List MVarId)) :=
  applyWith c.g n (#[(`Γ, c.ctx)] ++ given)

/-- The rules for the subject with their priorities, the highest first; among equals the more special and the later. -/
def rules : MetaM (Array (Name × Nat)) := do
  let rules ← withReducible ((polyExt.getState (← getEnv)).getMatchWithExtra (mkApp (.const c.head []) c.t))
  return (rules.reverse.insertionSort fun a b => a.1.2 > b.1.2).map (·.1)

/-- The facts with the predicate of the goal that are not quantified. -/
def hyps : Array Fact := c.facts.filter fun f => f.head == c.head && !f.ty.isForall

end Goal

/-- Whether the proof writes a constant into the program that cannot be computed. -/
def writesUncomputable (pf : Expr) : MetaM Bool := do
  let env ← getEnv
  let constant (e : Expr) := e.isAppOfArity ``Poly.const 4 || e.isAppOfArity `QL.Poly.un_const 2
  return ((← zetaReduce (← instantiateMVars pf)).find? fun e =>
    constant e && e.appArg!.getUsedConstants.any (isNoncomputable env)).isSome

section
variable (go : MVarId → PolyM (List MVarId))

/-- Goes on with the premises. -/
def on (gs : Option (List MVarId)) : PolyM (Option (List MVarId)) := gs.mapM (·.flatMapM go)

/-- Goes on with the subject written as `b`. -/
def again (c : Goal) (b : Expr) : PolyM (Option (List MVarId)) := do go (← c.change b)

/-- An attempt that is kept only if what it leaves passes the test. -/
def keptIf (test : List MVarId → PolyM Bool) (x : PolyM (Option (List MVarId))) : PolyM (Option (List MVarId)) := do
  let back ← checkpoint
  if let some gs ← x then
    let gs ← withReader ({ · with trial := true }) (gs.flatMapM go)
    if ← test gs then return some gs
  back; return none

/-- An attempt that is kept only if it leaves sizes and side conditions alone. -/
def closes (x : PolyM (Option (List MVarId))) : PolyM (Option (List MVarId)) := keptIf go (settled ·) x

/-- Whether only side conditions are left, all of which can be closed. -/
def closedAll (gs : List MVarId) : PolyM Bool := settled gs <&&> gs.allM fun g => g.isAssigned <||> side g

/-- A bundle is proved field by field. -/
def split (g : MVarId) (ty : Expr) : PolyM (Option (List MVarId)) := do
  unless ← isBundle ty do return none
  closes go do observing? (m := MetaM) do
    let gs ← (← g.replaceTargetDefEq ty).constructor
    gs.forM fun g => g.headBetaType
    return gs

/-- The goal is a fact; if it has unknowns, a fact on older situations may fix them. -/
def byFact (g : MVarId) (ty : Expr) (facts : Array Fact) : PolyM (Option (List MVarId)) := do
  let head := ty.getAppFn.constName!
  let Γ := ty.getArg! 0
  for f in facts do
    if f.head == head && !f.part then
      let b := f.ty.getForallBody
      unless ← pure (b.isAppOf head && (b.getArg! 0).isFVar && Γ.isFVar && b.getArg! 0 != Γ) <||> apart b ty do
        if let some gs ← observing? (m := MetaM) (applyRule g f.pf) then return ← on go gs
  if ty.hasExprMVar then
    for f in facts do
      if f.head == head && !f.ty.isForall then
        let moved : MetaM _ := do applyRule g (← transport head f.pf (← over Γ (f.ty.getArg! 0)))
        if let some gs ← observing? (m := MetaM) moved then return ← on go gs
  return none

/-- The facts on the situations of `Γ`; `deep`: with the parts of all objects. -/
def factsOn (Γ : Expr) (deep : Bool) : PolyM (Array Fact) := return ((← known deep) ++ (← givenBy Γ)).filter fun f =>
  !f.ty.isForall && f.ty.isApp && !((f.ty.getArg! 0).isFVar && Γ.isFVar && f.ty.getArg! 0 != Γ)

/-- An unknown subject is looked for among the objects at hand. -/
def byWitness : Stage := fun c => do
  unless c.t.getAppFn.isMVar do return none
  let some (p, _) ← readOff (factsOn c.ctx) c.ty 0 | return none
  c.g.assign p; return some []

/-- A field of a constructor is read off. -/
def byReading : Stage := fun c => do
  if let some s ← c.whole? then if ← isConstructorApp (← whnfR s) then return ← again go c (← whnfR c.t)
  let t ← if c.inner == c.t then pure c.t else tidy c.t
  if t == c.t then return none else again go c t

/-- The subject does not depend on the situation; `strict`: it is computable, no proposition, and uses no hypothesis.
A number in unary that may be large is not written into the program. -/
def byConst (strict : Bool) : Stage := fun c => do
  let env ← getEnv
  if c.x.occurs c.t then return none
  if strict then
    if ← pure (c.t.getUsedConstants.any (isNoncomputable env ·)) <||> isProp c.t then return none
    if ← (collectFVars {} c.t).fvarIds.anyM (isProof <| .fvar ·) then return none
  if (unary? c.t).any (·.nat?.all (smallNumeral ≤ ·)) then
    if let some gs ← c.rule (c.head ++ `un_const) then return some gs
  c.rule (c.head ++ `const)

/-- A goal `Γ.Le Δ φ` follows the structure of `Δ`. -/
def byReach : Stage := fun c => do
  unless c.head == ``Ctx.Le do return none
  for m in ← reach c.g c.facts c.ctx c.x (c.ty.getArg! 1) do
    let r ← observing? (m := MetaM) do
      let (z, k) ← m
      unless ← same z c.t do failure
      let (o, gs) ← k
      unless !o.isMVar && (← same (← inferType o) c.ty) do failure
      c.g.assign o; return gs
    if r.isSome then return ← on go r
  return none

/-- The goal for the older variables, if the newest one is not read. -/
def older (c : Goal) (Γ : Expr) : MetaM (Option MVarId) := observing? do
  let ι ← whnfR (situations (Γ.getArg! 0))
  let args ← (c.ty.getAppArgs.extract 1).mapM fun e => do
    unless ← pure e.isLambda <||> return (← whnfR (← inferType e)).isForall do return e
    let b ← Core.betaReduce (mkApp e c.x)
    withLocalDeclD `i ι fun y => do
      let b := b.replace fun e => if isFst c.x e then some y else none
      if c.x.occurs b then failure else mkLambdaFVars #[y] b
  let h ← c.g.withContext do withLCtx (← without c.ctx) (← getLocalInstances) do
    mkFreshExprSyntheticOpaqueMVar (mkAppN c.ty.getAppFn (#[Γ.getArg! 0] ++ args))
  let n := if c.head == ``Ctx.Le then if isSub Γ then ``Ctx.Le.sub else ``Ctx.Le.ext
    else c.head ++ if isSub Γ then `weakenSub else `weaken
  if (← getEnv).contains n then
    let r ← openedConst n
    let some m ← r.args.reverse.findM? fun m => return (← instantiateMVars (← inferType m)).isAppOf c.head | failure
    unless ← isDefEq (← inferType m) (← inferType h) <&&> isDefEq r.concl c.ty do failure
    m.mvarId!.assign h
    c.g.assign (← instantiateMVars r.proof)
  else
    let e ← transport c.head h (← over c.ctx (Γ.getArg! 0))
    unless ← isDefEq (← inferType e) c.ty do failure
    c.g.assign e
  return h.mvarId!

/-- Whether side conditions are left that hold only in the situations of the goal. -/
def needsHere (c : Goal) (gs : List MVarId) : PolyM Bool := do
  let mut needs := false
  for g in gs do
    if ← g.isAssigned then continue
    let .forallE _ d b _ ← instantiateMVars (← g.getType) | continue
    if ← side g then continue
    unless d.isAppOfArity ``Ctx.ι 1 do return false
    let saved ← Tactic.saveState
    let here ← observing? (m := MetaM) do
      let o ← over c.ctx d.appArg!
      let P ← c.lam (b.instantiate1 (← tidy (mkApp (← mapOf o) c.x)))
      fresh c.g (.forallE `i P.bindingDomain! P.bindingBody! .default)
    let holds ← here.elim (pure false) (side ·.mvarId!)
    saved.restore
    if holds then needs := true else return false
  return needs

/-- Whether the subject of `Poly Γ f` is more than a constant, a part of a variable or the subject of a hypothesis. -/
def compound (ty : Expr) : MetaM Bool := do
  let .forallE _ dom _ _ ← whnf (← inferType ty.appArg!) | return false
  withLocalDeclD `i dom fun x => do
    let rec part : Expr → Expr
      | .proj _ _ s => part s
      | e => e
    let t ← whnfR (← Core.betaReduce (mkApp ty.appArg! x))
    let t := part (if t.isAppOfArity ``UnaryNumber.mk 1 then t.appArg! else t)
    if t == x || (t.find? (· == x)).isNone then return false
    return !(t.getAppFn.isFVar && t.getAppNumArgs == 1 || t.isAppOf ``Enumeration.list
      && t.appFn!.appArg!.getAppFn.isFVar)

/-- The premises of the rule `n`. A text or a law is marked, and so are the compound arguments of the rule. -/
def Goal.ruleMarked (c : Goal) (n : Name) : PolyM (Option (List MVarId)) := do
  unless (← read).marks do return ← c.rule n
  let saved ← Tactic.saveState
  let g ← if c.head == ``Poly then pure c.g else marked c.g
  let some gs ← { c with g }.rule n | saved.restore; return none
  gs.mapM fun g => g.withContext do
    let t ← judgment (← instantiateMVars (← g.getType))
    if ← pure (t.isAppOf ``Poly && t.getArg! 0 == c.ctx && !t.hasExprMVar) <&&> compound t then marked g else pure g

/-- Whether a named hypothesis on the context of the goal computes a compound part of the subject, the listed
definitions being unfolded: a shared value. -/
def readsShared (c : Goal) : PolyM Bool := c.facts.anyM fun f => do
  unless f.head == ``Poly && !f.part && f.pf.isFVar && f.ty.isAppOfArity ``Poly 4 do return false
  if (← f.pf.fvarId!.getUserName).hasMacroScopes then return false
  unless (← showCtx (f.ty.getArg! 0)).isAppOf ``Ctx.ext do return false
  let value := slim (← Core.betaReduce (mkApp f.ty.appArg! c.x))
  let value := if value.isAppOfArity ``UnaryNumber.mk 1 then value.appArg! else value
  let reads : PolyM Bool := return value.occurs (slim (← Core.betaReduce (← deltaExpand c.t (← read).defs.contains)))
  same (f.ty.getArg! 0) c.ctx <&&> (pure (value.occurs c.t) <||> reads) <&&> compound f.ty

/-- A size or side condition on the situations of `Γ`, the context of `c`, is asked for the older variables. -/
def lowered (c : Goal) (Γ : Expr) (g : MVarId) : MetaM (Option MVarId) := g.withContext do
  unless (← getLCtx).containsFVar c.ctx do return g
  let ty ← Core.betaReduce (← instantiateMVars (← g.getType))
  let rest ← without c.ctx
  if ty.hasExprMVar || ty.hasAnyFVar fun y => !rest.contains y && .fvar y != c.ctx then return none
  if ty.isAppOf ``Small then
    return ← if ← same (ty.getArg! 0) c.ctx then older { c with g, ty, head := ``Small } Γ else pure none
  let .forallE n d b _ := ty | return none
  unless ← same d c.dom do return none
  withLocalDeclD n (mkApp (.const ``Ctx.ι []) (Γ.getArg! 0)) fun y => do
    let b := (b.instantiate1 c.x).replace fun e => if isFst c.x e then some y else none
    if c.x.occurs b || c.ctx.occurs b then return none
    let ty ← mkForallFVars #[y] b
    let h ← g.withContext do withLCtx (← without c.ctx) (← getLocalInstances) (mkFreshExprSyntheticOpaqueMVar ty)
    g.assign (.lam n d (mkApp h (.proj ``Sigma 0 (.bvar 0))) .default)
    return h.mvarId!

/-- A goal that reads a shared value stays in its context; what is left is asked for the older variables. -/
def byShared (rest : Stage) : Stage := fun c => do
  let Γ ← showCtx c.ctx
  unless ← pure (Γ.isAppOf ``Ctx.ext) <&&> readsShared c do return none
  let before ← checkpoint
  let some _ ← older c Γ | return none
  before
  if let some gs ← withReader ({ · with trial := true }) (rest c) then if ← settled gs then
    let left ← gs.filterM fun g => notM (g.isAssigned <||> side g)
    if let some gs := (← left.mapM (lowered c Γ ·)).allSome then return gs
  before; return none

/-- The newest variable is left out, unless `rest` does better with what it shows or what is known of it. -/
def byOlder (rest : Stage) : Stage := fun c => do
  let Γ ← showCtx c.ctx
  unless isLayer Γ do return none
  let before ← checkpoint
  let some h ← older c Γ | return none
  let gs ← go h
  let retry ← if ← settled gs then needsHere c gs else
    pure (Γ.isAppOf ``Ctx.ext && ((Γ.getArg! 1).find? fun e => e.isFVar && e.occurs c.t).isSome)
  unless retry do return gs
  let after ← checkpoint
  before
  if let some gs' ← withReader ({ · with trial := true }) (rest c) then if ← settled gs' then return gs'
  after; return gs

/-- The subject is the newest variable, or the situation itself. -/
def byVar : Stage := fun c => do
  unless c.head == ``Poly do
    unless (← c.whole?).any fun pair => pair.isApp && pair.appArg! == c.x || pair == .proj ``Sigma 1 c.x do return none
    return ← [`var, `var_of].findSomeM? fun n => closes go (c.rule (c.head ++ n))
  let t ← withReducibleAndInstances (whnf c.t)
  -- the forms of a term that can be the newest variable
  let possible ← pure (t.isProj || t.isLambda || t.isAppOf ``Subtype.val || t.getAppFn.isMVar) <||> isConstructorApp t
  if possible || isUnit (c.ty.getArg! 1) then if let some gs ← c.rule ``Poly.var then return gs
  if c.t == c.x then c.rule ``Poly.self else return none

/-- A rule `@[poly_fwd]` reads the goal off a fact; `early`: before the other rules, for atoms. -/
def byForward (early : Bool) : Stage := fun c => do
  let atom := c.built || c.t.getAppFn.isFVar || (← c.whole?).isSome
  if atom != early || (← lookup (fwdExt.getState (← getEnv)) c.ty).isEmpty then return none
  closes go do
    let some (p, gs) ← readOff (factsOn c.ctx) c.ty forwardDepth true | return none
    c.g.assign p
    gs.forM fun g => g.setKind .syntheticOpaque
    return some gs

/-- The value of a `let` is computed once. -/
def byLet : Stage := fun c => do
  let .letE n α v b nd := c.inner | return none
  if c.inner != c.t then return ← again go c (.letE n α v (c.wrap b) nd)
  if v.isApp && b.hasLooseBVars && !(← isProof v) && !(← isType v) then
    let f ← c.lam (.lam `a (← inferType v) b .default)
    if let some gs ← c.ruleWith (c.head ++ `let_) #[(`a, ← c.lam v), (`f, f)] then
      return ← on go (← gs.mapM fun g => do
        if (← read).marks && (← g.getType).getAppArgs[0]? == c.ctx then marked g else pure g)
  again go c (b.instantiate1 v)

/-- The head of a subject, fields of structures being identified with their projections. -/
def headKey (env : Environment) (e : Expr) : Expr :=
  let f := (number e).getAppFn
  let plain (n : Name) := [``Sigma, ``Subtype, ``Prod].contains n
  match f, f.constName?.bind env.getProjectionFnInfo? with
  | .proj n i _, _ => if plain n then f else .proj n i (.sort 0)
  | _, some p => if plain p.ctorName.getPrefix then f else .proj p.ctorName.getPrefix p.i (.sort 0)
  | _, none => f

/-- A fact on other situations is carried over. It is kept at once if it speaks of a function of one more object. -/
def byTransport : Stage := fun c => do
  let env ← getEnv
  if c.t.getAppFn == c.x then return none
  for f in c.hyps do
    let s := f.ty.appArg!
    unless headKey env (if s.isLambda then s.bindingBody!.headBeta.cleanupAnnotations else s) == headKey env c.t do
      continue
    let Δ ← showCtx (f.ty.getArg! 0)
    let near ← pure (Δ.isAppOf ``Ctx.ext) <&&> return (← observing? (m := MetaM) (over c.ctx (Δ.getArg! 0))).isSome
    for m in ← reach c.g c.facts c.ctx c.x (f.ty.getArg! 0) do
      let premises := observing? (m := MetaM) do
        let (z, k) ← m
        unless ← same (mkApp s z) c.t do failure
        let (o, gs) ← k
        let e ← transport c.head f.pf o
        unless ← same (← inferType e) c.ty <||> isDefEq (← inferType e) c.ty do failure
        c.g.assign e
        gs.filterM fun g => return (← observing? (m := MetaM) (held g)).isNone
      let r ← if near then do on go (← premises) else
        keptIf go closedAll premises
      if r.isSome then return r
  return none
where
  /-- the condition is the one on the newest variable -/
  held (g : MVarId) : MetaM Unit := do
    let .forallE _ d _ _ ← g.getType | failure
    let p ← withLocalDeclD `i d fun y => mkLambdaFVars #[y] (.proj ``Subtype 1 (.proj ``Sigma 1 y))
    unless ← isDefEq (← inferType p) (← g.getType) do failure
    g.assign p

/-- The rules `@[poly]`: the first that closes the goal, else the first that applies, unless the head may be
unfolded. -/
def byRule : Stage := fun c => do
  let apply ← (← c.rules).filterM fun (n, _) => (withoutModifyingState do return (← c.rule n).isSome : MetaM Bool)
  let some (n, _) := apply.find? (·.2 ≥ eval_prio default) | return none
  let listed := (← unfoldListed (← read).defs c.t).isSome
  if listed || apply.size > 1 then
    for m in #[n] ++ (apply.map (·.1)).erase n do if let some gs ← closes go (c.ruleMarked m) then return gs
  if listed then return none else on go (← c.ruleMarked n)

/-- Lists of index types, numbers in unary and numerals are built by rules rather than read off a large object. -/
def byBuilding : Stage := fun c => do
  unless c.built do return none
  let built (gs : List MVarId) : PolyM Bool := settled gs <&&> notM (writesUncomputable (.mvar c.g))
  (← c.rules).findSomeM? fun (n, prio) => if prio ≥ eval_prio default then keptIf go built (c.rule n) else pure none

/-- The rules of low priority, if they close the goal. -/
def byLowRule : Stage := fun c => do
  (← c.rules).findSomeM? fun (n, prio) => if prio < eval_prio default then closes go (c.rule n) else pure none

/-- Implications, quantifiers and functions on index types. -/
def byBinder : Stage := fun c => do
  let ns ← if c.t.isForall then pure [``Poly.imp, ← player ``Role.forallEnum]
    else if c.t.isLambda then pure [← player ``Role.lam] else pure []
  on go (← ns.findSomeM? (c.rule ·))

/-- The parts of a discriminant on which a `match` may be stuck. -/
partial def stuckParts (d : Expr) : MetaM (List Expr) := do
  if let some (c, args) ← constructorApp? d then
    return ← (args.extract c.numParams).toList.flatMapM stuckParts
  let some n := (← whnfR (← inferType d)).getAppFn.constName? | return []
  let env ← getEnv
  return if [``Sum, ``Option, ``List, ``Bool].contains n || isStructure env n || env.contains (n ++ `polySplit) then
    [d] else []

/-- A `match` is reduced, or split on the first object on which it is stuck. -/
def byMatch : Stage := fun c => do
  let env ← getEnv
  let some m ← matchMatcherApp? c.inner | return none
  match ← withReducibleAndInstances (reduceMatcher? c.inner) with
  | .reduced t => return ← again go c (c.wrap t.headBeta)
  | .stuck e =>
    let ys ← m.discrs.toList.flatMapM (stuckParts ·)
    if let some y := ys.find? (e.getAppArgs.contains ·) <|> ys.head? then
      let yt ← whnfR (← inferType y)
      let put (z : Expr) : Expr :=
        let discrs := m.discrs.map fun d : Expr => d.replace fun s => if s == y then some z else none
        c.wrap (MatcherApp.toExpr { m with discrs })
      let ind := yt.getAppFn.constName!
      if isStructure env ind then return ← again go c (put (mkAppN (← ctorOf yt) (← fieldsOf ind y)))
      let F ← withLocalDeclD `y yt fun z => mkLambdaFVars #[c.x, z] (put z)
      let n := if c.head == ``Poly && env.contains (ind ++ `polySplit) then ind ++ `polySplit
        else c.head ++ (ind.getString!.decapitalize ++ "Split").toName
      if let some gs ← c.ruleWith n #[(`x, ← c.lam y), (`F, F)] then return ← on go gs
  | _ => pure ()
  let some t ← delta? c.inner | return none
  again go c (c.wrap (← Core.betaReduce t))

/-- Listed definitions and equations, the operations of a monad, and `casesOn` of a structure are unfolded. -/
def byUnfolding : Stage := fun c => do
  let env ← getEnv
  if let some t ← unfoldListed (← read).defs c.t then return ← again go c t
  for (n, e) in (← read).eqns do
    if n == c.fn || n.isAnonymous then if let some gs ← rewrite c.g c.ty c.x c.t e then return ← on go gs
  if [``bind, ``pure, ``Functor.map, ``monadLift, ``MonadLift.monadLift].contains c.fn then
    if let some t ← unfoldEnc c.t then
      return ← again go c (← Core.betaReduce ((← delta? t (· == ``Function.comp)).getD t))
  if isCasesOnRecursor env c.fn && isStructure env c.fn.getPrefix then
    let k := (← getConstInfoInduct c.fn.getPrefix).numParams
    let args := c.t.getAppArgs
    if h : k + 2 < args.size then
      let fields ← fieldsOf c.fn.getPrefix args[k + 1]!
      return ← again go c (mkAppN (args[k + 2].beta fields) (args.extract (k + 3))).headBeta
  return none

/-- Constructors and fields of a structure are read through its encoding. -/
def byEncoding : Stage := fun c => do
  unless c.head == ``Poly do return none
  let poly (s : Expr) : MetaM Expr := do mkAppOptM ``Poly #[c.ctx, none, none, ← c.lam s]
  let code := mkEnc ((c.ty.getArg! 1).beta #[c.x]) ((c.ty.getArg! 2).beta #[c.x]) c.t
  if c.t.isAppOfArity ``unary 1 then return ← go (← c.g.replaceTargetDefEq (← poly (inUnary c.t.appArg!)))
  if let some (.ctorInfo k) := (← getEnv).find? c.fn then
    if isStructure (← getEnv) k.induct && k.induct != ``UnaryNumber then
      if let some b ← unfoldEnc code then return ← go (← c.g.replaceTargetDefEq (← poly b))
  let some s ← c.whole? | return none
  let some e ← observing? (m := MetaM) (mkAppM ``Enc.enc #[s]) | return none
  let some path ← findPath e code true | return none
  let h ← fresh c.g (← poly s)
  c.g.assign (← follow path c.ctx (← c.lam e) h)
  go h.mvarId!

/-- A function on an index type is given by its values; a value is looked up; a number may be known in unary. -/
def byApplication : Stage := fun c => do
  unless c.head == ``Poly do return none
  let α := (c.ty.getArg! 1).beta #[c.x]
  unless (← read).tabulated.contains c.fn do if let some t ← values c (← whnfR α) then
    let r ← withReader (fun r => { r with tabulated := r.tabulated.insert c.fn })
      (keptIf go closedAll do return some [← c.change t])
    if r.isSome then return r
  if ← pure (c.t.isApp && !(α.isProp && c.t.getAppFn.isConst)) <&&>
      notM (isProof c.t.appArg! <||> isType c.t.appArg!) then
    if let some gs ← byLowRule go c then return gs
    let (role, a) := if (← whnfR (← inferType c.t.appFn!)).isAppOf ``Matrix then (``Role.matrixApp, `A)
      else (``Role.app, `f)
    if let some gs ← c.ruleWith (← player role) #[(a, ← c.lam c.t.appFn!), (`j, ← c.lam c.t.appArg!)] then
      return ← on go gs
  if α.isConstOf ``Nat then closes go (c.rule (← player ``Role.binary)) else return none
where
  /-- `fun j => t j`, if the head of `t` has a rule for its values -/
  values (c : Goal) (α : Expr) : MetaM (Option Expr) := do
    unless α.isForall do return none
    forallBoundedTelescope α (some 1) fun ys _ => do
      let own (r : Name × Nat) := return (← getConstVal r.1).type.getForallBody.getUsedConstants.contains c.fn
      if ← (← { c with t := mkAppN c.t ys }.rules).anyM own then mkLambdaFVars ys (mkAppN c.t ys) else return none

/-- Encodings of queries, fields of instance-reducible definitions and reducible definitions are unfolded. -/
def byReduction : Stage := fun c => do
  if c.fn == ``InterfaceCode.q then if let some t ← unfoldEnc c.t then
    return ← again go c (← if t.isAppOf ``Sum.elim then whnfCore ((← unfoldDefinition? t).getD t) else pure t)
  let field? ← observing? (m := MetaM) do
    let some p ← c.inner.getAppFn.constName?.bindM getProjectionFnInfo? | failure
    let s ← whnfR (← c.inner.getAppArgs[p.numParams]?.getDM failure)
    guard (!p.fromClass && (← getReducibilityStatus (← s.getAppFn.constName?.getDM failure)) == .instanceReducible)
    let some y ← (← delta? s).bindM fun s => do project? (← whnfR s.headBeta) p.i | failure
    return (mkAppN y (c.inner.getAppArgs.extract (p.numParams + 1))).headBeta
  if let some y := field? then return ← again go c (c.wrap y)
  let t ← whnfR c.t
  if t == c.t then return none else again go c t

/-- A number is bounded, or computed in unary, by what the situation holds of it. -/
def byBound : Stage := fun c => do
  unless c.head == ``PBd || c.inner != c.t do return none
  for (h, e) in ← (← heldAt c.facts c.x).flatMapM (spread ·) do
    if ← pure (e.isAppOfArity ``Eq 3) <&&> same (e.getArg! 1) c.inner then
      let h ← if c.inner == c.t then pure h else mkCongrArg c.t.appFn! h
      if let some gs ← closes go (rewrite c.g c.ty c.x c.t h) then return gs
    let bound := (e.isAppOfArity ``LE.le 4 || e.isAppOfArity ``LT.lt 4) && (e.getArg! 0).isConstOf ``Nat
    if ← pure (c.head == ``PBd && bound) <&&> same (e.getArg! 2) c.t then
      let r ← closes go do
        let n ← c.lam e.appArg!
        let b ← fresh c.g (mkApp c.ty.appFn! n)
        let rule := if e.isAppOf ``LE.le then ``PBd.of_le else ``PBd.of_lt
        c.g.assign (← mkAppOptM rule #[c.ctx, c.ty.appArg!, n, b, ← c.lam h])
        return some [b.mvarId!]
      if r.isSome then return r
  if c.inner != c.t then closes go (c.rule (← player ``Role.unary)) else return none

/-- The input and the size of a context that is given by its definition are computed. -/
def byBase : Stage := fun c => do
  if ← pure (c.head == ``Ctx.Le) <&&> return (← whnfR (c.ty.getArg! 1)).isAppOf ``Ctx.mk then
    on go (← c.rule ``Ctx.Le.toBase)
  else return none

/-- What is tried when the newest variable is read. -/
def stages : Stage := fun c => do
  if (← read).atHand && c.head == ``Poly && !c.built && c.fn != ``DFunLike.coe then
    return ← [byVar go, byForward go true, byTransport go, byEncoding go, byForward go false, byReduction go,
      byConst false].findSomeM? (· c)
  [byVar go, byBuilding go, byForward go true, byLet go, byTransport go, byRule go, byBinder go, byMatch go,
    byUnfolding go, byEncoding go, byForward go false, byApplication go, byReduction go, byLowRule go, byConst false,
    byBound go, byBase go, fun c => split go c.g c.ty].findSomeM? (· c)

/-- The goals that are left of the judgment `ty`. -/
def step (g : MVarId) (ty : Expr) : PolyM (List MVarId) := do
  let facts := (← known) ++ (← givenBy (ty.getArg! 0))
  if let some gs ← byFact go g ty facts then return gs
  let .forallE _ dom _ _ ← whnf (← inferType ty.appArg!) | return (← split go g ty).getD [g]
  withLocalDeclD `i dom fun x => do
    let t := (slim (← Core.betaReduce (mkApp ty.appArg! x))).cleanupAnnotations
    let c : Goal := { g, ty, head := ty.getAppFn.constName!, facts, dom, x, t }
    let r ← [byWitness, byReading go, byConst true, byReach go, byShared (stages go), byOlder go (stages go),
      stages go].findSomeM? (· c)
    return r.getD [g]

end

end QL.PolyTac
