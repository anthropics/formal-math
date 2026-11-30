/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public meta import Lean.Elab.Tactic.ElabTerm
public meta import Lean.Elab.Tactic.Simp
public meta import Lean.Elab.Command
public meta import Lean.LabelAttribute
public meta import Lean.Meta.Tactic.Simp.RegisterCommand
public meta import Lean.Meta.Match.MatcherApp.Basic
public meta import Lean.Compiler.NoncomputableAttr
public import Lean.Parser.Extra
public meta import QLMeta.Rule
public meta import QLMeta.Run
public meta import QL.Tactic.Meta.Arguments
public import QL.Tactic.Small
public import QLMeta.Terms

/-! # Judgments on texts, derived from the text

A judgment is a proposition `J ins t outs` whose argument `t` is a text (its type is marked `text_type`). The arguments
after the text are its results: a value, a count, a law, a property of the output. A theorem marked `text_rule`
concludes `J ins (c ..) outs` for one form `c` of texts; one marked `text_mono` concludes `J ins t outs'` from
`J ins t outs`. The tactic `walk` proves judgments. -/

public meta section

open Lean Meta Elab Tactic

/-- A type of texts. -/
register_label_attr text_type
/-- A rule of a judgment for one form of texts. -/
register_label_attr text_rule
/-- The rule that weakens the results of a judgment. -/
register_label_attr text_mono
/-- A rule `J ins t outs → J' ins' t outs'` that is applied to facts. -/
register_label_attr text_lift
/-- A text that is unfolded where no rule applies, or a judgment that is a case of another one. -/
register_label_attr text_unfold
/-- Equations that bring a text into a form for which there is a rule. -/
register_simp_attr text_form
/-- Normal forms of computed results. -/
register_simp_attr text_simp

namespace QL.Walk

open Terms

/-- A statement `J ins t outs`, with the place of `t`. -/
structure Claim where
  fn : Expr
  args : Array Expr
  place : Nat

def Claim.name (c : Claim) : Name := c.fn.constName!
def Claim.text (c : Claim) : Expr := c.args[c.place]!
def Claim.outs (c : Claim) : Array Expr := c.args[c.place + 1:]
def Claim.withText (c : Claim) (t : Expr) : Expr := mkAppN c.fn (c.args.set! c.place t)

/-- What the attributes and the arguments of `walk` give. -/
structure Context where
  types : Array Name
  /-- the rules, by the judgment and the head of the text -/
  rules : Std.HashMap (Name × Name) (Array Name)
  monos : NameMap Name
  lifts : Array Name
  defs : NameSet
  /-- the facts, with the heads of their texts -/
  facts : Array (Term × Name)
  /-- unfold every definition for which there is no rule -/
  unfoldAll : Bool := false
  /-- the smallest text of which a result could not be computed -/
  stuck : IO.Ref (Option Expr)

def isText (types : Array Name) (e : Expr) : MetaM Bool := do
  return types.contains (headName (← whnfR (← inferType e)))

/-- Read `e` as a judgment; abbreviations and definitions marked `text_unfold` are unfolded. -/
def claim? (types : Array Name) (e : Expr) : MetaM (Option Claim) := do
  let mut e ← whnfR (← instantiateMVars e)
  if (← labelled `text_unfold).contains (headName e) then e ← whnfR ((← unfoldDefinition? e).getD e)
  unless e.getAppFn.isConst && (← isProp e) do return none
  let args := e.getAppArgs
  let some place ← args.findIdxM? (isText types) | return none
  return some ⟨e.getAppFn, args, place⟩

def mkContext (defs : NameSet) (facts : Array (Term × Expr)) : MetaM Context := do
  let types ← labelled `text_type
  let conclusion (n : Name) : MetaM (Option (Name × Name)) := do
    let some info := (← getEnv).find? n | return none
    forallTelescope info.type fun _ b => return (← claim? types b).map fun c => (c.name, headName c.text)
  let mut rules := {}
  for n in ← labelled `text_rule do
    if let some key ← conclusion n then rules := rules.insert key (#[n] ++ rules.getD key #[])
  let mut monos := {}
  for n in ← labelled `text_mono do
    if let some (j, _) ← conclusion n then monos := monos.insert j n
  let defs := defs.insertMany (← labelled `text_unfold)
  let facts ← facts.mapM fun (h, e) => do
    forallTelescope (← instantiateMVars (← inferType e)) fun _ b => do
      return (h, ← (← claim? types b).elim (pure .anonymous) fun c => return headName (← whnfR c.text))
  return { types, rules, monos, lifts := ← labelled `text_lift, defs, facts, stuck := ← IO.mkRef none }

/-- Whether there is a rule for the judgment `j`. -/
def Context.knows (cx : Context) (j : Name) : Bool := cx.monos.contains j || cx.rules.keys.any (·.1 == j)

/-- Whether `type` concludes a judgment for which there is a rule. -/
def Context.concludes (cx : Context) (type : Expr) : MetaM Bool :=
  forallTelescope type fun _ b => return (← claim? cx.types b).any (cx.knows ·.name)

/-- The case distinctions that are written as functions. -/
def eliminators : List Name := [``Sum.elim, ``Option.elim]

/-- Is the result number `i` of `j` an upper bound, which the rule `text_mono` increases? -/
def Context.isBound (cx : Context) (j : Name) (i : Nat) : MetaM Bool := do
  let some mono := cx.monos.find? j | return false
  forallTelescope (← getConstInfo mono).type fun xs b => do
    let some c ← claim? cx.types b | return false
    xs.anyM fun x => return (← inferType x).isAppOf ``LE.le && (← inferType x).appArg! == c.outs[i]!

/-- Whether the result `e` is still to be computed. -/
def isOpen (e : Expr) : MetaM Bool := return (← instantiateMVars e).getAppFn.isMVar

/-- One step toward a form for which there is a rule: notation of monads, abbreviations, listed definitions, names
of single instructions. -/
def unfoldText? (cx : Context) (t : Expr) : MetaM (Option Expr) := do
  let .const n _ := t.getAppFn | return none
  if let some t' ← unfoldProjInst? t then return some t'
  let some t' ← unfoldDefinition? t | return none
  let listed := cx.defs.contains n || [``Function.comp, ``liftM, ``id, ``Function.const].contains n
  if listed || cx.unfoldAll && !(← isProjectionFn n) || (← isReducible n) then return t'
  let t' ← whnfCore t'
  if ← isProjectionFn n then return if t'.getAppFn.isProj then none else some t'
  if eliminators.contains n then return t'
  let compound ← t'.getAppArgs.anyM fun a => do
    forallTelescope (← inferType a) fun _ b => return cx.types.contains (headName (← whnfR b))
  return if (← isConstructorApp t') && !compound then some t' else none

/-- The place of the part of `t` that comes first, if `j` has rules for the form of `t`. -/
def first? (cx : Context) (j : Name) (t : Expr) : MetaM (Option Nat) := do
  if cx.rules.contains (j, headName t) then t.getAppArgs.findIdxM? (isText cx.types) else return none

/-- The first instruction of `t`. -/
partial def front (cx : Context) (j : Name) (t : Expr) : MetaM Expr := do
  let some i ← first? cx j t | return t
  front cx j (← whnfCore (t.getArg! i))

/-- Unfold the first instruction of `t`. -/
partial def unfoldFront? (cx : Context) (j : Name) (t : Expr) : MetaM (Option Expr) := do
  if let some i ← first? cx j t then
    if let some u ← unfoldFront? cx j (← whnfCore (t.getArg! i)) then
      return mkAppN t.getAppFn (t.getAppArgs.set! i (← whnfCore u))
  unfoldText? cx t

/-- Beta, and case distinctions applied to a constructor. -/
partial def reduce (cx : Context) (e : Expr) : MetaM Expr := do
  let e := (← instantiateMVars e).cleanupAnnotations.headBeta
  unless eliminators.contains (headName e) || cx.defs.contains (headName e) do return e
  let some e' ← unfoldDefinition? e | return e
  let env ← getEnv
  let isCases (e : Expr) := [isAuxRecursor, isRecCore, isMatcherCore].any (· env (headName e))
  unless isCases e'.headBeta do return e
  let e' ← whnfCore e'
  if isCases e' || e'.isLambda then return e else reduce cx e'

/-- `fun q => (f.add g) (.inl q)` is `f`. -/
def reduceUnder (cx : Context) (e : Expr) : MetaM Expr := do
  unless e.isLambda do return e
  lambdaTelescope e fun xs b => do
    let b ← reduce cx b
    if b.isAppOf `Top.top then
      if let some top ← observing? (mkAppOptM `Top.top #[← inferType e, none]) then return top
    return (← mkLambdaFVars xs b).eta

/-- The names that a function binds. -/
def boundNames : Expr → List Name
  | .lam n _ b _ => n :: boundNames b
  | _ => []

/-- Introduce `n` binders: variables under the given names, what is known of `x` as `hx`. An equation
for a variable without a name is substituted. -/
def introduce (cx : Context) (g : MVarId) (n : Nat) (names : List Name) : MetaM MVarId := do
  let mut g := g
  let mut names := names
  let mut last : Option Name := none
  for i in [:n] do
    let .forallE _ d .. ← g.withContext (reduce cx (← g.getType)) | break
    if ← g.withContext (isProp d) then
      let name ← match last with
        | some x => pure (Name.mkSimple s!"h{x}")
        | none => mkFreshUserName `h
      let (h, g') ← g.intro name
      let known ← g'.withContext (reduce cx d)
      g ← if known.isAppOf `Top.top || known.isTrue then g'.tryClear h else g'.replaceLocalDeclDefEq h known
      if last.isNone && i > 0 && known.isEq then g ← g.withContext (trySubst g h)
    else
      last := names.head?.filter fun x => x.isStr && x.isAtomic && !x.isInternal
      names := names.tail
      g := (← g.intro (← last.getDM (mkFreshUserName `a))).2
  return g

/-- A side condition: closed if it is a hypothesis or trivial. -/
def side (g : MVarId) : TacticM (List MVarId) := do
  if ← g.isAssigned then return []
  let claim ← instantiateMVars (← g.getType)
  if claim.hasExprMVar then
    if claim.isAppOf ``LE.le || claim.isEq then return [g]
    return ← evalTacticAt (← `(tactic| try with_reducible assumption)) g
  evalTacticAt (← `(tactic| try first
    | with_reducible assumption | with_reducible rfl | exact trivial | decide | omega | (simp; done))) g

/-- From a proof about the text of `c` to one of the judgment of `c` with its inputs, by the rules `text_lift`. -/
partial def lift (cx : Context) (c : Claim) (proof : Expr) (depth : Nat := 2) : MetaM (Expr × Claim) := do
  let some c' ← claim? cx.types (← inferType proof) | failure
  let direct : MetaM (Expr × Claim) := do
    guard (c'.name == c.name && c'.args.size == c.args.size && (← isDefEq c'.fn c.fn))
    for i in [:c.place] do guard (← isDefEq c'.args[i]! c.args[i]!)
    return (proof, c')
  direct <|> do
    guard (depth > 0)
    cx.lifts.firstM fun n => do
      let rule ← openedConst n
      let some y ← rule.args.findM? fun y => return headName (← inferType y) == c'.name | failure
      guard (← isDefEq (← inferType y) (mkAppN c'.fn c'.args))
      y.mvarId!.assign proof
      let lifted ← lift cx c rule.proof (depth - 1)
      discard rule.rest
      return lifted

mutual

/-- The goals that remain of the premise `x`; the binders that the rule states are introduced. -/
partial def premise (cx : Context) (names : List Name) (x : MVarId) : TacticM (List MVarId) := do
  if ← x.isAssigned then return []
  let n := (← x.getType).getNumHeadForalls
  if n > 0 then
    if (← side x).isEmpty then return []
  walk cx (← introduce cx x n names)

/-- Prove `g`, which is the claim `c`, by the theorem `e`. -/
partial def use (cx : Context) (g : MVarId) (c : Claim) (e : Expr) : TacticM (List MVarId) := do
  let rule ← opened e
  let xs := rule.args
  let premises := rule.explicit.map (·.mvarId!)
  let isInstance (x : MVarId) : MetaM Bool := return !premises.contains x && (← isClass? (← x.getType)).isSome
  let some stated ← claim? cx.types rule.concl | failure
  let general := stated.text.isMVar
  let schematic := stated.text.getAppArgs.all (·.isMVar) && headName stated.text == headName c.text
  guard (← withTransparency (if schematic then .default else .instances) (isDefEq stated.text c.text))
  let (proof, c') ← lift cx c rule.proof
  for a in c'.outs, b in c.outs do
    let a ← instantiateMVars a
    unless a.isMVar do continue
    if !(← isOpen b) then guard (← isDefEq a b)
    else guard (← xs.anyM fun x => do
      forallTelescope (← inferType x) fun _ p => return (← claim? cx.types p).any (·.outs.any (·.getAppFn == a)))
  Term.synthesizeSyntheticMVarsNoPostponing
  let xs := (← getMVars e) ++ xs.map (·.mvarId!)
  let synthesize (all : Bool) := xs.forM fun x => do
    let type ← instantiateMVars (← x.getType)
    if !(← x.isAssigned) && (← isInstance x) && (all || !type.hasExprMVar) then
      guard (← isDefEq (.mvar x) (← synthInstance type))
  synthesize false
  let outNames := (c.outs.toList.map boundNames).flatten
  let names := (if general then [] else boundNames (c.text.getAppArgs.back?.getD c.text)) ++ outNames
  let rename (e : Expr) : Expr := match names, e with
    | n :: _, .lam _ d b i => .lam n d b i
    | n :: _, .letE _ d v b nd => if n.hasMacroScopes then e else .letE n d v b nd
    | _, e => e
  let mut rest := []
  let mut later := []
  for x in xs do
    if (← x.isAssigned) || !(← isProp (← x.getType)) || (← isInstance x) then continue
    let type ← x.getType
    if !(← cx.concludes type) then later := later ++ [x]
    else if type.isForall then rest := rest ++ (← walk cx (← introduce cx x type.getNumHeadForalls names))
    else rest := rest ++ (← walk cx (← x.replaceTargetDefEq (mkAppN type.getAppFn (type.getAppArgs.map rename))))
  rest := rest ++ (← later.flatMapM (premise cx names))
  let same ← (c'.outs.zip c.outs).allM fun (a, b) => do
    let (a, _) ← dsimp (← instantiateMVars a) (← Simp.mkContext { zeta := false, failIfUnchanged := false })
    withTransparency .instances (isDefEq (rename a) b)
  if same then g.assign proof
  else
    let some mono := cx.monos.find? c.name | failure
    let first :: others ← g.apply (← mkConstWithFreshMVarLevels mono) { newGoals := .nonDependentOnly } | failure
    guard (← isDefEq (← first.getType) (mkAppN c'.fn c'.args))
    first.assign proof
    rest := rest ++ (← others.flatMapM (premise cx outNames))
  guard !(← c.outs.anyM (isOpen ·))
  synthesize true
  return rest

/-- The goals that remain of `g`. -/
partial def walk (cx : Context) (g : MVarId) : TacticM (List MVarId) := g.withContext do
  if ← g.isAssigned then return []
  let target ← reduce cx (← g.getType)
  let g ← g.replaceTargetDefEq target
  let split (g : MVarId) (major : Expr) : TacticM (Option (List MVarId)) := observing? do
    let parts ← if let .fvar x := major then pure ((← g.cases x).toList.map (·.mvarId))
      else evalTacticAt (← `(tactic| split)) g
    parts.flatMapM fun g => do
      walk cx (← (← g.withContext getLCtx).foldlM (init := g) fun g d => g.withContext do
        g.replaceLocalDeclDefEq d.fvarId (← reduce cx d.type))
  if target.isForall then
    return ← if ← cx.concludes target then walk cx (← g.intros).2 else side g
  let some c ← claim? cx.types target | do
    if target.isAppOfArity ``Sum.elim 6 then return (← split g target.appArg!).getD [g]
    if target.isAppOfArity ``Option.elim 5 then return (← split g (target.getArg! 2)).getD [g]
    side g
  unless cx.knows c.name do return ← side g
  let c := { c with args := ← c.args.mapIdxM fun i a => if i == c.place then pure a else reduceUnder cx a }
  let hyps ← (← getLCtx).foldrM (init := []) fun d l =>
    return if !d.isImplementationDetail && (← isProof d.toExpr) then d.toExpr :: l else l
  let attempt (t : Expr) (rules : Array Name) (facts : Bool) : TacticM (Option (List MVarId)) := do
    let form := headName (← whnfR t)
    let listed := cx.facts.toList.filter fun h => h.2 == form || h.2.isAnonymous
    let given : List (TacticM Expr) := listed.map (elabTermForApply ·.1) ++ hyps.map pure
    let rules : List (TacticM Expr) := rules.toList.map (mkConstWithFreshMVarLevels ·)
    ((if facts then given else []) ++ rules).findSomeM? fun e => observing? do
      use cx g { c with args := c.args.set! c.place t } (← e)
  let mut t ← whnfCore c.text
  repeat
    if isClass (← getEnv) c.name then
      if let .some known ← trySynthInstance (c.withText t) then
        g.assign known
        return []
    if let some gs ← attempt t (cx.rules.getD (c.name, headName t) #[]) true then return gs
    let some t' ← unfoldFront? cx c.name t | break
    t ← whnfCore t'
  let g' ← g.replaceTargetDefEq (c.withText t)
  if let some [g] ← observing? (evalTacticAt (← `(tactic| simp only [text_form])) g') then return ← walk cx g
  let front ← front cx c.name t
  if let some (.recInfo rec) := (← getEnv).find? (headName front) then
    if let some gs ← split g' (front.getArg! rec.getMajorIdx) then return gs
  if let some cases ← matchMatcherApp? front then
    if let some gs ← observing? (do if front == t then results cx c cases
                                    guard !(← c.outs.anyM (isOpen ·))) *> split g' front then return gs
  let known := cx.rules.keys.any (·.2 == headName t) && cx.rules.keys.any fun (j, f) => j == c.name && !f.isAnonymous
  let general := do
    let some gs ← attempt t (cx.rules.getD (c.name, .anonymous) #[]) false | failure
    guard (gs.isEmpty || !known)
    return gs
  if let some gs ← observing? general then return gs
  if ← c.outs.anyM (isOpen ·) then
    if (← cx.stuck.get).all (t.sizeWithoutSharing < ·.sizeWithoutSharing) then cx.stuck.set t
    failure
  return [g']

/-- The results of a text that begins with `match`: the largest one for bounds, else the same `match`. -/
partial def results (cx : Context) (c : Claim) (cases : MatcherApp) : TacticM Unit := do
  unless ← c.outs.anyM (isOpen ·) do return
  let found ← (cases.alts.zip cases.altNumParams).mapM fun (alt, n) => lambdaBoundedTelescope alt n fun xs t => do
    let outs ← c.outs.mapM fun a => do
      if ← isOpen a then mkFreshExprMVar (← inferType a) else return a
    let claim := mkAppN c.fn (c.args[:c.place].toArray.push (mkAppN t cases.remaining) ++ outs)
    discard <| walk cx (← mkFreshExprSyntheticOpaqueMVar claim).mvarId!
    outs.mapM (mkLambdaFVars xs ·)
  for out in c.outs, i in [:c.outs.size] do
    unless ← isOpen out do continue
    let alts ← found.mapM fun outs => instantiateMVars outs[i]!
    let type ← inferType out
    let bodies := (alts.zip cases.altNumParams).map fun (a, n) => n.repeat (·.bindingBody!) a
    let result ← if (← cx.isBound c.name i) && bodies.all (!·.hasLooseBVars) then
        bodies[1:].foldlM (init := bodies[0]!) fun a b => mkAppM ``max #[a, b]
      else do
        let some place := cases.uElimPos? | failure
        let motive ← lambdaTelescope cases.motive fun xs _ => mkLambdaFVars (xs[:cases.discrs.size]) type
        let matcherLevels := cases.matcherLevels.set! place (← getLevel type)
        pure { cases with motive, alts, matcherLevels, remaining := #[] }.toExpr
    guard (← isDefEq out result)

end

/-- Sort the arguments of `walk` into definitions and facts. -/
def context (hs : Array Term) : TacticM Context := do
  let mut defs : NameSet := {}
  let mut facts := #[]
  for h in hs do
    match ← readArgument h with
    | .definition (.const n _) => defs := defs.insert n
    | .definition e | .statement e | .fact e => facts := facts.push (h, e)
  mkContext defs facts

/-- Bring a computed result into normal form. -/
def normalize (e : Expr) : MetaM Simp.Result := do
  let some ext ← getSimpExtension? `text_simp | return { expr := e }
  let ctx ← Simp.mkContext { zeta := false, failIfUnchanged := false } #[← ext.getTheorems] (← getSimpCongrTheorems)
  return (← simp (← instantiateMVars e) ctx #[← Simp.getSimprocs]).1

/-- `walk [d, h, …]` proves a judgment along its text. The definitions `d` are unfolded; the facts `h` and the
hypotheses are tried before the rules, and so are the instances if the judgment is a class. Results that are
metavariables are computed; a result that is stated is compared with the computed one by the rule `text_mono`. Side
conditions that `assumption`, `rfl`, `decide`, `omega`, `simp` do not close are left as goals, as are the parts without
a rule. `walk !` unfolds every definition without a rule; `walk ?` names the smallest part of which a result could not
be computed. -/
syntax (name := walkTac) "walk" (" !")? (" ?")? (" [" term,* "]")? : tactic

elab_rules : tactic
  | `(tactic| walk $[!%$all]? $[?%$tell]? $[[$hs,*]]?) => withMainContext do
    let cx ← withoutModifyingState (context ((hs.map (·.getElems)).getD #[]))
    let goal ← getMainGoal
    let stuck : TacticM MessageData := return m!"no rule or fact gives the results of {← cx.stuck.get}"
    let goals ← walk { cx with unfoldAll := all.isSome } goal <|> do throwError (← stuck)
    if tell.isSome then logInfo (← stuck)
    replaceMainGoal (← goals.filterM fun g => return !(← g.isAssigned))
    evalTactic (← `(tactic| all_goals (try simp only [text_simp]); (try omega)))

end QL.Walk
