/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import QL.Extract.Basic

/-! # The command `def … from` and the tactic `named`

`def x from T` names the programs and constants `T.xdata`, and `named` proves a statement on them. -/

namespace QL.Named

open Lean Elab Command Meta Tactic

/-- Whether `c` is declared in this file, or in a module below `root`. -/
def below (env : Environment) (root c : Name) : Bool :=
  (env.getModuleIdxFor? c).all fun i => root.isPrefixOf env.header.modules[i.toNat]!.module

/-- Whether `c` is a definition of `QL/Named` that unfolds to a term with a constant in `p`. -/
partial def leads (env : Environment) (p : Name → Bool) (c : Name) : Bool :=
  !isData c && below env `QL.Named c && match env.find? c with
    | some (.defnInfo d) => d.value.getUsedConstants.any fun k => k != c && (p k || leads env p k)
    | _ => false

/-- Rewrites the goal with the definitions that lead to the `xs`. The kernel unfolds each of them once. -/
partial def opening (xs : Array Name) (g : MVarId) : MetaM MVarId := do
  let env ← getEnv
  let T ← instantiateMVars (← g.getType)
  let some c := T.find? fun e => e.isConst && leads env xs.contains e.constName! | return g
  let v ← instantiateValueLevelParams (← getConstInfo c.constName!) c.constLevels!
  let motive ← withLocalDeclD `y (← inferType c) fun y =>
    mkLambdaFVars #[y] (T.replace fun e => if e == c then some y else none)
  let e ← mkExpectedTypeHint (← mkEqRefl c) (← mkEq c v)
  opening xs (← g.replaceTargetEq (motive.bindingBody!.instantiate1 v) (← mkCongrArg motive e))

/-- Puts a variable in place of the constant `c`, so that the kernel does not evaluate `c`. -/
def hide (g : MVarId) (c : Expr) : MetaM MVarId := g.withContext do
  let T ← withLocalDeclD `X (← inferType c) fun x => do
    mkForallFVars #[x] ((← instantiateMVars (← g.getType)).replace fun e => if e == c then some x else none)
  let g' ← mkFreshExprSyntheticOpaqueMVar T
  g.assign (mkApp (← mkExpectedTypeHint g' T) c)
  return (← g'.mvarId!.intro1).2

/-- The term `T a₁ …`, also under projections, with `f T` for `T`. -/
partial def atHead {m : Type → Type} [Monad m] [MonadQuotation m] (f : Ident → m Ident) (t : Term) : m Term := do
  match t with
  | `($T:ident) => f T
  | `(@$T:ident) => `(@$(← f T))
  | `(($s)) => `(($(← atHead f s)))
  | `($s.$i:fieldIdx) => `($(← atHead f s).$i)
  | `($s.$i:ident) => `($(← atHead f s).$i:ident)
  | `($s $as*) => if as.isEmpty then pure t else `($(← atHead f s) $as*)
  | _ => pure t

/-- `def x … : D from T a₁ …` names the data that are read off the proof of the theorem `T`: it is
`def x … : D := T.xdata a₁ …`. Without arguments, `T.xdata` is applied to the variables with the names of its own. -/
elab mods:declModifiers "def " id:declId sig:optDeclSig " from " t:term : command => do
  let data (T : Ident) : Ident := mkIdentFrom T (T.getId ++ `xdata)
  let value ← atHead (pure <| data ·) t
  let mut sources := #[]
  for s in value.raw.topDown do
    if s.isIdent && isData s.getId then sources := sources.push (mkIdentFrom s s.getId.getPrefix)
  readOff sources
  let value ← if value.raw.isIdent then do
      let own := (← getConstInfo (← liftCoreM (realizeGlobalConstNoOverload value))).value!
      let names := own.getNumHeadLambdas.fold (init := (own, #[])) fun _ _ (e, names) =>
        (e.bindingBody!, names.push (mkIdentFrom t e.bindingName!))
      `(@$(⟨value⟩):ident $(names.2)*)
    else pure value
  elabCommand (← `($mods:declModifiers def $id $sig := $value))

/-- The term `T a₁ …` with `T.xby` for `T`, if there is such a theorem. -/
def withBy (t : Term) : TermElabM Term := flip atHead t fun T => do
  let [(c, [])] ← resolveGlobalName T.getId | return T
  let n ← aux c `xby
  return if (← getEnv).contains n then mkCIdentFrom T n else T

/-- The data to which the last defined of the definitions in `e` leads. -/
partial def lastData (e : Expr) : MetaM Name := do
  if let some (.const x _) := e.find? fun s => s.isConst && isData s.constName! then return x
  let env ← getEnv
  let mut last := none
  for c in e.getUsedConstants do
    let some range ← findDeclarationRanges? c | continue
    let line := if (env.getModuleIdxFor? c).isNone then range.range.pos.line else 0
    if leads env isData c && last.all (·.1 < line) then last := some (line, c)
  let some (_, c) := last | throwError "no data in{indentExpr e}"
  lastData (← getConstInfo c).value!

/-- The rules of `QL/Named/Gates` by which `named` opens a goal; the last hypothesis is the new goal. -/
def openings : List Name := [`QL.GateSet.OverElementary.of_tables, `QL.GateSet.OverStandard.of_kits]

/-- `T.xby` at unknown arguments, for the theorem `T` from which the last defined data in the goal are read. The goal is
opened by a rule, and its variables are introduced as far as they are arguments of `T`; `whole` says that it is the
conclusion of `T`. -/
def findBy (whole : Bool) (g : MVarId) : MetaM (MVarId × Expr × Array Expr) := do
  let x ← lastData (← instantiateMVars (← g.getType))
  let proof ← getConstInfo (x.getPrefix ++ `xby)
  let p ← mkConstWithFreshMVarLevels proof.name
  let arity := (← getConstInfo x).value!.getNumHeadLambdas
  let applied (e : Expr) : MetaM (Option Expr) := do
    return (← Core.betaReduce (← instantiateMVars e)).find? fun s => s.isAppOfArity x arity && !s.hasLooseBVars
  let given := (Share.unshare (proof.value! (allowOpaque := true))).getNumHeadLambdas
  let mut g := g
  for r in openings.filter (← getEnv).contains do
    if let some [g'] ← observing? (withReducible (g.apply (← mkConstWithFreshMVarLevels r))) then
      g := (← forallTelescope (← getConstInfo r).type fun hs _ => do
        g'.introN (← inferType hs.back!).getNumHeadForalls).2
  g ← opening #[x] g
  if (← applied (← g.getType)).isNone && !(← g.getType).isForall then g ← g.change (← whnf (← g.getType))
  while (← applied (← g.getType)).isNone && (← g.getType).isForall do g := (← g.intro1).2
  if whole then g := (← g.introN ((← g.getType).getNumHeadForalls - (proof.type.getNumHeadForalls - given))).2
  g.withContext do
    let (args, _, A) ← forallMetaBoundedTelescope (← inferType p) given
    if let (some l, some r) := (← applied A, ← applied (← g.getType)) then discard (isDefEq l r)
    return (g, mkAppN p args, args)

/-- `named T a₁ …, U b₁ … using f` closes the goal by `f (T.xby a₁ …) (U.xby b₁ …)`, where the definitions of the goal
are unfolded to the data in these statements, and the data are replaced by variables. Other proofs may stand in the
list. If the list is empty, `T` is the theorem that stands behind `from` in the last definition of data that the goal
names (`findBy`); its arguments are those of the data, follow from the goal, are hypotheses, or speak of other data
and are proved in the same way. -/
syntax "named" (ppSpace colGt term),* (" using " term)? : tactic

elab_rules : tactic | `(tactic| named $ts,* $[using $f]?) => do
  let mut unknowns := #[]
  let mut ps ← withMainContext <| ts.getElems.mapM fun t => do instantiateMVars (← elabTerm (← withBy t) none)
  if ps.isEmpty then
    let (g, p, args) ← withMainContext (findBy f.isNone (← getMainGoal))
    replaceMainGoal [g]
    (ps, unknowns) := (#[p], args)
  withMainContext do
  let As ← ps.mapM fun p => do instantiateMVars (← inferType p)
  let T ← As.foldrM (fun A T => mkArrow A T) (← getMainTarget)
  let g ← mkFreshExprSyntheticOpaqueMVar T
  (← getMainGoal).assign (mkAppN g ps)
  let env ← getEnv
  let found ← IO.mkRef (#[] : Array Expr)
  for A in As do A.forEach fun e => do
    if e.isConst && (isData e.constName! || leads env isData e.constName!) then
      found.modify fun cs => if cs.contains e then cs else cs.push e
  let cs ← found.get
  let g ← cs.foldlM (hide · ·) (← opening (cs.map (·.constName!)) g.mvarId!)
  replaceMainGoal [← g.replaceTargetDefEq (← Core.betaReduce (← instantiateMVars (← g.getType)))]
  let f ← f.getDM `(fun h => h)
  evalTactic (← `(tactic| refine $f))
  for u in unknowns.reverse.map (·.mvarId!) do
    unless ← u.isAssigned <||> withReducibleAndInstances u.assumptionCore do
      if (← instantiateMVars (← u.getType)).getUsedConstants.any (leads env isData) then
        discard (run u (evalTactic (← `(tactic| named))))
  for u in unknowns.map (·.mvarId!) do unless ← u.isAssigned do u.inferInstance

end QL.Named
