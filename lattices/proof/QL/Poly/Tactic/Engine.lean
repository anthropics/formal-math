/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Poly.Tactic.Stages

/-! # The tactic `poly`

It proves a judgment `J Γ .. fun i => t` along the syntax of `t` and leaves what it cannot prove: as a rule, the sizes
of the states of loops (`Small`). -/

/-- Closes a goal `Small` that `poly` has left; extend it by `macro_rules`. -/
syntax "poly_small" : tactic

macro_rules | `(tactic| poly_small) => `(tactic| fail)

public meta section

namespace QL.PolyTac

open Lean Meta Elab Tactic Terms

/-- `step` with a memory: a goal is treated once, a goal in work is not entered again, and a failure is remembered if it
does not come from meeting an older goal in work. -/
def remembering (g : MVarId) (ty : Expr) (x : PolyM (List MVarId)) : PolyM (List MVarId) := do
  let st ← get
  if let some d := st.open_[ty]? then set { st with low := some (st.low.elim d (min d)) }; return [g]
  match st.seen[ty]? with
  | some (some p) => g.assign p; return []
  | some none => return [g]
  | none => pure ()
  if (← read).trial && st.failed.contains ty then return [g]
  let depth := st.open_.size
  set { st with open_ := st.open_.insert ty depth, low := none }
  let gs ← try x finally modify fun s => { s with open_ := s.open_.erase ty }
  let low := (← get).low.filter (· < depth)
  let lost := low.isNone && !(← settled gs)
  modify fun s => { s with
    seen := s.seen.insert ty (if gs.contains g then none else some (.mvar g))
    low := low.elim st.low fun d => some (st.low.elim d (min d))
    failed := if lost then s.failed.insert ty else s.failed }
  return gs

/-- The goals that `poly` leaves of `g`. -/
partial def go (g : MVarId) : PolyM (List MVarId) := withIncRecDepth <| g.withContext do
  if ← g.isAssigned then return []
  let_expr Known q fallback := (← instantiateMVars (← g.getType)).cleanupAnnotations | plain g
  let found (e : Expr) (gs : List MVarId) : PolyM Bool := closedAll gs <&&> notM (writesUncomputable e)
  let sought ← mkFreshExprSyntheticOpaqueMVar q
  let height := ![``Poly, ``PBd].contains (headName (← judgment q))
  let read := (subterms (fun | .str _ s => s.endsWith "of_poly" | _ => false) fallback).flatMap (·.getAppArgs)
  let read := read ++ read.flatMap (·.getAppArgs)
  let read ← read.filterM fun a => isProof a <&&> do isJudgment (← judgment (← inferType a))
  let args ← read.flatMapM (closure · false)
  let args := args.map fun f => (f, (collectFVars {} (mkApp f.ty f.pf)).fvarIds)
  let measuring (r : Cfg) := if height then { r with atHand := true, args := r.args ++ args } else r
  let before ← get
  let attempt ← withReader measuring (keptIf go (found sought) (return [sought.mvarId!]))
  if height then modify fun s =>
    { s with failed := before.failed, seen := s.seen.filter fun ty p => p.isSome || before.seen.contains ty }
  if let some gs := attempt then
    let better := headName q ++ `better
    if (← getEnv).contains better then
      let both ← applyRule (← g.replaceTargetDefEq q) (← mkConstWithFreshMVarLevels better)
      for m in both, p in [sought, fallback] do m.assign p
    else g.assign sought
    return gs
  g.assign fallback
  return []
where plain (g : MVarId) : PolyM (List MVarId) := do
  let ty ← Core.betaReduce (← judgment (← instantiateMVars (← g.getType)))
  let head := headName ty
  if head == ``PolyT then
    return ← go (← g.replaceTargetDefEq (← mkAppOptM ``Poly #[ty.getArg! 0, none, none, ty.getArg! 1]))
  if head == ``Small || head == ``Computes then return [g]
  unless ← isJudgment ty do
    unless ← isProp ty do return [g]
    if let .forallE _ d b _ := ty then
      if ← pure (!d.isAppOf ``Ctx.ι) <&&> isJudgment (← judgment ty.getForallBody) then return ← go (← g.intros).2
      if d.isAppOf ``Ctx.ι && b.isConstOf ``True then g.assign (.lam `i d (.const ``True.intro []) .default); return []
      return [g]
    if ty.getAppFn.isMVar then return [g]
    for f in ← known do if f.head == head then
      if let some gs ← observing? (m := MetaM) (applyRule g f.pf) then return ← gs.flatMapM go
    return (← split go g ty).getD [g]
  let Γ := ty.getArg! 0
  unless Γ.isFVar do
    let Γ' ← showCtx Γ
    if isLayer Γ' then
      let (v, g) ← (← g.define (← getUnusedUserName `Γ) (.const ``Ctx []) (slim (← Core.betaReduce Γ'))).intro1P
      return ← g.withContext do
        go (← g.replaceTargetDefEq (slim (ty.replace fun e => if e == Γ then some (.fvar v) else none)))
  checkSystem "poly"
  remembering g ty do
    trace[poly] "{head}: {ty.appArg!}"
    step go g ty

/-- Whether `poly_small` closes the goal. -/
def bySize (g : MVarId) : TacticM Bool := briefly briefHeartbeats do closeBy g (← `(tactic| poly_small))

/-- The last attempt at what `go` has left. -/
partial def finish (g : MVarId) : PolyM (List MVarId) := g.withContext do
  if ← g.isAssigned then return []
  let ty ← judgment (← instantiateMVars (← g.getType))
  let all (gs : List MVarId) : PolyM Bool := do return (← (← gs.flatMapM go).flatMapM finish).isEmpty
  let attempt (x : PolyM Bool) : PolyM Bool := do
    let back ← checkpoint
    if ← try x catch _ => pure false then return true
    back; return false
  if ty.isAppOf ``Small then
    for f in ← known do
      if f.head == ``Small && !f.ty.isForall then
        let ways ← withLocalDeclD `i (situations (ty.getArg! 0)) fun x => do
          (← reach g (← known) (ty.getArg! 0) x (f.ty.getArg! 0)).filterMapM fun m => observing? (m := MetaM) do (← m).2
        for (o, gs) in ways do
          if ← attempt do all (gs ++ (← g.apply (← mkAppM ``Small.mono #[← mkAppM ``Small.le #[f.pf, o]]))) then
            return []
    return if ← bySize g then [] else [g]
  if ← isJudgment ty <||> notM (isProp ty) then return [g]
  return if ← side g then [] else [g]

/-- The heartbeats of `size` for one bound through a type, and for all of them in one proof. -/
def typeHeartbeats : Nat × Nat := (4000000, 16000000)

/-- The bounds through types that have been found, as closed proofs with their statements and numbers of variables.
They are filed under the goal without its variables. -/
initialize typeBounds : EnvExtension (Std.HashMap Expr (List (Expr × Expr × Nat))) ←
  registerEnvExtension (pure {}) (asyncMode := .local)

/-- Closes the size goal `g` by a bound that has been found, if its hypotheses are at hand. -/
def byFound (g : MVarId) (goal key : Expr) : MetaM Bool :=
  ((typeBounds.getState · |>.getD key []) <$> getEnv) >>= (·.anyM fun (pf, type, n) => Option.isSome <$> observing? do
    let (xs, _, result) ← forallMetaBoundedTelescope type n
    guard (← withReducible (isDefEq result goal))
    for x in xs do unless ← x.mvarId!.isAssigned do withReducible x.mvarId!.assumption
    g.assign (← instantiateMVars (pf.beta xs)))

/-- The size goal `g` for the oldest variables that its type reads. -/
partial def oldest (g : MVarId) : MetaM MVarId := g.withContext do
  let ty ← Core.betaReduce (← instantiateMVars (← g.getType))
  let Γ ← showCtx (ty.getArg! 0)
  let rest ← without (ty.getArg! 0)
  let lost := (collectFVars {} ty).fvarIds.any fun y => !rest.contains y && .fvar y != ty.getArg! 0
  if !isLayer Γ || lost then return g
  let dom := situations (ty.getArg! 0)
  let h ← withLocalDeclD `i dom fun x => older { g, ty, head := ``Small, facts := #[], dom, x, t := x } Γ
  h.elim (pure g) oldest

/-- Bounds the size of all objects of a type, if possible in the oldest context; the state holds the goals that fail. -/
def byType (g : MVarId) : StateRefT (Std.HashSet Expr) TacticM Bool := do
  let search (g : MVarId) : StateRefT (Std.HashSet Expr) TacticM Bool := g.withContext do
    let goal ← Core.betaReduce (← instantiateMVars (← g.getType))
    if (← get).contains goal then return false
    let key := goal.replace fun e => if e.isFVar then some (mkConst ``Unit) else none
    if ← byFound g goal key then return true
    unless ← bySize g do modify (·.insert goal); return false
    let pf ← instantiateMVars (.mvar g)
    let closed : MetaM (Expr × Expr × Nat) := do
      let xs ← sortFVarIds (← (collectFVars (collectFVars {} goal) pf).addDependencies).fvarIds
      guard !(← xs.anyM (·.isLetVar))
      let (pf, type) := (← mkLambdaFVars (xs.map .fvar) pf, ← mkForallFVars (xs.map .fvar) goal)
      guard !([pf, type].any fun e => e.hasFVar || e.hasMVar)
      return (pf, type, xs.size)
    if let some found ← observing? closed then
      modifyEnv (typeBounds.modifyState · (·.alter key (some <| found :: ·.getD [])))
    return true
  let saved ← Tactic.saveState
  let h ← oldest g
  if ← search h then return true
  if h == g then return false
  saved.restore
  search g

/-- At the marked places of the proof of `g`, the size of the result is also bounded through its type. This search
has limits of its own and does not count for the time of the proof. -/
def sized (g : MVarId) : TacticM Unit := StateRefT'.run' (s := {}) do
  let used ← IO.getNumHeartbeats
  for f in ← getMVars (.mvar g) do
    unless (← f.getTag) == `byType && !(← f.isAssigned) do continue
    let spent := (← IO.getNumHeartbeats) - used
    withCurrHeartbeats <| withOptions (SizeTac.size.budget.set · typeHeartbeats.1) <| f.withContext do
      let ty := (← instantiateMVars (← f.getType)).bindingDomain!
      let same := Expr.lam `h ty (.bvar 0) .default
      unless spent < typeHeartbeats.2 do return ← f.assign same
      withLocalDeclD `h ty fun h => do
      let rule ← mkConstWithFreshMVarLevels (ty.getAppFn.constName! ++ `byType)
      let (ms, _, result) ← forallMetaTelescope (← inferType rule)
      unless ← isDefEq result ty do return ← f.assign same
      let types ← ms.mapM (inferType ·)
      let (some small, some given) := (types.findIdx? (·.isAppOf ``Small), types.findIdx? (·.getAppFn == ty.getAppFn))
        | return ← f.assign same
      let bound ← f.withContext (mkFreshExprSyntheticOpaqueMVar (← instantiateMVars types[small]!))
      unless ← byType bound.mvarId! do return ← f.assign same
      ms[small]!.mvarId!.assign bound
      ms[given]!.mvarId!.assign h
      f.assign (← mkLambdaFVars #[h] (← instantiateMVars (mkAppN rule ms)))
  IO.setNumHeartbeats used

/-- `poly` on the main goal; `start` is the first walk. -/
def run (items : Array Term) (start : MVarId → PolyM (List MVarId) := go) : TacticM Unit := withMainContext do
  let local? (n : Name) : TacticM Bool := return ((← getLCtx).findFromUserName? n.getRoot).any (!·.isAuxDecl)
  let mut cfg : Cfg := { marks := true }
  let mut g ← getMainGoal
  for i in items do
    let c? ← if i.raw.isIdent && !(← local? i.raw.getId) then
      observing? (realizeGlobalConstNoOverloadWithInfo i) else pure none
    if let some c := c? then unless ← isProp (← getConstVal c).type do
      cfg := { cfg with defs := cfg.defs.insert c }; continue
    let e ← match c? with
      | some c => mkConstWithFreshMVarLevels c
      | none => instantiateMVars (← Tactic.elabTerm i none)
    let t ← instantiateMVars (← inferType e)
    let b := t.getForallBody
    if b.isAppOfArity ``Eq 3 || b.isAppOfArity ``Iff 2 then
      cfg := { cfg with eqns := cfg.eqns.push (headName b.appFn!.appArg!, e) }
    else
      g := (← (← g.assert (← mkFreshUserName `h) t e).intro1).2
  let gs ← ((do
    let gs ← start (← marked g)
    let mut out := #[]
    for g in ← gs.flatMapM finish do
      let t ← instantiateMVars (← g.getType)
      match ← out.findM? fun g' : MVarId => do
        return (← g'.getDecl).lctx.isSubPrefixOf (← g.getDecl).lctx && (← instantiateMVars (← g'.getType)) == t with
      | some g' => g.assign (.mvar g')
      | none => out := out.push g
    return out.toList : PolyM _).run cfg).run' {}
  sized g
  replaceMainGoal gs

/-- `poly [f, e, h]` may unfold the definition `f`, rewrite by the equation `e` and use the fact `h`. -/
syntax (name := polyTac) "poly" (" [" term,* "]")? : tactic

elab_rules : tactic
  | `(tactic| poly $[[$ts,*]]?) => run (ts.map (·.getElems) |>.getD #[])

end QL.PolyTac
