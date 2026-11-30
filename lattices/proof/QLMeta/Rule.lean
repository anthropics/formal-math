/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public meta import QLMeta.Terms
public meta import Lean.Meta.Tactic.Apply

/-! # Rules: theorems applied at unknown arguments, and theorems read in a special case -/

public meta section

namespace QL.Terms

open Lean Meta

/-! ## Applying a rule -/

/-- A rule at unknown arguments. -/
structure Opened where
  proof : Expr
  args : Array Expr
  infos : Array BinderInfo
  concl : Expr

/-- The term `e` at unknown arguments. -/
def opened (e : Expr) : MetaM Opened := do
  let (args, infos, concl) ← forallMetaTelescope (← instantiateMVars (← inferType e))
  return ⟨mkAppN e args, args, infos, concl⟩

/-- The theorem `n` at unknown arguments. -/
def openedConst (n : Name) : MetaM Opened := do opened (← mkConstWithFreshMVarLevels n)

/-- The explicit arguments. -/
def Opened.explicit (r : Opened) : Array Expr :=
  (r.args.zip r.infos).filterMap fun (m, b) => if b.isExplicit then m else none

/-- The instances that can be found already. -/
def Opened.synthesize (r : Opened) : MetaM Unit :=
  synthAppInstances `rule default r.args r.infos (synthAssignedInstances := false) (allowSynthFailures := true)

/-- The instances that are still unknown are found; the other unknowns are returned. -/
def Opened.rest (r : Opened) : MetaM (Array MVarId) := do
  synthAppInstances `rule default r.args r.infos (synthAssignedInstances := false) (allowSynthFailures := false)
  (r.args.map (·.mvarId!)).filterM (notM ·.isAssigned)

/-- `apply`, the instances of the classes `read` being found by unification; `given?` is an argument with its name, and
`prepare` is run on the conclusion and the goal if they do not fit at once. -/
def applyUnified (read : List Name) (g : MVarId) (e : Expr) (given? : Option (Name × Expr))
    (prepare : Expr → Expr → MetaM Unit) : MetaM (List MVarId) := g.withContext do
  let mut ty ← instantiateMVars (← inferType e)
  let mut ms := #[]
  let mut insts := #[]
  while ty.isForall do
    let kind := if read.contains (headName ty.bindingDomain!.getForallBody) then .syntheticOpaque else .natural
    let m ← mkFreshExprMVar (ty.bindingDomain!.instantiateRev ms) kind ty.bindingName!
    if let some (n, h) := given? then if ty.bindingName! == n then
      unless ← withAssignableSyntheticOpaque (isDefEq m h) do failure
    ms := ms.push m
    insts := insts.push ty.bindingInfo!.isInstImplicit
    ty := ty.bindingBody!
  ty := ty.instantiateRev ms
  let fits := do withAssignableSyntheticOpaque (withReducibleAndInstances (isDefEq ty (← g.getType)))
  unless ← fits do
    let before ← instantiateMVars ty
    withAssignableSyntheticOpaque (withReducibleAndInstances (prepare ty (← g.getType)))
    if (← instantiateMVars ty) == before then failure
    for m in ms, inst in insts do
      if inst && (← m.mvarId!.getKind).isNatural && !(← m.mvarId!.isAssigned) then
        let type ← instantiateMVars (← inferType m)
        if !type.hasExprMVar && (← synthInstance? type).isNone then failure
    unless ← fits do failure
  let mut gs := #[]
  for m in ms, inst in insts do
    unless ← m.mvarId!.isAssigned do
      if inst then m.mvarId!.assign (← synthInstance (← instantiateMVars (← inferType m)))
      else
        m.mvarId!.setKind .syntheticOpaque
        m.mvarId!.headBetaType
        gs := gs.push m.mvarId!
  g.assign (mkAppN e ms)
  gs.toList.filterM fun g => notM g.isAssigned

variable {m : Type → Type} [Monad m] [MonadLiftT MetaM m]

/-- The rule with its instances found and its premises proved by `side`, which may fix other unknowns; none is left. -/
def Opened.close (r : Opened) (side : MVarId → m Unit) : m Expr := do
  r.synthesize
  for x in r.args, b in r.infos do
    let premise : MetaM Bool := pure !b.isInstImplicit <&&> notM x.mvarId!.isAssigned <&&> isProof x
    if ← premise then side x.mvarId!
  (do guard (← r.rest).isEmpty; instantiateMVars r.proof : MetaM _)

/-- The rule `e`, after `fit` has unified a part of it with what is given. -/
def instantiate (e : Expr) (fit : Opened → m Unit) (side : MVarId → m Unit) : m Expr := do
  let r ← opened e
  fit r
  r.close side

/-- The theorem `n` at the term `x`, which takes the place of the part `pattern` of its conclusion. -/
def instantiateAt (n : Name) (pattern : Expr → Option Expr) (x : Expr) (side : MVarId → m Unit) : m Expr := do
  let fit (r : Opened) : MetaM Unit := do
    let some pattern := pattern r.concl | failure
    guard (← withReducible (isDefEq (← inferType pattern) (← inferType x)))
    r.synthesize
    guard (← withReducibleAndInstances (isDefEq pattern x))
  instantiate (← mkConstWithFreshMVarLevels n) (fit ·) side

/-! ## Special cases of a rule -/

/-- Arguments for the binders of `type`. `choose name domain info next` passes its choice to `next`, below variables of
its own if it needs some. -/
partial def withArguments {α : Type} [Inhabited (m α)] (type : Expr)
    (choose : Name → Expr → BinderInfo → (Expr → m α) → m α) (k : Array Expr → m α) (xs : Array Expr := #[]) : m α :=
  match type with
  | .forallE n d b info => choose n d info fun x => withArguments (b.instantiate1 x) choose k (xs.push x)
  | _ => k xs

/-- The rule at the arguments that `choose` gives, for all values of the variables that it has introduced. -/
def specialize (rule : Expr) (choose : Name → Expr → BinderInfo → (Expr → MetaM Expr) → MetaM Expr) : MetaM Expr := do
  let old := (← getLCtx).numIndices
  withArguments (← inferType rule) choose fun xs => do
    mkLambdaFVars ((← getLCtx).foldl (start := old) (·.push ·.toExpr) #[]) (mkAppN rule xs)

end QL.Terms
