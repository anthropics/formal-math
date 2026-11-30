/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Poly.Given.Held
public import QL.Poly.Tactic.Reuse.Carry

/-! # The tactics `hold` and `prepare`

In a goal `Γ.After J`, `hold h := proof` computes the object of `proof : Poly Γ a` once; from then on `h` reads it, and
the other facts on `Γ` are carried along. -/

public meta section

namespace QL.PolyTac

open Lean Meta Elab Tactic

/-- After `w` and `along : (Γ.on w).Le Γ _` are introduced, the facts on `Γ` pass to `Γ.on w`, except `dropped`. -/
def carryHeld (g : MVarId) (Γ : Expr) (dropped : Name) : TacticM MVarId := do
  let (w, g) ← g.intro1
  let (along, g) ← g.intro1
  g.withContext do
  let base := if Γ.isAppOfArity ``Ctx.on 2 then Γ.appFn!.appArg! else Γ
  let Δ := mkApp2 (.const ``Ctx.on []) base (.fvar w)
  let move (e : Expr) := e.replace fun e => if e == mkApp2 (.const ``Ctx.on []) Γ (.fvar w) then some Δ else none
  let mut g ← g.replaceTargetDefEq (move (← instantiateMVars (← g.getType)))
  let mut old := #[along]
  for d in ← getLCtx do
    let ty ← instantiateMVars d.type
    if d.isImplementationDetail || d.fvarId == along || !(← isProp ty) then continue
    let some at_ ← ty.getAppArgs.findIdxM? (isCtx ·) | continue
    unless ty.getArg! at_ == Γ do continue
    old := old.push d.fvarId
    if d.userName == dropped then continue
    let new := ty.setArg at_ Δ
    let some proof ← lifted g (.fvar along) d.toExpr ty new | continue
    g := (← (← g.assert d.userName new proof).intro1P).2
  g.tryClearMany old.reverse

/-- `hold h : Poly Γ a := proof`, or `hold h` for a local fact `h`: the object is computed once. -/
syntax "hold " ident (" : " term)? (" := " term)? : tactic

elab_rules : tactic
  | `(tactic| hold $h $[: $ty]? $[:= $proof]?) => withMainContext do
    let Γ := (← instantiateMVars (← getMainTarget)).cleanupAnnotations.getArg! 0
    if let some proof := proof then evalTactic (← `(tactic| have $h $[: $ty]? := $proof))
    evalTactic (← `(tactic| refine Ctx.After.next $h ?_))
    replaceMainGoal [(← (← carryHeld (← getMainGoal) Γ h.getId).intro h.getId).2]

end QL.PolyTac
