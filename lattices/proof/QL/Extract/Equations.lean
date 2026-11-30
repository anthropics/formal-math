/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import QL.Extract.Types
import QLMeta.Share

/-! # Equations between statements, with the data put in on both sides -/

namespace QL.Named

open Lean Meta

/-- Puts in the definition or the proof of the head constant, also below projections. -/
partial def unfoldHead (e : Expr) : MetaM Expr := do
  if let .proj S i s := e.getAppFn then
    let e' ← whnfCore e
    if e' != e then return e'
    return mkAppN (.proj S i (← unfoldHead s)) e.getAppArgs
  let .const c us := e.getAppFn | throwError "cannot translate{indentExpr e}"
  let info ← getConstInfo c
  let some v := info.value? (allowOpaque := true) | throwError "cannot translate {c}{indentExpr e}"
  return ((Share.unshare v).instantiateLevelParams info.levelParams us).beta e.getAppArgs

/-- A predicate with the data put in. -/
def lift (f d : Expr) : M Expr := do
  forallTelescopeReducing (← inferType f) fun xs _ => do mkLambdaFVars xs (← byType (mkAppN f xs) d)

/-- The equation `A = B`, under binders, with the data put in on both sides. -/
def eqType (t d : Expr) : M Expr :=
  forallTelescope t.headBeta fun xs b => do
    let some (_, l, r) := b.eq? | throwError "not an equation{indentExpr b}"
    mkForallFVars xs (← mkEq (← lift l d) (← lift r d))

/-- From a proof of `A = B` to a proof of `byType A d = byType B d`. -/
partial def trEq (h d : Expr) : M Expr := do
  let h := h.headBeta.consumeMData
  if h.isLambda then return ← lambdaTelescope h fun xs b => do mkLambdaFVars xs (← trEq b d)
  if let .letE _ _ v b _ := h then return ← trEq (b.instantiate1 v) d
  let some (_, l, r) := (← instantiateMVars (← inferType h)).headBeta.eq? | throwError "not an equation{indentExpr h}"
  let carries (f : Expr) : M Bool := do
    forallTelescopeReducing (← inferType f) fun xs _ => return (← dataType (mkAppN f xs)).isSome
  unless ← carries l do return h
  if l == r then return ← mkEqRefl (← lift l d)
  let a := h.getAppArgs
  let both (A hA B hB : Expr) : M Expr := do
    let two := (← dataType A).isSome && (← dataType B).isSome
    mkCongr (← mkCongrArg (mkConst ``And) (← trEq hA (if two then fst d else d))) (← trEq hB (if two then snd d else d))
  match h.getAppFn.constName, a.size with
  | ``Eq.refl, 2 | ``rfl, 2 => mkEqRefl (← lift l d)
  | ``Eq.symm, 4 => mkEqSymm (← trEq a[3]! d)
  | ``Eq.trans, 6 => mkEqTrans (← trEq a[4]! d) (← trEq a[5]! d)
  | ``congrArg, 6 =>
    if a[4]!.isAppOfArity ``And 1 then
      both a[4]!.appArg! (← mkEqRefl a[4]!.appArg!) a[2]! a[5]!
    else if a[4]!.isAppOfArity ``Exists 1 then mkCongrArg a[4]! (← trEq a[5]! d)
    else withLocalDeclD `x a[0]! fun x => do
      let f ← mkLambdaFVars #[x] (← lift (mkApp a[4]! x).headBeta d)
      return mkApp6 (mkConst ``congrArg [← getLevel a[0]!, ← getLevel a[1]!]) a[0]! a[1]! a[2]! a[3]! f a[5]!
  | ``congrFun, 6 | ``congrFun', 6 =>
    if a[4]!.isAppOfArity ``congrArg 6 && (a[4]!.getArg! 4).isConstOf ``And then
      both (a[4]!.getArg! 2) (a[4]!.getArg! 5) a[5]! (← mkEqRefl a[5]!)
    else mkCongrFun (← trEq a[4]! d) a[5]!
  | ``congr, 8 =>
    if a[6]!.isAppOfArity ``congrArg 6 && (a[6]!.getArg! 4).isConstOf ``And then
      both (a[6]!.getArg! 2) (a[6]!.getArg! 5) a[4]! a[7]!
    else mkCongr (← trEq a[6]! d) a[7]!
  | ``funext, 5 => mkFunExt (← trEq (← etaExpand a[4]!) d)
  | ``forall_congr, 4 =>
    if (← role a[0]!) != .dropped then throwError "rewriting under a binder with data"
    mkAppM ``forall_congr #[← trEq (← etaExpand a[3]!) d]
  | ``implies_congr, 6 =>
    if (← role a[0]!) == .dropped then return ← mkAppM ``implies_congr #[a[4]!, ← trEq a[5]! d]
    unless ← isProp a[0]! do throwError "rewriting under a binder with data"
    withLocalDeclD `d (← dataType a[0]!).get! fun dx => do
      let each ← mkAppM ``implies_congr #[← trEq a[4]! dx, ← trEq a[5]! (mkApp d dx).headBeta]
      mkCongr (← mkCongrArg (mkConst ``And) h) (← mkAppM ``forall_congr #[← mkLambdaFVars #[dx] each])
  | ``propext, _ => throwError "a judgment is rewritten by an equivalence{indentExpr h}"
  | ``Eq.rec, _ =>
    let motive ← lambdaBoundedTelescope a[2]! 2 fun xs b => do mkLambdaFVars xs (← eqType b d)
    return mkAppN h.getAppFn (#[a[0]!, a[1]!, motive, ← trEq a[3]! d] ++ a[4:])
  | _, _ => trEq (← unfoldHead h) d

end QL.Named
