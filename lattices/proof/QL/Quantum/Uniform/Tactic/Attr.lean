/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Poly.Rules.Attr

/-! # The attribute `@[staged]`: rules on circuits and registers, in the table of `poly` -/

public meta section

namespace QL.PolyTac

open Lean Meta

/-- The argument of which a judgment on circuits or registers speaks: the last family over the situations that is
neither a predicate nor an instance. -/
def topic? (ty : Expr) : MetaM (Option Expr) := do
  if ty.isAppOf `QL.Small then return ty.getArg! 1
  ty.getAppArgs.reverse.findM? fun a => do
    forallTelescopeReducing (← inferType a) fun xs b => do
      let situated ← (xs.extract 0 2).anyM fun x => return (← inferType x).isAppOf `QL.Ctx.ι
      return situated && !b.isProp && (← isClass? b).isNone

/-- Of a task, the circuit. -/
def circuitOf (t : Expr) : Expr :=
  let t := t.headBeta.cleanupAnnotations
  if t.isApp && t.getAppFn.constName?.any (·.getString! == "mk") then t.appArg! else t

/-- The term under which the rules for the judgment `head` on `t` are kept. -/
def stagedKey (head : Name) (t : Expr) : Expr := mkAnd (mkStrLit head.toString) (circuitOf t)

/-- `@[staged]` or `@[staged prio]`: a theorem that concludes a judgment on circuits (`QStg Q ..`, `QOp Q ..`, ..) or
on registers (`Q.Reg A`, `Q.Occ A P`). -/
syntax (name := staged) "staged" (ppSpace prio)? : attr

initialize registerBuiltinAttribute {
  name := `staged
  descr := "a rule of the tactic staged"
  add := fun decl stx kind => MetaM.run' do
    let c ← judgment (← conclusion decl)
    let some a ← topic? c | throwError "staged: unexpected conclusion"
    let .forallE _ d _ _ ← whnf (← inferType a) | throwError "staged: unexpected conclusion"
    let key ← withLocalDeclD `i d fun x => do
      withReducible (DiscrTree.mkPath (stagedKey c.getAppFn.constName! (mkApp a x)))
    polyExt.add (key, decl, ← getAttrParamOptPrio stx[1]) kind }

end QL.PolyTac
