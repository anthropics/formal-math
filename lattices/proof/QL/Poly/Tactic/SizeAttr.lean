/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public meta import Lean.Meta.AppBuilder
public import Lean.Parser.Extra
public import QL.Poly.Tactic.Code
public import QLMeta.Registry

/-! # The attribute `@[size]`: rules for the tactic `size` -/

public meta section

namespace QL.SizeTac

open Lean Meta PolyTac

initialize registerTraceClass `size

register_option size.calls : Nat := { defValue := 0, descr := "the number of calls of poly by size around this one" }
register_option size.budget : Nat := { defValue := 120000000, descr := "the heartbeats of size" }
register_option poly.sized : Bool := { defValue := true, descr := "bound the sizes of results through their types" }

/-- The size of a tree as a `leafCount`. -/
def asLeafCount (t : Expr) : Expr :=
  if !t.isAppOfArity ``BinaryTree.size 1 then t
  else if t.appArg!.isAppOfArity ``Enc.enc 3 then mkAppN (.const ``leafCount []) t.appArg!.getAppArgs
  else mkLeafCount (.const ``BinaryTree []) (.const ``instEncBinaryTree []) t.appArg!

/-- The rules, indexed by the number that they bound or by the type whose elements are small. -/
initialize sizeExt : SimpleScopedEnvExtension (Array DiscrTree.Key × Name × Nat) (DiscrTree (Name × Nat)) ←
  registerIndex _

/-- `@[size]` on `t ≤ b`, `t < b`, `t = b` (natural numbers) or `Small Γ α P`; on another lemma `P → Q`: a fact gives a
fact. -/
syntax (name := size) "size" (ppSpace prio)? : attr

initialize registerBuiltinAttribute {
  name := `size
  descr := "a rule for the tactic size"
  add := fun decl stx kind => MetaM.run' do
    let prio ← getAttrParamOptPrio stx[1]
    let (ms, _, c) ← withReducible (forallMetaTelescope (← inferType (← mkConstWithFreshMVarLevels decl)))
    let add (e : Expr) : MetaM Unit := do sizeExt.add (← withReducible (DiscrTree.mkPath e), decl, prio) kind
    if c.isAppOf ``Small && !(c.getArg! 0).isMVar then add (.const ``Small [])
    else if c.isAppOf ``Small then
      let .forallE _ d _ _ ← whnf (← inferType (c.getArg! 1)) | throwError "size: unexpected conclusion"
      withLocalDeclD `i d fun i => add (mkApp (.const ``Small []) (mkApp (c.getArg! 1) i).headBeta)
    else if !([``LE.le, ``LT.lt, ``Eq].any c.isAppOf && (c.getArg! 0).isConstOf ``Nat) then
      let some h ← ms.findM? fun m => do isProp (← inferType m) | throwError "size: unexpected conclusion"
      add (mkApp (.const ``Not []) (← inferType h))
    else
      let t := c.appFn!.appArg!
      add (if t.isApp && t.appArg!.isAppOf ``Enc.enc then t else asLeafCount t) }

end QL.SizeTac
