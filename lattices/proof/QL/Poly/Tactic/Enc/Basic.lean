/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Poly.Tactic.Rules
public import QL.Poly.Tactic.SizeAttr

/-! # What the generated rules for encodings share: families, judgments, proofs from the leaves -/

public meta section

namespace QL.EncDerive

open Lean Meta Terms PolyTac

/-- The number that `t` writes in unary, and the symbol if it is a list. -/
def counted? (t : Expr) : MetaM (Option (Expr × Option Expr)) := do
  if let some n := unary? t then return some (n, none)
  let t ← if t.isAppOf ``unary then unfoldDefinition t else pure t
  return if t.isAppOfArity ``List.replicate 3 then some (t.appFn!.appArg!, some t.appArg!) else none

/-- A leaf of an encoding as `enc t`. -/
def asCode (l : Expr) : MetaM Expr :=
  if l.isAppOfArity ``Enc.enc 3 then pure l
  else mkAppM ``Enc.enc #[if l.isAppOfArity ``BinaryTree.ofUnary 1 then inUnary l.appArg! else l]

/-- The variables `ps` become families over `Γ`; `k` gets them and the map from a term in `ps` to a family. -/
partial def families {α : Type} (Γ : Expr) (ps : Array Expr) (k : Array Expr → (Expr → MetaM Expr) → MetaM α)
    (qs : Array Expr := #[]) : MetaM α := do
  let at_ (bind : Array Expr → Expr → MetaM Expr) (e : Expr) : MetaM Expr :=
    withLocalDeclD `i (situations Γ) fun i => do
      bind #[i] (← Core.betaReduce (e.replaceFVars (ps.extract 0 qs.size) (qs.map (mkApp · i))))
  if h : qs.size < ps.size then
    let d ← ps[qs.size].fvarId!.getDecl
    let ty ← at_ (mkForallFVars · ·) d.type
    let bi := if (← isClass? d.type).isSome then .instImplicit else .implicit
    withLocalDecl d.userName bi ty fun q => families Γ ps k (qs.push q)
  else k qs fun e => Expr.eta <$> at_ (mkLambdaFVars · ·) e

/-- Declares a theorem, with the attribute `attr` if there is one. -/
def addRule (n : Name) (us : List Name) (xs : Array Expr) (ty pf : Expr) (attr : Option Syntax) : MetaM Unit := do
  addThm n us xs ty pf
  if let some a := attr then Attribute.add n a.getKind.getString!.toName a

/-- For `code = enc t`: the judgment that the family of `t` is computed. -/
def computed (Γ : Expr) (fam : Expr → MetaM Expr) (code : Expr) : MetaM Expr :=
  return mkAppN (.const ``Poly []) (#[Γ] ++ (← code.getAppArgs.mapM fam))

/-- The proof that the tree `e` is computed; `known l way` proves it for the leaf `l` at the end of `way`. -/
partial def assemble (Γ : Expr) (fam : Expr → MetaM Expr) (known : Expr → List Bool → Option Expr) (e : Expr)
    (way : List Bool := []) : MetaM Expr := do
  if let some h := known e way then return ← follow [] Γ (← fam e) h
  if !e.hasFVar then return ← mkAppOptM ``PolyT.const #[Γ, e]
  let some (a, b) ← node? e | throwError "fields: unexpected leaf{indentExpr e}"
  mkAppM ``PolyT.cons #[← assemble Γ fam known a (way ++ [false]), ← assemble Γ fam known b (way ++ [true])]

end QL.EncDerive
