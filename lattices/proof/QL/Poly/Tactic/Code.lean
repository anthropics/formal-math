/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Poly.Rules.Layers

/-! # Encodings as terms: their nodes, their leaves and the ways to them -/

public meta section

namespace QL.PolyTac

open Lean Meta Terms

/-- `enc v` by the instance `inst : Enc α`. -/
def mkEnc (α inst v : Expr) : Expr := mkApp3 (.const ``Enc.enc []) α inst v

/-- `leafCount v` by the instance `inst : Enc α`. -/
def mkLeafCount (α inst v : Expr) : Expr := mkApp3 (.const ``leafCount []) α inst v

/-- The node with two subtrees. -/
def mkNode (a b : Expr) : Expr := mkApp2 (.const ``BinaryTree.cons []) a b

/-- The code of `unary n` is read as that of the number in unary. -/
def inUnaryCode (e : Expr) : MetaM Expr :=
  if e.isAppOfArity ``Enc.enc 3 && e.appArg!.isAppOfArity ``unary 1 then mkAppM ``Enc.enc #[inUnary e.appArg!.appArg!]
  else pure e

/-- Unfold the instance in `enc v`. -/
def unfoldEnc (e : Expr) : MetaM (Option Expr) := do
  let some e ← withTransparency .instances (unfoldProjInst? e) | return none
  inUnaryCode (← whnfCore e)

/-- The two subtrees of a node or of the encoding of a pair. -/
def node? (e : Expr) : MetaM (Option (Expr × Expr)) := do
  if e.isAppOfArity ``BinaryTree.cons 2 then return some (e.appFn!.appArg!, e.appArg!)
  let v := e.getAppArgs.back?.getD e |>.consumeMData
  unless e.isAppOfArity ``Enc.enc 3 && v.isAppOfArity ``Prod.mk 4 do return none
  let some (.app (.app _ (.app a _)) (.app b _)) ← unfoldEnc e | return none
  return some (← inUnaryCode (mkApp a v.appFn!.appArg!), ← inUnaryCode (mkApp b v.appArg!))

/-- The leaves `enc t` of an encoding, with the way to them. -/
partial def leaves (e : Expr) (way : List Bool := []) : MetaM (List (Expr × List Bool)) := do
  let some (a, b) ← node? e | return [(e, way)]
  return (← leaves a (way ++ [false])) ++ (← leaves b (way ++ [true]))

/-- The size of a tree as the sum of the sizes of its leaves. -/
partial def sizes (e : Expr) : MetaM Expr := do
  if let some (a, b) ← node? e then return ← mkAdd (← sizes a) (← sizes b)
  return if e.isAppOfArity ``Enc.enc 3 then mkAppN (.const ``leafCount []) e.getAppArgs
    else mkApp (.const ``BinaryTree.size []) e

/-- The way from the encoding `e` of a structure to the encoding `target` of a field. -/
partial def findPath (e target : Expr) (top : Bool) : MetaM (Option (List Bool)) := do
  if !top && (← withReducibleAndInstances (isDefEq e target)) then return some []
  if e.isAppOfArity ``BinaryTree.cons 2 then
    if let some p ← findPath e.appFn!.appArg! target false then return some (false :: p)
    return (← findPath e.appArg! target false).map (true :: ·)
  if e.isAppOfArity ``Enc.enc 3 then
    let v ← if top then pure e.appArg! else whnfR e.appArg!
    if top || v.isAppOf ``Prod.mk then
      if let some e ← unfoldEnc (mkApp e.appFn! v) then return ← findPath e target false
  return none

/-- The first component of `v` and the rest, if `v` is a pair or is encoded as a pair. -/
partial def asPair (v : Expr) : MetaM (Expr × Expr) := do
  let w ← whnfD v
  if w.isAppOfArity ``Prod.mk 4 then return (w.appFn!.appArg!, w.appArg!)
  let some code := (← unfoldEnc (← mkAppM ``Enc.enc #[v])).filter (·.isAppOfArity ``Enc.enc 3)
    | throwError "not a tuple{indentExpr v}"
  asPair code.appArg!

/-- The function that takes the right or the left subtree. -/
def turn (right : Bool) : Expr := .const (if right then ``BinaryTree.tl else ``BinaryTree.hd) []

/-- The subtree of the tree `v` at the end of a way. -/
def subtree (way : List Bool) (v : Expr) : Expr := way.foldl (fun v b => mkApp (turn b) v) v

/-- From an equation of trees to the equation of the subtrees at the end of a way. -/
def subtreeEq (way : List Bool) (h : Expr) : MetaM Expr := way.foldlM (fun h b => mkAppM ``congrArg #[turn b, h]) h

/-- From `h`, a proof that the trees `v` are computed in `Γ`, to the subtrees at the end of a way. -/
def follow (way : List Bool) (Γ v h : Expr) : MetaM Expr := do
  way.foldlM (fun h b => mkAppM (if b then ``PolyT.tl else ``PolyT.hd) #[h])
    (← mkExpectedTypeHint h (mkApp2 (.const ``PolyT []) Γ v))

end QL.PolyTac
