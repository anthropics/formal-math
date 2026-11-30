/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import QL.Extract.Types
import PaperDetails.Common.Tree

/-! # Data that are evaluated once -/

namespace QL.Named

open Lean Meta

universe u

/-- An object of any type. -/
structure Any : Type 1 where
  {α : Type}
  a : α

/-- The values of `memo` found so far, by name and addresses of the keys. The table is shared between threads, so that
an array would be copied at each entry. -/
initialize memoTable : IO.Ref (PersistentHashMap (Name × List USize) (NonScalar × NonScalar)) ← IO.mkRef {}

/-- The entry of `memoTable` for the key `k`. -/
@[noinline] def memoFind (k : Name × List USize) : BaseIO (Option (NonScalar × NonScalar)) :=
  return (← memoTable.get).find? k

/-- Enters the result `r`; the keys `ks` are kept with it, so that their addresses stay in use. -/
@[noinline] def memoStore (k : Name × List USize) (ks r : NonScalar) : BaseIO Unit :=
  memoTable.modify (·.insert k (ks, r))

/-- The evaluation of `memo` keeps a table of the results. -/
unsafe def memoImpl {β : Type u} (n : Name) (ks : List Any) (v : Unit → β) : β := unsafeCast <| unsafeBaseIO do
  let k := (n, ks.map fun x => ptrAddrUnsafe x.a)
  if let some (_, r) ← memoFind k then return r
  let r : NonScalar := unsafeCast (v ())
  memoStore k (unsafeCast ks) r
  return r

/-- `v ()`, a value that depends on `n` and `ks` only. -/
@[implemented_by memoImpl] def memo {β : Type u} (_n : Name) (_ks : List Any) (v : Unit → β) : β := v ()

/-- The evaluation of `remember` keeps a list of the values of the function, by the address of the argument. -/
@[noinline] unsafe def rememberImpl {α β : Type} (f : α → β) : (α → β) × Unit := unsafeBaseIO do
  let seen ← IO.mkRef ([] : List (α × β))
  let g (a : α) : β := unsafeBaseIO do
    if let some (_, r) := (← seen.get).find? fun x => ptrAddrUnsafe x.1 == ptrAddrUnsafe a then return r
    let r := f a
    seen.modify ((a, r) :: ·)
    return r
  return (g, ())

/-- The function `f`. It stands in a pair, so that the evaluation makes its list once and not at each call. -/
@[implemented_by rememberImpl] def remember {α β : Type} (f : α → β) : (α → β) × Unit := (f, ())

/-- The numbers of leaves found so far, by address; the trees are kept, so that their addresses stay in use. -/
initialize sizeTable : IO.Ref (PersistentHashMap USize (BinaryTree × Nat)) ← IO.mkRef {}

/-- The number of leaves; a subtree that has been counted is looked up. -/
unsafe def countLeaves (t : BinaryTree) (seen : PersistentHashMap USize (BinaryTree × Nat)) :
    Nat × PersistentHashMap USize (BinaryTree × Nat) :=
  match t, seen.find? (ptrAddrUnsafe t) with
  | .nil, _ => (1, seen)
  | _, some (_, n) => (n, seen)
  | .cons a b, none =>
    let (i, seen) := countLeaves a seen
    let (j, seen) := countLeaves b seen
    (i + j, seen.insert (ptrAddrUnsafe t) (t, i + j))

/-- The evaluation of `leafNumber` keeps a table: the trees of programs share their subtrees. -/
@[noinline] unsafe def leafNumberImpl (t : BinaryTree) : Nat := unsafeBaseIO (sizeTable.modifyGet (countLeaves t))

/-- The number of leaves. -/
@[implemented_by leafNumberImpl] def leafNumber (t : BinaryTree) : Nat := t.size

@[csimp] theorem size_eq_leafNumber : @BinaryTree.size = @leafNumber := rfl

/-- The identity. It stands around the value of every definition of data, so that the kernel compares the definition
with its value without evaluating either. -/
@[inline] def keep {α : Type u} (a : α) : α := a

/-- Data up to this weight are evaluated again at each use; heavier ones are remembered. -/
def light : Nat := 8

/-- The weight of each definition of data, in this file and in those that it imports. -/
initialize weights : MapDeclarationExtension Nat ← mkMapDeclarationExtension

/-- About how many applications of rules the evaluation of `d` takes. -/
def weigh (d : Expr) : MetaM Nat := do
  let env ← getEnv
  let r ← IO.mkRef 1
  d.forEach fun e => do
    if let .app (.const c@(.str _ "xdata") _) _ := e then r.modify (· + (weights.find? env c).getD light)
  r.get

/-- The data `d : D` of a hypothesis that is an implication: a rule may use it several times at the same data. -/
def remembered (d D : Expr) : M Expr := do
  let rec go : Expr → Expr → Expr
    | .lam n α b bi, .forallE _ _ β _ => .proj ``Prod 0 (mkApp3 (mkConst ``remember) α β (.lam n α (go b β) bi))
    | d, _ => d
  let d ← instantiateMVars d
  return if d.isLambda && (← dataLevel D) == 0 && (← weigh d) > light then go d D else d

/-- The value `d : D` of the definition `n` at the arguments `us`, kept in the table of `memo`. The table is indexed by
the arguments in `Type`; types and proofs have no value at run time. With `boxed` the value, a function, stands in a
pair, so that what precedes the function is evaluated once. -/
def memoized (n : Name) (D : Expr) (boxed : Bool) (us : Array Expr) (d : Expr) : MetaM Expr := do
  if us.isEmpty && !boxed then return d
  if ← us.anyM fun u => do
      return (← inferType (← inferType u)) != mkSort 1 && !(← isProof u) && !(← isTypeFormer u) then
    return d
  let ks ← us.toList.filterMapM fun u => do
    let t ← inferType u
    return if (← inferType t) == mkSort 1 then some (mkApp2 (mkConst ``Any.mk) t u) else none
  let unit := mkConst ``Unit
  let kept (D d : Expr) : MetaM Expr :=
    return mkApp4 (mkConst ``memo [← dataLevel D]) D (toExpr n) (← mkListLit (mkConst ``Any) ks)
      (.lam `u unit d .default)
  unless boxed do return ← kept D d
  let (pair, P) ← tuple [(d, D), (mkConst ``Unit.unit, unit)]
  return .proj ``Prod 0 (← kept P pair)

end QL.Named
