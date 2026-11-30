/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import QL.Extract.Memo

/-! # The data of a theorem and its statement with these data are declared -/

namespace QL.Named

open Lean Meta Terms

/-- Some datum of type `D`, for data that nothing determines. -/
partial def defaultOf (D : Expr) : MetaM Expr := do
  match D with
  | .forallE n t b bi => return .lam n t (← defaultOf b) bi
  | _ =>
    if D.isAppOfArity ``Prod 2 then
      return (← tuple [(← defaultOf (D.getArg! 0), D.getArg! 0), (← defaultOf (D.getArg! 1), D.getArg! 1)]).1
    if D.isConstOf ``BinaryTree then return mkConst ``BinaryTree.nil
    if let .const S [] := D then if let .inductInfo { ctors := first :: _, .. } ← getConstInfo S then if ours S then
      let fields ← forallTelescope (← getConstInfo first).type fun xs _ => xs.mapM fun x => do defaultOf (← inferType x)
      return mkAppN (mkConst first) fields
    mkDefault D

/-- The structure and the number of the field, if `e` is a field of a structure of this library. -/
def ownField? (e : Expr) : MetaM (Option (Expr × Nat)) := do
  let owner := if let .proj S .. := e then S else headName e
  if e.hasLooseBVars || !ours owner then return none else return field? (← getEnv) e

/-- The value of a numeric field of an explicit structure. -/
partial def readField (e : Expr) : MetaM Expr := do
  let some (s, i) ← ownField? e | return e
  if s.isFVar || !keptType (← inferType e) || (s.find? fun t => t.isConst && isData t.constName!).isSome then
    return e
  let some v ← projectCore? (← whnfD s) i | return e
  readField v

/-- The pair of the two projections of `s` is `s`. -/
partial def unpair (d : Expr) : Expr :=
  if d.isAppOfArity ``Prod.mk 4 then
    match unpair (d.getArg! 2), unpair (d.getArg! 3) with
    | .proj _ 0 s, .proj _ 1 s' => if s == s' then s else d
    | _, _ => d
  else d

/-- A part of one of the `bs`, as a number: the last projection is the lowest digit. -/
partial def path (bs : Array Expr) : Expr → Option Nat
  | .proj ``Prod i s => (path bs s).map (3 * · + i + 1)
  | d => (bs.idxOf? d).map (3 * ·)

/-- The part of the `bs` that the number `p` of `path` names. -/
partial def follow (bs : Array Expr) (p : Nat) : Expr :=
  if p % 3 == 0 then bs[p / 3]! else (if p % 3 == 1 then fst else snd) (follow bs (p / 3))

/-- The components of nested pairs, with their types. -/
partial def leaves (d D : Expr) : Array (Expr × Expr) :=
  if d.isAppOfArity ``Prod.mk 4 then leaves (d.getArg! 2) (d.getArg! 0) ++ leaves (d.getArg! 3) (d.getArg! 1)
    else #[(d, D)]

/-- The same pairs with the components `ys`, from number `i` on. -/
partial def graft (d : Expr) (ys : Array Expr) (i : Nat) : Expr × Nat :=
  if d.isAppOfArity ``Prod.mk 4 then
    let (a, i) := graft (d.getArg! 2) ys i
    let (b, i) := graft (d.getArg! 3) ys i
    (mkApp2 d.appFn!.appFn! a b, i)
  else (ys[i]!, i + 1)

/-- A theorem whose proof is being read. -/
structure Rule where
  /-- its name -/
  name : Name
  /-- its universe parameters -/
  levels : List Name
  /-- its variables -/
  xs : Array Expr
  /-- the variables of its `xby` form: the data and the `By` form for a hypothesis with data -/
  bs : Array Expr
  /-- its conclusion -/
  A : Expr
  /-- the theorem at `xs` -/
  self : Expr
  /-- removes the hypotheses with data from a term -/
  close : Expr → M Expr

/-- The numbers in `d` that are fields of a variable. They are arguments of the data. -/
def numericFields (d : Expr) : MetaM (Array Expr) := do
  let fs ← IO.mkRef #[]
  d.forEach' fun e => do
    if let some (.fvar _, _) ← ownField? e then
      if keptType (← inferType e) then fs.modify (·.push e); return false
    return true
  fs.get

/-- From `p`, a proof of the conclusion with the data `d : D`, to a proof with the data `wrap d` and then, if it is
given, with the application `call` of the definition whose value this is. The components of `d` are variables on the
way, so that the kernel does not evaluate them. -/
def Rule.restate (r : Rule) (D d p : Expr) (wrap : Expr → MetaM Expr) (call : Option Expr) : M Expr := do
  let claim (y : Expr) : M Expr := do r.close (← byType r.A y r.self)
  let ls := leaves d D
  withLocalDeclsDND (ls.map fun l => (`d, l.2)) fun ys => do
    let x := (graft d ys 0).1
    withLocalDeclD `h (← claim x) fun h => do
    let b ← mkExpectedTypeHint h (← claim (← wrap x))
    let p := mkAppN (← mkLambdaFVars (ys.push h) b) ((ls.map (·.1)).push (← r.close p))
    let some call := call | return p
    let f ← withLocalDeclD `d D fun y => do mkLambdaFVars #[y] (← claim y)
    let value ← wrap d
    let u := (← dataLevel D).succ
    let e := mkApp6 (mkConst ``congrArg [u, 1]) D (mkSort 0) value call f
      (← mkExpectedTypeHint (mkApp2 (mkConst ``Eq.refl [u]) D call) (mkApp3 (mkConst ``Eq [u]) D value call))
    return mkApp4 (mkConst ``Eq.mp [0]) (mkApp f value) (mkApp f call) e p

/-- Declares `xdata` and `xby` for the rule, from its data `d` and the proof `p`. If the data are a part of those of a
hypothesis, `xsame` says which. -/
def declare (r : Rule) (d p : Expr) (weight : Option Nat := none) : M Unit := do
  let ⟨c, us, xs, bs, A, self, close⟩ := r
  let D := (← dataType A).get!
  for x in ← getMVars d do x.assign (← defaultOf (← x.getType))
  let d ← close d
  let same ← if (← weigh d) > 1 then pure none else (path bs <| unpair ·) <$> (zetaReduce d : MetaM _)
  let d := (same.map (follow bs)).getD d
  let n ← aux c `xdata
  let plain ← xs.allM fun x => do
    return (← x.fvarId!.getBinderInfo).isInstImplicit || (← role (← inferType x)) != .data
  let w ← weigh d
  let core := isCore c || plain && same.isNone && w > light
  let boxed := D.isForall && same.isNone && w > light
  let one := core || lightAttr.hasTag (← getEnv) c
  let wrap (us : Array Expr) (d : Expr) : MetaM Expr := do
    return mkApp2 (mkConst ``keep [← dataLevel D]) D (← if core || boxed then memoized n D boxed us d else pure d)
  let fs ← numericFields d
  let (v, used) ← withLocalDeclsDND (← fs.mapM fun e => return (`x, ← inferType e)) fun ys => do
    let d := d.replace fun e => (fs.idxOf? e).map (ys[·]!)
    let used := (← (collectFVars {} d).addDependencies).fvarSet
    let used := bs.filter (used.contains ·.fvarId!)
    return (← mkLambdaFVars (used ++ ys) (← wrap (used ++ ys) d), used ++ fs)
  let call := mkAppN (mkConst n (us.map mkLevelParam)) used
  let t ← close (← byType A (if same.isSome then d else call) self)
  let binders ← bs.mapIdxM fun i b => do
    return (← b.fvarId!.getUserName, (← close (← inferType b)).abstractRange i bs)
  let abstr (mk : Name → BinderInfo → Expr → Expr → Expr) (e : Expr) : Expr :=
    binders.foldr (fun (n, T) e => mk n .default T e) (e.abstract bs)
  let p ← r.restate D d p (wrap used) (if same.isSome then none else call)
  for x in ← getMVars p do x.assign (← defaultOf (← x.getType))
  let env ← getEnv
  try
    addDef n us v (compile := true)
    if (IR.findEnvDecl (← getEnv) n).isNone then throwError "the data are not computable:{indentExpr v}"
    modifyEnv (weights.insert · n (if one then 1 else weight.getD w))
    if let some j := same then addDef (← aux c `xsame) [] (mkRawNatLit j)
    addTheorem (← aux c `xby) us (abstr (fun n bi t b => .forallE n t b bi) t)
      (abstr (fun n bi t b => .lam n t b bi) (← instantiateMVars p))
  catch ex => setEnv env; throw ex

end QL.Named
