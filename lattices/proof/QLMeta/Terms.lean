/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public meta import Lean.Meta.AppBuilder
public meta import Lean.Meta.Transform
public meta import Lean.AddDecl
public meta import Lean.ProjFns
public meta import Lean.Structure
public meta import Lean.Util.CollectLevelParams

/-! # Terms taken apart and put together: heads, operations, fields, tuples, witnesses, declarations -/

public meta section

namespace QL.Terms

open Lean Meta

/-- Whether the declaration belongs to this library; the tactics unfold such definitions and open such structures. -/
def ours (n : Name) : Bool := (privateToUserName n).getRoot == `QL

/-- The name under which the declaration `n` is seen here, if it is. -/
def visible (n : Name) : CoreM (Option Name) := do
  let env ← getEnv
  return [n, mkPrivateName env (privateToUserName n)].find? env.contains

/-- The constant at the head, or the anonymous name. -/
def headName (e : Expr) : Name := e.getAppFn.constName

/-- Whether `e` reads one of the `xs`; shared subterms are visited once. -/
def reads (xs : Array Expr) (e : Expr) : Bool := (e.find? xs.contains).isSome

/-- The subterms of `e` without bound variables whose head satisfies `heads`, inner ones first. -/
partial def subterms (heads : Name → Bool) (e : Expr) : Array Expr :=
  (go e).run #[] |>.2
where
  /-- Visits the arguments, then the term. -/
  go (e : Expr) : StateM (Array Expr) Unit := do
    let e := e.consumeMData
    e.getAppArgs.forM go
    if heads (headName e) && !e.hasLooseBVars && !(← get).contains e then modify (·.push e)

/-! ## Operations on numbers -/

/-- The operations that the tactics take apart. -/
inductive Op | mul | div | add | sub | max | inv | neg | abs | sqrt | exp | npow | zpow | rpow
  deriving BEq

/-- The operation at the head of a term, the arguments that are not taken apart, and those of the type of the term.
The functions on ordered groups and on `ℝ` are only named here. -/
def view (e : Expr) : Option (Op × Array Expr × Array Expr) :=
  match e.consumeMData.getAppFnArgs with
  | (``HMul.hMul, #[_, _, _, _, a, b]) => some (.mul, #[], #[a, b])
  | (``HDiv.hDiv, #[_, _, _, _, a, b]) => some (.div, #[], #[a, b])
  | (``HAdd.hAdd, #[_, _, _, _, a, b]) => some (.add, #[], #[a, b])
  | (``HSub.hSub, #[_, _, _, _, a, b]) => some (.sub, #[], #[a, b])
  | (``Max.max, #[_, _, a, b]) => some (.max, #[], #[a, b])
  | (``Inv.inv, #[_, _, a]) => some (.inv, #[], #[a])
  | (``Neg.neg, #[_, _, a]) => some (.neg, #[], #[a])
  | (`abs, #[_, _, _, a]) => some (.abs, #[], #[a])
  | (`Real.sqrt, #[a]) => some (.sqrt, #[], #[a])
  | (`Real.exp, #[a]) => some (.exp, #[a], #[])
  | (``HPow.hPow, #[_, k, _, _, a, n]) =>
    some (if k.isConstOf ``Nat then .npow else if k.isConstOf ``Int then .zpow else .rpow, #[n], #[a])
  | _ => none

/-! ## Structures -/

/-- The structure and the number of the field, if `e` is a field of a structure that is no class. -/
def field? (env : Environment) (e : Expr) : Option (Expr × Nat) := do
  if let .proj _ i s := e then return (s, i)
  let p ← env.getProjectionFnInfo? (← e.getAppFn.constName?)
  guard (e.getAppNumArgs == p.numParams + 1 && !p.fromClass)
  return (e.appArg!, p.i)

/-- The fields of `e`, whose type has the head `S`. -/
def fieldsOf (S : Name) (e : Expr) : MetaM (Array Expr) := do
  (getStructureFields (← getEnv) S).mapM (mkProjection e ·)

/-- The constructor of the structure `T`, at the parameters. -/
def ctorOf (T : Expr) : CoreM Expr :=
  return mkAppN (mkConst (getStructureCtor (← getEnv) (headName T)).name T.getAppFn.constLevels!) T.getAppArgs

/-- An element of the structure `T`; `value i F` is the field number `i`, of the type `F`. -/
def fieldwise {m : Type → Type} [Monad m] [MonadLiftT MetaM m] (T : Expr) (value : Nat → Expr → m Expr) : m Expr := do
  let (start, count) ← (do return (← ctorOf T, (getStructureFields (← getEnv) (headName T)).size) : MetaM _)
  count.foldM (init := start) fun i _ e => do return mkApp e (← value i (← inferType e).bindingDomain!)

/-- Without redexes and fields of constructors. -/
def contract (e : Expr) : MetaM Expr := do
  Core.transform (← Core.betaReduce (← instantiateMVars e)) (post := fun e => do
    let some (s, i) := field? (← getEnv) e | return .done e
    let some (.ctorInfo c) := (← getEnv).find? (headName s) | return .done e
    return .done (s.getAppArgs[c.numParams + i]?.getD e))

/-! ## Tuples -/

/-- Projections without their type arguments, which grow with the depth of the context. -/
partial def slim (e : Expr) : Expr := e.replace fun e =>
  if e.isAppOfArity ``Sigma.fst 3 then some (.proj ``Sigma 0 (slim e.appArg!))
  else if e.isAppOfArity ``Sigma.snd 3 then some (.proj ``Sigma 1 (slim e.appArg!))
  else if e.isAppOfArity ``Subtype.val 3 then some (.proj ``Subtype 0 (slim e.appArg!))
  else none

/-- `contract`, with slim projections. -/
def tidy (e : Expr) : MetaM Expr := do contract (slim (← instantiateMVars e))

/-- The tuple `(e₁, …, eₙ)`, for `n ≥ 1`. -/
def mkTuple (es : Array Expr) : MetaM Expr := es.pop.foldrM (fun a b => mkAppM ``Prod.mk #[a, b]) es.back!

/-- The `n` members of the tuple `z`. -/
def members (z : Expr) : Nat → MetaM (List Expr)
  | 0 => pure []
  | 1 => pure [z]
  | n + 1 => return (← mkAppM ``Prod.fst #[z]) :: (← members (← mkAppM ``Prod.snd #[z]) n)

/-! ## Existential statements -/

/-- The proof of `goal` from `h : ∃ x : α, p x` and `k : ∀ x, p x → goal`. -/
def mkExistsRec (α p goal k h : Expr) : MetaM Expr := do
  let u ← getLevel α
  return mkApp5 (mkConst ``Exists.rec [u]) α p (.lam `h (mkApp2 (mkConst ``Exists [u]) α p) goal .default) k h

/-- A proof of `goal` from `h : ∃ x : α, p x`; `k` gets the witness and its property. -/
def unpacking {m : Type → Type} [Monad m] [MonadLiftT MetaM m] [MonadControlT MetaM m] (α p h goal : Expr)
    (k : Expr → Expr → m Expr) : m Expr :=
  withLocalDeclD `w α fun w => withLocalDeclD `h (p.beta #[w]) fun hw => do
    mkExistsRec α p goal (← mkLambdaFVars #[w, hw] (← k w hw)) h

/-- The proof of `∃ x : α, p x` from `h : p w`. -/
def packing (α p w h : Expr) : MetaM Expr := return mkApp4 (mkConst ``Exists.intro [← getLevel α]) α p w h

/-! ## Declarations -/

/-- Declares the theorem `name`, for all values of the variables `xs` and the universes `levels`; without `levels`, of
the universes that occur. -/
def addThm (name : Name) (levels : Option (List Name)) (xs : Array Expr) (statement proof : Expr) : MetaM Unit := do
  let type ← instantiateMVars (← mkForallFVars xs statement)
  let value ← instantiateMVars (← mkLambdaFVars xs proof)
  let levelParams := levels.getD (collectLevelParams (collectLevelParams {} type) value).params.toList
  addDecl (.thmDecl { name, levelParams, type, value })

end QL.Terms
