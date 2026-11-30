/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Analysis.Asymp.Tactic.Context
public meta import QL.Analysis.Asymp.Tactic.Context

/-! # The tactic `asymp`: how facts are read -/

public meta section

namespace QL.Asymp

open Lean Meta Filter Terms
open Numbers (uncast)

/-- The operations that the search takes apart. -/
def arithmetic (n : Name) : Bool :=
  [``HAdd.hAdd, ``HSub.hSub, ``HMul.hMul, ``HDiv.hDiv, ``HPow.hPow, ``Neg.neg, ``Inv.inv, ``OfNat.ofNat, ``max, ``min,
    ``Real.log, ``Real.exp, ``Real.sqrt, ``abs, ``Nat.ceil, ``Nat.floor].contains n

/-- The head of a term, below casts. -/
def key (e : Expr) : Name :=
  match (uncast e).getAppFn with
  | .const n _ => n
  | .fvar f => f.name
  | .proj s _ _ => s
  | _ => .anonymous

/-- The key of a pattern: for a logarithm also the head of its argument. -/
def longKey (e : Expr) : Name := if e.isAppOfArity ``Real.log 1 then key e ++ key e.appArg! else key e

/-- Whether a part of the fact has the head of `t` (and the given kind). -/
def Fact.speaksOf (f : Fact) (t : Expr) (kind : Option Kind := none) : Bool :=
  f.keys.any fun k => (k.1 == key t || k.1 == longKey t) && kind.all (k.2 == ·)

/-- A sum, a difference, a negative, a maximum or a minimum. -/
def isSum (e : Expr) : Bool := [``HAdd.hAdd, ``HSub.hSub, ``Neg.neg, ``max, ``min].any e.isAppOf

/-- An unknown function, or its logarithm. -/
partial def atomic (e : Expr) : Bool :=
  if e.isAppOfArity ``Real.log 1 then atomic e.appArg! else !(arithmetic (key e) || (key e).isAnonymous)

/-- A part of a fact: its proof from the variables `vars`; `along` is `(y, l₀)` for a statement on a filter `l₀`. -/
structure Leaf where
  proof : Expr
  vars : Array Expr
  along : Option (Expr × Expr × Expr) := none

/-- The parts of a fact. In `∀ᶠ y in l₀, p y` the statement `p y` becomes a premise. -/
partial def leaves (pf : Expr) (vars : Array Expr := #[]) (along : Option (Expr × Expr × Expr) := none) :
    MetaM (Array Leaf) := do
  let r ← opened pf
  let (pf, vars, t) := (r.proof, vars ++ r.args, ← whnfR r.concl)
  match t.getAppFnArgs with
  | (``And, _) =>
    return (← leaves (← mkAppM ``And.left #[pf]) vars along) ++ (← leaves (← mkAppM ``And.right #[pf]) vars along)
  | (``Asymptotics.IsTheta, _) =>
    return #[⟨← mkAppM ``Asymptotics.IsTheta.isBigO #[pf], vars, along⟩,
      ⟨← mkAppM ``Asymptotics.IsTheta.isBigO_symm #[pf], vars, along⟩]
  | (``Filter.Eventually, #[α, p, l₀]) =>
    if along.isSome then return #[]
    let y ← mkFreshExprMVar α
    let h ← mkFreshExprMVar (p.beta #[y])
    leaves h (vars.push h) (some (y, l₀, pf))
  | _ => return #[⟨pf, vars, along⟩]

/-- The terms that a statement speaks of, with kind and other side; `at'` applies a function to the variable. -/
def sides (t : Expr) (at' : Expr → Expr) : List (Expr × Kind × Expr) :=
  match t.getAppFnArgs with
  | (``Eq, #[_, a, b]) => [(a, .eq, b)]
  | (``LT.lt, #[_, _, a, b]) => [(a, .lt, b), (b, .gt, a)]
  | (``LE.le, #[_, _, a, b]) =>
    match a.getAppFnArgs with
    | (``abs, #[_, _, _, u]) =>
      (u, .absLe, b) :: (b, .ge, a) :: if u.isAppOfArity ``HSub.hSub 6 then [(u.getArg! 4, .near, u.getArg! 5)] else []
    | _ => [(a, .le, b), (b, .ge, a)]
  | (``Tendsto, #[_, _, f, _, F]) =>
    let u := at' f
    let part (whole quotient : Kind) :=
      (u, whole, u) :: if u.isAppOfArity ``HDiv.hDiv 6 then [(u.getArg! 4, quotient, u.getArg! 5)] else []
    if F.isAppOf ``nhds then part .lim .slope else if F.isAppOf ``atTop then part .top .ratio else []
  | (``Asymptotics.IsBigO, #[_, _, _, _, _, _, f, g]) => [(at' f, .bigO, at' g), (at' g, .bigOSymm, at' f)]
  | (``Asymptotics.IsLittleO, #[_, _, _, _, _, _, f, g]) => [(at' f, .littleO, at' g), (at' g, .littleOSymm, at' f)]
  | (``Asymptotics.IsEquivalent, #[_, _, _, _, f, g]) => [(at' f, .equiv, at' g)]
  | _ => []

/-- For a limit statement: the type of the variable, the filter, and the lemma that moves it along a map. -/
def limit? (t : Expr) : Option (Expr × Expr × Name) :=
  match t.getAppFnArgs with
  | (``Tendsto, #[α, _, _, l₀, _]) => some (α, l₀, ``Tendsto.comp)
  | (``Asymptotics.IsBigO, #[α, _, _, _, _, l₀, _, _]) => some (α, l₀, ``Asymptotics.IsBigO.comp_tendsto)
  | (``Asymptotics.IsLittleO, #[α, _, _, _, _, l₀, _, _]) => some (α, l₀, ``Asymptotics.IsLittleO.comp_tendsto)
  | (``Asymptotics.IsEquivalent, #[α, _, _, l₀, _, _]) => some (α, l₀, ``Asymptotics.IsEquivalent.comp_tendsto)
  | _ => none

/-- The `sides` of a part; for a limit statement also its variable, its filter and the lemma of `limit?`. -/
def Leaf.sides (f : Leaf) : MetaM (Option (Expr × Expr × Name) × List (Expr × Kind × Expr)) := do
  let t ← whnfR (← instantiateMVars (← inferType f.proof))
  let some (α, l₀, rule) := limit? t | return (none, Asymp.sides t id)
  if f.along.isSome then return (none, [])
  let y ← mkFreshExprMVar α
  return (some (y, l₀, rule), Asymp.sides t (·.beta #[y]))

/-- The fact that `pf` proves, with its keys. -/
def mkFact (pf : Expr) (wide registered : Bool) : MetaM Fact := withoutModifyingMCtx do
  let keys ← (← leaves pf).flatMapM fun f => return ((← f.sides).2.map fun s => (longKey s.1, s.2.1)).toArray
  return { proof := pf, keys, wide, registered }

/-- `t` is built from the variable of the filter alone. -/
partial def closed (t : Expr) : M Bool := do
  if !(← moves t) || (← read).maps.any (·.1 == uncast t) then return true
  if arithmetic (key t) then (uncast t).getAppArgs.allM closed else return false

/-- Proves a side condition at the variable, or on constants. -/
def point (p : Expr) : M Expr := do
  if ← moves p then proveBy p (← `(tactic| asymp_point)) else proveBy p (← `(tactic| first | asymp_point | num))

end QL.Asymp
