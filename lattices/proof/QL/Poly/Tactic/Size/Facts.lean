/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Poly.Tactic.Engine
public meta import Lean.Elab.Tactic.NormCast

/-! # What the tactic `size` knows: the state of the search, and the facts at hand taken apart -/

public theorem QL.le_max_of_or {p q : Prop} {t b c : ℕ} (h : p ∨ q) (f : p → t ≤ b) (g : q → t ≤ c) : t ≤ max b c :=
  h.elim (le_max_of_le_left <| f ·) (le_max_of_le_right <| g ·)

public meta section

namespace QL.SizeTac

open Lean Meta Elab Tactic Terms PolyTac

/-! ## The limits of the search -/

/-- How many terms one search explores. -/
def searchFuel : Nat := 1000

/-- How many bounds may follow one another. -/
def pathLength : Nat := 40

/-- How often a fact is unfolded or gives a further fact. -/
def factDepth : Nat := 4

/-- How many general facts in a row are applied backward. -/
def backDepth : Nat := 2

/-- The most heartbeats that a closing tactic gets. -/
def closingHeartbeats : Nat := 8000000

/-! ## The state and the facts -/

/-- What the search knows. -/
structure Env where
  /-- the situation and its index; none for an inequality -/
  sit : Option (Expr × Expr) := none
  /-- the context in which the situation was met -/
  outer : LocalContext × LocalInstances
  /-- the right side of an inequality -/
  rhs : Expr := default
  /-- the definitions that may be unfolded -/
  defs : Array Ident
  /-- the unknown objects, which may not stand in the bound -/
  bad : Array Expr := #[]
  /-- proofs with their statements -/
  facts : Array (Expr × Expr) := #[]
  /-- the terms that are being bounded -/
  path : List Expr := []
  /-- bounds need not be proved polynomial -/
  lax : Bool := false
  /-- what cannot be proved polynomial is left to the user -/
  give : Bool := false
  /-- the number of searches around this one -/
  depth : Nat := 0
  /-- the number of general facts that are being applied backward -/
  back : Nat := 0

/-- The leaves that were tried, the statements `Small` that were asked for, and the newest of them. -/
structure St where
  leaves : Std.HashMap Expr (Option Expr) := {}
  asked : Array Expr := #[]
  ask : Option Expr := none
  /-- the results of `step`, by the term, `lax` and the newest fact -/
  known : Std.HashMap (Expr × Bool × Option Expr) (Option (Expr × Expr)) := {}
  fuel : Nat := searchFuel
  /-- what `poly` has read off the hypotheses, and the goals at which it has failed -/
  poly : PolyTac.St := {}

/-- The monad of `size`. -/
abbrev M := ReaderT Env (StateRefT St TacticM)

/-- The first of the attempts that succeeds. -/
def firstOf {α : Type} (xs : List (M α)) : M α := do
  for x in xs do
    let s ← Tactic.saveState
    try return ← x catch e =>
      if (← get).ask.isSome || (← get).fuel == 0 then throw e
      let env ← getEnv
      s.restore
      modifyThe Core.State ({ · with env })
  failure

/-- Prove `p` by running `tac`. -/
def byRun (p : Expr) (tac : TacticM Unit) (hyps : Array (Expr × Expr) := #[]) : TacticM Expr := do
  let m ← mkFreshExprSyntheticOpaqueMVar p
  let (_, g) ← m.mvarId!.assertHypotheses (hyps.map fun (v, t) => { userName := `h, type := t, value := v })
  let some [] ← withinHeartbeats (min closingHeartbeats (size.budget.get (← getOptions) / 2))
    (Tactic.run g (withoutRecover tac)) | failure
  instantiateMVars m

/-- Prove `p` by a tactic. -/
def byTac (p : Expr) (tac : Syntax) (hyps : Array (Expr × Expr) := #[]) : TacticM Expr :=
  byRun p (evalTactic tac) hyps

/-- Whether `t` reads an unknown object. -/
def isBad (t : Expr) : M Bool := return reads (← read).bad t

/-- Whether `t` reads an unknown object or the situation. -/
def isLocal (t : Expr) : M Bool := isBad t <||> return (← read).sit.all fun (_, i) => i.occurs t

/-- A variable, or a field of something. -/
def isPart (t : Expr) : MetaM Bool := return t.isFVar || (field? (← getEnv) t).isSome

/-- A variable or a part of one. -/
partial def isAtom (t : Expr) : MetaM Bool := do pure t.isFVar <||> (field? (← getEnv) t).elim (pure false) (isAtom ·.1)

/-- The two sides of `≤`, `<` or `=` in `ℕ`. -/
def sides? (p : Expr) : Option (Expr × Expr) :=
  if !p.isApp || !(p.getArg! 0).isConstOf ``Nat then none
  else if p.isAppOfArity ``LE.le 4 || p.isAppOfArity ``LT.lt 4 || p.isAppOfArity ``Eq 3 then
    some (p.appFn!.appArg!, p.appArg!)
  else if p.isAppOfArity ``GE.ge 4 || p.isAppOfArity ``GT.gt 4 then some (p.appArg!, p.appFn!.appArg!)
  else none

/-- `≤` from `≤`, `<` or `=`. -/
def toLe (h p : Expr) : MetaM Expr :=
  if p.isAppOf ``Eq then mkAppM ``Nat.le_of_eq #[h]
  else if p.isAppOf ``LT.lt || p.isAppOf ``GT.gt then mkAppM ``Nat.le_of_lt #[h] else pure h

/-- The summands. -/
partial def summands (t : Expr) : List Expr :=
  if t.isAppOfArity ``HAdd.hAdd 6 || t.isAppOfArity ``Max.max 4 then summands t.appFn!.appArg! ++ summands t.appArg!
    else [t]

/-- Rewrite `t` with the fact `h : a = b`. -/
def rewriteWith (t h a b : Expr) : MetaM (Option (Expr × Expr)) := do
  let f ← kabstract t a
  unless f.hasLooseBVars do return none
  let f := Expr.lam `x (← inferType a) f .default
  unless ← isTypeCorrect f do return none
  return some (← Core.betaReduce (f.beta #[b]), ← mkCongrArg f h)

/-- An equation that replaces an unknown object. -/
def subst? (h p : Expr) (unknown : Expr → M Bool := isBad) : M (Option (Expr × Expr × Expr)) := do
  let some (α, a, b) := p.eq? | return none
  if α.isConstOf ``Nat then return none
  let ok (a b : Expr) : M Bool := unknown a <&&> isAtom a <&&> pure !a.occurs b
  if ← ok a b then return some (h, a, b)
  if ← ok b a then return some (← mkEqSymm h, b, a)
  return none

/-- What the general facts give for the fact `h : p`. -/
def forward (h p : Expr) : M (List Expr) := do
  let facts := (← read).facts
  let rules ← withReducible ((sizeExt.getState (← getEnv)).getMatch (mkApp (.const ``Not []) p))
  let rules ← rules.mapM fun (n, _) => do let f ← mkConstWithFreshMVarLevels n; return (f, ← inferType f)
  (rules ++ facts).toList.filterMapM fun (f, q) => do
    unless q.isForall do return none
    observing? (m := MetaM) do
      let (ms, bis, c) ← withReducible (forallMetaTelescope q)
      if let some (a, _) := c.iff? then
        unless ← withReducible (isDefEq a p) do failure
      else
        let fits (m : Expr) : MetaM Bool := do
          let d ← inferType m
          pure (!d.getAppFn.isMVar) <&&> withReducible (isDefEq d p) <&&> isDefEq m h
        unless ← ms.anyM (fits ·) do failure
      for m in ms, bi in bis do
        unless ← m.mvarId!.isAssigned do
          let d ← instantiateMVars (← inferType m)
          if bi.isInstImplicit then m.mvarId!.assign (← synthInstance d)
          else if ← isProp d then
            let some (x, _) ← facts.findM? fun (_, r) => withReducible (isDefEq d r) | failure
            m.mvarId!.assign x
      let e ← if c.iff?.isSome then mkAppM ``Iff.mp #[mkAppN f ms, h] else pure (mkAppN f ms)
      instantiateMVars (← mkLambdaFVars (← ms.filterM (notM ·.mvarId!.isAssigned)) e (binderInfoForMVars := .default))

/-- Run `k` with the facts `hs` taken apart; `k` returns a bound and its proof. -/
partial def withFacts (hs : List (Expr × Nat)) (k : M (Expr × Expr)) : M (Expr × Expr) := do
  let (h, n) :: hs := hs | k
  let p ← whnfR (← Core.betaReduce (← instantiateMVars (← inferType h)))
  let p := p.cleanupAnnotations
  if (← read).facts.any (·.2 == p) || p.isConstOf ``True || !(← isProp p) then return ← withFacts hs k
  if p.isAppOfArity ``And 2 then
    return ← withFacts ((.proj ``And 0 h, n) :: (.proj ``And 1 h, n) :: hs) k
  if p.isAppOfArity ``Exists 2 then
    return ← withLocalDeclD `w p.appFn!.appArg! fun w => withLocalDeclD `hw (p.appArg!.beta #[w]) fun hw => do
      let (b, pf) ← withReader (fun e => { e with bad := e.bad.push w }) (withFacts ((hw, n) :: hs) k)
      return (b, ← mkAppOptM ``Exists.elim #[none, p.appArg!, ← inferType pf, h, ← mkLambdaFVars #[w, hw] pf])
  if p.isAppOfArity ``Or 2 && (← isBad p) then
    let side (q : Expr) : M (Expr × Expr) := withLocalDeclD `h q fun x => do
      let (b, pf) ← withFacts ((x, n) :: hs) k
      return (b, ← mkLambdaFVars #[x] pf)
    return ← firstOf [withFacts hs k, do
      let (b, f) ← side p.appFn!.appArg!
      let (c, g) ← side p.appArg!
      return (← mkAppM ``Max.max #[b, c], ← mkAppM ``le_max_of_or #[h, f, g])]
  let mut more := []
  if let some (e, a, b) ← subst? h p then
    for (h', p') in (← read).facts do
      if let some (_, e') ← rewriteWith p' e a b then more := (← mkEqMP e' h', n) :: more
  else
    for (h', p') in (← read).facts do
      if let some (e, a, b) ← subst? h' p' then
        if let some (_, e') ← rewriteWith p e a b then return ← withFacts ((← mkEqMP e' h, n) :: hs) k
  let f := headName p
  let env ← getEnv
  let shallow := n < factDepth
  if [``Membership.mem, ``Sum.elim, ``ite, ``Not, ``Option.elim].contains f then
    let (r, _) ← simp p (← Simp.Context.mkDefault)
    if r.expr != p then more := (← mkEqMP (← r.getProof' p) h, n) :: more
  else if isStructure env f && !isClass env f && shallow && ![``PolyT, ``Ctx.Le].contains f then
    more := (← fieldsOf f h).toList.map (·, n + 1) ++ more
  else if shallow && (← isLocal p) && (ours f || (← read).defs.any (·.getId == f)) then
    if let some q ← unfoldDefinition? p then
      let q ← whnfCore q
      if (← matchMatcherApp? q).isNone then more := (← mkExpectedTypeHint h q, n + 1) :: more
  if shallow && [``LE.le, ``LT.lt, ``Eq].any p.isAppOf
    && (p.find? fun s => s.isAppOf ``Nat.cast || s.isAppOf ``Int.cast).isSome then
    if let some r ← observing? (m := MetaM) (NormCast.derive p) then
      if r.expr != p then more := (← mkEqMP (← r.getProof' p) h, n + 1) :: more
  if let some (a, _) := sides? p then
    if shallow && ours (headName a) && !a.isAppOf ``leafCount then
      if let some a' ← unfoldDefinition? a then
        if [``HAdd.hAdd, ``Max.max].any a'.isAppOf then
          more := (← mkExpectedTypeHint h (p.replace fun s => if s == a then some a' else none), n + 1) :: more
  if shallow && !p.isForall && (← isLocal p) then more := (← forward h p).map (·, n + 1) ++ more
  withReader (fun e => { e with facts := e.facts.push (h, p) }) (withFacts (more ++ hs) k)

/-- The general facts at the object `x`. -/
def factsAt (x : Expr) : M (List (Expr × Nat)) := do
  let α ← inferType x
  (← read).facts.toList.filterMapM fun (h, p) => do
    let .forallE _ d _ _ := p | return none
    let same := if d.isAppOf ``Membership.mem && α.isAppOf ``Eq then withReducibleAndInstances (isDefEq d α)
      else withReducible (isDefEq d α)
    return if ← same then some (mkApp h x, 1) else none

/-- Run `k` under the binders of `p`, which are new unknown objects and facts. -/
partial def under (p : Expr) (k : Expr → M (Expr × Expr)) : M (Expr × Expr) := do
  let .forallE n d b bi := p | k p
  withLocalDecl n bi d fun x => do
    let prop ← isProp d
    let (r, pf) ← withReader (fun e => if prop then e else { e with bad := e.bad.push x }) do
      withFacts ((if prop then [(x, 0)] else []) ++ (← factsAt x)) (under (b.instantiate1 x).headBeta k)
    return (r, ← mkLambdaFVars #[x] pf)

end QL.SizeTac
