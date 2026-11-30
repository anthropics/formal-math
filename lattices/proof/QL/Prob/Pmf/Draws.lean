/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public meta import Lean.Elab.Tactic.Basic
public meta import QL.Prob.Pmf.Attr
public import QL.Tactic.Small
public import PaperDetails.Common.Laws

/-! # The tactic `same_draws`: the common draws of two experiments -/

public meta section

open Lean Meta Elab Tactic

namespace QL.SameDraws

/-- An experiment `e = law.bind rest`. -/
structure Draw where
  law : Expr
  rest : Expr
  proof : Expr

/-- The first draw of `e`. An experiment that is neither `bind` nor `map` nor `pure` is one draw. -/
def first? (e : Expr) : MetaM (Option Draw) := do
  let e := e.headBeta
  match_expr e with
  | PMF.bind _ _ p f => return some ⟨p, f, ← mkEqRefl e⟩
  | PMF.map α _ f p =>
    let x := if f.isLambda then f.bindingName! else `a
    let rest ← withLocalDeclD x α fun a => do mkLambdaFVars #[a] (← mkAppM ``PMF.pure #[f.beta #[a]])
    return some ⟨p, rest, ← mkExpectedTypeHint (← mkEqRefl e) (← mkEq e (← mkAppM ``PMF.bind #[p, rest]))⟩
  | PMF.pure _ _ => return none
  | _ =>
    let proof ← mkEqSymm (← mkAppM ``PMF.bind_pure #[e])
    return some ⟨e, (← inferType proof).appArg!.appArg!, proof⟩

/-- The type of the values of the law. -/
def Draw.type (d : Draw) : MetaM Expr := return (← whnfR (← inferType d.law)).appArg!

/-- The draws of `e` that do not depend on the draws before them, each moved to the front. -/
partial def fronts (e : Expr) : MetaM (List Draw) := do
  let some d ← first? e | return []
  let x := if d.rest.isLambda then d.rest.bindingName! else `a
  let later ← withLocalDeclD x (← d.type) fun a => do
    (← fronts (d.rest.beta #[a])).filterMapM fun d' => do
      if d'.law.containsFVar a.fvarId! then return none
      let y := if d'.rest.isLambda then d'.rest.bindingName! else `b
      withLocalDeclD y (← d'.type) fun b => do
        let body := d'.rest.beta #[b]
        let swap ← mkAppM ``PMF.bind_comm #[d.law, d'.law, ← mkLambdaFVars #[a, b] body]
        let inner ← mkAppOptM `PMF.bind_ext #[none, none, d.law, d.rest, none, ← mkLambdaFVars #[a] d'.proof]
        let rest ← mkLambdaFVars #[b] (← mkAppM ``PMF.bind #[d.law, ← mkLambdaFVars #[a] body])
        return some ⟨d'.law, rest, ← mkEqTrans d.proof (← mkEqTrans inner swap)⟩
  return d :: later

/-- How much two terms differ. -/
partial def distance (a b : Expr) : Nat :=
  if a == b then 0 else match a, b with
    | .app f x, .app g y => if a.getAppFn == b.getAppFn && a.getAppNumArgs == b.getAppNumArgs then
        distance f g + distance x y else a.approxDepth.toNat + b.approxDepth.toNat + 1
    | .lam _ _ x _, .lam _ _ y _ => distance x y
    | .mdata _ x, y | y, .mdata _ x => distance x y
    | _, _ => a.approxDepth.toNat + b.approxDepth.toNat + 1

/-- The best way to pair at most `n` draws: the positions in `fronts`, and how much the rests differ.
Equal rests come first, then more paired draws, then the smaller distance of the rests. -/
partial def pairing (n : Nat) (l r : Expr) : MetaM (List (Nat × Nat) × Nat) := do
  let alike ← withReducibleAndInstances (isDefEq l r)
  if n = 0 || alike then return ([], if alike then 0 else distance l r + 1)
  let rs := (← fronts r).zipIdx
  for (d, i) in (← fronts l).zipIdx do
    let mut best : Option (List (Nat × Nat) × Nat) := none
    for (d', j) in rs do
      unless ← withReducibleAndInstances (isDefEq d.law d'.law) do continue
      let (p, k) ← withLocalDeclD `a (← d.type) fun a => pairing (n - 1) (d.rest.beta #[a]) (d'.rest.beta #[a])
      if best.all fun (p', k') => k = 0 || k < k' && p'.length ≤ p.length + 1 || p'.length < p.length + 1 then
        best := some ((i, j) :: p, k)
      if k = 0 then break
    if let some b := best then return b
  return ([], distance l r + 1)

/-- `bind` followed by `pure` is written as `map`. -/
def tidy (e : Expr) : MetaM Expr := Meta.transform e.headBeta (post := fun e => do
  let_expr PMF.bind _ _ p f := e | return .done e
  let .lam x α body bi := f | return .done e
  let_expr PMF.pure _ a := body | return .done e
  return .done (← mkAppM ``PMF.map #[.lam x α a bi, p]))

/-- The two experiments that the goal compares, and the goal as a function of them. -/
def sides (goal : Expr) : MetaM (Expr × Expr × (Expr → Expr → Expr) × Name) := do
  let goal := (← instantiateMVars goal).cleanupAnnotations
  match_expr goal with
  | Eq _ l r => return (l, r, mkApp2 goal.appFn!.appFn!, `PMF.bind_congr_support)
  | LE.le _ _ t ε =>
    unless t.isAppOf `PMF.totalVariation do throwError "same_draws: the goal is no equation and no bound for a distance"
    return (t.appFn!.appArg!, t.appArg!, fun l r => mkApp2 goal.appFn!.appFn! (mkApp2 t.appFn!.appFn! l r) ε,
      `PMF.tv_bind_le_of_forall)
  | _ => throwError "same_draws: the goal is no equation and no bound for a distance"

/-- The two terms are seen to be equal by definition, within a tenth of the usual effort. -/
def quicklyEqual (l r : Expr) : MetaM Bool :=
  tryCatchRuntimeEx (withCurrHeartbeats <| withTheReader Core.Context ({ · with maxHeartbeats := 20000000 }) <|
    isDefEq l r) fun _ => pure false

/-- From `f μ = f ν`, for a function `f` of a law such as a probability or a mean, to `μ = ν`. -/
partial def toLaws (g : MVarId) : MetaM MVarId := g.withContext do
  let some (type, l, r) := (← instantiateMVars (← g.getType)).cleanupAnnotations.eq? | return g
  if (← whnfR type).isAppOf ``PMF then return g
  unless l.isApp && l.getAppFn == r.getAppFn && l.getAppNumArgs == r.getAppNumArgs do
    throwError "same_draws: the two sides are not values of one function of a law"
  let differ ← (List.range l.getAppNumArgs).filterM fun i =>
    return !(← withReducibleAndInstances (isDefEq (l.getArg! i) (r.getArg! i)))
  let [i] := differ | throwError "same_draws: the two sides are not values of one function of a law"
  let f ← withLocalDeclD `μ (← inferType (l.getArg! i)) fun μ =>
    mkLambdaFVars #[μ] (mkAppN l.getAppFn (l.getAppArgs.set! i μ))
  let rest ← mkFreshExprSyntheticOpaqueMVar (← mkEq (l.getArg! i) (r.getArg! i)) (← g.getTag)
  g.assign (← mkExpectedTypeHint (← mkCongrArg f rest) (← g.getType))
  toLaws rest.mvarId!

/-- The most draws that are paired if none are named. -/
def mostDraws : Nat := 64

/-- The paired draws are made. -/
partial def make (g : MVarId) (names : List Name) : List (Nat × Nat) → MetaM MVarId
  | [] => return g
  | (i, j) :: pairs => g.withContext do
    let (l, r, goal, rule) ← sides (← g.getType)
    let (some d, some d') := ((← fronts l)[i]?, (← fronts r)[j]?) | throwError "same_draws: no such draw"
    let side (rest : Expr) := mkAppM ``PMF.bind #[d.law, rest]
    let type ← inferType l
    let motive ← withLocalDeclD `l type fun a => withLocalDeclD `r type fun b =>
      mkLambdaFVars #[a, b] (goal a b)
    let g ← g.replaceTargetEq (goal (← side d.rest) (← side d'.rest))
      (← mkCongr (← mkCongrArg motive d.proof) d'.proof)
    let [g] ← g.apply (← mkConstWithFreshMVarLevels rule) | throwError "same_draws: the rule does not apply"
    let (x, h) ← match names with
      | .str _ x :: _ => pure (Name.mkSimple x, Name.mkSimple ("h" ++ x))
      | _ => pure (← mkFreshUserName `a, ← mkFreshUserName `h)
    let (a, g) ← g.intro x
    let (_, g) ← g.intro h
    make (← g.withContext do g.replaceTargetDefEq (goal (d.rest.beta #[.fvar a]) (d'.rest.beta #[.fvar a])))
      names.tail pairs

/-- `same_draws [h, …] with x y …` works on a goal `μ = ν`, `f μ = f ν` or `μ.totalVariation ν ≤ ε`. Both experiments
are brought into normal form by `simp only [pmf, h, …]`. Then the draws that occur on both sides are made first, in
the order of the left side; independent draws are reordered. They are named `x y …`, with `hx : x ∈ support`, and no
more draws are made than are named.
Among draws with equal laws those are paired that make the rests most alike. What remains is the goal for the
rests, unless they are equal by definition; for `pure a = pure b` it is `a = b`, at the
names that are left if these are functions. -/
syntax (name := sameDraws) "same_draws" (" [" Lean.Parser.Tactic.simpLemma,* "]")?
  (" with" (ppSpace colGt Lean.binderIdent)+)? : tactic

elab_rules : tactic
  | `(tactic| same_draws $[[$hs,*]]? $[with $xs*]?) => do
    let hs := (hs.map (·.getElems)).getD #[]
    evalTactic (← `(tactic| try simp only [pmf, $hs,*]))
    if (← getUnsolvedGoals).isEmpty then return
    withMainContext do
    let g ← getMainGoal
    if let some (_, l, r) := (← instantiateMVars (← g.getType)).cleanupAnnotations.eq? then
      let paired ← observing? (withoutModifyingState (toLaws g))
      if xs.isNone && paired.isNone && (← quicklyEqual l r) then g.assign (← mkEqRefl l); return ← replaceMainGoal []
    let g ← toLaws g
    let (l, r, _) ← sides (← g.getType)
    let names := (xs.getD #[]).toList.map fun x => if x.raw[0].isIdent then x.raw[0].getId else .anonymous
    let (pairs, _) ← pairing (if xs.isSome then names.length else mostDraws) l r
    let g ← make g names pairs
    g.withContext do
    let (l, r, goal, rule) ← sides (← g.getType)
    let g ← g.replaceTargetDefEq (goal (← tidy l) (← tidy r))
    if rule != `PMF.bind_congr_support then return ← replaceMainGoal [g]
    if ← quicklyEqual l r then g.assign (← mkEqRefl l); return ← replaceMainGoal []
    if l.isAppOfArity ``PMF.pure 2 && r.isAppOfArity ``PMF.pure 2 then
      let rest ← mkFreshExprSyntheticOpaqueMVar (← mkEq l.appArg! r.appArg!) (← g.getTag)
      g.assign (← mkCongrArg l.appFn! rest)
      replaceMainGoal [rest.mvarId!]
      for x in (xs.getD #[]).toList.drop pairs.length do
        let x : Term := ⟨x.raw[0]⟩
        evalTactic (← `(tactic| funext $x))
      return
    replaceMainGoal [g]

end QL.SameDraws
