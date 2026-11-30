/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Num.Interval.Functions
public import QL.Tactic.Num.Basic
public meta import Mathlib.Tactic.NormNum.Core
public meta import QL.Num.Interval.Attr
public meta import QL.Tactic.Num.Read

/-! # The tactic `interval`

It proves comparisons of real constants, such as `√2 * exp (-π / 2) ≤ 0.3`: both sides are enclosed in balls, which
the kernel evaluates, once for all comparisons of the goal. A variable is first replaced by a constant bound from the
context. -/

public meta section

namespace QL.Interval

open Lean Meta Elab Tactic Qq Mathlib.Meta Terms Numbers Ball

/-- The definition at the head is unfolded. -/
def unfolded (e : Expr) : MetaM Expr := do
  let e' ← whnfCore e
  if e' != e then return e'
  let some e' ← unfoldDefinition? e | throwError "interval: no rule for{indentExpr e}"
  return e'

/-- A proof that the constant `x` lies in a ball, by the `known` enclosures and the rules `@[enclosure]`. -/
partial def enclose (known : List Expr) (x : Q(ℝ)) : MetaM Expr := do
  if let some ⟨_, _, _, h⟩ ← observing? (NormNum.deriveRat x q(inferInstance)) then
    return ← mkAppM ``mem_of_isRat #[h]
  let rules := (enclosureExt.getState (← getEnv)).getD (headName x) #[]
  for rule in known ++ rules.toList.map mkConst do
    let r ← opened rule
    let point := r.concl.appArg!
    if point.getAppFn == x.getAppFn && (← withReducibleAndInstances (isDefEq point x)) then
      return ← r.close fun part => do
        guard (← isDefEq (.mvar part) (← enclose known (← instantiateMVars (← part.getType)).appArg!))
  let mem ← enclose known (← unfolded x)
  mkExpectedTypeHint mem (mkApp (← inferType mem).appFn! x)

/-- A test, and the proof of `goal` from the proof that the test succeeds. -/
partial def test (known : List Expr) (goal : Expr) : MetaM (Expr × (Expr → MetaM Expr)) := do
  let apart (x y : Expr) : MetaM (Expr × (Expr → MetaM Expr)) := do
    let lt ← mkAppM ``lt_of_lt #[← enclose known x, ← enclose known y]
    return ((← inferType lt).bindingDomain!.appFn!.appArg!, fun h => pure (mkApp lt h))
  match comparison? goal with
  | some { rel := .lt, carrier := .const ``Real _, lhs, rhs, negated := false } => apart lhs rhs
  | some { rel := .le, carrier := .const ``Real _, lhs, rhs, negated := false } =>
    let (b, proof) ← apart lhs rhs
    return (b, fun h => do mkAppM ``le_of_lt #[← proof h])
  | some _ => return (← mkDecide goal, fun h => mkAppM ``of_decide_eq_true #[h])
  | none =>
    unless isStructure (← getEnv) (headName goal) do
      let (b, proof) ← test known (← unfolded goal)
      return (b, fun h => do mkExpectedTypeHint (← proof h) goal)
    let ctor ← ctorOf goal
    let fields ← forallTelescope (← inferType ctor) fun xs _ => xs.mapM inferType
    let empty : Expr × (Expr → MetaM (List Expr)) := (mkConst ``Bool.true, fun _ => pure [])
    let (b, proofs) ← fields.foldrM (init := empty) fun field (b', proofs) => do
      let (b, proof) ← test known field
      return (mkApp2 (mkConst ``and) b b', fun h => do
        let both ← mkAppM ``Iff.mp #[← mkAppOptM ``Bool.and_eq_true_iff #[b, b'], h]
        return (← proof (← mkAppM ``And.left #[both])) :: (← proofs (← mkAppM ``And.right #[both])))
    return (b, fun h => return mkAppN ctor (← proofs h).toArray)

/-- A proof of `goal` by one evaluation. -/
def prove (known : List Expr) (goal : Expr) : TermElabM Expr := do
  let (b, proof) ← test known goal
  proof (← proveBy (← mkEq (← instantiateMVars b) (mkConst ``Bool.true)) (← `(tactic| decide +kernel)))

/-- Where the goal is monotone in a term that one of the `bounds` compares with a constant, the constant takes its
place; then the goal is evaluated. -/
partial def close (known bounds : List Expr) : TacticM Unit := withMainContext do
  let goal := (← instantiateMVars (← getMainTarget)).cleanupAnnotations
  let evaluate : TacticM Unit := do closeMainGoal `interval (← prove known goal)
  let split : TacticM Unit := do
    for part in ← (← getMainGoal).apply (mkConst ``And.intro) do
      setGoals [part]
      close known bounds
  let replace (bound : Expr) : TacticM Unit := do
    let #[a, b] := sides (← instantiateMVars (← inferType bound)) | failure
    guard (a.hasFVar != b.hasFVar && (if a.hasFVar then a else b).occurs goal)
    let h ← Term.exprToSyntax (← mkExpectedTypeHint bound (← whnfR (← inferType bound)))
    evalTactic (← if a.hasFVar then `(tactic| grw [$h:term]) else `(tactic| grw [← $h:term]))
    let main :: sides ← getUnsolvedGoals | return
    for side in sides do
      setGoals [side]
      evalTactic (← `(tactic| num)) <|> close known bounds
    setGoals [main]
    close known (bounds.erase bound)
  if !goal.hasFVar then evaluate
  else (if (carrier? goal).isNone then split else bounds.firstM replace) <|> evaluate

/-- `interval` proves `<` and `≤` between real constants built from numerals, `π`, field operations, powers, `√`,
`|·|`, `max`, `exp`, `log`, `logb` and definitions, if the two sides differ; also decidable comparisons, membership in
an interval, and conjunctions and structures of such. Among the hypotheses and the facts in `interval [h₁, h₂]`, a bound
such as `3 ≤ x` is used where the goal is monotone in `x`; an enclosure `x ∈ a`, or a rule `x ∈ a → f x ∈ g a` (written
with `@`), gives the ball of a term. -/
syntax "interval" (" [" term,* "]")? : tactic

elab_rules : tactic
  | `(tactic| interval $[[$hs,*]]?) => focus do
    noteAll hs
    if (← instantiateMVars (← getMainTarget)).hasFVar then
      evalTactic (← `(tactic| try simp only [neg_mul, neg_div, inv_pow, one_div]))
    withMainContext do
      let known ← (← getLocalHyps).filterM fun h => do
        let t := (← instantiateMVars (← inferType h)).getForallBody
        return t.isAppOfArity ``Membership.mem 5 && (t.getArg! 1).isConstOf ``Ball
      let bounds ← (← comparisons).mapM fun p => do
        if (← proved? p).any (·.carrier.isConstOf ``Nat) then sharpen p else pure p
      close known.toList bounds.toList.reverse

end QL.Interval
