/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public meta import QLMeta.Rule
public meta import QLMeta.Run
public meta import QL.Tactic.Meta.Arguments
public meta import Mathlib.Data.Ineq
public meta import Qq
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Order.Interval.Finset.Defs
public import QL.Tactic.Small
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import QLMeta.Terms

/-! # How the tactics on numbers read terms and hypotheses: casts, constants, comparisons -/

public meta section

namespace QL.Numbers

open Lean Meta Qq Mathlib Terms


/-! ## Terms -/

/-- Whether `e` is the cast of a number from `ℕ`, `ℤ`, `ℚ` or `ℝ≥0`. -/
def isCast (e : Expr) : Bool :=
  [``Nat.cast, ``Int.cast, ``Rat.cast].any (e.isAppOfArity · 3) || e.isAppOfArity ``NNReal.toReal 1

/-- The term below the casts at the head. -/
partial def uncast (e : Expr) : Expr :=
  let e := e.cleanupAnnotations
  if isCast e then uncast e.appArg! else e

/-- The summands of a linear expression. -/
partial def summands (e : Expr) : Array Expr :=
  match view e with
  | some (.add, _, args) | some (.sub, _, args) | some (.neg, _, args) => args.flatMap summands
  | _ => #[e]

/-! ## Constants -/

/-- The value of a numeral, of a decimal number or of the cast of a literal. -/
def numeral? (e : Expr) : Option Rat :=
  match e.getAppFnArgs with
  | (``OfScientific.ofScientific, #[_, _, m, s, d]) => do
    let (m, d) := (← m.numeral?, ← d.numeral?)
    return if s.isConstOf ``true then m / (10 ^ d : Nat) else (m * 10 ^ d : Nat)
  | (``Nat.cast, #[_, _, n]) => n.numeral?
  | _ => e.nat?

/-- The value of a constant in `α`; `more` knows the functions beyond the operations of a field. -/
partial def evaluate {α : Type} [Add α] [Sub α] [Mul α] [Div α] [Neg α] (ofRat : Rat → α)
    (more : (Expr → Option α) → Expr → Option α) (e : Expr) : Option α :=
  let go := evaluate ofRat more
  (numeral? e).map ofRat <|> match view e with
    | some (.neg, _, #[a]) => return -(← go a)
    | some (.inv, _, #[a]) => return ofRat 1 / (← go a)
    | some (.add, _, #[a, b]) => return (← go a) + (← go b)
    | some (.sub, _, #[a, b]) => return (← go a) - (← go b)
    | some (.mul, _, #[a, b]) => return (← go a) * (← go b)
    | some (.div, _, #[a, b]) => return (← go a) / (← go b)
    | _ => more go e

/-- The value of a rational constant; exponents are at most 64. -/
def value? : Expr → Option Rat := evaluate id fun go e =>
  match view e with
  | some (.npow, #[k], #[a]) => return (← go a) ^ (← k.nat?.filter (· ≤ 64))
  | _ => if isCast e then go e.appArg! else none

/-- The real numeral `n`. -/
def real (n : Nat) : MetaM Expr := mkNumeral (mkConst ``Real) n

/-- The real number `c`, written with casts of literals: they need no search for instances, and `ring` reads them as
they stand. -/
def rat (c : Rat) : Expr :=
  let n : Q(ℕ) := mkRawNatLit c.num.natAbs
  let d : Q(ℕ) := mkRawNatLit c.den
  let x : Q(ℝ) := if c.den == 1 then q($n) else q($n / $d)
  if c < 0 then q(-$x) else x

/-! ## Comparisons -/

/-- `lhs = rhs`, `lhs ≤ rhs` or `lhs < rhs` in the type `carrier`, or its negation. -/
structure Comparison where
  rel : Ineq
  carrier : Expr
  lhs : Expr
  rhs : Expr
  negated := false

/-- Reads a comparison; `≥` and `>` are turned round. -/
partial def comparison? (t : Expr) : Option Comparison :=
  match t.cleanupAnnotations.getAppFnArgs with
  | (``Eq, #[α, a, b]) => some ⟨.eq, α, a, b, false⟩
  | (``Ne, #[α, a, b]) => some ⟨.eq, α, a, b, true⟩
  | (``LE.le, #[α, _, a, b]) | (``GE.ge, #[α, _, b, a]) => some ⟨.le, α, a, b, false⟩
  | (``LT.lt, #[α, _, a, b]) | (``GT.gt, #[α, _, b, a]) => some ⟨.lt, α, a, b, false⟩
  | (``Not, #[p]) => ((comparison? p).filter (!·.negated)).map ({ · with negated := true })
  | _ => none

/-- Whether the comparison is `lhs ≠ rhs`. -/
def Comparison.isNe (c : Comparison) : Bool := c.rel == .eq && c.negated

/-- The comparison that `p` proves. -/
def proved? (p : Expr) : MetaM (Option Comparison) := return comparison? (← instantiateMVars (← inferType p))

/-- The type that a comparison is about. -/
def carrier? (t : Expr) : Option Expr := (comparison? t).map (·.carrier)

/-- The two sides of a comparison. -/
def sides (t : Expr) : Array Expr := (comparison? t).elim #[] fun c => #[c.lhs, c.rhs]

/-- The place of a type in the tower `ℕ, ℤ, ℚ, ℝ`. -/
def level (α : Expr) : Option Nat :=
  [``Nat, ``Int, ``Rat, ``Real].findIdx? α.isConstOf

/-- Membership in an interval, as a comparison or a conjunction of two. -/
def unfoldInterval? (p : Expr) : MetaM (Option Expr) :=
  [``Finset.mem_range, ``Finset.mem_Icc, ``Finset.mem_Ico, ``Finset.mem_Ioc, ``Finset.mem_Ioo, ``Set.mem_Icc,
    ``Set.mem_Ico, ``Set.mem_Ioc, ``Set.mem_Ioo, ``Set.mem_Ici, ``Set.mem_Ioi, ``Set.mem_Iic,
    ``Set.mem_Iio].findSomeM? fun n => observing? do
    let iff ← openedConst n
    guard (← withReducibleAndInstances (isDefEq iff.concl.appFn!.appArg! (← inferType p)))
    instantiateMVars (← mkAppM ``Iff.mp #[iff.proof, p])

/-- The comparisons in a fact: parts of `∧`, intervals, `2 ≤ p` for primes, both bounds in `|x| ≤ c`. -/
partial def conjuncts (p : Expr) : MetaM (Array Expr) := do
  let t := (← instantiateMVars (← inferType p)).cleanupAnnotations
  if t.isAppOfArity ``And 2 then
    return (← conjuncts (← mkAppM ``And.left #[p])) ++ (← conjuncts (← mkAppM ``And.right #[p]))
  if t.isAppOfArity ``Nat.Prime 1 then return #[← mkAppM ``Nat.Prime.two_le #[p]]
  if t.isAppOfArity ``Membership.mem 5 then return ← ((← unfoldInterval? p).map conjuncts).getD (pure #[])
  unless (sides t)[0]?.any (·.isAppOf ``abs) do return #[p]
  let sides ← #[``le_of_abs_le, ``neg_le_of_abs_le, ``lt_of_abs_lt, ``neg_lt_of_abs_lt].filterMapM fun n =>
    observing? (withReducible (mkAppM n #[p]))
  return sides.push p

/-- The comparisons in the context: in hypotheses, `NeZero`, `Fact`, and bounds of indices. -/
def comparisons : MetaM (Array Expr) := do
  let mut out := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let t := (← instantiateMVars d.type).cleanupAnnotations
    if t.isAppOfArity ``Fin 1 then out := out.push (← mkAppM ``Fin.isLt #[d.toExpr])
    else if t.isAppOfArity ``NeZero 3 then out := out.push (← mkAppOptM ``NeZero.out #[none, none, none, d.toExpr])
    else if t.isAppOfArity ``Fact 1 then out := out ++ (← conjuncts (← mkAppOptM ``Fact.out #[none, d.toExpr]))
    else if ← isProp t then out := out ++ (← conjuncts d.toExpr)
  out.filterM fun p => return (← proved? p).isSome

/-- The statements of the comparisons in the context. -/
def comparisonTypes : MetaM (Array Expr) := do (← comparisons).mapM fun p => do instantiateMVars (← inferType p)

/-- The context without the comparisons that speak of other variables than `e` only; `positivity` would read them in
vain at every part of `e`. -/
def contextOf (e : Expr) : MetaM LocalContext := do
  let context ← getLCtx
  let own := (collectFVars {} (← zetaDeltaFVars e (context.getFVarIds.filter (context.get! · |>.isLet)))).fvarSet
  context.foldlM (init := context) fun fewer d => do
    let t ← instantiateMVars d.type
    let idle := (comparison? t).isSome && t.hasFVar && !t.hasAnyFVar fun x => own.contains x || (context.get! x).isLet
    return if idle then fewer.setKind d.fvarId .implDetail else fewer

/-- The negation of an inequality is turned round. -/
def positive (p : Expr) : MetaM Expr := do
  match ← proved? p with
  | some { rel := .le, negated := true, .. } => mkAppM ``lt_of_not_ge #[p]
  | some { rel := .lt, negated := true, .. } => mkAppM ``le_of_not_gt #[p]
  | _ => pure p

/-- On `ℕ` and `ℤ`, negations of inequalities are turned round and `a < b` is `a + 1 ≤ b`; on `ℕ`, `a ≠ 0` is
`1 ≤ a`. -/
def sharpen (p : Expr) : MetaM Expr := (· <|> pure p) do
  let p ← positive p
  let some c ← proved? p | failure
  match c.carrier.constName, c.rel with
  | ``Nat, .lt => mkAppM ``Nat.succ_le_of_lt #[p]
  | ``Int, .lt => mkAppM ``Int.add_one_le_of_lt #[p]
  | ``Nat, .le | ``Int, .le => pure p
  | ``Nat, .eq =>
    guard (c.negated && c.rhs.nat? == some 0)
    mkAppM ``Iff.mpr #[mkApp (mkConst ``Nat.one_le_iff_ne_zero) c.lhs, p]
  | _, _ => failure

end QL.Numbers
