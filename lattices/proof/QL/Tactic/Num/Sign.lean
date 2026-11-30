/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public meta import Mathlib.Tactic.Positivity.Core
public import Mathlib.Tactic.Positivity.Core
public meta import QLMeta.Registry
public import QL.Tactic.Num.Read
public import QL.Tactic.Num.Real
public meta import QL.Tactic.Num.Read
public import QLMeta.Rule

/-! # The tactic `positivity` knows our notions

`@[sign]` marks a lemma `c < t`, `c ≤ t` or `t ≠ 0` with a numeral `c`, or a structure with such fields.
`positivity` uses it at the term `t`; it takes the hypotheses of the lemma from the context, or proves them if they
are signs of smaller terms. A natural number `n` with `NeZero n` is positive.
`@[positivity f _, g _ _] meta def evalFG := QL.unfoldPositivity` makes `positivity` unfold `f` and `g`. -/

public meta section

open Lean Meta Qq Mathlib.Meta.Positivity

/-- The same sign of another term, with the proof `f p` for `p`. -/
def Mathlib.Meta.Positivity.Strictness.transport {u : Level} {α : Q(Type u)} {zα : Q(Zero $α)} {e e' : Q($α)}
    {pα : Q(PartialOrder $α)} (f : Expr → Expr) : Strictness zα e pα → Strictness zα e' pα
  | .positive p => .positive (f p)
  | .nonnegative p => .nonnegative (f p)
  | .nonzero p => .nonzero (f p)
  | .none => .none

namespace QL.Signs

open Terms Numbers

/-- The marked lemmas, by the function that they are about or by the hypothesis on their variable. -/
initialize signExt : SimpleScopedEnvExtension (Name × Name) (NameMap (Array Name)) ← registerFacts

/-- The term whose sign a statement gives. -/
def subject? (t : Expr) : Option Expr := do
  let c ← comparison? t
  let (bound, e) := if c.isNe then (c.rhs, c.lhs) else (c.lhs, c.rhs)
  guard ((c.rel == .eq) == c.negated && bound.isAppOf ``OfNat.ofNat)
  return e

/-- The function that a term applies, below the casts; for a bundled map it is the map. -/
partial def head (e : Expr) : Expr :=
  let e := uncast e
  if e.isAppOf ``DFunLike.coe && 4 < e.getAppNumArgs then head (e.getArg! 4) else e.getAppFn

/-- Whether `f` is an operation such as `+` or `*`, which `positivity` takes apart by itself. -/
def isOperation (f : Expr) : MetaM Bool := return (← f.constName?.bindM getProjectionFnInfo?).any (·.fromClass)

/-- The key of the lemmas on a variable that a hypothesis of type `t` speaks of. -/
def hypothesisKey? (t : Expr) : Option Name := t.getAppFn.constName?.map (`hypothesis ++ ·)

/-- The key under which the lemma `fact` is found. -/
def key? (fact : Name) : MetaM (Option Name) := do
  forallTelescope (← getConstInfo fact).type fun xs body => do
    let some f := (subject? body).map head | return none
    if f.isConst then return if ← isOperation f then none else f.constName?
    xs.findSomeM? fun x => do
      let t ← inferType x
      return if f.occurs t && (← isProp t) then hypothesisKey? t else none

initialize registerBuiltinAttribute {
  name := `sign
  descr := "a sign that positivity knows"
  applicationTime := .afterCompilation
  add := fun decl _ kind => MetaM.run' do
    let env ← getEnv
    let facts := if isStructure env decl then (getStructureFields env decl).map (decl ++ ·) else #[decl]
    let entries ← facts.filterMapM fun fact => return (← key? fact).map (·, fact)
    if entries.isEmpty then throwError "sign: {decl} does not give the sign of a term"
    for entry in entries do
      signExt.add entry kind
      recordIndirectModUse "sign" entry.2 }

/-- The lemma `fact` at the term `e`, with its hypotheses proved. -/
def factAt (fact : Name) (e : Expr) : MetaM Expr := withNewMCtxDepth do
  instantiateAt fact subject? e fun premise => do
    withReducibleAndInstances premise.assumption <|> do
      let t ← instantiateMVars (← premise.getType)
      guard ((subject? t).any fun x => !x.hasExprMVar && x.sizeWithoutSharing < e.sizeWithoutSharing)
      premise.assign (← solve t)

/-- The lemmas that may give the sign of `e`. -/
def candidates (e : Expr) : MetaM (Array Name) := do
  let head := head e
  if ← isOperation head then return #[]
  let facts := signExt.getState (← getEnv)
  let keys ← (← getLCtx).foldlM (init := #[head.constName?]) fun keys d =>
    return keys.push (hypothesisKey? (← instantiateMVars d.type).cleanupAnnotations)
  let found := keys.flatMap fun key => (key.bind facts.find?).getD #[]
  return if (← inferType e).isConstOf ``Nat then found.push ``NeZero.ne else found

/-- `positivity` uses the marked lemmas. -/
@[positivity _] def evalSign : PositivityExt where eval {_ _} zα pα? e :=
  match pα? with
  | none => pure .none
  | some pα => do
    (← candidates e).foldlM (init := .none) fun result fact => orElse result do
      let some p ← observing? (factAt fact e) | pure .none
      for used in [fact, ``signExt] do recordExtraModUseFromDecl used (isMeta := false)
      withLocalDeclD `h (← inferType p) fun h => do
        return (← compareHyp zα pα e (← h.fvarId!.getDecl)).transport (·.replaceFVar h p)

end QL.Signs

/-- Unfold the head of the term and go on. -/
def QL.unfoldPositivity : PositivityExt where eval {_ _} zα pα? e :=
  match pα? with
  | none => pure .none
  | some pα => do
    let some e' ← unfoldDefinition? e (ignoreTransparency := true) | throwError "not a definition"
    return (← core zα (some pα) e').transport id
