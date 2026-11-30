/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Analysis.Asymp.Tactic.Search
public meta import QL.Analysis.Asymp.Tactic.Search
public meta import QL.Tactic.Num.Cast

/-! # The tactic `asymp`: goals and hypotheses -/

public meta section

namespace QL.Asymp

open Lean Meta Elab Tactic Qq Filter Terms

/-- The filter of a basic goal. -/
def filter? (t : Expr) : Option Expr :=
  match t.getAppFnArgs with
  | (``Filter.Eventually, #[_, _, l]) | (``ExpCap, #[_, l, _, _]) | (``ExpDecay, #[_, l, _, _])
  | (``Asymptotics.IsTheta, #[_, _, _, _, _, l, _, _]) => some l
  | _ => (limit? t).map (·.2.1)

/-- Proves a basic goal. -/
partial def basic (t : Expr) : M Expr := do
  let fn (f : Expr) : M Q(ℝ) := body f
  let strict (g : Expr) : M (Expr × Expr × Expr) := do
    let h ← lead (← fn g) true
    return (h, ← scale h, ← isNe (← coeff h))
  let equal (h : Expr) (c : Q(ℝ)) : M Expr := do
    let c' ← coeff h
    app ``Lead.cast [h, ← withLCtx (← read).base.1 (← read).base.2 (proveBy q($c' = $c) (← `(tactic| asymp_const)))]
  match t.getAppFnArgs with
  | (``Filter.Eventually, #[_, p, _]) => ev (← body p)
  | (``Tendsto, #[_, α, f, _, F]) =>
    if !α.isConstOf ``Real then along (← body f) F
    else if F.isAppOf ``atTop then top (← fn f)
    else if F.isAppOf ``atBot then decide .bot (← fn f) []
    else app ``Lead.tendsto [← equal (← leadAt (← fn f) q(0)) F.appArg!]
  | (``Asymptotics.IsTheta, #[_, _, _, _, _, l, f, g]) =>
    let side (f g : Expr) : M Expr := do basic (← mkAppM ``Asymptotics.IsBigO #[l, f, g])
    mkAppM ``And.intro #[← side f g, ← side g f]
  | (``Asymptotics.IsBigO, #[_, _, _, _, _, _, f, g]) =>
    let (hg, m, ne) ← strict g
    let hf ← up (← fn f)
    app ``Up.isBigO [← app ``Up.mono [hf, ← within (← scale hf) m], hg, ne]
  | (``Asymptotics.IsLittleO, #[_, _, _, _, _, _, f, g]) =>
    let (hg, m, ne) ← strict g
    app ``Lead.isLittleO [← equal (← leadAt (← fn f) m) q(0), hg, ne]
  | (``Asymptotics.IsEquivalent, #[_, _, _, _, f, g]) =>
    let (hg, m, ne) ← strict g
    app ``Lead.isEquivalent [← equal (← leadAt (← fn f) m) (← coeff hg), hg, ne]
  | (``ExpCap, #[_, _, f, E]) =>
    let (hf, hE) := (← up (← fn f), ← low (← fn E))
    app ``Up.expCap [hf, ← decide (.cap (← scale hE)) (← scale hf) [], hE, ← top (← fn E)]
  | (``ExpDecay, #[_, _, f, E]) =>
    let (hf, hE) := (← up (← fn f), ← up (← fn E))
    app ``Up.expDecay [hf, ← decide (.low (← scale hE)) (← scale hf) [], hE, ← top (← fn E)]
  | _ => failure

/-- Whether a hypothesis speaks of limits or of large arguments. -/
def mentionsFilter (t : Expr) : Bool := (t.find? (·.isConstOf ``Filter.atTop)).isSome ||
  (t.find? fun e => [``Filter.Eventually, ``Tendsto].any e.isConstOf).isSome

/-- The labeled lemmas whose conclusion (or last premise) has the head of `t`. -/
def matching (label : Name) (t : Expr) (part : Opened → MetaM Expr) : MetaM (Array Name) := do
  (← labelled label).filterM fun n => withoutModifyingMCtx do
    return headName (← whnfR (← part (← openedConst n))) == headName t

/-- The rules `asymp_elim` for the hypothesis `t`. -/
def elims (t : Expr) : MetaM (Array Name) :=
  if t.getAppFn.isConst then matching `asymp_elim t (inferType ·.args.back!) else pure #[]

/-- Brings a fact into the context in normal form, with `∧`, `∃` and notions of growth opened; `side` proves the other
premises of a rule `asymp_elim`. -/
partial def adopt (norm : Simp.Context) (wide : Bool) (side : MVarId → TermElabM Unit) (g : MVarId) (pf : Expr) :
    TermElabM (MVarId × Array Fact) :=
  g.withContext do
  let pf ← normalized norm pf
  let t ← whnfR (← instantiateMVars (← inferType pf))
  let all (g : MVarId) (pfs : Array Expr) : TermElabM (MVarId × Array Fact) :=
    pfs.foldlM (init := (g, #[])) fun (g, facts) p => do
      let (g, new) ← adopt norm wide side g p; return (g, facts ++ new)
  if t.isAppOf ``And then return ← all g #[← mkAppM ``And.left #[pf], ← mkAppM ``And.right #[pf]]
  if t.isAppOf ``Exists then
    let (h, g) ← g.note `adopted pf
    let #[s] ← g.cases h | failure
    return ← adopt norm wide side s.mvarId s.fields[1]!
  let rules ← elims t
  if rules.isEmpty then
    let (h, g) ← g.note `adopted pf
    return (g, #[← g.withContext (mkFact (.fvar h) wide false)])
  all g (← rules.filterMapM fun n => observing? do
    instantiate (← mkConstWithFreshMVarLevels n) (fun r => do guard (← isDefEq r.args.back! pf)) side)

/-- The simp set of the given name. -/
def simpSet (name : Name) : MetaM SimpTheorems := do (← (← getSimpExtension? name).getDM failure).getTheorems

/-- Proves the goal from the facts, after the hypotheses that come after the first `seen` have been added to them;
`none` adds no hypothesis. -/
partial def solve (norm : Simp.Context) (facts : Array Fact) (seen : Option Nat) (g : MVarId) : TermElabM Unit := do
  let mut (g, facts) := (g, facts)
  let decls ← g.withContext do return (← getLCtx).decls.toArray.filterMap id
  for d in decls do
    if seen.all (d.index < ·) || d.isImplementationDetail || d.userName == `adopted then continue
    let t ← instantiateMVars d.type
    let wanted ← g.withContext do
      unless ← isProp t do return false
      let t ← whnfR t
      if (Numbers.carrier? t).any (Numbers.level · |>.any (· < 3)) then return true
      if mentionsFilter t || (t.isForall && (Numbers.carrier? t.getForallBody).isSome) then return true
      return !(← elims (← simp t norm).1.expr).isEmpty
    if wanted then
      if let some (g', new) ← observing? (adopt norm false (solve norm facts none) g d.toExpr) then
        (g, facts) := (g', facts ++ new)
  g.withContext do
  let seen := some (← getLCtx).numIndices
  let t ← whnfR (← instantiateMVars (← g.getType))
  if t.isForall then return ← solve norm facts seen (← g.intro1P).2
  if t.isAppOf ``And then return ← (← g.constructor).forM (solve norm facts seen)
  let nested := t.isAppOf ``Filter.Eventually && (t.getArg! 1).bindingBody!.isAppOf ``Filter.Eventually
  if let (some l, false) := (filter? t, nested) then
    let r := (← simp t norm).1
    let t ← whnfR r.expr
    if t.isTrue then return ← g.assign (← mkOfEqTrue (← r.getProof))
    let base := (← getLCtx, ← getLocalInstances)
    let arith ← Simp.mkContext {} #[← simpSet `asymp_arith] (← getSimpCongrTheorems)
    let ι := (← whnfR (← inferType l)).appArg!
    for expand in [false, true] do
      let (signs, fuel) := (← IO.mkRef {}, ← IO.mkRef maxSteps)
      let pf ← observing? <| withLocalDeclD `x ι fun x => do
        let finer ← facts.filterMapM fun f => observing? do
          let_expr LE.le _ _ l₁ l₀ := ← whnfR (← inferType f.proof) | failure
          guard (← withReducible (isDefEq l l₁))
          return (x, l₀, ← mkAppM ``tendsto_of_le #[f.proof])
        let maps := finer.push (x, l, ← mkAppM ``tendsto_of_le #[← mkAppM ``le_refl #[l]])
        instantiateMVars
          (← (basic t { l, x, base, maps, hyps := #[], facts, norm, arith, signs, fuel, expand }).run' {})
      if let some pf := pf then return ← g.assign (← mkEqMPR (← r.getProof) (← mkExpectedTypeHint pf r.expr))
  for rule in ← matching `asymp_goal t (pure ·.concl) do
    let done ← observing? do
      let goals ← g.apply (← mkConstWithFreshMVarLevels rule) { newGoals := .nonDependentOnly }
      goals.forM fun g => do
        solve norm facts seen (← g.withContext do g.change (← Core.betaReduce (← instantiateMVars (← g.getType))))
    if done.isSome then return
  try g.assign (← proveBy (← g.getType) (← `(tactic| first | asymp_point | num)))
  catch _ => throwError "asymp: could not prove{indentExpr t}"

/-- `asymp [h₁, f, ..]` proves `∀ᶠ x in l, f x ≤ g x` (also `<`, `∧`, under `∀`), `Tendsto`, `=O`, `=o`, `=Θ`, `~` and
the notions of growth by comparing leading terms. It uses the hypotheses and the facts `hᵢ` on unknown functions, and
unfolds the definitions `f`. -/
syntax "asymp" (" [" term,* "]")? : tactic

elab_rules : tactic | `(tactic| asymp $[[$hs,*]]?) => withMainContext do
  let hs := (hs.map (·.getElems)).getD #[]
  let mut set ← Numbers.addCastRules (← simpSet `asymp_norm)
  let mut stated := #[]
  let mut lemmas := (← labelled `asymp_fact).map (·, true)
  for h in hs do
    match ← readArgument h with
    | .fact e =>
      if e.isConst then lemmas := lemmas.push (e.constName!, false)
      else stated := stated.push (← abstractMVars (← instantiateMVars e)).expr
    | .definition e | .statement e =>
      set ← if e.isFVar then pure (set.addLetDeclToUnfold e.fvarId!) else set.addDeclToUnfold (headName e)
  let norm ← Simp.mkContext { failIfUnchanged := false } (#[set] ++ (← Numbers.castSets)) (← getSimpCongrTheorems)
  let mut facts ← lemmas.mapM fun (n, registered) => do
    mkFact (← normalized norm (← mkConstWithFreshMVarLevels n)) true registered
  let mut g ← getMainGoal
  for e in stated do
    let (g', new) ← adopt norm true (solve norm facts (some 0)) g e
    (g, facts) := (g', facts ++ new)
  let r ← simpTarget g norm
  let some g' := r.1 | replaceMainGoal []
  solve norm facts (some 0) g'
  replaceMainGoal []

end QL.Asymp
