/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Poly.Tactic.Reuse.Carry

/-! # The value of a line is kept

`keep h` proves `J Γ .. fun i => (step l (a i)).bind (k i)` from `h : Poly Γ a` and the goal `J Γ .. fun i => k i (a
i)`, in which `h` reads the recorded value instead of computing it again. `enter x hx hP` names the newest object of a
context `Γ.ext α P`. -/

public meta section

namespace QL.PolyTac

open Lean Meta Elab Tactic Terms

/-- Whether `Γ` is a variable without a value. -/
def isVariable (Γ : Expr) : MetaM Bool := pure Γ.isFVar <&&> return (← Γ.fvarId!.getValue?).isNone

/-- The rule `name` of the judgment of the goal. -/
partial def ruleOf (name : Name) (ty : Expr) : MetaM Name := do
  let some head := ty.getAppFn.constName? | throwError "keep: not a judgment{indentExpr ty}"
  if (← getEnv).contains (head ++ name) then return head ++ name
  let some ty ← withReducible (unfoldDefinition? ty) | throwError "keep: there is no rule {head ++ name}"
  ruleOf name ty.headBeta

/-- The rest of the text, on `Γ.ext α P` with the hypothesis that `a` is computed, is brought into its form on `Γ`.
Every hypothesis that says the same of `a`, also under an abbreviation such as `PolyU`, reads the record. -/
def carryOn (rest : MVarId) (name : Name) (stated : Option Expr) : TacticM MVarId := do
  let rest ← if (← instantiateMVars (← rest.getType)).bindingDomain!.isAppOf ``Poly then pure rest else
    pure (← rest.intro1).2
  let (value, g) ← rest.intro name
  g.withContext do
  let recorded ← instantiateMVars (← value.getType)
  let (Δ, Γ) := (recorded.getArg! 0, (recorded.getArg! 0).getArg! 0)
  let onΓ (ty : Expr) : MetaM Expr := return mkAppN ty.getAppFn (#[Γ] ++ (← (ty.getAppArgs.extract 1).mapM (below Γ ·)))
  let fact ← onΓ recorded
  let kept ← (← getLCtx).getFVarIds.filterM fun x => do
    let ty ← instantiateMVars (← x.getType)
    return x != value && (← whnfR ty).isAppOf ``Poly && (← withNewMCtxDepth ((fact :: stated.toList).anyM (same ty ·)))
  let target := (← instantiateMVars (← g.getType)).cleanupAnnotations
  let named ← kept.anyM fun x => return (← x.getUserName) == name
  if (← isVariable Γ) && !target.hasExprMVar then
    if named then return ← generalizeCtx g Γ Δ (← onΓ target) kept (.fvar value) #[] #[]
    withLocalDeclD name (stated.getD fact) fun h => do
      generalizeCtx g Γ Δ (← onΓ target) kept (.fvar value) #[h] #[.fvar value]
  else
    let g ← g.replaceTargetDefEq (← Core.betaReduce target)
    let g ← shiftFacts g Δ kept (.fvar value)
    if named then g.tryClear value else pure g

/-- `keep h`, `keep h := proof`: the value of the next line is computed by the proof, and from then on `h` reads the
record. `keep h := run, sure`: the same for the output of a subroutine, which `sure` determines. On the premise
`Poly (Γ.ext α P) (a ·.1) → J (Γ.ext α P) ..` of a rule, `keep h` names the value and restores the form on `Γ`. -/
syntax (name := keepTac) "keep " ident (" : " term)? (" := " term (", " term)?)? : tactic

elab_rules : tactic
  | `(tactic| keep $h $[: $ty]? $[:= $proof $[, $sure]?]?) => withMainContext do
    let goal := (← instantiateMVars (← getMainTarget)).cleanupAnnotations
    let others := (← getGoals).tail
    let proof := proof.getD h
    let rest := mkIdent (← mkFreshUserName `rest)
    let mut stated := none
    if goal.isForall then
      return ← replaceMainGoal [← carryOn (← getMainGoal) h.getId (← ty.mapM (elabTerm · none))]
    if let some (some sure) := sure then
      evalTactic (← `(tactic| refine $(mkCIdent (← ruleOf `bind_share goal)) $proof $sure ?$rest))
      stated ← ty.mapM (elabTerm · none)
    else
      let line := mkIdent (← mkFreshUserName `line)
      evalTactic (← `(tactic| refine $(mkCIdent (← ruleOf `step_share goal)) ?$line ?$rest))
      let some first ← (← getGoals).findM? (fun g => return (← g.getTag) == line.getId) | failure
      let expected ← match ty with | some ty => elabTerm ty none | none => first.getType
      let (e, side) ← elabTermWithHoles proof expected `keep
      let given ← instantiateMVars (← inferType e)
      unless ← isDefEq given (← first.getType) do throwError "keep: the line computes{indentExpr (← first.getType)}"
      first.assign e
      setGoals (side ++ (← getUnsolvedGoals))
      stated := some (← if ty.isSome then instantiateMVars expected else Core.betaReduce given)
    let new := (← getUnsolvedGoals).filter (!others.contains ·)
    let (found, side) ← new.partitionM fun g => return (← g.getTag) == rest.getId
    let [g] := found | failure
    let g ← carryOn g h.getId stated
    g.setTag .anonymous
    setGoals (side ++ g :: others)

/-- The names for a layer of a context: `x hx hP` for `ext α P`, `hR` for `sub R`. -/
syntax layerNames := (ppSpace colGt ident)+

/-- New hypotheses for the layers `todo`, the innermost first: `at_ i` is the situation reached so far. -/
partial def withLayers {γ : Type} (Θ Δ : Expr) (todo : List (Expr × Array Name)) (at_ : Expr → Expr)
    (news proofs : Array Expr) (k : (Expr → Expr) → Array Expr → Array Expr → TacticM γ) : TacticM γ := do
  let (layer, names) :: todo := todo | k at_ news proofs
  let all (body : Expr → Expr) : MetaM Expr :=
    withLocalDeclD `i (situations Θ) fun i => do mkForallFVars #[i] (← contract (body i))
  let each (body : Expr → Expr) : MetaM Expr := family Θ (contract <| body ·)
  let along ← over Δ layer
  let read (part : Expr → Expr) : MetaM Expr := family Δ fun p => do tidy (part (mkApp (← mapOf along) p))
  let σ ← whnfR (situations layer)
  match layer.getAppArgs, names with
  | #[_, R], #[hR] =>
    withLocalDeclD hR (← all fun i => mkApp R (at_ i)) fun known => do
      withLayers Θ Δ todo (fun i => mkApp4 (.const ``Subtype.mk [1]) σ.appFn!.appArg! σ.appArg! (at_ i) (mkApp known i))
        (news.push known) (proofs.push (← read (condition layer))) k
  | #[Γ, α, inst, P], #[x, hx, hP] =>
    withLocalDeclD x (← all fun i => mkApp α (at_ i)) fun v => do
    let computed := mkAppN (.const ``Poly []) #[Θ, ← each (mkApp α <| at_ ·), ← each (mkApp inst <| at_ ·), v]
    withLocalDeclD hx computed fun computed => do
    withLocalDeclD hP (← all fun i => mkApp2 P (at_ i) (mkApp v i)) fun known => do
      let next (i : Expr) := mkApp4 (.const ``Sigma.mk [0, 0]) σ.appFn!.appArg! σ.appArg! (at_ i)
        (mkApp4 (.const ``Subtype.mk [1]) (mkApp α (at_ i)) (mkApp P (at_ i)) (mkApp v i) (mkApp known i))
      let var ← transport ``Poly (mkAppN (.const ``Poly.var []) #[Γ, α, inst, P]) along
      withLayers Θ Δ todo next (news ++ #[v, computed, known])
        (proofs ++ #[← read newest, var, ← read (condition layer)]) k
  | _, _ => throwError "enter: the names {names} do not fit the layer{indentExpr layer}"

/-- `enter x hx hP, hR`: on `(Γ.ext α P).sub R` with a variable `Γ`, the objects and conditions become hypotheses on
`Γ`: a family `x` with `hx : Poly Γ x` and `hP : ∀ i, P i (x i)`, and `hR`. All layers are named, the oldest first. -/
elab "enter " groups:layerNames,+ : tactic => withMainContext do
  let g ← getMainGoal
  let target ← Core.betaReduce (← instantiateMVars (← g.getType)).cleanupAnnotations
  let some Δ ← ctxOf? target | throwError "enter: not a judgment{indentExpr target}"
  let Δ ← showCtx Δ
  let steps := ((← layers Δ).take groups.getElems.size).reverse
  let (Γ, _) :: _ := steps | throwError "enter: nothing is given in{indentExpr Δ}"
  unless ← isVariable Γ do
    throwError "enter: not a variable; name all layers, or state a lemma for any `Γ`{indentExpr Γ}"
  let names := groups.getElems.toList.map fun (s : TSyntax ``layerNames) => s.raw[0].getArgs.map (·.getId)
  withLayers Γ Δ ((steps.map (·.2)).zip names) id #[] #[] fun at_ news proofs => do
    replaceMainGoal [← generalizeCtx g Γ Δ (← restate target Γ (← family Γ (pure <| at_ ·))) #[] Δ news proofs]

end QL.PolyTac
