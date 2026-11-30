/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Poly.Rules.Lines

/-! # The command `local_rules` -/

public meta section

namespace QL.Local

open Lean Meta Elab Terms PolyTac

/-- The proof of `goal`, an instance of a hypothesis such as `Le` or `Cond`, by the rule `n`. The judgment is
unfolded before the hypotheses are read only if they cannot be read otherwise. -/
def byRule (n : Name) (goal : Expr) : MetaM Expr := do
  forallTelescope (← Core.betaReduce (← whnfR goal)) fun xs concl => do
    let attempt (first : TransparencyMode) : MetaM Expr := do
      let rule ← openedConst n
      discard (withTransparency first (isDefEq rule.concl concl))
      let mut hyps ← xs.filterM (isProof ·)
      for arg in rule.explicit do
        if ← isProof arg then
          let some h ← hyps.findM? (isDefEq arg ·) | throwError "local_rules: unexpected hypothesis of {n}"
          hyps := hyps.erase h
      unless ← isDefEq rule.concl concl do throwError "local_rules: {n} does not prove{indentExpr concl}"
      mkLambdaFVars xs (← instantiateMVars rule.proof)
    attempt .instances <|> attempt .default

/-- The judgment `head Δ families` for `args = #[Δ, φ, .., t]`: the subject is `t`, a family with one of the names `own`
is the argument at this place, and the other families over `ι` are read through `φ`. -/
def state (head ι subject : Expr) (families : Array Expr) (own : Array Name) (args : Array Expr) : MetaM Expr := do
  let moved ← families.mapM fun a => do
    let type := (← inferType a).cleanupAnnotations
    if a == subject then return args.back!
    if let some k := own.idxOf? (← a.fvarId!.getUserName) then return args[k + 2]!
    unless type.isForall && type.bindingDomain! == ι do return a
    return (← family args[0]! fun i => return mkApp a (args[1]!.beta #[i])).eta
  return mkAppN head (#[args[0]!] ++ moved)

/-- The proofs of the hypotheses on `J` at the start of `type`. The hypothesis `Le` holds by the rule `le` of the first
of the judgments `js` that has it, `StepLet` by `step_let`, and so on; with `parts`, the hypothesis `Cond` holds part by
part. -/
partial def premises (js : List Name) (parts : Bool) (J type : Expr) : MetaM (Option (Array Expr)) := do
  let .forallE _ hyp rest info := type | return some #[]
  if info.isInstImplicit then
    let .some found ← trySynthInstance hyp | return none
    return (← premises js parts J (rest.instantiate1 found)).map (#[found] ++ ·)
  let .const (.str _ name) _ := hyp.getAppFn | return some #[]
  unless hyp.isApp && hyp.appArg! == J do return some #[]
  let name := name.decapitalize.foldl (fun s c => if c.isUpper then (s.push '_').push c.toLower else s.push c) ""
  let proof ← match (js.map (.str · name)).find? (← getEnv).contains with
    | some rule => byRule rule hyp
    | none =>
      unless parts do return none
      forallTelescope (← Core.betaReduce (← whnfR hyp)) fun xs goal => do
        let #[hc, hR, h, h'] := xs[xs.size - 4:].toArray | unreachable!
        mkLambdaFVars xs (← join hc hR h h' goal)
  return (← premises js parts J (rest.instantiate1 proof)).map (#[proof] ++ ·)

/-- The binders `t`, `t'` get the name that the judgment has for its subject. -/
partial def rename (subject : Name) : Expr → Expr
  | .forallE x d b info =>
    .forallE (if x == `t then subject else if x == `t' then subject.appendAfter "'" else x) d (rename subject b) info
  | e => e

/-- The number of binders of `type` before the first one with the property `p`. -/
def bindersBefore (type : Expr) (p : Expr → MetaM Bool) : MetaM (Option Nat) :=
  forallTelescope type fun xs _ => xs.findIdxM? p

/-- The explicit arguments of a judgment, its pace and its space are implicit in its rules. -/
def implicitly (xs : Array Expr) (k : MetaM Unit) : MetaM Unit := do
  let classes ← [``Role.pace, ``Role.space].mapM (player ·)
  let explicit ← xs.filterM fun x =>
    return (← x.fvarId!.getBinderInfo).isExplicit || classes.any (← inferType x).isConstOf
  withNewBinderInfos (explicit.map (·.fvarId!, .implicit)) k

/-- Declares the general rule `rule` as `name` for the judgment `j`, which may use the rules of `parents`. Its subject
is its argument `t`, or else the last one. The rule has the binders `.. T J ..`; a family before `T` is the family of
`j` with its name, or `⊤`. -/
def specialize (j : Name) (parents : List Name) (rule name : Name) (parts : Bool) : TermElabM Unit := do
  let judgment ← getConstInfo j
  let general ← getConstInfo rule
  let levels ← mkFreshLevelMVars general.levelParams.length
  let type ← instantiateTypeLevelParams general.toConstantVal levels
  let beforeJ ← bindersBefore type fun x => return headName (← inferType x) matches .str _ "Judgment"
  let beforeCtx ← bindersBefore judgment.type isCtx
  forallBoundedTelescope type (beforeJ.map (· - 1)) fun ruleArgs fromT => do
  forallBoundedTelescope judgment.type beforeCtx fun params fromCtx => do
  let ι := fromT.bindingDomain!.bindingDomain!
  forallTelescope (fromCtx.bindingBody!.instantiate1 ι.appArg!) fun args _ => do
    let named (n : Name) := args.findM? fun x => return (← x.fvarId!.getUserName) == n
    let subject := (← named `t).getD args.back!
    let head := mkAppN (mkConst j (judgment.levelParams.map mkLevelParam)) params
    let T ← family ι.appArg! fun i => do instantiateForall (← inferType subject) #[i]
    unless ← isDefEq (← inferType T) fromT.bindingDomain! do throwError "local_rules: universe of {j}"
    let given ← ruleArgs.mapM fun x => do
      let type ← inferType x
      unless type.isForall && type.bindingDomain! == ι do return x
      (← named (← x.fvarId!.getUserName)).getDM do Term.elabTermAndSynthesize (← `(fun _ => ⊤)) type
    let fromJ := (← instantiateMVars fromT.bindingBody!).instantiateBetaRevRange 0 1 #[T]
    let fromJ := (fromJ.abstract ruleArgs).instantiateBetaRevRange 0 given.size given
    let own := (← whnfR fromJ.bindingDomain!).getForallBinderNames.toArray.pop.extract 2
    let J ← forallTelescopeReducing fromJ.bindingDomain! fun xs _ => do
      mkLambdaFVars xs (← state head ι subject args own xs)
    let some proofs ← premises (j :: parents) parts J (fromJ.bindingBody!.instantiate1 J) | return
    let value := mkAppN (mkConst rule levels) (given ++ #[T, J] ++ proofs)
    let type ← Meta.transform (← instantiateForall fromJ (#[J] ++ proofs)) (post := fun e => do
      if e.getAppFn == J && e.getAppNumArgs == J.getNumHeadLambdas then
        return .done (← state head ι subject args own e.getAppArgs)
      else if e.isAppOf ``Lines.line then return .done ((← unfoldProjInst? e).getD e).headBeta
      else return .done e)
    let families ← (args.erase subject).filterM fun x => return !own.contains (← x.fvarId!.getUserName)
    let subject ← subject.fvarId!.getUserName
    let type := if type.getForallBinderNames.contains subject then type else rename subject type
    let binders := given.filter (·.isFVar) ++ params ++ families
    let binders := binders.toList.eraseDups.toArray
    implicitly binders do
      addThm name judgment.levelParams binders type value

/-- Declares the rule `r` of the namespace `home` as `j.name`, unless this is declared. -/
def declare (j : Name) (parents : List Name) (home : Name) (r : String) (name := r) (parts := false) :
    TermElabM Bool := do
  if !(← getEnv).contains (.str home r) || (← getEnv).contains (.str j name) then return false
  specialize j parents (.str home r) (.str j name) parts
  return (← getEnv).contains (.str j name)

/-- The binders that the rule `r` has besides those of the judgment on `Γ`, and its passage `o : Δ.Le Γ φ`. -/
def withPassage {α : Type} (r : Name) (Γ : Expr) (k : Array Expr → Expr → MetaM α) : MetaM α := do
  if r == `le then
    return ← withLocalDecl `Δ .implicit (mkConst ``Ctx) fun Δ => do
      withLocalDecl `φ .implicit (← mkArrow (situations Δ) (situations Γ)) fun φ =>
        withLocalDeclD `hφ (mkApp3 (mkConst ``Ctx.Le) Δ Γ φ) fun o => k #[Δ, φ, o] o
  let rule := mkApp2 (mkConst (if r == `weaken then ``Ctx.Le.ext else ``Ctx.Le.sub)) Γ Γ
  let refl := mkApp (mkConst ``Ctx.Le.refl) Γ
  forallTelescope (← inferType rule) fun xs _ => do
    k xs.pop.pop (mkAppN rule (xs.pop.pop ++ #[(← inferType refl).appArg!, refl]))

/-- Declares the rule `r` (`le`, `weaken` or `weakenSub`) for the judgment `j`, proved for each of its parts. -/
def declareByParts (j r : Name) : TermElabM Unit := do
  let judgment ← getConstInfo j
  let J := mkConst j (judgment.levelParams.map mkLevelParam)
  forallTelescope judgment.type fun xs _ => do
  let some k ← xs.findIdxM? (isCtx ·) | throwError "local_rules: no context"
  withPassage r xs[k]! fun ys o => withLocalDeclD `h (mkAppN J xs) fun h => do
    let goal ← xs[k + 1:].foldlM (init := mkAppN J (xs[:k].toArray.push ((← inferType o).getArg! 0))) fun e x => do
      return mkApp e (← carry r o x (← inferType e).bindingDomain!)
    let binders := xs.push h ++ ys
    implicitly xs do
      addThm (j ++ r) judgment.levelParams binders goal (← byParts r o h (mkAppN J xs) goal)
  addDocStringCore (j ++ r) "Declared by `local_rules`: the rule holds of each part of the judgment."
  addDeclarationRangesFromSyntax (j ++ r) (← getRef)

/-- `local_rules J` declares the rules `J.le`, `J.weaken`, `J.let_`, `J.ite`, `J.sumSplit`, .. that are not declared
yet: `J.le` by the parts of `J` (fields, `∀`, `∃`, `∧`), the others from `J.le` and `J.cond`. With `from K`, the
judgment `J` is an instance of `K` by definition, and the rules of `K` are used. `local_rules [le, weaken] J` declares
the listed rules only; then `weaken`, `weakenSub` and `cond` come by parts too, each part by its rule of that name.
If the subject is the last argument, `poly` gets its rules. -/
elab "local_rules " only:(group("[" ident,* "] "))? js:ident+ parent:(group(" from " ident))? :
    command => Command.liftTermElabM do
  let parents ← parent.toList.mapM fun p => realizeGlobalConstNoOverloadWithInfo p.raw[1]
  let listed := only.map fun l => l.raw[1].getSepArgs.toList.map (·.getId.toString)
  for j in js do withRef j do
    let j ← realizeGlobalConstNoOverloadWithInfo j
    let binders := (← getConstInfo j).type.getForallBinderNames
    if listed.isNone then for r in ["le", "cond"] do discard (declare j parents `QL.Local.Inherited r)
    let rules := (localExt.getState (← getEnv)).toList
    for r in listed.getD ("le" :: rules.map (·.1)) do
      if r == "le" || listed.isSome && r.startsWith "weaken" then
        unless (← getEnv).contains (.str j r) do declareByParts j (.mkSimple r)
      else if listed.isSome && r == "cond" then discard (declare j parents `QL.Local.Inherited r (parts := true))
      else if (← declare j parents `QL.Local r) && rules.contains (r, true) && !binders.dropLast.contains `t then
        Attribute.add (.str j r) `poly (← `(attr| poly))

end QL.Local
