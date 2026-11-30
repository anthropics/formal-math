/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import Crypto.Lang.Surface.Syntax
public import Crypto.Lang.Surface.Call
public import Crypto.Lang.Stmt
public import Crypto.Lang.Tactic

/-! # Named contexts, and the values of contexts as records

`context` declares a list of named variables. A value of such a context, or of the contexts of a procedure in a law,
can be written as a record `{ x := a, y := b }` or `{ w with x := a }`; it is the tuple `(a, b, ())`. -/

namespace Crypto.Lang

open Lean

/-- The values of `Γ` at their unfolded type `α`, naming the variables while a law elaborates. -/
public abbrev Ctx.Record (_names : List String) (_Γ : Ctx) (α : Type) : Type := α

public section

/-- Variables of one kind, sizes, or the variables of another context. -/
syntax contextEntry := group(&"size " (ppSpace colGt term:max)+) <|> group(".. " term) <|>
  group((docComment)? (ppSpace ident)+ " : " term)

/-- Defines a context `C`, the type `C.Val` of its values and the projections `C.Val.x`. -/
scoped syntax (name := contextCmd) declModifiers "context " declId (ppSpace bracketedBinder)* " where"
  manyIndent(ppLine contextEntry) : command

/-- `⟦S⟧ r w`, `⟦S⟧ r w = t` or `eval O (⟦S⟧ r w) = t`; the oracles default to the `Θ` in scope. -/
scoped syntax (name := lawTerm) "law% " term:max ppSpace term:max ppSpace term:max (" = " term)? (" at " term)? : term

/-- Replaces a value of a `context` by its variables, under their names. -/
scoped syntax (name := unpackTac) "unpack " ident : tactic

end

namespace Surface

open Meta Elab Term

public meta section

/-- The type of the values of a context, unfolded as far as it is known. -/
partial def ctxType (Γ : Expr) : MetaM Expr := do
  let Γ ← whnfR Γ
  match_expr Γ with
  | List.nil _ => return mkConst ``Unit
  | List.cons _ k t =>
    let k' ← whnfR k
    let α ← match_expr k' with
      | Kind.data s => valType (mkConst ``Word) s
      | Kind.idx m => pure (mkApp (mkConst ``Fin) m)
      | Kind.nat _ => pure (mkConst ``Unit)
      | _ => pure (mkApp (mkConst ``Kind.Val) k)
    return mkApp2 (mkConst ``Prod [0, 0]) α (← ctxType t)
  | _ => return mkApp (mkConst ``Ctx.Val) Γ

/-- A tuple typed by `Kind.Val` and `Ctx.Val`, the form in which laws apply. -/
partial def retype (Γ x : Expr) : MetaM Expr := do
  let (Γ, x) := (← whnfR Γ, ← instantiateMVars x)
  let_expr List.cons _ k t := Γ | return x
  let_expr c@Prod.mk _ _ a b := x | return x
  return mkApp4 c (mkApp (mkConst ``Kind.Val) k) (mkApp (mkConst ``Ctx.Val) t) a (← retype t b)

/-- The components of a value of `Γ`. -/
partial def components (Γ x : Expr) : MetaM (Array Expr) := do
  let_expr List.cons _ k t := ← whnfD Γ | return #[]
  let app (c : Name) := mkApp3 (mkConst c [0, 0]) (mkApp (mkConst ``Kind.Val) k) (mkApp (mkConst ``Ctx.Val) t) x
  return #[app ``Prod.fst] ++ (← components t (app ``Prod.snd))

/-- The context whose values have the given type, with the names of its variables. -/
def recordType? (type : Expr) : MetaM (Option (Expr × Array Name)) := do
  let type ← instantiateMVars type
  match_expr type with
  | Ctx.Record names Γ _ =>
    return names.listLit?.map fun (_, l) => (Γ, l.toArray.map fun | .lit (.strVal s) => s.toName | _ => .anonymous)
  | _ =>
    let some c := type.getAppFn.constName? | return none
    let type ← if (varNamesExt.find? (← getEnv) c.getPrefix .local).isSome then whnfR type else pure type
    let_expr Tuple κ _ Γ := ← whnfR type | return none
    unless κ.isConstOf ``Kind do return none
    let (entries, rest) ← namedEntries Γ
    let unnamed ← entries.anyM fun (x, k) => pure x.isAnonymous <&&> notM ((·.isAppOf ``Kind.nat) <$> whnfR k)
    return if unnamed || rest.isSome then none else some (Γ, entries.map (·.1))

/-- A value of a context as a record; the sources before `with` may be values of other contexts. -/
def elabRecord : TermElab := fun stx expected? => do
  let some (Γ, names) ← expected?.bindM (recordType? ·) | throwUnsupportedSyntax
  let fields := stx[2][0].getSepArgs.map fun f => (f[0][0], (⟨f[1][2][2]⟩ : Term))
  for (x, _) in fields do unless names.contains x.getId do throwErrorAt x "not one of the variables {names}"
  let inherited ← stx[1][0].getSepArgs.flatMapM fun s => do
    let e ← elabTerm s none
    if let some (Δ, names) ← recordType? (← inferType e) then return names.zip (← components Δ e)
    return names.zip (← components Γ (← Term.ensureHasType (mkApp (mkConst ``Ctx.Val) Γ) e))
  let parts ← (names.zip (← listEntries Γ)).mapM fun (x, k) => do
    if let some (_, v) := fields.find? (·.1.getId == x) then return v
    if (← whnfR k).isAppOf ``Kind.nat then return ← `(())
    if let some (_, v) := inherited.find? (·.1 == x) then return ← exprToSyntax v
    if stx[3][0].isNone then throwError "the variable `{x}` is missing" else `(_)
  retype Γ (← elabTermEnsuringType (← parts.foldrM (fun a t => `(($a, $t))) (← `(()))) (← ctxType Γ))

@[term_elab lawTerm, inherit_doc lawTerm]
def elabLawTerm : TermElab := fun stx _ => do
  let #[_, S, r, w, claimed, oracle] := stx.getArgs | throwUnsupportedSyntax
  let (xs@#[Ω, Ξ, Θ, R, W, _], _, type) ← forallMetaTelescope (← inferType (mkConst ``Stmt.skip)) | unreachable!
  let S ← elabTermEnsuringType S type
  synthesizeSyntheticMVars (postpone := .yes)
  let record (Γ : Expr) (i : Nat) (t : Syntax) : TermElabM Expr := do
    unless (t.find? (·.isOfKind ``Parser.Term.structInst)).isSome do return ← ctxType Γ
    let names ← (← declaredNames (← instantiateMVars S).consumeMData i).getDM do
      return (← namedEntries Γ).1.map (·.1)
    return mkApp3 (mkConst ``Ctx.Record) (toExpr (names.toList.map toString)) Γ (← ctxType Γ)
  let value (t : Syntax) (Γ : Expr) (i : Nat) := do
    let t := if t.isOfKind choiceKind then (t.getArgs.find? (·.isOfKind ``Parser.Term.structInst)).getD t else t
    elabTermEnsuringType t (← record Γ i t)
  let (r, w) := (← value r R 0, ← value w W 1)
  let (comp, val) := (mkApp4 (mkConst ``Comp [0]) Ω Ξ Θ, mkApp (mkConst ``Ctx.Val) W)
  let result := if oracle.isNone then comp else mkApp (mkConst ``Option [0])
  let t? ← claimed.getArgs.back?.mapM fun t => do elabTermEnsuringType t (result (← record W 1 t))
  let den := mkAppN (mkConst ``Stmt.den) (xs ++ #[S, ← retype R r, ← retype W w])
  let lhs ← oracle.getArgs.back?.elim (pure den) fun O => do
    elabTerm (← `(Comp.eval $(⟨O⟩) $(← exprToSyntax den))) none
  synthesizeSyntheticMVars (postpone := .yes)
  if let (.mvar _, some d) := (← instantiateMVars Θ, (← getLCtx).findFromUserName? `Θ) then
    if ← isDefEq (← inferType Θ) d.type then discard (isDefEq Θ d.toExpr)
  let law ← t?.elim (pure lhs) fun t => do
    let t ← instantiateMVars t
    let t ← match_expr t with
      | c@ITree.done s _ x => pure (mkApp3 c s val (← retype W x))
      | c@some _ x => pure (mkApp2 c val (← retype W x))
      | _ => pure t
    return mkApp3 (mkConst ``Eq [1]) (result val) lhs t
  return (← instantiateMVars law).replace fun e => if e.isAppOfArity ``Ctx.Record 3 then e.appArg! else none

@[command_elab contextCmd, inherit_doc contextCmd]
def elabContext : Command.CommandElab := fun stx => do
  let #[modifiers, _, id, binders, _, entries] := stx.getArgs | throwUnsupportedSyntax
  let entries := entries.getArgs.map (·[0].getArgs)
  let vars := entries.flatMap fun | #[doc, xs, _, kind] => xs.getArgs.map (·, doc, kind) | _ => #[]
  let rest : Term ← match entries.back? with
    | some #[dots, Γ] => if dots.isToken ".." then pure ⟨Γ⟩ else `([])
    | _ => `([])
  let kinds ← entries.flatMapM fun
    | #[_, xs, _, kind] => xs.getArgs.mapM fun x => return (x.getId, ← `(kind% $(⟨kind⟩)))
    | #[key, sizes] =>
      if key.isToken ".." then pure #[] else sizes.getArgs.mapM fun k => return (.anonymous, ← `(Kind.nat $(⟨k⟩)))
    | _ => throwUnsupportedSyntax
  let value ← kinds.foldrM (fun (_, k) t => `($k :: $t)) rest
  Command.elabCommand (← `($(⟨modifiers⟩):declModifiers abbrev $(⟨id⟩):declId $(.mk binders.getArgs)* : Ctx := $value))
  Command.liftTermElabM do
    let name ← realizeGlobalConstNoOverload id[0]
    let info ← getConstInfo name
    let define (decl : Name) (type value : Expr) (ref : Syntax) (doc : String) : TermElabM Unit := do
      addDecl (forceExpose := true) <| .defnDecl (← mkDefinitionValInferringUnsafe decl [] type value .abbrev)
      setReducibleAttribute decl
      setInlineAttribute decl
      compileDecls #[decl]
      enableRealizationsForConst decl
      addDeclarationRangesFromSyntax decl ref
      addDocStringCore decl doc
    forallTelescope info.type fun xs _ => do
      let Γ := mkAppN (mkConst name) xs
      let names := kinds.map (·.1) ++ ((← namedEntries Γ).1.extract kinds.size).map (·.1)
      modifyEnv (varNamesExt.insert · name #[names])
      define (name ++ `Val) (← mkForallFVars xs (mkSort 1)) (← mkLambdaFVars xs (mkApp (mkConst ``Ctx.Val) Γ)) id
        s!"The values of `{name}`."
      withNewBinderInfos (xs.map (·.fvarId!, .implicit)) <|
      withLocalDeclD `w (mkAppN (mkConst (name ++ `Val)) xs) fun w => do
        for x in names, (_, k) in (← namedEntries Γ).1, c in ← components Γ w do
          if x.isAnonymous then continue
          let (ref, doc) := (vars.find? (·.1.getId == x)).elim (id, .missing) fun (ref, doc, _) => (ref, doc)
          let doc ← if doc[0].isMissing then pure s!"The variable `{x}`." else getDocStringText ⟨doc[0]⟩
          let type := (← ctxType (← mkListLit (mkConst ``Kind) [k])).appFn!.appArg!
          define (name ++ `Val ++ x) (← mkForallFVars (xs.push w) type) (← mkLambdaFVars (xs.push w) c) ref doc
          for ext in [simpExtension, denExt] do ext.add (.toUnfold (name ++ `Val ++ x)) .global

@[tactic unpackTac, inherit_doc unpackTac]
def evalUnpack : Tactic.Tactic := fun stx => Tactic.withMainContext do
  let some (_, names) ← recordType? (← inferType (← Tactic.getFVarId stx[1] <&> .fvar))
    | throwError "not a value of a context with named variables"
  let unit ← `(rcasesPat| ⟨⟩)
  let pats ← names.mapM fun x => if x.isAnonymous then pure unit else `(rcasesPat| $(mkIdentFrom stx[1] x):ident)
  let pats ← (pats.push unit).mapM fun p => `(Parser.Tactic.rcasesPatLo| $p:rcasesPat)
  Tactic.evalTactic (← `(tactic| obtain ⟨$pats,*⟩ := $(⟨stx[1]⟩):ident))

open PrettyPrinter.Delaborator SubExpr in
/-- Shows a component of a value of a `context` by the name of its variable. -/
@[app_delab Prod.fst] partial def delabComponent : Delab := withOverApp 3 <| withAppArg (go 0)
where
  go (i : Nat) : Delab := do
    if (← getExpr).isAppOfArity ``Prod.snd 3 then return ← withAppArg (go (i + 1))
    let some (_, names) ← recordType? (← inferType (← getExpr)) | failure
    let some x@(.str ..) := names[i]? | failure
    `($(← delab).$(mkIdent x))

end

end Surface

attribute [scoped term_elab Lean.Parser.Term.structInst] Surface.elabRecord

end Crypto.Lang
