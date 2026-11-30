/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Witness.Basic
public import QLMeta.Terms
public meta import Lean.Elab.Command
public meta import Lean.Meta.Structure
public meta import Lean.Meta.Constructions.CasesOn
public meta import Lean.Meta.Constructions.RecOn
public import Mathlib.Order.Filter.Defs

/-! # The inputs of a statement as a type

A closing theorem speaks of a family of inputs `i : ι`; a statement on a program has binders `∀ n G, 2 ≤ n → …`.
`derive_inputs I at J named h₁ h₂ in theorem …` declares the private structure `I` whose fields are the binders under
which the clause `J` stands in the statement of the theorem; `h₁`, `h₂` name the hypotheses that have no name.
`derive_inputs I of T at J` does the same for the statement `T`. `at J 2` is the second clause `J`; the name `_` and
`omitting x` leave out a binder and what depends on it; `adding (h : A)` adds a field. The term `input%` is the input
whose fields are in the context. -/

public meta section

namespace QL.Inputs

open Lean Meta Elab Term Command Terms

/-- Whether the definition or the fields of `c` lead to `leaf`. -/
partial def leads (leaf c : Name) : StateT (NameMap Bool) MetaM Bool := do
  if c == leaf then return true
  if let some b := (← get).find? c then return b
  modify (·.insert c false)
  unless ours c do return false
  let body ← match ← getConstInfo c with
    | .defnInfo d => pure d.value
    | .inductInfo d => if let [k] := d.ctors then pure (← getConstInfo k).type else return false
    | _ => return false
  let b ← body.getUsedConstants.anyM (leads leaf)
  modify (·.insert c b)
  return b

/-- Runs `k` on the binders above the clause number `n` with the head `leaf`; returns the number of clauses left if
there are fewer. Witnesses of `∃` are binders that are left out, unless they are instances. -/
partial def walk {α : Type} (leaf : Name) (k : Array Expr → Array Expr → TermElabM α) (e : Expr) (n : Nat)
    (xs out : Array Expr) : StateT (NameMap Bool) TermElabM (Except Nat α) := do
  let e := (← instantiateMVars e).headBeta.cleanupAnnotations
  let (some', s) ← (e.getUsedConstants.anyM (leads leaf)).run (← get)
  set s
  unless some' do return .error n
  let under (p : Expr) (kept : Bool) := do
    let .lam x t b i ← instantiateMVars (← etaExpand p) | return .error n
    if !kept then if (← isClass? t).isSome then if let .some v ← trySynthInstance t then
      return ← walk leaf k (b.instantiate1 v) n xs out
    withLocalDecl x i t fun y =>
      walk leaf k (b.instantiate1 y) n (if kept then xs.push y else xs) (if kept then out else out.push y)
  let first (es : Array Expr) := do
    let mut n := n
    for e in es do
      match ← walk leaf k e n xs out with
      | .ok a => return .ok a
      | .error m => n := m
    return .error n
  match e with
  | .forallE x t b i => under (.lam x t b i) true
  | .letE _ _ v b _ => walk leaf k (b.instantiate1 v) n xs out
  | _ =>
    let .const c us := e.getAppFn | return .error n
    if c == leaf then return ← if n ≤ 1 then .ok <$> k xs out else pure (.error (n - 1))
    if c == ``DEx || c == ``Exists then return ← under e.appArg! false
    if c == ``Filter.Eventually then return ← under (e.getArg! 1) true
    if let .inductInfo { ctors := [mk], numParams, .. } ← getConstInfo c then
      let type ← instantiateForall (← inferType (mkConst mk us)) e.getAppArgs[:numParams]
      return ← forallTelescope type fun fields _ => do first (← fields.mapM (inferType ·))
    let some e ← unfoldDefinition? e | return .error n
    walk leaf k e n xs out

/-- Declares the structure `I` with the fields `xs` and the parameters among `vars` that they mention. -/
def declare (I : Name) (vars xs out : Array Expr) (names omitted : List Name) : TermElabM Unit := do
  let mut (fields, out, names, seen) := (#[], out, names, (#[] : Array Name))
  for x in xs do
    let decl ← x.fvarId!.getDecl
    let type ← instantiateMVars decl.type
    let large := !(← isProp type) && !(← isDefEq (← inferType type) (mkSort 1))
    if large || omitted.contains decl.userName || out.any (type.containsFVar ·.fvarId!) then
      out := out.push x
      continue
    let mut name := decl.userName
    if name.hasMacroScopes then (name, names) := (names.headD ((`h).appendIndexAfter fields.size), names.tail)
    if omitted.contains name then
      out := out.push x
      continue
    while seen.contains name do name := name.appendAfter "'"
    seen := seen.push name
    fields := fields.push x
  unless names.isEmpty do throwError "no hypothesis is left for the names {names}"
  let all ← instantiateMVars (← mkForallFVars fields (mkConst ``Unit))
  let used ← (collectFVars {} all).addDependencies
  let params := vars.filter (used.fvarSet.contains ·.fvarId!)
  let rename (e : Expr) : Expr := Id.run do
    let rec go : List Name → Expr → Expr
      | x :: l, .forallE _ t b _ => .forallE x t (go l b) .default
      | _, e => e
    go seen.toList e
  let ctor ← mkForallFVars params (rename (← mkForallFVars fields (mkAppN (mkConst I) params)))
  let ctor := (← instantiateMVars ctor).updateForallBinderInfos
    (← params.toList.mapM fun p : Expr =>
      return if (← p.fvarId!.getBinderInfo).isInstImplicit then none else some BinderInfo.implicit)
  if ctor.hasMVar || ctor.hasFVar then throwError "the inputs depend on what is left open{indentExpr ctor}"
  let type ← instantiateMVars (← mkForallFVars params (mkSort 1))
  addDecl (.inductDecl [] params.size [⟨I, type, [⟨I ++ `mk, ctor⟩]⟩] false)
  compileDecls #[I]
  mkRecOn I
  mkCasesOn I
  mkProjections I (seen.map fun x => { ref := .missing, projName := I ++ x }) false
  modifyEnv fun env => registerStructure env
    ⟨I, seen.map fun x => { fieldName := x, projFn := I ++ x, subobject? := none, binderInfo := .default }⟩
  setStructureParents I #[]
  let flat := mkFlatCtorOfStructCtorName (I ++ `mk)
  addDecl (.defnDecl (← mkDefinitionValInferringUnsafe flat [] ctor (← etaExpand (mkConst (I ++ `mk))) .abbrev))
  for c in #[I, I ++ `mk] ++ seen.map (I ++ ·) do enableRealizationsForConst c
  for x in fields, name in seen do
    if (← isClass? (← inferType x)).isSome then addInstance (I ++ name) .global (eval_prio default)

/-- Which clause, and the names. -/
syntax clause := " at " ident (ppSpace num)? (&" named" (ppSpace !&"omitting" !&"adding" binderIdent)+)?
  (&" omitting" (ppSpace !&"adding" ident)+)? (&" adding" (ppSpace bracketedBinder)+)?

/-- Declares `I` for the statement `T` under the binders `bs`. -/
def run (doc : Option (TSyntax ``Parser.Command.docComment)) (exported : Bool) (I : Ident) (bs : Array Syntax)
    (T : Syntax) (c : TSyntax ``clause) : CommandElabM Unit := do
  let (J, n) := (c.raw[1], c.raw[2][0].isNatLit?.getD 1)
  let names (l : Syntax) := l[1].getArgs.toList.map fun h => ((h.find? (·.isIdent)).map (·.getId)).getD `_
  let name := (← getCurrNamespace) ++ I.getId
  let name ← if exported then pure name else pure (mkPrivateName (← getEnv) name)
  withEnableInfoTree false <| runTermElabM fun vars => withExporting (isExporting := exported) <|
      elabBinders bs fun ps => do
    let T ← elabType T
    synthesizeSyntheticMVarsNoPostponing
    let leaf ← realizeGlobalConstNoOverloadWithInfo J
    let declared := fun xs out => elabBinders c.raw[5][1].getArgs fun ys => do
      synthesizeSyntheticMVarsNoPostponing
      declare name (vars ++ ps) (xs ++ ys) out (names c.raw[3]) (`_ :: names c.raw[4])
    if let .error _ ← (walk leaf declared T n #[] #[]).run' {} then
      throwError "there is no such clause {leaf}"
    if let some doc := doc then addMarkdownDocString name doc

@[inherit_doc QL.Inputs.run] elab doc:(docComment)? e:("public ")? "derive_inputs " I:ident &" of " T:term:max
    c:clause : command => run doc e.isSome I #[] T c

@[inherit_doc QL.Inputs.run] elab "derive_inputs " I:ident c:clause " in" ppLine d:command : command => do
  let some sig := d.raw.find? (·.isOfKind ``Parser.Command.declSig) | throwError "a theorem is expected"
  run none false I sig[0].getArgs sig[1][1] c
  elabCommand d

/-- Fills the fields `ms` of `I` from the context: data by their names, then `check`, then hypotheses by their types. -/
def fill (I : Name) (ms : Array Expr) (check : TermElabM Bool) : TermElabM Bool := do
  for m in ms, name in getStructureFields (← getEnv) I do
    let some x := (← getLCtx).findFromUserName? name | continue
    unless ← isProp x.type do discard (isDefEq m x.toExpr)
  unless ← check do return false
  for m in ms do
    unless ← m.mvarId!.isAssigned <||> m.mvarId!.assumptionCore do
      throwError "no hypothesis{indentExpr (← inferType m)}"
  return true

/-- The constructor of the structure `I`. -/
def constructor (I : Expr) : TermElabM (Name × Expr) := do
  let I ← whnfR (← instantiateMVars I)
  unless isStructure (← getEnv) (headName I) do throwError "not a structure{indentExpr I}"
  return (headName I, ← ctorOf I)

/-- The input whose fields are in the context. -/
elab "input%" : term <= I => do
  let (c, mk) ← constructor I
  let (ms, _, _) ← forallMetaTelescope (← inferType mk)
  discard (fill c ms (pure true))
  instantiateMVars (mkAppN mk ms)

end QL.Inputs
