/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Lean.Parser.Extra
public import Lean.Meta.WHNF
public import QLMeta.Registry
public import QL.Poly.Rules.Layers

/-! # What the tactic `poly` and the command `local_rules` are told by attributes

The rules are `@[poly]`, `@[poly_fwd]` and `@[poly_side]`. A declaration of a later file that the tactic treats in a
particular way says so itself, by one of the marks at the end of this file. The rules that belong to a judgment `J` are
found by their names: `J.le`, `J.at`, `J.weaken`, `J.const`, `J.un_const`, `J.better`, `J.byType`, `J.var`,
`J.var_of`, `J.step_share`, `J.bind_share`, those that `local_rules J` declares, and the names that end in `of_poly`,
which read a height off a size. -/

public meta section

namespace QL.PolyTac

open Lean Meta

initialize registerTraceClass `poly

/-- Whether `ty` is a predicate whose first argument is a context. -/
def isJudgment (ty : Expr) : MetaM Bool := do
  if ty.getAppNumArgs < 2 || !ty.getAppFn.isConst then return false
  let Γ := ty.getArg! 0
  if Γ.hasLooseBVars then
    let .forallE _ d _ _ := (← getConstInfo ty.getAppFn.constName!).type | return false
    return d.isConstOf ``Ctx
  isCtx Γ

/-- The rules, indexed by the shape of their subject. -/
initialize polyExt : SimpleScopedEnvExtension (Array DiscrTree.Key × Name × Nat) (DiscrTree (Name × Nat)) ←
  registerIndex _

/-- `@[poly]` or `@[poly prio]`: a theorem with conclusion `Poly Γ fun i => t`, `Feas Γ ans fun i => t` or
`PBd Γ fun i => t`; rules of higher priority are tried first. -/
syntax (name := poly) "poly" (ppSpace prio)? : attr

/-- Unfold abbreviations, except those that have rules of their own (a lemma `weaken`). -/
partial def judgment (e : Expr) : MetaM Expr := do
  let e := e.headBeta.cleanupAnnotations
  let some n := e.getAppFn.constName? | return e
  if (← getEnv).contains (n ++ `weaken) && n != ``PolyU then return e
  match ← withReducible (unfoldDefinition? e) with
  | some e => judgment e
  | none => return e

/-- The predicate applied to the term under the binder, as a key: rules for different predicates are kept apart. -/
def subject (c : Expr) (x : Expr) : MetaM Expr := do
  let t ← Core.betaReduce (mkApp c.appArg! x)
  return mkApp (.const c.getAppFn.constName! []) t

/-- Rules whose first hypothesis is looked for among the facts at hand. -/
initialize fwdExt : SimpleScopedEnvExtension (Array DiscrTree.Key × Name) (DiscrTree Name) ←
  registerIndex _

/-- Facts that hold in a context by its definition. -/
initialize baseExt : SimpleScopedEnvExtension Name (Array Name) ← registerListing _

/-- Lemmas for side conditions, indexed by their conclusion. -/
initialize sideExt : SimpleScopedEnvExtension (Array DiscrTree.Key × Name) (DiscrTree Name) ←
  registerIndex _

/-- The conclusion of a theorem. -/
def conclusion (decl : Name) : MetaM Expr := do
  return (← withReducible (forallMetaTelescope (← inferType (← mkConstWithFreshMVarLevels decl)))).2.2

/-- The key of a judgment. -/
def ruleKey (decl : Name) : MetaM (Array DiscrTree.Key) := do
  let c ← judgment (← conclusion decl)
  let .forallE _ d _ _ ← whnf (← inferType c.appArg!) | throwError "poly: unexpected conclusion"
  withLocalDeclD `i d fun x => do withReducible (DiscrTree.mkPath (← subject c x))

initialize registerBuiltinAttribute {
  name := `poly
  descr := "a rule of the tactic poly"
  add := fun decl stx kind => MetaM.run' do
    polyExt.add (← ruleKey decl, decl, ← getAttrParamOptPrio stx[1]) kind }

initialize registerBuiltinAttribute {
  name := `poly_fwd
  descr := "a rule of poly that reads its conclusion off a fact at hand"
  add := fun decl _ kind => MetaM.run' do
    let alone ← forallTelescope (← getConstVal decl).type fun xs _ =>
      xs.allM fun x => return !(← x.fvarId!.getBinderInfo).isExplicit
    if alone then baseExt.add decl kind else fwdExt.add (← ruleKey decl, decl) kind }

initialize registerBuiltinAttribute {
  name := `poly_side
  descr := "a lemma for the side conditions of poly"
  add := fun decl _ kind => MetaM.run' do
    sideExt.add (← withReducible (DiscrTree.mkPath (← conclusion decl)), decl) kind }

/-! ## Marks on declarations of later files -/

/-- The parts that single declarations play in the tactics. -/
inductive Role
  /-- the rules for `∀ j, P j`, `fun j => f j`, `f j`, and `A j` for a matrix, on index types -/
  | forallEnum | lam | app | matrixApp
  /-- the rules from a number in unary to the number in binary, and back -/
  | binary | unary
  /-- the judgment that index types are listed, and the classes of rings and fields with efficient operations -/
  | enum | ring | field
  /-- the classes that `local_rules` makes implicit arguments -/
  | pace | space

/-- The declarations, by the constructor of `Role`. -/
initialize roleExt : SimpleScopedEnvExtension (Name × Name) (NameMap Name) ← registerTable

/-- `@[poly_role r]`: the declaration plays the part `Role.r`. -/
syntax (name := polyRole) "poly_role " ident : attr

initialize registerBuiltinAttribute {
  name := `polyRole
  descr := "a declaration that the tactic poly uses"
  add := fun decl stx kind => do
    let role := ``Role ++ stx[1].getId
    unless ((← getEnv).setExporting false).isConstructor role do throwError "poly_role: there is no {role}"
    roleExt.add (role, decl) kind }

/-- The declaration that plays the part `role`; the anonymous name, which no declaration has, if it is not imported. -/
def player {m : Type → Type} [Monad m] [MonadEnv m] (role : Name) : m Name :=
  return (roleExt.getState (← getEnv)).getD role .anonymous

/-- The judgments of `derive_poly`, by the type of the objects that they judge. -/
initialize judgeExt : SimpleScopedEnvExtension (Name × Name) (NameMap Name) ← registerTable

initialize registerBuiltinAttribute {
  name := `poly_judgment
  descr := "the judgment that derive_poly states for objects of the type of its subject"
  add := fun decl _ kind => MetaM.run' do
    let type ← forallTelescope (← getConstVal decl).type fun xs _ => do
      return (← inferType xs.back!).getForallBody.getAppFn.constName?
    let some type := type | throwError "poly_judgment: the type of the subject is no constant"
    judgeExt.add (type, decl) kind }

/-- A structure of propositions that `poly` does not open into its fields. -/
initialize atomAttr : TagAttribute ← registerTagAttribute `poly_atom "a judgment that poly does not open"

/-- The general rules that `local_rules` states for a judgment, in the order in which they are derived, and whether
`poly` finds them by the shape of the term. -/
initialize localExt : SimpleScopedEnvExtension (String × Bool) (Array (String × Bool)) ← registerListing _

/-- `@[local_rule]`, `@[local_rule poly]`: a rule in the namespace `QL.Local` that all judgments share. -/
syntax (name := localRule) "local_rule" (ppSpace &"poly")? : attr

initialize registerBuiltinAttribute {
  name := `localRule
  descr := "a rule that local_rules states for a judgment"
  add := fun decl stx kind => localExt.add (decl.getString!, !stx[1].isNone) kind }

end QL.PolyTac
