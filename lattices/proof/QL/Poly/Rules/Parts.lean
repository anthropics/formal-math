/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Poly.Rules.Repeated
public import QLMeta.Rule

/-! # Rules that hold of a judgment because they hold of each of its parts

`carry` takes a statement to computed situations, `join` puts it together from two cases; both follow `∀`, `∃`, fields
and definitions down to judgments that have the rule. -/

public section

namespace QL.Local

variable {Γ : Ctx} {T : Γ.ι → Sort*} {R R' : Γ.ι → Prop} {c : Γ.ι → BinaryTree}

theorem pointwise {B : Γ.ι → Prop} (hR : ∀ i, R i ∨ R' i) (h : ∀ p : (Γ.sub R).ι, B p.1)
    (h' : ∀ p : (Γ.sub R').ι, B p.1) (i) : B i := (hR i).elim (h ⟨i, ·⟩) (h' ⟨i, ·⟩)

/-- The witnesses in two cases that exclude each other are parts of one family. -/
theorem exists_of_cases {G : (∀ i, T i) → Prop} {A : (∀ p : (Γ.sub fun i => c i ≠ .nil).ι, T p.1) → Prop}
    {B : (∀ p : (Γ.sub fun i => c i = .nil).ι, T p.1) → Prop} (h : ∃ u, A u) (h' : ∃ v, B v)
    (both : ∀ s : ∀ i, T i, A (fun p => s p.1) → B (fun p => s p.1) → G s) : ∃ s, G s := by
  classical
  obtain ⟨u, hu⟩ := h
  obtain ⟨v, hv⟩ := h'
  let s i := if e : c i = .nil then v ⟨i, e⟩ else u ⟨i, e⟩
  have yes p : u p = s p.1 := by simp only [s, dite_eq_right p.2]
  have no p : v p = s p.1 := by simp only [s, dite_eq_left p.2]
  exact ⟨s, both s (funext yes ▸ hu) (funext no ▸ hv)⟩

theorem le_node (hR : TellsApart c R R') : (Γ.sub fun i => c i ≠ .nil).Le (Γ.sub R) fun p => ⟨p.1, hR.node p.2⟩ :=
  Ctx.Le.refl.sub.toSub _

theorem le_leaf (hR : TellsApart c R R') : (Γ.sub fun i => c i = .nil).Le (Γ.sub R') fun p => ⟨p.1, hR.leaf p.2⟩ :=
  Ctx.Le.refl.sub.toSub _

end QL.Local

public meta section

namespace QL.Local

open Lean Meta Terms PolyTac

/-- From `o : Δ₀.Le Γ₀ φ` to `Δ.Le Γ _`, where `Δ` extends `Δ₀` as `Γ` extends `Γ₀`. -/
partial def extend (o Δ Γ : Expr) : MetaM Expr := do
  if Γ == (← inferType o).getArg! 1 then return o
  let (some Δ', some Γ') := (← layer? Δ, ← layer? Γ) | throwError "local_rules: unexpected context {Γ}"
  let (new, old) := (Δ'.getAppArgs.map some, Γ'.getAppArgs.map some)
  let o ← extend o (Δ'.getArg! 0) (Γ'.getArg! 0)
  let below (rule : Name) := mkAppOptM rule (#[new[0]!, old[0]!] ++ new[1:] ++ #[none, some o])
  let above (rule : Name) (args : Array (Option Expr)) := mkAppOptM rule (#[old[0]!, some Δ] ++ old[1:] ++ args)
  let known ← family Δ (pure <| condition Γ' ·)
  if isSub Γ' then above ``Ctx.Le.toSub #[none, ← below ``Ctx.Le.sub, known]
  else
    let object ← family Δ (pure <| newest ·)
    above ``Ctx.Le.cut #[none, ← below ``Ctx.Le.ext, object, ← mkAppOptM ``Poly.var new, known]

/-- For `o : Δ.Le Γ φ`: the argument of the type `type` over `Γ` that comes from the argument `x` over `Δ`. -/
partial def back (o x type : Expr) : MetaM Expr := do
  let own ← inferType x
  if ← withReducible (isDefEq own type) then return x
  if let .forallE n d b info := type then
    return ← withLocalDecl n info d fun y => do mkLambdaFVars #[y] (← back o (mkApp x y) (b.instantiate1 y))
  if type.isAppOf ``Ctx.Le then return ← mkAppM ``Ctx.Le.trans #[x, ← extend o (own.getArg! 1) (type.getArg! 1)]
  unless type.isAppOf ``Ctx.ι do throwError "local_rules: unexpected argument{indentExpr type}"
  return (← inferType (← extend o own.appArg! type.appArg!)).appArg!.beta #[x]

/-- The rule `n` at the hypotheses `hyps` as a proof of `goal`, if there is such a rule. -/
def applied (n : Name) (hyps : MetaM (Array Expr)) (goal : Expr) (goalFirst := false) : MetaM (Option Expr) :=
  observing? do
    let rule ← openedConst n
    if goalFirst then guard (← isDefEq rule.concl goal)
    for arg in rule.explicit, hyp in ← hyps do guard (← isDefEq arg hyp)
    guard (← isDefEq rule.concl goal)
    synthAppInstances n default rule.args rule.infos false false
    let proof ← instantiateMVars rule.proof
    guard !proof.hasExprMVar
    return proof

/-- The statement without redexes and annotations. -/
def plain (type : Expr) : MetaM Expr := return (← Core.betaReduce type).cleanupAnnotations

mutual

/-- For `o : Δ.Le Γ φ`: the object of the type `goal` over `Δ` that comes from `h : type` over `Γ`. A judgment passes
by its rule `r` or else by its rule `le`, anything else part by part. -/
partial def carry (r : Name) (o h goal : Expr) (type? : Option Expr := none) : MetaM Expr := do
  let (type, goal) := (← plain (← type?.getDM (inferType h)), ← plain goal)
  if ← withReducible (isDefEq type goal) then return h
  let contexts ← (goal.getAppArgs.zip type.getAppArgs).findM? (isCtx ·.1)
  let (some (Δ, Γ), .const K _) := (contexts, type.getAppFn) | byParts r o h type goal
  if r != `le then if let some proof ← applied (K ++ r) (pure #[h]) goal then return proof
  (← applied (K ++ `le) (return #[h, ← extend o Δ Γ]) goal).getDM (byParts r o h type goal)

/-- `carry` under `∀` and `∃`, for the fields of a structure, and for the body of a definition. -/
partial def byParts (r : Name) (o h type goal : Expr) : MetaM Expr := do
  if let (.forallE _ d _ _, .forallE n d' b info) := (type, goal) then
    return ← withLocalDecl n info d' fun x => do
      mkLambdaFVars #[x] (← carry r o (h.beta #[← back o x d]) (b.instantiate1 x))
  if let (some (α, p), some (α', p')) := (type.app2? ``Exists, goal.app2? ``Exists) then
    return ← unpacking α p h goal fun w hw => do
      let w' ← carry r o w α'
      packing α' p' w' (← carry r o hw (p'.beta #[w']))
  if isStructure (← getEnv) (headName type) then
    let fields ← fieldsOf (headName type) h
    return ← fieldwise goal fun i => carry r o fields[i]!
  let (some type', some goal') := (← unfoldDefinition? type, ← unfoldDefinition? goal)
    | throwError "local_rules: no rule for the part{indentExpr type}"
  carry r o h goal' type'

end

/-- The context of a judgment, or the one over whose situations a statement is made. -/
def context? (e : Expr) : MetaM (Option Expr) := do
  if let .forallE _ d _ _ := e then return if d.isAppOf ``Ctx.ι then some d.appArg! else none
  ctxOf? e

/-- The proof of `goal` from `h` and `h'`, which state it in the two cases `hR` of the test `hc`. A judgment holds by
its rule `cond` or `cases`, anything else part by part. -/
partial def join (hc hR h h' goal : Expr) : MetaM Expr := do
  let goal ← plain goal
  let (Γ, c) := ((← inferType hc).getArg! 0, (← inferType hc).getArg! 1)
  let type (h : Expr) := do plain (← inferType h)
  if ← withReducible (isDefEq (← type h) goal) then return h
  let cover ← mkAppM ``TellsApart.cover #[hR]
  if let some Δ ← context? goal then
    unless ← withReducible (isDefEq Δ Γ) do
      let some Δ ← layer? Δ | throwError "local_rules: unexpected context {Δ}"
      let moved (h : Expr) := do
        let some (some Θ) ← (← context? (← type h)).mapM layer? | throwError "local_rules: no context"
        let o ← mkAppOptM ``Ctx.Le.swap ((Δ.getAppArgs.push ((Θ.getArg! 0).getArg! 1)).map some)
        if goal.isForall then
          return ← family ((← inferType o).getArg! 0) fun p => return mkApp h ((← mapOf o).beta #[p])
        (← applied (headName goal ++ `le) (pure #[h, o]) (← mkFreshExprMVar none)).getDM failure
      let test ← mkAppOptM ``Computes.weaken ((Δ.getAppArgs ++ #[c, hc]).map some)
      return ← join test (← family Δ fun p => return mkApp hR (beneath Δ p)) (← moved h) (← moved h') goal
    if let .forallE n d b info := goal then
      return ← mkAppOptM ``pointwise #[Γ, none, none, Expr.lam n d b info, cover, h, h']
    for (r, hyps) in [(`cond, #[hc, hR, h, h']), (`cases, #[cover, h, h'])] do
      if let some proof ← applied (headName goal ++ r) (pure hyps) goal (goalFirst := true) then return proof
  if let .forallE n d b info := goal then
    return ← withLocalDecl n info d fun x => do
      mkLambdaFVars #[x] (← join hc hR (mkApp h x) (mkApp h' x) (b.instantiate1 x))
  if let some (W, G) := goal.app2? ``Exists then
    let narrow (rule : Name) (h : Expr) := do
      let o ← mkAppOptM rule #[Γ, none, none, none, hR]
      let (narrow, wide) := (((← inferType o).getArg! 0).appArg!, ((← inferType o).getArg! 1).appArg!)
      if wide.isFVar then carry `le o h ((← type h).replaceFVar wide narrow) else return h
    let (h, h') := (← narrow ``le_node h, ← narrow ``le_leaf h')
    let (A, B) := ((← type h).appArg!, (← type h').appArg!)
    let .forallE n d T info := W | throwError "local_rules: the witness is not a family{indentExpr W}"
    let rule ← mkAppOptM ``exists_of_cases #[Γ, Expr.lam n d T info, c, G, A, B, h, h']
    let both ← forallBoundedTelescope (← inferType rule).bindingDomain! (some 3) fun xs goal => do
      mkLambdaFVars xs (← join hc (← mkAppM ``TellsApart.self #[c]) xs[1]! xs[2]! goal)
    return mkApp rule both
  if isStructure (← getEnv) (headName goal) then
    let (fields, fields') := (← fieldsOf (headName goal) h, ← fieldsOf (headName goal) h')
    return ← fieldwise goal fun i => join hc hR fields[i]! fields'[i]!
  let unfold (h : Expr) := do mkExpectedTypeHint h (← unfoldDefinition (← type h))
  join hc hR (← unfold h) (← unfold h') (← unfoldDefinition goal)

end QL.Local
