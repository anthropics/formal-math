/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Crypto.Lang.Compile
public meta import Crypto.Lang.Tactic
public meta import Lean.Meta.Match.MatcherApp.Basic
public meta import Lean.Meta.Tactic.Cases
public meta import Lean.Meta.Closure
public import Crypto.Util.ByRecursor

/-! # Two statements with the same code

`same_code` leaves to the kernel what it can evaluate. Elsewhere it uses hypotheses `S.code = T.code`, a theorem
marked `code_rule` for two calls of one function, or splits on the name or condition at which evaluation stops, and
combines the results by congruence. -/

namespace Crypto.Lang

open Lean Meta Elab Tactic

namespace SameCode

public meta section

/-- The compiler. -/
def codeName : Name := ``Stmt.code

/-- What has been found so far. -/
structure Cache where
  /-- proofs for pairs of statements -/
  pairs : Std.HashMap (ExprStructEq × ExprStructEq) (Option Expr) := {}
  /-- for a type, whether its values have statements among their fields -/
  holds : NameMap Bool := {}

/-- The reader tells whether to check each step at once. -/
abbrev M := ReaderT Bool (StateRefT Cache MetaM)

/-- `a = b`, left to the kernel. -/
def byKernel (a b : Expr) : M Expr := do
  if ← read then
    unless ← ofExceptKernelException (Kernel.isDefEq (← getEnv) (← getLCtx) a b) do
      throwError "same_code: the terms{indentExpr a}\nand{indentExpr b}\ndiffer"
  return mkExpectedPropHint (← mkEqRefl a) (← mkEq a b)

/-- `S.code`, at the contexts in the type of `S`. -/
def stmtCode (S : Expr) : MetaM Expr :=
  return mkApp (mkAppN (mkConst codeName) (← whnfR (← inferType S)).getAppArgs) S

/-- The term is a piece of a program, not of code. -/
def isSyntax (e : Expr) : MetaM Bool := do
  let type ← whnfR (← inferType e)
  let some c := type.getAppFn.constName? | return false
  unless (`Crypto).isPrefixOf c && !(`Crypto.Asm).isPrefixOf c do return false
  (return (← whnfR (← inferType type)) == mkSort 2) <||>
    type.getAppArgs.anyM fun x => return (← inferType x).isConstOf `Crypto.Lang.Ctx

/-- The values of the type have statements among their fields. -/
partial def holdsStmt (type : Expr) : M Bool := do
  let some c := type.getForallBody.getAppFn.constName? | return false
  if let some b := (← get).holds.find? c then return b
  modify fun s => { s with holds := s.holds.insert c (c == ``Stmt) }
  let some (.inductInfo info) := (← getEnv).find? c | return false
  if c == ``Stmt then return true
  if !(`Crypto).isPrefixOf c || info.type.getForallBody.isProp then return false
  let b ← info.ctors.anyM fun k => do
    forallTelescope (← getConstInfo k).type fun xs _ => xs.anyM fun x => do holdsStmt (← inferType x)
  modify fun s => { s with holds := s.holds.insert c b }
  return b

/-- A variable that the match inspects, directly or under constructors. -/
partial def inspected? (m : MatcherApp) : MetaM (Option Expr) := m.discrs.findSomeM? go
where
  go (d : Expr) : MetaM (Option Expr) := do
    if d.isFVar then return if (← inferType d).isConstOf ``Nat then none else d
    let some c ← isConstructorApp? d | return none
    (d.getAppArgs.extract c.numParams).findSomeM? go

/-- The conditional or match at which evaluation stops, with the unfoldings that expose it. -/
abbrev Stuck := List (Expr × Expr) × Expr

@[inherit_doc Stuck] partial def stuck? (e₀ : Expr) : MetaM (Option Stuck) := do
  let e ← whnfFields e₀ isSyntax
  let after (e' sub : Expr) := return (← stuck? sub).map fun (l, c) => ((e₀, e') :: l, c)
  if e.isAppOfArity ``ite 5 || e.isAppOfArity ``dite 5 then
    return if ← isConstructorApp (← whnfD (e.getArg! 2)) then none else some ([(e₀, e)], e)
  if let some m ← matchMatcherApp? e then
    return ← if (← inspected? m).isSome then pure (some ([(e₀, e)], e)) else m.discrs.findSomeM? (after e)
  if let .proj _ _ x := e then return ← after e x
  if let some info ← e.getAppFn.constName?.bindM getProjectionFnInfo? then
    if let some x := e.getAppArgs[info.numParams]? then return ← after e x
  let some e' ← unfoldDefinition? e | return none
  after e' e'

/-- Unfolds a term until the statements in it appear as arguments of `Stmt.code`. -/
partial def expose (e : Expr) : StateRefT (Option Stuck) M Expr := do
  let e ← whnfFields e isSyntax
  if e.isAppOf codeName then return e
  if e.isLambda then return ← lambdaTelescope e fun xs b => do mkLambdaFVars xs (← expose b)
  let args ← e.getAppArgs.mapM fun x => return (x, ← inferType x)
  let note (x : Expr) := do if (← get).isNone then set (← stuck? x)
  if ← args.anyM (holdsStmt ·.2) then
    if (← matchMatcherApp? e).isNone then if let some e' ← unfoldDefinition? e then return ← expose e'
    for (x, type) in args do if ← holdsStmt type then note x
    return e
  mkAppN e.getAppFn <$> args.mapM fun (x, type) => do
    if type.getForallBody.isAppOf ``Asm.Code || type.isConstOf ``Asm.Block then return ← expose x
    if ← isSyntax x then note x
    return x

/-- The corresponding terms `S.code` in `a` and `b`, and `a` with variables in their place. -/
partial def abstractCodes (a b : Expr) : StateT (Array (Expr × Expr × Expr)) MetaM Expr := do
  if a == b || (a.find? (·.isConstOf codeName)).isNone then return a
  if a.isAppOfArity codeName 7 then
    unless b.isAppOfArity codeName 7 && !a.hasLooseBVars && !b.hasLooseBVars do return a
    let z := .fvar (← mkFreshFVarId)
    modify (·.push (z, a, b))
    return z
  match a, b with
  | .app f x, .app g y => return .app (← abstractCodes f g) (← abstractCodes x y)
  | .lam n t x i, .lam _ _ y _ => return .lam n t (← abstractCodes x y) i
  | _, _ => return a

/-- Replace the conditional `c` in `e` by the branch that `h` selects. -/
def selectBranch (e c h : Expr) (pos : Bool) : MetaM (Expr × (Expr → MetaM Expr)) := do
  let thm := if c.isAppOf ``ite then (if pos then ``if_pos else ``if_neg) else if pos then ``dif_pos else ``dif_neg
  let eq ← mkAppOptM thm #[c.getArg! 1, c.getArg! 2, h, c.getArg! 0, c.getArg! 3, c.getArg! 4]
  let body := e.replace fun t => if t == c then some (.bvar 0) else none
  let e' := body.instantiate1 (← inferType eq).appArg!.headBeta
  return (e', fun other => do
    let type ← inferType e
    let motive := .lam `z (c.getArg! 0) (mkApp3 (mkConst ``Eq [← getLevel type]) type body e') .default
    mkEqTrans (← mkEqNDRec motive (← mkEqRefl e') (← mkEqSymm eq)) other)

/-- Run `x` under more hypotheses. -/
def locally {α : Type} (x : M α) : M α := do
  let pairs := (← get).pairs
  try x finally modify ({ · with pairs })

/-- The statements that are direct parts of a constructor application. -/
def parts (S : Expr) : MetaM (Array Expr) := do
  let types := (← getConstInfo S.getAppFn.constName!).type
  let (l, _) := S.getAppArgs.foldl (init := (#[], types)) fun (l, t) x =>
    (if t.bindingDomain!.isAppOf ``Stmt then l.push x else l, t.bindingBody!)
  l.mapM stmtCode

mutual

/-- A proof of `a = b`. -/
partial def prove (a b : Expr) : M Expr := do (← terms a b).getDM (byKernel a b)

/-- A proof of `a = b` for terms made of codes; `none` if it can be left to the kernel. -/
partial def terms (a b : Expr) : M (Option Expr) := do
  if a == b then return none
  let goal ← mkEq a b
  Option.map (mkExpectedPropHint · goal) <$> do
    if a.isAppOfArity codeName 7 && b.isAppOfArity codeName 7 then return ← codes a b
    let type ← whnfD goal.appFn!.appFn!.appArg!
    if let .forallE x α _ _ := type then
      return ← withLocalDeclD x α fun x => do
        (← terms (a.beta #[x]) (b.beta #[x])).mapM fun h => do mkFunExt (← mkLambdaFVars #[x] h)
    if type.isAppOf ``Prod || type.isAppOf ``Asm.Site then
      let (a, b, n) := (← whnfD a, ← whnfD b, type.getAppNumArgs)
      if ← isConstructorApp a <&&> isConstructorApp b then
        return ← congruent (mkAppN a.getAppFn (a.getAppArgs.extract 0 n)) b ((a.getAppArgs.zip b.getAppArgs).extract n)
    let ((a, s), (b, t)) := (← (expose a).run none, ← (expose b).run none)
    let some pf ← split goal a b s t | abstracted a b
    return pf

/-- `f x₁ … = b` from `xᵢ = yᵢ` and `f y₁ … = b`. -/
partial def congruent (f b : Expr) (l : Array (Expr × Expr)) : M (Option Expr) := do
  let hs ← l.mapM fun (x, y) => terms x y
  if hs.all (·.isNone) then return none
  let pf ← (l.zip hs).foldlM (fun h ((x, y), hx) => do mkCongr h (← hx.getDM (byKernel x y))) (← mkEqRefl f)
  mkEqTrans pf (← byKernel (mkAppN f (l.map (·.2))) b)

/-- Compare the statements in `a` and `b`, and the rest by the kernel. -/
partial def abstracted (a b : Expr) : M (Option Expr) := do
  let (f, l) ← (abstractCodes a b).run #[]
  let F ← l.foldrM (fun (z, x, _) f => return .lam `c (← inferType x) (f.abstract #[z]) .default) f
  congruent F b (l.map (·.2))

/-- By cases on the variable or the condition at which the evaluation of `a` and `b` stops. -/
partial def split (goal a b : Expr) : Option Stuck → Option Stuck → M (Option Expr)
  | some s, t => do
    if let some x ← (← matchMatcherApp? s.2).bindM (inspected? ·) then
      let g ← mkFreshExprMVar goal
      for s in ← g.mvarId!.cases x.fvarId! do
        s.mvarId.withContext <| locally do
          if let some e ← s.fields.findM? fun e => return (← whnfD (← inferType e)).isConstOf ``Empty then
            return ← discard (s.mvarId.cases e.fvarId!)
          let t ← instantiateMVars (← s.mvarId.getType)
          modify ({ · with pairs := {} })
          s.mvarId.assign (← prove t.appFn!.appArg! t.appArg!)
      return ← instantiateMVars g
    let some t := t | return none
    let c := s.2.getArg! 1
    unless ← pure (t.2.getAppFn.constName == s.2.getAppFn.constName) <&&> isDefEq c (t.2.getArg! 1) do return none
    let exhibit (l : List (Expr × Expr)) (e : Expr) :=
      l.foldl (fun e (x, y) => e.replace fun u => if u == x then y else none) e
    let branch (pos : Bool) : M Expr := withLocalDeclD `h (if pos then c else mkNot c) fun h => do
      let ((a', ha), (b', hb)) := (← selectBranch (exhibit s.1 a) s.2 h pos, ← selectBranch (exhibit t.1 b) t.2 h pos)
      mkLambdaFVars #[h] (← ha (← mkEqSymm (← hb (← mkEqSymm (← locally (prove a' b'))))))
    mkAppOptM ``dite #[goal, c, s.2.getArg! 2, ← branch true, ← branch false]
  | none, _ => pure none

/-- `terms` for `S.code = T.code`. -/
partial def codes (a b : Expr) : M (Option Expr) := do
  if let some pf := (← get).pairs.get? (⟨a.appArg!⟩, ⟨b.appArg!⟩) then return pf
  let pf ← step a.appArg! b.appArg!
  modify fun c => { c with pairs := c.pairs.insert (⟨a.appArg!⟩, ⟨b.appArg!⟩) pf }
  return pf
where
  step (S T : Expr) : M (Option Expr) := do
    let (cS, cT) := (← isConstructorApp S, ← isConstructorApp T)
    if cS && cT then
      unless S.getAppFn == T.getAppFn do throwError "same_code: {S.getAppFn} against {T.getAppFn}"
      if S.isAppOf ``Stmt.prim then
        let code (S : Expr) := mkAppN (mkConst ``Prim.code) S.getAppArgs
        return ← terms (code S) (code T)
      let pairs := (← parts S).zip (← parts T)
      unless ← read <||> pairs.anyM fun (x, y) => (·.isSome) <$> terms x y do return none
      let unfold (S : Expr) : MetaM (Expr × Expr) := do
        let eqn := mkAppN (mkConst (eqnName codeName S.getAppFn.constName!)) S.getAppArgs
        let .forallE _ α t _ ← inferType eqn | unreachable!
        let r := .lam `E α t.appArg! .default
        return (r, mkExpectedPropHint (← mkFunExt eqn) (← mkEq (← stmtCode S) r))
      let ((x, hx), (y, hy)) := (← unfold S, ← unfold T)
      return ← mkEqTrans hx (← mkEqTrans (← (← abstracted x y).getDM (byKernel x y)) (← mkEqSymm hy))
    let goal ← mkEq (← stmtCode S) (← stmtCode T)
    let apply (thm : Expr) : M (Option Expr) := do
      let (xs, _, t) ← forallMetaTelescope (← inferType thm)
      unless ← withReducibleAndInstances (isDefEq t goal) do return none
      for x in xs do
        unless ← x.mvarId!.isAssigned do
          x.mvarId!.assign <| ← forallTelescope (← instantiateMVars (← inferType x)) fun ys t => do
            mkLambdaFVars ys (← locally (prove t.appFn!.appArg! t.appArg!))
      instantiateMVars (mkAppN thm xs)
    for d in ← getLCtx do
      let t := d.type.getForallBody
      if t.isEq && t.appArg!.isAppOf codeName && !d.isImplementationDetail then
        if let some pf ← apply d.toExpr then return pf
    -- A list of statements of known length is evaluated.
    let known := S.isApp && S.appArg!.isAppOf ``List.ofFn && !(S.appArg!.getArg! 1).hasFVar
    if let (.const f _, true) := (S.getAppFn, T.getAppFn.constName? == S.getAppFn.constName? && !known) then
      for thm in codeRuleExt.getState (← getEnv) do
        if (← getConstInfo thm).type.getForallBody.appArg!.appArg!.isAppOf f then
          if let some pf ← apply (mkConst thm) then return pf
    let unfold (c : Bool) (S : Expr) : M (Option Expr) := do
      if c then return none
      let S' ← whnfFields S
      if S' == S then (if (← matchMatcherApp? S).isSome then pure none else unfoldDefinition? S) else pure S'
    match ← unfold cS S, ← unfold cT T with
    | none, none => split goal goal.appFn!.appArg! goal.appArg! (← stuck? S) (← stuck? T)
    | S', T' => step (S'.getD S) (T'.getD T)

end

end

end SameCode

/-- Proves that two programs have the same code; `same_code?` reports the step that fails. -/
scoped syntax (name := sameCode) ("same_code" <|> "same_code?") : tactic

@[tactic sameCode, inherit_doc sameCode] public meta def evalSameCode : Tactic := fun stx => do
  evalTactic (← `(tactic| intros))
  withMainContext do
    let some (_, a, b) := (← instantiateMVars (← getMainTarget)).consumeMData.eq?
      | throwError "same_code: the goal is not an equation"
    let check := stx[0][0].getAtomVal != "same_code"
    let pf ← withoutExporting <| withAtLeastTransparency .default ((SameCode.prove a b check).run' {})
    let env ← getEnv
    let pf ← tryCatchRuntimeEx (mkAuxTheorem (← mkEq a b) (← instantiateMVars pf) (zetaDelta := true)) fun e => do
      setEnv env; throw e
    closeMainGoal `same_code pf false

namespace Stmt

/-! ## Congruences for `same_code` -/

variable {Ω Ξ : Type} {Θ : QSig Ω Ξ} {R W : Ctx} {Q : List Shape}
  {Θ' : QSig Ω Ξ} {R' W' : Ctx} {Q' : List Shape} {c : Prop} {i j : Decidable c}

@[code_rule] public theorem code_ite_congr {s t : Stmt Θ R W Q} {s' t' : Stmt Θ' R' W' Q'} (pos : c → s.code = s'.code)
    (neg : ¬c → t.code = t'.code) : (@_root_.ite _ c i s t).code = (@_root_.ite _ c j s' t').code := by
  by_cases h : c <;> simp [*]

@[code_rule] public theorem code_unroll_congr {n : ℕ} {f : Fin n → Stmt Θ R W Q} {g : Fin n → Stmt Θ' R' W' Q'}
    (h : ∀ i, (f i).code = (g i).code) : (seqs (.ofFn f)).code = (seqs (.ofFn g)).code := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have := ih fun i => h i.succ
    cases n <;> simp only [List.ofFn_succ, List.ofFn_zero, seqs] at this ⊢
    exacts [h 0, funext fun E => by rw [code, code, h 0, this]]

end Stmt

end Crypto.Lang
