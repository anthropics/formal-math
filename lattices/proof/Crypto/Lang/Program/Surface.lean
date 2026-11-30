/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Crypto.Lang.Proc
public import Crypto.Lang.Program
public import Crypto.Lang.Program.Host

/-! # Syntax for layouts, whole programs and the answers of a host

`layout%` takes equations `e.eval n = k`, equations between structures of lengths, and homes for a part of a context
that is not listed; other lengths that do not mention the level `n` are constants. -/

namespace Crypto.Lang

open Lean
open Lean.Parser.Tactic (tacticSeq)

@[den] public theorem Homes.read_nil {n : ℕ} {b : Bool} (μ) : Homes.read (n := n) (b := b) .nil μ = () := rfl

attribute [den] Layout.readR Homes.read_len List.append_assoc

public section

/-- The last statement of `main%` and `clause%`: the place of the result. -/
scoped syntax (name := sReturn) "return " term (" by " tacticSeq)? : procStmt

/-- The layout that computes the sizes from the level `n`, given equations `e.eval n = k`. -/
scoped syntax:max (name := layoutTerm) "layout%" (" [" term,* "]")? : term

/-- A whole program: parameters, statements and `return`, with the layout found as by `layout%`. -/
scoped syntax (name := mainTerm) "main%" (" [" term,* "]")? (ppSpace procParam)* " => " procBlock : term

end

namespace Surface

open Meta Elab Term

public meta section

/-! ## Layouts -/

/-- A length expression with value `k` at `n`, and the proof, from facts `e.eval n = k`. -/
partial def reifyLen (n : Expr) (facts : Array (Expr × Expr × Expr)) (k : Expr) : MetaM (Expr × Expr) := do
  let atoms := (facts.map (·.2.1)).push n
  let params := atoms.flatMap fun a => (collectFVars {} a).fvarIds
  let eval (e : Expr) := mkApp2 (mkConst ``LenExpr.eval) e n
  let rec go (k : Expr) : MetaM (Expr × Expr) := do
    let done (e h : Expr) : Expr × Expr := (e, mkExpectedPropHint h (mkNatEq (eval e) k))
    let const := return done (mkApp (mkConst ``LenExpr.const) k) (← mkEqRefl k)
    unless params.any k.containsFVar do return ← const
    if k == n then return done (mkConst ``LenExpr.var) (← mkEqRefl k)
    for (e, k', h) in facts do
      if ← withReducibleAndInstances (isDefEq k k') then return done e h
    let isConst (x : Expr × Expr) := x.1.isAppOf ``LenExpr.const
    let unary (mk : Expr → Expr) (a : Expr) := do
      let x ← go a
      if isConst x then const else
      return done (mk x.1) (← mkCongrArg (← withLocalDeclD `x (mkConst ``Nat) fun y => do
        mkLambdaFVars #[y] (k.replace fun t => if t == a then y else none)) x.2)
    let binary (c : Name) (a b : Expr) := do
      let (x, y) := (← go a, ← go b)
      if isConst x && isConst y then const else
      return done (mkApp2 (mkConst c) x.1 y.1) (← mkCongr (← mkCongrArg k.appFn!.appFn! x.2) y.2)
    match_expr k with
    | HAdd.hAdd _ _ _ _ a b => binary ``LenExpr.add a b
    | HSub.hSub _ _ _ _ a b => binary ``LenExpr.sub a b
    | HMul.hMul _ _ _ _ a b => binary ``LenExpr.mul a b
    | HDiv.hDiv _ _ _ _ a b => unary (mkApp2 (mkConst ``LenExpr.div) · b) a
    | HPow.hPow _ _ _ _ a b => unary (mkApp2 (mkConst ``LenExpr.pow) · b) a
    | Nat.log2 a => unary (mkApp (mkConst ``LenExpr.log2)) a
    | words a => unary (mkApp (mkConst ``LenExpr.words)) a
    | LenExpr.eval e a => if a == n then return done e (← mkEqRefl k) else unary (mkApp2 (mkConst ``LenExpr.subst) e) a
    | _ =>
      if let some k' ← unfold? k then let x ← go k'; return ← if isConst x then const else pure (done x.1 x.2)
      if n.isFVar && k.containsFVar n.fvarId! then throwError "no length expression is known for{indentExpr k}"
      const
  go k

/-- The number of cells of a shape without the factors `1`, and the proof that it is the size. -/
partial def cells (s : Expr) : MetaM (Expr × Expr) := do
  let s' ← whnfShape s
  match_expr s' with
  | Shape.one => return (mkNatLit 1, ← mkEqRefl (mkNatLit 1))
  | Shape.vec n t =>
    if (← whnfShape t).isConstOf ``Shape.one then return (n, ← mkEqSymm (mkApp (mkConst ``Nat.mul_one) n))
    let (k, h) ← cells t
    return (mkNatMul n k, ← mkCongrArg (mkNatMul n k).appFn! h)
  | Shape.prod a b =>
    let ((k, h), (l, g)) := (← cells a, ← cells b)
    return (mkNatAdd k l, ← mkCongr (← mkCongrArg (mkNatAdd k l).appFn!.appFn! h) g)
  | _ => let k := mkApp (mkConst ``Shape.size) s; return (k, ← mkEqRefl k)

/-- The room for the stack of a layout that `layout%` finds. -/
def unbounded : Expr := mkApp2 (.const ``Top.top [0]) (.const ``ENat []) (.const ``instTopENat [])

/-- The layout of `R` and `W` at level `n`. -/
def mkLayout (n R W : Expr) (given : Array Syntax) : TermElabM Expr := do
  let given ← given.mapM fun h => withSynthesize (elabTerm h none)
  let equations ← given.flatMapM fun h => do
    let some (α, l, r) := (← instantiateMVars (← inferType h)).eq? | return #[]
    let some info := α.getAppFn.constName?.bind (getStructureInfo? (← getEnv)) | return #[(l, r, h)]
    info.fieldNames.mapM fun f => do
      let h ← mkCongrArg (← withLocalDeclD `x α fun x => do mkLambdaFVars #[x] (← mkProjection x f)) h
      return (← mkProjection l f, ← mkProjection r f, h)
  let facts ← equations.filterMapM fun (l, k, h) => do
    let some l ← whnfUntil l ``LenExpr.eval | return none
    return if l.appArg! == n then some (l.appFn!.appArg!, k, mkExpectedPropHint h (mkNatEq l k)) else none
  let homes (b : Bool) (Γ : Expr) : MetaM Expr := do
    let A := mkApp2 (mkConst ``Home) n (toExpr b)
    let (entries, rest) ← namedEntries Γ
    let last ← rest.elim (pure (mkApp (mkConst ``List.nil [0]) (mkConst ``Kind),
      mkApp2 (mkConst ``Args.nil [0]) (mkConst ``Kind) A)) fun Δ => do
        let type := mkApp3 (mkConst ``Args [0]) (mkConst ``Kind) A Δ
        let some σ ← given.findM? fun σ => do isDefEq (← inferType σ) type
          | throwError "no homes are given for{indentExpr Δ}"
        return (Δ, σ)
    Prod.snd <$> entries.foldrM (init := last) fun (_, kind) (Δ, σ) => do
      let home ← match ← VarKind.ofKind kind with
        | .nat k => let (e, h) ← reifyLen n facts k; pure (mkApp4 (mkConst ``Home.len) n k e h)
        | .data s =>
          let (k, hk) ← cells s
          let (e, h) ← reifyLen n facts k
          pure (mkApp5 (mkConst ``Home.mem) n (toExpr b) s e (mkExpectedPropHint (← mkEqTrans h hk)
            (mkNatEq (mkApp2 (mkConst ``LenExpr.eval) e n) (mkApp (mkConst ``Shape.size) s))))
        | _ =>
          let k ← mkFreshExprMVar (mkConst ``Nat)
          unless b && (← isDefEq kind (mkApp (mkConst ``Kind.idx) (mkNatAdd k (mkNatLit 1)))) do
            throwError "a variable of kind{indentExpr kind}\ncannot be laid out"
          instantiateMVars (mkApp2 (mkConst ``Home.counter) n k)
      return (mkApp3 (mkConst ``List.cons [0]) (mkConst ``Kind) kind Δ,
        mkApp6 (mkConst ``Args.cons [0]) (mkConst ``Kind) A kind Δ home σ)
  let w ← homes true W
  let roomy := mkApp5 (mkConst ``Homes.Room) n (toExpr true) W w unbounded
  let some h ← (given.push (mkConst ``True.intro)).findM? fun h => do isDefEq (← inferType h) roomy
    | throwError "no proof is given of{indentExpr roomy}"
  return mkApp7 (mkConst ``Layout.mk) n R W unbounded (← homes false R) w h

@[term_elab layoutTerm, inherit_doc layoutTerm]
def elabLayoutTerm : TermElab := fun stx expected? => do
  if let some t := expected? then
    let t ← whnfR t
    if t.isAppOfArity ``Layout 4 then discard (isDefEq t.appArg! unbounded)
  let t ← tryPostponeIfHasMVars expected? "the expected type must be known"
  let_expr Layout n R W _ := ← whnfR t | throwError "expected a term of type{indentExpr t}"
  mkLayout n R W stx[1][1].getSepArgs

/-! ## Programs and answers -/

/-- The width of a name, read off the definition of the interface. -/
partial def width (e : Expr) : MetaM Expr := do
  if [``QSig.inW, ``QSig.outW, ``Arity.inLen, ``Arity.outLen].any e.isAppOf then go e else pure e
where
  go (e : Expr) : MetaM Expr := do
    let e ← whnfCore e
    (← reduceField? e).elim (pure e) go

/-- The statements before `return`, the place that is returned and the proof that it is long enough. -/
def splitReturn (block : Syntax) : MacroM (Array Syntax × Syntax × Option Syntax) := do
  let stmts := block[0].getSepArgs
  let (``sReturn, #[_, place, proof]) := (stmts.back!.getKind, stmts.back!.getArgs)
    | Macro.throwErrorAt stmts.back! "expected `return`"
  return (stmts.pop, place, optional proof)

/-- The statements as a term. -/
def mkStmtTerm (ps : Array Syntax) (stmts : Array Syntax) : MacroM Term := do
  if stmts.isEmpty then `(Stmt.skip) else
  return ⟨mkNode ``stmtTerm #[mkAtom "stmt%", mkNullNode ps, mkNullNode, mkAtom "=>",
    mkNode ``procBlock #[mkNullNode (mkSepArray stmts (mkAtom ";"))]]⟩

@[macro mainTerm, inherit_doc mainTerm]
def expandMain : Macro := fun stx => do
  let #[_, facts, ps, _, block] := stx.getArgs | Macro.throwUnsupported
  let (stmts, place, _) ← splitReturn block
  -- The kinds are known from the body.
  let names := ps.getArgs.map fun p => if (paramParts p).2.1 then p else p.setArg 4 mkNullNode
  let result := mkNode ``placeTerm #[mkAtom "place%", mkNullNode names, mkAtom "=>", place]
  `({ body := $(← mkStmtTerm ps.getArgs stmts), result := $(⟨result⟩)
      layout := $(⟨mkNode ``layoutTerm #[mkAtom "layout%", facts]⟩) })

/-! ## Sizes -/

@[tactic sizeArgTac, inherit_doc sizeArgTac]
partial def evalSizeArg : Tactic.Tactic := fun _ => do
  let g := (← (← Tactic.getMainGoal).intros).2
  g.withContext do
    let t ← whnfR (← instantiateMVars (← g.getType))
    let_expr Sz R W k := t | sizeArg g
    let k ← Meta.transform k (pre := fun e => return .continue (← width e))
    g.assign <| ← M.run <| withParams #[] R W (Contexts.of #[] #[] #[]).Q.expr fun F => return (← reifySz k) F
  Tactic.replaceMainGoal []
where
  /-- The variable that holds the size, or a literal; by cases on the name if need be. -/
  sizeArg (g : MVarId) : TermElabM Unit := g.withContext do
    let t ← instantiateMVars (← g.getType)
    let_expr SizeArg R k := t | throwError "size_arg: unexpected goal{indentExpr t}"
    let sizes ← (← namedEntries R).1.zipIdx.filterMapM fun ((_, kind), i) => do
      return ((← whnfR kind).app1? ``Kind.nat).map (·, i)
    let lit := mkApp2 (mkConst ``SizeArg.lit) R k
    unless (varying (sizes.map (·.1))).any k.containsFVar do return ← g.assign lit
    let k ← width k
    if let some m@{ discrs := xs@#[.fvar _], .. } ← matchMatcherApp? k then
      let cases := { m with motive := ← mkLambdaFVars xs t, alts := #[] }.toExpr
      let (alts, _) ← forallMetaBoundedTelescope (← inferType cases) m.alts.size
      for alt in alts, n in m.altNumParams do
        alt.mvarId!.setType (← Core.betaReduce (← inferType alt))
        sizeArg (← alt.mvarId!.introN n).2
      return ← g.assign (mkAppN cases alts)
    let some (k', i) ← sizes.findM? (withReducibleAndInstances <| isDefEq k ·.1) | g.assign lit
    let v ← i.foldM (fun _ _ v => `(Var.s $v)) (← `(Var.z))
    g.assign (← elabTermEnsuringType (← `(SizeArg.var $v)) (mkApp2 t.getAppFn R k'))

end

end Surface

end Crypto.Lang
