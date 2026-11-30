/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Crypto.Lang.Surface.Syntax
public import Crypto.Lang.Surface.Call
public import Crypto.Lang.Tactic

/-! # The elaboration of procedures -/

namespace Crypto.Lang

open Lean

namespace Surface

open Meta Elab Term

public meta section

/-! ## Kinds -/

/-- The head identifier and the arguments of an application. -/
def headArgs (stx : Syntax) : Name × Array Syntax :=
  if stx.isOfKind ``Lean.Parser.Term.app then (stx[0].getId.eraseMacroScopes, stx[1].getArgs)
  else (stx.getId.eraseMacroScopes, #[])

/-- Elaborate a shape. -/
partial def elabShape (stx : Syntax) : M Expr := withRef stx do
  match stx with
  | `(($s)) => elabShape s
  | `($a × $b) => return mkApp2 (mkConst ``Shape.prod) (← elabShape a) (← elabShape b)
  | _ => match headArgs stx with
    | (`word, #[]) | (`qubit, #[]) => return mkConst ``Shape.one
    | (`vec, #[n]) => return mkApp2 (mkConst ``Shape.vec) (← elabLean n (mkConst ``Nat)) (mkConst ``Shape.one)
    | (`vec, #[n, s]) => return mkApp2 (mkConst ``Shape.vec) (← elabLean n (mkConst ``Nat)) (← elabShape s)
    | _ => elabLean stx (mkConst ``Shape)

/-- Elaborate a kind. -/
def elabKind (stx : Syntax) : M VarKind := withRef stx do
  match headArgs stx with
  | (`idx, #[m]) => return .idx (← elabLean m (mkConst ``Nat))
  | (`bits, #[m]) => VarKind.ofKind (mkApp (mkConst ``Kind.bits) (← elabLean m (mkConst ``Nat)))
  | _ => try return .data (← elabShape stx) catch e =>
    try VarKind.ofKind (← elabLean stx (mkConst ``Kind)) catch _ => throw e

/-! ## Statements -/

/-- The last part of an optional group, if it is there. -/
def optional (group : Syntax) : Option Syntax := group.getArgs.back?

/-- `e`, in which `h : i < n`, as a function on `Fin n`. -/
def overFin (name : Name) (n i h e : Expr) : Expr :=
  .lam name (mkApp (mkConst ``Fin) n) ((e.abstract #[i, h]).instantiateRev
    #[mkApp2 (mkConst ``Fin.val) n (.bvar 0), mkApp2 (mkConst ``Fin.isLt) n (.bvar 0)]) .default

/-- Run `k` with `name` as an abbreviation of `val`. -/
def withAbbrev {α : Type} (name : Name) (type val : Expr) (k : M α) : M α :=
  withLetDecl name type val fun x => withReader (fun s => { s with lets := s.lets.push x.fvarId! }) k

/-- Run `k` with the names in a pattern as abbreviations of the components of `val`. -/
partial def withPattern {α : Type} (pat : Syntax) (val : Expr) (k : M α) : M α := do
  match pat with
  | `($x:ident) => withAbbrev x.getId (← whnfR (← inferType val)) val k
  | `(_) => k
  | `(($a, $b)) => withPattern a (← mkAppM ``Prod.fst #[val]) (withPattern b (← mkAppM ``Prod.snd #[val]) k)
  | `(($a, $b, $cs,*)) =>
    withPattern a (← mkAppM ``Prod.fst #[val]) (withPattern (← `(($b, $cs,*))) (← mkAppM ``Prod.snd #[val]) k)
  | _ => throwErrorAt pat "expected a name or a tuple of names"

/-- Run `k` with a variable for each pattern. -/
def withBound {α : Type} (l : List (Syntax × Arg)) (k : Array PVar → M α) (acc : Array PVar := #[]) : M α := do
  match l with
  | [] => k acc
  | (pat, a) :: l =>
    let name ← if pat.isIdent then pure pat.getId else mkFreshUserName `x
    withVar name a.kind (← a.kind.type) (a.place.any (·.root.writable)) fun v =>
      if pat.isIdent then withBound l k (acc.push v) else withPattern pat (.fvar v.id) (withBound l k (acc.push v))

/-- Record the names of the variables of the procedure `decl`. -/
def recordNames (decl : Name) (F : Contexts) : MetaM Unit :=
  modifyEnv (varNamesExt.insert · decl <| #[F.R, F.W].map fun Γ =>
    Γ.vars.toArray.map fun v => if v.kind matches .nat _ then .anonymous else v.name)

/-- Define the program `s` under the label, if there is one. -/
def define (label : Syntax) (s : Emit) (F : Contexts) : M Expr := do
  let some #[doc, id, _] := (optional label).map (·.getArgs) | return s F
  let some decl ← getDeclName? | throwError "a label needs an enclosing declaration"
  let name := decl ++ id.getId
  let e ← instantiateMVars (s F)
  if e.hasExprMVar then throwError "the body has metavariables:{indentExpr e}"
  let e ← mkAuxDefinition name (← instantiateMVars ((← frameType) F)) (← abstractNestedProofs e)
    (logCompileErrors := false)
  recordNames name F
  enableRealizationsForConst name
  addDeclarationRangesFromSyntax name id
  if let some doc := optional doc then addDocString name .missing ⟨doc⟩
  return e

/-- The arguments for a block, and the block over the variables it binds and captures. -/
def closeBody (bound : Array (Syntax × Arg)) (body : M (Contexts → M Expr)) :
    M (Array Arg × Array Arg × Array Arg × Expr) := do
  let outer := (← read).vars
  let ((vs, s), u) ← usage (withBound bound.toList fun vs => return (vs, ← body))
  let captured := (outer ++ (← cachedSizes).map (·.var)).filter fun v => u.read.contains v.id || u.written.contains v.id
  modify (·.add (.ofArray (captured.map (·.id))) (often := true))
  let sizes := captured.filter (·.kind matches .nat _)
  let all := (vs.zip (bound.map (·.2))).filter (fun (v, a) => !a.isIndex || u.read.contains v.id) ++
    (captured.filter (!·.kind matches .nat _) ++ sizes).map fun v => (v, .of { root := v })
  let (q, rest) := all.partition (·.1.kind matches .wires _)
  let (w, r) := rest.partition (u.written.contains ·.1.id)
  for (_, a) in w do markWritten a.place.get!.root
  return (r.map (·.2), w.map (·.2), q.map (·.2), ← s (Contexts.of (r.map (·.1)) (w.map (·.1)) (q.map (·.1))))

/-- The last argument of `f`, a proof, by the tactic `tac`. -/
def applyProof (f : Expr) (tac : Syntax) : M Expr := withRef tac do
  let .forallE _ type _ _ ← inferType f | unreachable!
  return mkApp f (← withoutVars (elabLean (← `(by $(⟨tac⟩):tacticSeq)) type))

/-- The condition of a loop. -/
def loopCond (stx : Syntax) : M Emit := withRef stx <| inner do
  let c ← reifyCond (← elabLean stx (mkSort 0))
  unless (← get).temps.isEmpty do throwError "the condition of a loop cannot declare variables"
  return c

/-- A test, with `∧` and `∨` as nested tests. -/
partial def mkIte (c : Expr) (s t : Emit) : M Emit := do
  match_expr c with
  | And a b => mkIte a (← mkIte b s t) t
  | Or a b => mkIte a s (← mkIte b s t)
  | _ => let c ← reifyCond c; stmt ``Stmt.ite fun F => #[c F, s F, t F]

mutual

/-- Elaborate a block. -/
partial def elabBlock (stx : Syntax) : M Emit := inner (elabStmts stx[0].getSepArgs.toList)

/-- Elaborate statements; a declaration's scope is the rest of the block. -/
partial def elabStmts : List Syntax → M Emit
  | [] => stmt ``Stmt.skip fun _ => #[]
  | s :: rest => withRef s do
    let declare (name : Name) (kind : VarKind) (writable : Bool) (e : M Emit) : M Emit := declaringTemps do
      let e ← e
      inner <| withVar name kind (← kind.type) writable fun v => do
        let body ← if kind matches .nat _ then cachingSizes #[v.id] false (elabStmts rest) else elabStmts rest
        if writable then stmt ``Stmt.letW fun F => #[kind.toExpr, e F, body { F with W := F.W.push v }]
        else letR v e body
    match s.getKind, s.getArgs with
    | ``sVar, #[_, x, kind, value] =>
      let kind ← (optional kind).elim (pure (.data (mkConst ``Shape.one))) elabKind
      declare x.getId kind true (elabExp kind ((optional value).getD .missing) true)
    | ``sLet, #[_, x, kind, _, value] =>
      if let some kind := optional kind then
        let kind ← elabKind kind
        return ← declare x.getId kind false (elabExp kind value true)
      let e ← elabLean value none
      let type ← inferType e
      if ← isStatic e then return ← withPattern x e (elabStmts rest)
      if ← isWord type then
        return ← declare x.getId (.data (mkConst ``Shape.one)) false do
          let word ← reifyWord e
          return fun F => F.app ``Exp.word #[word F]
      let (p?, u) ← usage do if ← isNat type then discard (reifyNat e); pure none else some <$> reifyPlace e
      if (← read).vars.any fun v => v.writable && u.read.contains v.id && !p?.any (·.root.id == v.id) then
        throwError "an abbreviation cannot read writable variables; give a kind, or use `with`"
      match p? with
      | some p =>
        if x.isIdent then withAbbrev x.getId (← p.kind.type) e (elabStmts rest) else withPattern x e (elabStmts rest)
      | none => withPattern x e (elabStmts rest)
    | _, _ =>
      let a ← declaringTemps (elabStmt s)
      if rest.isEmpty then return a
      let b ← elabStmts rest
      stmt ``Stmt.seq fun F => #[a F, b F]

/-- Elaborate a statement that declares nothing. -/
partial def elabStmt (s : Syntax) : M Emit := do
  let type ← frameType
  let labelled (label block : Syntax) : M (Contexts → M Expr) := define label <$> branch (elabBlock block)
  let invoke (bound : Array (Syntax × Arg)) (body : M (Contexts → M Expr)) : M Emit := do
    let (r, w, q, body) ← closeBody bound body
    mkInvoke r w q body
  match s.getKind, s.getArgs with
  | ``sCall, #[head, args] =>
    match head.getId.eraseMacroScopes, args.getArgs with
    | `skip, #[] => elabStmts []
    | `ask, #[o, p] => elabAsk o p
    | f, args => (← elabGate f args).getDM <|
      if let (`qask, #[o, q]) := (f, args) then elabQask o q else elabCall ⟨head⟩ args
  | ``sSet, #[p, _, e] =>
    let p ← reifyPlace (← elabLean p none)
    markWritten p.root
    let e ← elabExp p.kind e false
    stmt ``Stmt.set fun F => #[p.kind.toExpr, p.emit F.W F, e F]
  | ``sMeasure, #[p, _, _, q] =>
    let p ← elabArg (.data (mkConst ``Shape.one)) true p
    markWritten p.place.get!.root
    let q ← elabArg (.wires (mkConst ``Shape.one)) true q
    stmt ``Stmt.measure fun F => #[p.place.get!.emit F.W F, q.place.get!.wires F]
  | ``sIf, #[_, name, c, _, pos, neg] =>
    let c ← elabLean c (mkSort 0)
    let (pos, neg) := (elabBlock pos, (optional neg).elim (elabStmts []) elabBlock)
    let name := name.getArgs[0]?.map (·.getId)
    unless ← isLiteral c do
      if name.isNone then return ← mkIte c (← branch pos) (← branch neg)
      throwError "only a condition known at compile time can be named; see `if let`"
    let dec ← synthInstance (mkApp (mkConst ``Decidable) c)
    let under (c : Expr) (b : M Emit) : M Emit := name.elim (branch b) fun h => withLocalDeclD h c fun x => do
      let b ← branch b #[x.fvarId!]
      return fun F => .lam h c ((b F).abstract #[x]) .default
    let (a, b) := (← under c pos, ← under (mkNot c) neg)
    return fun F => mkApp5 (mkConst (if name.isNone then ``ite else ``dite) [2]) (type F) c dec (a F) (b F)
  | ``sFor, #[label, _, vars, stop, _, block] =>
    let mut count : Option Expr := none
    let mut bound := #[]
    for b in vars.getSepArgs do
      let #[x, _, t] := b.getArgs | throwUnsupportedSyntax
      let (up, t) := match headArgs t with | (`rev, #[t]) => (false, t) | _ => (true, t)
      let t := match t with | `(($t)) => t.raw | _ => t
      let (n, a) ← withRef b do
        if let (`range, #[k]) := headArgs t then
          let n ← count.getDM (elabLean k (mkConst ``Nat))
          unless ← isDefEq n (← elabLean k (mkConst ``Nat)) do throwError "expected the range{indentExpr n}"
          if ← isLiteral n then markLiteral n
          let small ← flag (mkNatLT n two64)
          return (n, { kind := .idx n, isIndex := true, other := (·.app ``ReadArg.index (#[n, toExpr up] ++ small)) })
        let p ← reifyPlace (← elabLean t none)
        let_expr Shape.vec m u := ← p.shape | throwError "not a vector"
        let n := count.getD m
        if ← isLiteral n then markLiteral n
        let p ← p.cast (mkApp2 (mkConst ``Shape.vec) n u)
        let kind := if p.kind matches .wires _ then .wires u else .data u
        return (n, ({ kind, place := p, cursor := some (up, ← reifyStride n u) } : Arg))
      count := n
      bound := bound.push (x, a)
    let test ← IO.mkRef none
    let (r, w, q, body) ← closeBody bound <| loopBody do
      let c ← (optional stop).mapM loopCond
      let body ← labelled label block
      return fun F => do test.set (c.map (· F)); body F
    mkEach r w q body count.get! (← test.get)
  | ``sWith, #[label, _, vars, _, block] =>
    let bound ← vars.getSepArgs.mapM fun b => withRef b do
      let #[x, _, p] := b.getArgs | throwUnsupportedSyntax
      return (x, Arg.of (← reifyPlace (← elabLean p none)))
    invoke bound (labelled label block)
  | ``sDo, #[label, _, block] => invoke #[] (labelled (mkNullNode #[label]) block)
  | ``sIfLet, #[_, _, name, _, kind, _, value, _, pos, neg] =>
    let .idx k ← elabKind kind | throwError "expected `idx k`"
    let e ← elabLean value (mkConst ``Nat)
    let m := match ← var? e with | some { kind := .idx m, .. } => m | _ => two64
    let value ← elabExp (.idx m) value true
    let (z, t) := (← reifySz k, ← (optional neg).elim (elabStmts []) (branch <| elabBlock ·))
    let x : PVar := { id := ← mkFreshFVarId, name := `x, kind := .idx m }
    withVar name.getId (.idx k) default false fun j => do
      let a ← branch (elabBlock pos)
      let test ← stmt ``Stmt.narrow fun F =>
        #[m, k, z { F with R := F.R.push x }, a { F with R := F.R.push j }, t { F with R := F.R.push x }]
      stmt ``Stmt.letR fun F => #[x.kind.toExpr, value F, test F]
  | ``sWhile, #[label, _, c, _, block, _, n, _, ends] => invoke #[] <| loopBody do
    let c ← loopCond c
    let (body, n) := (← labelled label block, ← elabLean n (mkConst ``Nat))
    return fun F => do
      let body ← body F
      applyProof ((← stmt `Crypto.Lang.Stmt.while fun F => #[c F, body, n]) F) ends
  | ``sWithin, #[_, a, _, b] =>
    let (a, b) := (← elabBlock a, ← elabBlock b)
    stmt (circName ++ `conj) fun F => #[a F, b F]
  | ``sUnroll, #[_, x, _, _, n, _, block] =>
    let n ← elabLean n (mkConst ``Nat)
    unless ← isLiteral n do throwError "the number of copies must be known at compile time"
    withLocalDeclD x.getId (mkConst ``Nat) fun i =>
    withLocalDeclD (x.getId.appendAfter "_lt") (mkNatLT i n) fun h => do
      markLiteral (mkNatLT i n)
      let (body, u) ← usage (cachingSizes #[i.fvarId!, h.fvarId!] false (elabBlock block))
      modify fun u' => { u'.add u.read (often := true) with written := u'.written.union u.written }
      stmt ``Stmt.seqs fun F =>
        #[mkApp3 (mkConst ``List.ofFn [1]) (type F) n (overFin x.getId n i h (body F))]
  | ``sFresh, #[_, name, _, sh, _, block] =>
    let sh ← elabShape sh
    let k := mkApp (mkConst ``Shape.size) sh
    let z ← reifySz k
    let some pos ← withoutVars (prove? (mkNatLT (mkNatLit 0) (← sizeOf sh)) #[] false)
      | throwError "could not prove that there is a new qubit"
    let wires := (← read).vars.filter (·.kind matches .wires _)
    withVar name.getId (.wires sh) (← (VarKind.wires sh).type) false fun v => do
      let (body, u) ← usage (elabBlock block)
      modify fun u' => { (u'.add u.read).add u.reread with written := u'.written.union u.written }
      let (used, unused) := wires.partition (u.read.contains ·.id)
      let some x := (used ++ unused)[0]? | throwError "`fresh` needs wires in scope"
      markRead x
      stmt ``Stmt.fresh fun F => #[sh, z F, mkExpectedPropHint pos (mkNatLT (mkNatLit 0) k),
        mkApp3 (mkConst ``Var.ne_nil) F.Q.expr x.kind.toExpr (F.Q.var x), body { F with Q := F.Q.push v }]
  | `choice, _ => throwError "this statement can be read in more than one way"
  | _, _ => throwUnsupportedSyntax

end

/-! ## Terms and the command -/

/-- A group of parameters: its keyword, whether it has the form `(key .. Γ)`, its terms and their kind. -/
def paramParts (p : Syntax) : String × Bool × Array Syntax × Syntax :=
  match p.getArgs with
  | #[_, key, rest, terms, kind, _] => (key[0].getAtomVal, !rest.isNone, terms.getArgs, (optional kind).getD .missing)
  | _ => default

/-- The parameters as triples of a keyword, a name (or a size) and an optional kind. -/
def params (ps : Array Syntax) : Array (String × Syntax × Syntax) :=
  (ps.map paramParts).flatMap fun (key, rest, terms, kind) => if rest then #[] else terms.map (key, ·, kind)

/-- The context `Γ` in a parameter `(key .. Γ)`. -/
def restParam (ps : Array Syntax) (key : String) : Option Term :=
  (ps.map paramParts).findSome? fun (key', rest, terms, _) =>
    if rest && key' == key then some (Syntax.mkApp ⟨terms[0]!⟩ (.mk (terms.extract 1))) else none

/-- Run `k` with the parameters, then the further variables of `R`, `W`, `Q`, in scope. -/
def withParams {α : Type} (stx : Array Syntax) (R W Q : Expr) (k : Contexts → M α) : M α := do
  let ps := params stx
  let mismatch {β : Type} : M β :=
    throwError "the parameters do not match the contexts{indentExpr R}{indentExpr W}{indentExpr Q}"
  let entries (Γ : Expr) (keys : List String) : M (Array (String × Name × M VarKind) × Option Expr) := do
    let listed := ps.filter (keys.contains ·.1)
    if let some t := restParam stx keys.head! then
      let Γ' ← listed.foldlM (init := ← elabLean t (← inferType Γ)) fun l _ => do mkAppM ``List.cons #[← mkFreshExprMVar
        (← whnfR (← inferType Γ)).appArg!, l]
      unless ← isDefEq Γ Γ' do mismatch
    let (known, rest) ← namedEntries Γ
    let kind (k : Expr) : M VarKind := if keys == ["wire"] then pure (.wires k) else VarKind.ofKind k
    let first := listed.mapIdx fun i (key, x, ty) => (key, x.getId,
      if key == "size" then .nat <$> elabLean x (mkConst ``Nat)
      else if ty.isMissing then known[i]?.elim (throwErrorAt x "too many parameters") (kind ·.2)
      else if key == "wire" then .wires <$> elabShape ty else elabKind ty)
    let others ← (known.extract listed.size).mapM fun (x, k) =>
      return (keys.head!, ← if x.isAnonymous then mkFreshUserName `x else pure x, kind k)
    return (first ++ others, rest.filter (!·.isMVar))
  let ((r, R'), (w, W'), (q, Q')) := (← entries R ["in", "size"], ← entries W ["var"], ← entries Q ["wire"])
  let rec go (l : List (String × Name × M VarKind)) (vs : Array PVar) : M α := do
    match l with
    | [] =>
      let F : Contexts := ⟨.of ``Kind (vs.extract 0 r.size) R', .of ``Kind (vs.extract r.size (r.size + w.size)) W',
        .of ``Shape (vs.extract (r.size + w.size)) Q'⟩
      unless ← isDefEq R F.R.expr <&&> isDefEq W F.W.expr <&&> isDefEq Q F.Q.expr do mismatch
      k F
    | (key, x, kind) :: l =>
      let kind ← kind
      withVar x kind (← kind.type) (key == "var") fun v => go l (vs.push v)
  go (r ++ w ++ q).toList #[]

/-- Wait for a context of which no variable is listed. -/
def postponeUnlessListed (ps : Array Syntax) (R W : Expr) : TermElabM Unit := do
  for (Γ, keys) in [(R, ["in", "size"]), (W, ["var"])] do
    unless ps.any (keys.contains <| paramParts · |>.1) do tryPostponeIfMVar Γ

/-- Run the elaboration monad. -/
def M.run {α : Type} (x : M α) (sig : Array Expr := #[]) (isCirc := false) : TermElabM α := do
  ReaderT.run x { sig, isCirc, literals := ← IO.mkRef {} } |>.run' {}

@[term_elab kindTerm, inherit_doc kindTerm]
def elabKindTerm : TermElab := fun stx _ => M.run do return (← elabKind stx[1]).toExpr

@[term_elab shapeTerm, inherit_doc shapeTerm]
def elabShapeTerm : TermElab := fun stx _ => M.run (elabShape stx[1])

@[term_elab stmtTerm, inherit_doc stmtTerm]
def elabStmtTerm : TermElab := fun stx expected? => do
  let #[keyword, ps, oracles, _, block] := stx.getArgs | throwUnsupportedSyntax
  tryPostponeIfNoneOrMVar expected?
  let (xs, _) ← forallMetaTelescope (← inferType (mkConst ``Stmt.skip))
  if let some θ := optional oracles then
    discard <| isDefEq xs[2]! (← elabTermEnsuringType θ (← inferType xs[2]!))
  let isCirc := (← expected?.mapM (whnfR ·)).any (·.isAppOf circName)
  if let some t := expected? then
    unless ← isDefEq t (progType isCirc (xs.extract 0 3) xs[3]! xs[4]! xs[5]!) do
      throwError "expected a term of type{indentExpr t}"
  postponeUnlessListed ps.getArgs xs[3]! xs[4]!
  M.run (sig := ← (xs.extract 0 3).mapM instantiateMVars) (isCirc := isCirc) <|
    withParams ps.getArgs xs[3]! xs[4]! xs[5]! fun F => do
      if keyword.getAtomVal == "proc" then recordNames (← getDeclName?).get! F
      instantiateMVars ((← cachingSizes #[] true (elabBlock block)) F)

@[term_elab placeTerm, inherit_doc placeTerm]
def elabPlaceTerm : TermElab := fun stx expected? => do
  let #[_, ps, _, place] := stx.getArgs | throwUnsupportedSyntax
  tryPostponeIfNoneOrMVar expected?
  let t ← whnfR (← expected?.getDM (throwError "the expected type must be known"))
  let args := t.getAppArgs
  unless args.size ≥ 3 do throwError "expected a term of type{indentExpr t}"
  postponeUnlessListed ps.getArgs args[0]! args[1]!
  let Q ← if t.isAppOf ``Wires then pure args[2]! else pure (mkApp (mkConst ``List.nil [0]) (mkConst ``Shape))
  M.run <| withParams ps.getArgs args[0]! args[1]! Q fun F => do
    let kind ← if t.isAppOf ``Wires then pure (.wires t.appArg!) else VarKind.ofKind t.appArg!
    let a ← elabArg kind (!t.isAppOf ``Src) place
    unless (← get).temps.isEmpty do throwError "not a variable, a part of one or a literal"
    let e := if t.isAppOf ``Src then a.place.elim (a.other F) (·.src F)
      else if t.isAppOf ``Wires then a.place.get!.wires F
      else a.place.get!.emit (if (F.W.ix? a.place.get!.root.id).isSome then F.W else F.R) F
    Term.ensureHasType t (← instantiateMVars e)

@[term_elab varTerm, inherit_doc varTerm]
def elabVarTerm : TermElab := fun stx expected? => do
  tryPostponeIfNoneOrMVar expected?
  let t ← whnfR (← expected?.getDM (throwError "the expected type must be known"))
  let_expr Var _ Γ _ := t | throwError "expected a term of type{indentExpr t}"
  tryPostponeIfMVar Γ
  M.run <| withParams #[] Γ (mkApp (mkConst ``List.nil [0]) (mkConst ``Kind)) (Contexts.of #[] #[] #[]).Q.expr
      fun F => do
    let some v := F.R.vars.find? (·.name == stx[1].getId) | throwErrorAt stx[1] "not a variable of{indentExpr Γ}"
    Term.ensureHasType t (F.R.var v)

@[macro procCmd, inherit_doc procCmd]
def expandProc : Macro := fun stx => do
  let #[modifiers, keyword, id, binders, oracles, arrow, block] := stx.getArgs | Macro.throwUnsupported
  let (ps, bs) := binders.getArgs.partition (·.isOfKind ``procParam)
  let ctx (keys : List String) : MacroM Term := do
    let l ← (params ps).filterMapM fun (key, x, ty) => do
      unless keys.contains key do return none
      if key == "size" then return ← `(Kind.nat $(⟨x⟩))
      if ty.isMissing then Macro.throwErrorAt x "the kind is missing"
      if key == "wire" then `(shape% $(⟨ty⟩)) else `(kind% $(⟨ty⟩))
    (restParam ps keys.head!).elim `([$l,*]) (l.foldrM (fun k t => `($k :: $t)))
  let order : Array Nat := (params ps).map fun (key, _) => (["var", "wire"].idxOf key + 1) % 3
  unless order == order.qsort do Macro.throwError "declare `in` and `size` parameters first, then `var`, then `wire`"
  let [Ω, Ξ, Θ] := [`Ω, `Ξ, `Θ].map mkIdent | unreachable!
  let sig ← if oracles.isNone then
      pure #[← `(bracketedBinder| {$Ω $Ξ : Type}), ← `(bracketedBinder| {$Θ : QSig $Ω $Ξ})] else pure #[]
  let θ : Term := ⟨(optional oracles).getD Θ⟩
  let body : Term := ⟨mkNode ``stmtTerm #[mkAtomFrom keyword "proc", mkNullNode ps, mkNullNode, arrow, block]⟩
  let (r, w, q) := (← ctx ["in", "size"], ← ctx ["var"], ← ctx ["wire"])
  let type ← if keyword[0].getAtomVal == "proc" then `($(mkCIdent ``Stmt) $θ $r $w $q)
    else `($(mkCIdent circName) $θ $r $q)
  `($(⟨modifiers⟩):declModifiers def $(⟨id⟩):declId $(sig ++ .mk bs):bracketedBinder* : $type := $body)

end

end Surface

end Crypto.Lang
