/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Crypto.Lang.Syntax.Expr
public import Crypto.Lang.Surface.Notation

/-! # What the reader of a procedure works with: variables and frames, its monad, proofs of bounds, shapes

Each variable is a local hypothesis (an index is a natural with a bound). The positions of the variables are known only
after the enclosing loop body has been read, so what is read is a function of the `Contexts`. -/

namespace Crypto.Lang.Surface

open Lean Meta Elab Term

public meta section

export Farkas (mkNatLT)

/-! ## Variables and frames -/

/-- A kind, by cases. -/
inductive VarKind where
  | data (s : Expr) | idx (m : Expr) | nat (k : Expr) | wires (s : Expr)
deriving Inhabited

/-- As a term of type `Kind`, or `Shape` for wires. -/
def VarKind.toExpr : VarKind → Expr
  | data s => if s.isConstOf ``Shape.one then mkConst ``Kind.word else mkApp (mkConst ``Kind.data) s
  | idx m => mkApp (mkConst ``Kind.idx) m
  | nat k => mkApp (mkConst ``Kind.nat) k
  | wires s => s

/-- With the assigned metavariables replaced. -/
def VarKind.instantiate : VarKind → MetaM VarKind
  | data e => data <$> instantiateMVars e
  | idx e => idx <$> instantiateMVars e
  | nat e => nat <$> instantiateMVars e
  | wires e => wires <$> instantiateMVars e

/-- A variable of the program. -/
structure PVar where
  id : FVarId
  name : Name
  kind : VarKind
  writable : Bool := false
  /-- the hypothesis that bounds an index -/
  bound : Option FVarId := none
deriving Inhabited

/-- A context: its variables and the list of their kinds. -/
structure Contexts.Part where
  elem : Expr
  vars : List PVar := []
  expr : Expr := mkApp (mkConst ``List.nil [0]) elem

/-- With one more variable in front. -/
def Contexts.Part.push (Γ : Contexts.Part) (x : PVar) : Contexts.Part :=
  { Γ with vars := x :: Γ.vars, expr := mkApp3 (mkConst ``List.cons [0]) Γ.elem x.kind.toExpr Γ.expr }

/-- The position of a variable. -/
def Contexts.Part.ix? (Γ : Contexts.Part) (x : FVarId) : Option Nat := Γ.vars.findIdx? (·.id == x)

/-- The variable as a term of type `Var Γ k`. -/
def Contexts.Part.var (Γ : Contexts.Part) (x : PVar) : Expr :=
  go Γ.expr ((Γ.ix? x.id).getD 0)
where
  go (l : Expr) : Nat → Expr
    | 0 => mkApp3 (mkConst ``Var.z) Γ.elem l.appArg! x.kind.toExpr
    | i + 1 => mkApp5 (mkConst ``Var.s) Γ.elem l.appArg! x.kind.toExpr l.appFn!.appArg! (go l.appArg! i)

/-- The three contexts of a statement. -/
structure Contexts where
  R : Contexts.Part
  W : Contexts.Part
  Q : Contexts.Part

/-- The variables `l` in front of the context `rest`, by default the empty one. -/
def Contexts.Part.of (elem : Name) (l : Array PVar) (rest : Option Expr := none) : Contexts.Part :=
  let nil : Contexts.Part := { elem := mkConst elem }
  l.foldr (fun x Γ => Γ.push x) { nil with expr := rest.getD nil.expr }

/-- The contexts with the given variables. -/
def Contexts.of (r w q : Array PVar) : Contexts := ⟨.of ``Kind r, .of ``Kind w, .of ``Shape q⟩

/-- A term that depends on the frame. -/
abbrev Emit := Contexts → Expr

/-- The constant `c` applied to the contexts `R`, `W` and to `args`. -/
def Contexts.app (F : Contexts) (c : Name) (args : Array Expr) : Expr :=
  mkAppN (mkApp2 (mkConst c) F.R.expr F.W.expr) args

/-- Stands for the value of `R` in side conditions. -/
def rVal : Expr := .fvar ⟨`_proc_r⟩

/-- Stands for the value of `W` in side conditions. -/
def wVal : Expr := .fvar ⟨`_proc_w⟩

/-- The proof `pf` about the program's variables as a proof of `∀ r w, type`. -/
def Contexts.close (F : Contexts) (type pf : Expr) : Expr :=
  let proj (g : Expr) (i : Nat) : Expr := .proj ``Prod 0 (i.fold (fun _ _ e => .proj ``Prod 1 e) g)
  let find (x : FVarId) (Γ : Contexts.Part) (g : Expr) : Option Expr := do
    let (v, i) ← Γ.vars.zipIdx.find? fun (v, _) => v.id == x || v.bound == some x
    return if v.bound.isNone then proj g i else .proj ``Fin (if v.id == x then 0 else 1) (proj g i)
  let pf := pf.replace fun
    | .fvar x => find x F.R rVal <|> find x F.W wVal
    | e => if e.hasFVar then none else some e
  let bind (mk : Name → BinderInfo → Expr → Expr → Expr) (e : Expr) :=
    mk `r .default (mkApp (mkConst ``Ctx.Val) F.R.expr) <| mk `w .default (mkApp (mkConst ``Ctx.Val) F.W.expr) <|
      e.abstract #[rVal, wVal]
  mkExpectedPropHint (bind mkLambda pf) (bind mkForall type)

/-! ## The monad -/

/-- An expression with values in ℕ. -/
structure NatExp where
  emit : Emit
  /-- its value as a Lean term -/
  val : Expr
  /-- the statement that it is well formed, and its proof -/
  wf : Expr × Expr := (mkConst ``True, mkConst ``True.intro)

/-- A compound size, which is computed once if it is used more than once. -/
structure CachedSize where
  var : PVar
  value : NatExp
  /-- the sizes from which it is computed -/
  read : FVarIdSet

/-- A point of the program at which compound sizes are computed. -/
structure SizeCache where
  entries : IO.Ref (Array CachedSize)
  /-- the sizes that mention one of these are computed here -/
  binders : Array FVarId
  /-- no size is computed further out for the code below -/
  last : Bool

/-- What is in scope. -/
structure Scope where
  /-- the oracles: names, coherent names, widths -/
  sig : Array Expr
  /-- the program is a circuit -/
  isCirc : Bool := false
  /-- the variables, in the order of their declarations -/
  vars : Array PVar := #[]
  /-- the parameters on which the code is known to depend -/
  literals : IO.Ref FVarIdSet
  /-- local abbreviations -/
  lets : Array FVarId := #[]
  /-- the enclosing points at which sizes are computed, the innermost first -/
  caches : List SizeCache := []
  inLoop : Bool := false

/-- What has been used so far. -/
structure Usage where
  read : FVarIdSet := {}
  /-- read more than once -/
  reread : FVarIdSet := {}
  written : FVarIdSet := {}
  /-- read-only variables to be declared before the current statement, with their values -/
  temps : Array (PVar × Option LocalDecl × Emit) := #[]

/-- With the variables `xs` read once more, or `often`. -/
def Usage.add (u : Usage) (xs : FVarIdSet) (often := false) : Usage :=
  { u with read := u.read.union xs, reread := u.reread.union (xs.filter fun x => often || u.read.contains x) }

/-- The elaboration monad. -/
abbrev M := ReaderT Scope (StateRefT Usage TermElabM)

/-! Shortcuts that keep instance search and specialization small. -/

@[always_inline] instance : Monad M := let i : Monad M := inferInstance; { pure := i.pure, bind := i.bind }
@[always_inline] instance : MonadLiftT MetaM M := ⟨fun x _ _ => x⟩
@[always_inline] instance : MonadLiftT CoreM M := ⟨fun x _ _ => x⟩
@[always_inline] instance : MonadLiftT TermElabM M := ⟨fun x _ _ => x⟩
instance : MonadError M := inferInstance
instance : MonadControlT MetaM M := inferInstance

/-- Run `x` and return what it used, apart from what was used before. -/
def usage {α : Type} (x : M α) : M (α × Usage) := do
  let u ← modifyGet fun u => (u, {})
  let a ← x
  return (a, ← modifyGet fun u' => (u', u))

/-- The compound sizes computed so far. -/
def cachedSizes : M (Array CachedSize) := do (← read).caches.toArray.reverse.flatMapM (·.entries.get)

/-- The program variable that a term is. -/
def var? (e : Expr) : M (Option PVar) := do
  let .fvar x := e | return none
  return ((← read).vars ++ (← get).temps.map (·.1)).find? (·.id == x)

/-- Record that a variable is read. -/
def markRead (x : PVar) : M Unit := modify (·.add {x.id})

/-- Record that a variable is written. -/
def markWritten (x : PVar) : M Unit := do
  unless x.writable do throwError "`{x.name}` is read-only"
  modify fun u => { u with written := u.written.insert x.id }

/-- The program variables that a term mentions, directly or through the bound of an index. -/
def varsOf (e : Expr) : M (Array PVar) := do
  unless e.hasFVar do return #[]
  let s := (collectFVars {} e).fvarSet
  return ((← read).vars ++ (← get).temps.map (·.1)).filter fun v => s.contains v.id || v.bound.any s.contains

/-- The term mentions no variable of the program. -/
def isStatic (e : Expr) : M Bool := return (← varsOf e).isEmpty

/-- The parameters the code must not depend on: a size's only one, else all of an uncovered size. -/
def varying (sizes : Array Expr) : Array FVarId :=
  let params := sizes.map fun k => (collectFVars {} k).fvarIds
  let forced := (params.filter (·.size == 1)).flatten
  forced ++ (params.filter (!·.any forced.contains)).flatten

/-- The term mentions neither a variable nor a parameter on which the code must not depend. -/
def isLiteral (e : Expr) : M Bool := do
  unless e.hasFVar do return true
  unless ← isStatic e do return false
  return !(varying ((← read).vars.filterMap fun | { kind := .nat k, .. } => k | _ => none)).any e.containsFVar

/-- Record that the code depends on the parameters in `e`. -/
def markLiteral (e : Expr) : M Unit := do
  if e.hasFVar then (← read).literals.modify (collectFVars { fvarSet := · } e |>.fvarSet)

/-- Elaborate a Lean term, with the local abbreviations unfolded. -/
def elabLean (stx : Syntax) (type? : Option Expr) : M Expr := do
  let e ← withoutErrToSorry <| withSynthesize <| elabTermEnsuringType stx type?
  let e ← instantiateMVars e
  if (← read).lets.isEmpty then return e else zetaDeltaFVars e (← read).lets

/-- Run `x` without the program's variables, except `keep`, among the hypotheses. -/
def withoutVars {α : Type} (x : M α) (keep : Array PVar := #[]) : M α := do
  let vs := (← read).vars.filter fun v => !keep.any (·.id == v.id)
  let lctx ← (← read).lets.foldlM (init := ← getLCtx) fun l x => do
    unless l.contains x do return l
    let used ← varsOf (← zetaDeltaFVars (.fvar x) (← read).lets)
    return if used.any fun u => vs.any (·.id == u.id) then l.erase x else l
  withLCtx' (vs.foldl (fun l v => (v.bound.elim l l.erase).erase v.id) lctx) x

/-- Run `x` with the variables to be declared before the current statement among the hypotheses. -/
def withTemps {α : Type} (x : M α) : M α := do withExistingLocalDecls ((← get).temps.filterMap (·.2.1)).toList x

/-! ## Bounds -/

/-- Try to prove a bound, using the hypotheses `facts`. -/
def prove? (goal : Expr) (facts : Array Expr := #[]) (quick := true) : M (Option Expr) := do
  let known := some (Farkas.registry.getState (← getEnv)) |>.filter fun _ => !quick || !goal.hasFVar
  let attempt : M (Option Expr) := withTemps <| withoutExporting <| Farkas.prove? goal facts known
  let mentioned := (← varsOf goal) ++ (← facts.flatMapM varsOf)
  let pf? ← withoutVars attempt mentioned
  let some pf ← if pf?.isSome || quick then pure pf? else attempt | return none
  let pf ← zetaDeltaFVars pf (← read).lets
  (← varsOf pf).forM markRead
  return pf

/-- Prove a bound. -/
def prove (what : MessageData) (goal : Expr) (facts : Array Expr := #[]) : M Expr := do
  let some pf ← prove? goal facts false
    | withTemps do throwError "could not prove {what}\n{(← mkFreshExprMVar goal).mvarId!}"
  return pf

/-- A Boolean `b` with a proof of `b → goal`: `true`, `decide goal` or `false`. -/
def flag (goal : Expr) (attempt := true) (dec := attempt) : M (Array Expr) := do
  let eqTrue (b : Name) := mkApp3 (mkConst ``Eq [1]) (mkConst ``Bool) (mkConst b) (mkConst ``true)
  match ← if attempt then withoutVars (prove? goal) else pure none with
  | some pf => return #[mkConst ``true, .lam `h (eqTrue ``true) (mkExpectedPropHint pf goal) .default]
  | none =>
    let known ← (← read).literals.get
    if ← pure (dec && goal.hasFVar && !goal.hasAnyFVar (!known.contains ·)) <&&> isLiteral goal then
      let i ← synthInstance (mkApp (mkConst ``Decidable) goal)
      return #[mkApp2 (mkConst ``Decidable.decide) goal i, mkApp2 (mkConst ``of_decide_eq_true) goal i]
    return #[mkConst ``false, .lam `h (eqTrue ``false)
      (mkApp3 (mkConst ``absurd [0]) (eqTrue ``false) goal (.bvar 0) |>.app (mkConst ``Bool.false_ne_true)) .default]

/-- `2 ^ 64` -/
def two64 : Expr := mkNatPow (mkNatLit 2) (mkNatLit 64)

/-! ## New variables -/

/-- Run `k` with a new variable in scope. -/
def withVar {α : Type} (name : Name) (kind : VarKind) (type : Expr) (writable : Bool) (k : PVar → M α) : M α :=
  let go (v : PVar) := withReader (fun s => { s with vars := s.vars.push v }) (k v)
  match kind with
  | .nat _ => do go { id := ← mkFreshFVarId, name, kind }
  | .idx m => withLocalDeclD name (mkConst ``Nat) fun x =>
    withLocalDeclD (name.appendAfter "_lt") (mkNatLT x m) fun h =>
      go { id := x.fvarId!, name, kind, writable, bound := h.fvarId! }
  | _ => withLocalDeclD name type fun x => go { id := x.fvarId!, name, kind, writable }

/-- Declare a read-only word before the current statement and run `k` with it. -/
def withTemp {α : Type} (name : Name) (value : Emit) (k : PVar → M α) : M α :=
  withLocalDeclD name (mkConst ``Word) fun x => do
    let v : PVar := { id := x.fvarId!, name, kind := .data (mkConst ``Shape.one) }
    let d ← x.fvarId!.getDecl
    modify fun u => { u with temps := u.temps.push (v, d, fun F => F.app ``Exp.word #[value F]) }
    k v

/-! ## Shapes -/

/-- The head of a shape. -/
def whnfShape (s : Expr) : MetaM Expr := do
  let s ← whnfR s
  if s.getAppFn.constName?.any [``Shape.one, ``Shape.vec, ``Shape.prod].contains then return s
  whnfD s

/-- The type of the values of a shape, unfolded. -/
partial def valType (α s : Expr) : MetaM Expr := do
  let s' ← whnfShape s
  match_expr s' with
  | Shape.one => return α
  | Shape.vec n t => mkArrow (mkApp (mkConst ``Fin) n) (← valType α t)
  | Shape.prod a b => return mkApp2 (mkConst ``Prod [0, 0]) (← valType α a) (← valType α b)
  | _ => return mkApp2 (mkConst ``Shape.Val) α s

/-- The type of the local hypothesis that stands for a variable. -/
def VarKind.type : VarKind → MetaM Expr
  | data s => valType (mkConst ``Word) s
  | wires s => valType (mkConst ``Bool) s
  | _ => return mkConst ``Nat

/-- The size of a shape, unfolded. -/
partial def sizeOf (s : Expr) : MetaM Expr := do
  let s' ← whnfShape s
  match_expr s' with
  | Shape.one => return mkNatLit 1
  | Shape.vec n t => return mkNatMul n (← sizeOf t)
  | Shape.prod a b => return mkNatAdd (← sizeOf a) (← sizeOf b)
  | _ => return mkApp (mkConst ``Shape.size) s

/-- A term of type `Kind` by cases. -/
def VarKind.ofKind (k : Expr) : MetaM VarKind := do
  let k ← whnfD k
  match_expr k with
  | Kind.data s => return .data s
  | Kind.idx m => return .idx m
  | Kind.nat n => return .nat n
  | _ => throwError "not a kind:{indentExpr k}"

/-- The view of `s` as `t` that changes lengths to equal ones; `none` if the shapes are the same. -/
partial def castIso (s t : Expr) : M (Option Expr) := do
  if ← withReducibleAndInstances (isDefEq s t) then return none
  let s ← whnfShape s
  let t ← whnfShape (← instantiateMVars t)
  let refl (s : Expr) := mkApp (mkConst ``Shape.Iso.refl) s
  match s.getAppFnArgs, t.getAppFnArgs with
  | (``Shape.vec, #[m, a]), (``Shape.vec, #[n, b]) =>
    let inner ← castIso a b
    if ← withReducibleAndInstances (isDefEq m n) then
      return inner.map (mkApp4 (mkConst ``Shape.Iso.vec) a b m)
    discard <| isDefEq m n
    let n ← instantiateMVars n
    if n.hasExprMVar then throwError "cannot infer the length{indentExpr n}\nfrom{indentExpr m}"
    if inner.isSome then throwError "cast the entries and the length of{indentExpr s}\nin two steps"
    let h ← withoutVars <| prove "that the lengths are equal" (mkNatEq m n)
    return mkApp4 (mkConst ``Shape.Iso.cast) m n h a
  | (``Shape.prod, #[a, b]), (``Shape.prod, #[c, d]) =>
    let (x, y) := (← castIso a c, ← castIso b d)
    if x.isNone && y.isNone then return none
    return mkApp6 (mkConst ``Shape.Iso.prod) a c b d (x.getD (refl a)) (y.getD (refl b))
  | _, _ =>
    if ← isDefEq s t then return none
    throwError "expected the shape{indentExpr t}\nbut found{indentExpr s}"

end

end Crypto.Lang.Surface
