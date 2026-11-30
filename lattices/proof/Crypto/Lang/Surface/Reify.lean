/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Crypto.Lang.Surface.Scope

/-! # From Lean terms to expressions of the language

An expression is elaborated as a Lean term and read back as an expression of the language. For naturals `val` ties the
result to the term; for words and conditions nothing does: a text means what the statement that is built means. -/

namespace Crypto.Lang.Surface

open Lean Meta Elab Term

public meta section

/-- The conjunction of statements given with their proofs. -/
def conj : List (Expr × Expr) → Expr × Expr
  | [] => (mkConst ``True, mkConst ``True.intro)
  | [a] => a
  | a :: l => let b := conj l; (mkAnd a.1 b.1, mkApp4 (mkConst ``And.intro) a.1 b.1 a.2 b.2)

/-- A conjunction or its proof, without the parts on sizes that are held in variables of the contexts. -/
def Contexts.dropCached (F : Contexts) (e : Expr) : Expr := e.replace fun
  | .mdata d _ => if F.R.vars.any (·.id.name == d.getName `cached) then some (if d.getBool `proof then
      mkConst ``True.intro else mkConst ``True) else none
  | a => if a.isApp && [``And, ``And.intro].contains a.getAppFn.constName then none else some a

/-- The expression with the proof `h` that its value satisfies `P`. -/
def NatExp.num (e : NatExp) (P h : Expr) : Emit := fun F =>
  let x := e.emit F
  let type := mkAnd (F.app ``Ix.WF #[rVal, wVal, x]) (P.beta #[F.app ``Ix.eval #[rVal, wVal, x]])
  F.app ``Num.mk #[P, x, F.close type (F.dropCached (conj [e.wf, (P.beta #[e.val], h)]).2)]

/-- The statement that `x : Ix R W` reads sizes only, and its proof. -/
partial def readsSizes (x : Expr) : Expr × Expr :=
  match_expr x with
  | Ix.nat _ _ k _ =>
    let kind := mkApp (mkConst ``Kind.nat)
    let p := Expr.lam `m (mkConst ``Nat) (mkApp3 (mkConst ``Eq [1]) (mkConst ``Kind) (kind k) (kind (.bvar 0))) .default
    (mkApp2 (mkConst ``Exists [1]) (mkConst ``Nat) p, mkApp4 (mkConst ``Exists.intro [1]) (mkConst ``Nat) p k
      (mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Kind) (kind k)))
  | Ix.lit _ _ _ => conj []
  | Ix.small _ _ y => readsSizes y
  | Ix.len _ _ _ y => readsSizes y
  | _ => conj [readsSizes x.appFn!.appArg!, readsSizes x.appArg!]

/-- The expression as a way to compute the size `k`, which is its value. -/
def NatExp.size (e : NatExp) (k : Expr) : Emit := fun F =>
  let x := e.emit F
  let value := (mkNatEq e.val k, mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Nat) k)
  let pf := (conj [readsSizes x, (F.dropCached e.wf.1, F.dropCached e.wf.2), value]).2
  F.app ``Sz.mk #[k, x, mkExpectedPropHint pf (F.app ``Ix.IsSize #[x, k])]

/-- The predicate `fun x => p x` on ℕ. -/
def natPred (p : Expr → Expr) : Expr := .lam `x (mkConst ``Nat) (p (.bvar 0)) .default

/-- As a natural without a bound. -/
def NatExp.any (e : NatExp) : Emit := e.num (natPred fun _ => mkConst ``True) (mkConst ``True.intro)

/-- Marked as fitting a word, if that can be proved. -/
def NatExp.small (z : NatExp) : M NatExp := do
  let some h ← prove? (mkNatLT z.val two64) | return z
  return ⟨fun F => F.app ``Ix.small #[z.emit F], z.val, conj [z.wf, (mkNatLT z.val two64, h)]⟩

/-- A variable as a term of type `Ref R W k`. -/
def PVar.ref (v : PVar) : Emit := fun F =>
  if (F.W.ix? v.id).isSome then F.app ``Ref.w #[v.kind.toExpr, F.W.var v] else F.app ``Ref.r #[v.kind.toExpr, F.R.var v]

/-- The size in the variable `v` if that is declared, else `z`. -/
def NatExp.orVar (z : NatExp) (v : PVar) : NatExp :=
  let mark (e : Expr) (proof : Bool) := Expr.mdata ((KVMap.empty.setName `cached v.id.name).setBool `proof proof) e
  ⟨fun F => if (F.R.ix? v.id).isSome then F.app ``Ix.nat #[v.kind.toExpr.appArg!, v.ref F] else z.emit F, z.val,
    mark z.wf.1 false, mark z.wf.2 true⟩

/-- The variable that holds the size `k`, with the expression that it abbreviates. -/
def sizeVar? (k : Expr) : M (Option (PVar × NatExp)) := do
  let known := (← read).vars.reverse.map (·, ⟨default, k, conj []⟩) ++ (← cachedSizes).map fun c => (c.var, c.value)
  let found ← known.findM? fun
    | ({ kind := .nat k', .. }, _) => withReducibleAndInstances (withNewMCtxDepth (isDefEq k' k))
    | _ => pure false
  found.forM (markRead ·.1)
  return found

/-- A variable for the size `k`, computed by `x` as far out as its parts are known, or else `x`. -/
def cacheSize (k : Expr) (x : M NatExp) : M (Option PVar × NatExp) := do
  let s ← read
  if s.caches.isEmpty || k.hasExprMVar then return (none, ← x)
  let (z, u) ← usage (withoutVars x)
  let mentions (x : FVarId) := u.read.contains x || k.containsFVar x || z.wf.2.containsFVar x
  let some cache ← s.caches.findM? fun c => do
      let entries ← c.entries.get
      return c.last || c.binders.any mentions || entries.any (mentions ·.var.id)
    | throwError "no place to compute the size{indentExpr k}"
  let var : PVar := { id := ← mkFreshFVarId, name := `size, kind := .nat k }
  cache.entries.modify (·.push ⟨var, z, u.read⟩)
  markRead var
  return (var, z)

/-- A step of a place. -/
structure PStep where
  (src tgt : Expr)
  emit : Emit
  offset : Expr := mkNatLit 0
  /-- a proof that the part ends within the whole, where this is not linear arithmetic -/
  within : Option Expr := none
deriving Inhabited

/-- A variable or a part of one. -/
structure PPlace where
  root : PVar
  steps : Array PStep := #[]
  kind : VarKind := root.kind
deriving Inhabited

/-- Its shape. -/
def PPlace.shape (p : PPlace) : MetaM Expr :=
  match p.kind with
  | .data s | .wires s => whnfShape s
  | _ => throwError "`{p.root.name}` has no parts"

/-- One step further. -/
def PPlace.step (p : PPlace) (st : PStep) : PPlace :=
  { p with steps := p.steps.push st, kind := if p.kind matches .wires _ then .wires st.tgt else .data st.tgt }

/-- Seen through a view. -/
def PPlace.view (p : PPlace) (s t e : Expr) : PPlace := p.step ⟨s, t, (·.app ``Step.iso #[s, t, e]), mkNatLit 0, none⟩

/-- At a shape with equal lengths. -/
def PPlace.cast (p : PPlace) (t : Expr) : M PPlace := do
  let s ← p.shape
  let some e ← castIso s t | return p
  return p.view s (← instantiateMVars t) e

/-- The kind of its variable, wires counting as data. -/
def PPlace.rootKind (p : PPlace) : Expr :=
  match p.root.kind with
  | .wires s => mkApp (mkConst ``Kind.data) s
  | k => k.toExpr

/-- Its path. -/
def PPlace.path (p : PPlace) : Emit := fun F =>
  p.steps.foldl (fun e st => F.app ``Path.snoc #[p.rootKind, st.src, st.tgt, e, st.emit F])
    (F.app ``Path.nil #[p.rootKind])

/-- As a place with root in `Γ`. -/
def PPlace.emit (p : PPlace) (Γ : Contexts.Part) : Emit := fun F =>
  F.app ``Place.mk #[Γ.expr, p.kind.toExpr, p.root.kind.toExpr, Γ.var p.root, p.path F]

/-- As wires. -/
def PPlace.wires (p : PPlace) : Emit := fun F =>
  F.app ``Wires.mk #[F.Q.expr, p.kind.toExpr, p.root.kind.toExpr, F.Q.var p.root, p.path F]

/-- As a source. -/
def PPlace.src (p : PPlace) : Emit := fun F =>
  if (F.W.ix? p.root.id).isSome then F.app ``Src.w #[p.kind.toExpr, p.emit F.W F]
  else F.app ``Src.r #[p.kind.toExpr, p.emit F.R F]

/-- Its first cell within its variable. -/
def PPlace.offset (p : PPlace) : Expr := p.steps.foldl (fun o st => mkNatAdd o st.offset) (mkNatLit 0)

/-- Its number of cells. -/
def PPlace.size (p : PPlace) : MetaM Expr :=
  match p.kind with
  | .data s | .wires s => sizeOf s
  | _ => pure (mkNatLit 1)

/-- One unfolding of a definition that is not an operation on numbers. -/
def unfold? (e : Expr) : MetaM (Option Expr) := do
  if let .reduced e ← reduceMatcher? e then return e.headBeta
  let some c := e.getAppFn.constName? | return none
  if ← pure ([`BitVec, `Nat, `Fin].contains c.getRoot) <||> isProjectionFn c then return none
  return (← unfoldDefinition? e).map (·.headBeta)

/-- The term has type ℕ. -/
def isNat (type : Expr) : MetaM Bool := withReducible (isDefEq type (mkConst ``Nat))

/-- The term has type `Word`. -/
def isWord (type : Expr) : MetaM Bool := withReducible (isDefEq type (mkConst ``Word))

mutual

/-- Read a term of type ℕ, an unfolding of `folded`; `share`: a compound size may get a variable. -/
partial def reifyNat (e : Expr) (folded := e) (share := true) : M NatExp := do
  let e := e.consumeMData.headBeta
  if ← isLiteral e then markLiteral e; return ⟨(·.app ``Ix.lit #[e]), e, conj []⟩
  if let some v ← var? e then
    let .idx m := v.kind | throwError "`{v.name}` is not an index"
    markRead v
    return ⟨fun F => F.app ``Ix.idx #[m, v.ref F], e, conj []⟩
  if ← isStatic e then
    if let some (v, z) ← sizeVar? e then return z.orVar v
    let compound := match_expr e with
      | HMul.hMul _ _ _ _ a b => a.nat? != some 1 && b.nat? != some 1
      | _ => [``HAdd.hAdd, ``HSub.hSub, ``HDiv.hDiv, ``HMod.hMod, ``HPow.hPow, ``Nat.log2, ``LenExpr.eval].any e.isAppOf
    if compound && share then
      let (v, z) ← cacheSize folded (reifyNat e (share := false))
      return v.elim z z.orVar
  let bin (c : Name) (mk : Expr → Expr → Expr) (x y : NatExp) (side : List (Expr × Expr) := []) : NatExp :=
    ⟨fun F => F.app c #[x.emit F, y.emit F], mk x.val y.val, conj (x.wf :: y.wf :: side)⟩
  let fits (x : NatExp) : M (Expr × Expr) := do
    return (mkNatLT x.val two64, ← prove "that the operand of a division fits a word" (mkNatLT x.val two64))
  let onWords (c : Name) (mk : Expr → Expr → Expr) (a b : Expr) : M NatExp := do
    let (x, y) := (← reifyNat a, ← reifyNat b)
    return bin c mk x y [← fits x, ← fits y]
  let len (l a : Expr) : M NatExp := do
    let x ← reifyNat a
    return ⟨fun F => F.app ``Ix.len #[l, x.emit F], e.replace fun t => if t == a then some x.val else none, x.wf⟩
  match_expr e with
  | HAdd.hAdd _ _ _ _ a b => return bin ``Ix.add mkNatAdd (← reifyNat a) (← reifyNat b)
  | Nat.succ a => reifyNat (mkNatAdd a (mkNatLit 1))
  | HMul.hMul _ _ _ _ a b =>
    let z := bin ``Ix.mul mkNatMul (← reifyNat a) (← reifyNat b)
    if a.nat? == some 1 || b.nat? == some 1 then return z
    z.small
  | HSub.hSub _ _ _ _ a b =>
    let (x, y) := (← reifyNat a, ← reifyNat b)
    let (p, q) := (mkNatLE y.val x.val, mkNatLT (mkNatSub x.val y.val) two64)
    let some h ← prove? (mkAnd p q) | return bin ``Ix.sub mkNatSub x y
    return bin ``Ix.diff mkNatSub x y [(mkAnd p q, h)]
  | HDiv.hDiv _ _ _ _ a b =>
    if ← isStatic a <&&> isLiteral b <&&> (·.isNone) <$> prove? (mkNatLT a two64) then
      len (mkApp2 (mkConst ``LenExpr.div) (mkConst ``LenExpr.var) b) a
    else onWords ``Ix.div (mkApp2 e.appFn!.appFn!) a b
  | HPow.hPow _ _ _ _ a b =>
    unless ← isLiteral b do throwError "the exponent in{indentExpr e}\nmust be known at compile time"
    len (mkApp2 (mkConst ``LenExpr.pow) (mkConst ``LenExpr.var) b) a
  | Nat.log2 a => len (mkApp (mkConst ``LenExpr.log2) (mkConst ``LenExpr.var)) a
  | LenExpr.eval l a => len l a
  | small a h =>
    let n := (← get).temps.size
    let x ← reifyNat a
    let h ← if n == (← get).temps.size then (← varsOf h).forM markRead; pure h
      else prove "a bound" (mkNatLT x.val two64)
    return ⟨fun F => F.app ``Ix.small #[x.emit F], x.val, conj [x.wf, (mkNatLT x.val two64, h)]⟩
  | HMod.hMod _ _ _ _ a b => onWords ``Ix.mod (mkApp2 e.appFn!.appFn!) a b
  | BitVec.toNat n x =>
    let ofVar (v : PVar) : NatExp := ⟨fun F => F.app ``Ix.word #[v.ref F], mkApp2 e.getAppFn n (.fvar v.id), conj []⟩
    if let some v ← var? x then markRead v; return ofVar v
    withTemp `x (← reifyWord x) fun v => return ofVar v
  | Shape.size s =>
    let k ← sizeOf s
    if k == e then throwError "the size{indentExpr e}\nis not known at run time; declare it with `size`"
    reifyNat k
  | Fin.val _ i =>
    let i ← whnfD i
    let_expr Fin.mk _ k _ := i | throwError "cannot compute the index{indentExpr e}"
    reifyNat k
  | _ =>
    let some e' ← unfold? e
      | throwError "cannot compute{indentExpr e}\nat run time; a size is declared with `size`"
    reifyNat e' folded

/-- Read `e`, whose value satisfies `P` by `h?` or by a proof to be found. -/
partial def reifyNum (e P : Expr) (h? : Option Expr := none) : M (Emit × Expr × Expr) := do
  let n := (← get).temps.size
  let x ← reifyNat e
  let h ← match h?, n == (← get).temps.size with
    | some h, true =>
      let (used, mentioned) := (← varsOf h, ← varsOf x.val)
      let h' ← if used.all fun u => mentioned.any (·.id == u.id) then pure none else prove? (P.beta #[x.val])
      if h'.isNone then used.forM markRead
      pure (h'.getD h)
    | _, same => prove "a bound" (P.beta #[if same then e else x.val])
  return (x.num P h, x.val, h)

/-- A way to compute the size `k`. -/
partial def reifySz (k : Expr) : M Emit := do
  let k' ← match_expr k with | Shape.size s => sizeOf s | _ => pure k
  return (← withoutVars (reifyNat k')).size k

/-- The stride of a vector of `n` entries of shape `s`. -/
partial def reifyStride (n s : Expr) : M Emit := do
  let k := mkApp (mkConst ``Shape.size) s
  let z ← reifySz k
  let small ← flag (mkNatLT (mkNatMul n (← sizeOf s)) two64) (dec := !(← whnfShape s).isConstOf ``Shape.one)
  return fun F => F.app ``Stride.mk (#[n, s, z F] ++ small)

/-- Entry `i` of a vector. -/
partial def PPlace.elem (p : PPlace) (i : Expr) (h? : Option Expr) : M PPlace := do
  let s ← p.shape
  let_expr Shape.vec n t := s | throwError "not a vector:{indentExpr s}"
  let (x, v, h) ← reifyNum i (natPred (mkNatLT · n)) h?
  let (z, k) := (← reifyStride n t, ← sizeOf t)
  return p.step ⟨s, t, fun F => F.app ``Step.elem #[n, t, x F, z F], mkNatMul v k,
    if k.nat?.isSome then none else mkApp4 (mkConst ``elem_end_le) v n h k⟩

/-- Read a term as a place, if it is one. -/
partial def place? (e : Expr) : M (Option PPlace) := do
  let e := e.consumeMData.headBeta
  if let some v ← var? e then
    markRead v
    return some { root := v }
  let sub (x : Expr) (k : PPlace → Expr → M PPlace) : M (Option PPlace) := do
    let some p ← place? x | return none
    k p (← whnfShape (match p.kind with | .data s | .wires s => s | k => k.toExpr))
  let component (x : Expr) (second : Bool) := sub x fun p s => do
    let_expr Shape.prod a b := s | throwError "not a pair:{indentExpr x}"
    unless second do return p.step ⟨s, a, (·.app ``Step.fst #[a, b]), mkNatLit 0, none⟩
    let z ← reifySz (mkApp (mkConst ``Shape.size) a)
    return p.step ⟨s, b, fun F => F.app ``Step.snd #[a, b, z F], ← sizeOf a, none⟩
  let vec (n s : Expr) := mkApp2 (mkConst ``Shape.vec) n s
  let regroup (x a b h : Expr) (iso : Name) (len : Expr) (tgt : Expr → Expr) := sub x fun p s => do
    let_expr Shape.vec n t := s | throwError "not a vector:{indentExpr x}"
    unless ← isStatic a <&&> isStatic b do throwError "lengths cannot depend on variables"
    let p ← if ← withReducibleAndInstances (isDefEq n len) <||> notM (isStatic h) then p.cast (vec len t)
      else pure (p.view s (vec len t) (mkApp4 (mkConst ``Shape.Iso.cast) n len h t))
    return p.view (vec len t) (tgt t) (mkApp3 (mkConst iso) a b t)
  if let .proj ``Prod i x := e then return ← component x (i == 1)
  match_expr e with
  | Prod.fst _ _ x => component x false
  | Prod.snd _ _ x => component x true
  | GetElem.getElem _ ι _ _ _ x i h =>
    if ← isNat ι then sub x fun p _ => p.elem i h else place? (mkApp x i)
  | slice _ _ o l h x => sub x fun p s => do
    let_expr Shape.vec n t := s | throwError "not a vector:{indentExpr x}"
    unless ← isStatic l do throwError "the length{indentExpr l}\ncannot depend on variables"
    let (y, v, h) ← reifyNum o (natPred fun i => mkNatLE (mkNatAdd i l) n) h
    let (z, k) := (← reifyStride n t, ← sizeOf t)
    return p.step ⟨s, vec l t, fun F => F.app ``Step.slice #[n, t, l, y F, z F], mkNatMul v k,
      if k.nat?.isSome then none else mkApp5 (mkConst ``slice_end_le) v l n h k⟩
  | chunk _ _ a b x h => regroup x a b h ``Shape.Iso.chunk (mkNatMul a b) fun t => vec a (vec b t)
  | split _ _ a b x h =>
    regroup x a b h ``Shape.Iso.split (mkNatAdd a b) fun t => mkApp2 (mkConst ``Shape.prod) (vec a t) (vec b t)
  | view _ s t i x => sub x fun p _ => return (← p.cast s).view s t i
  | _ =>
    let .app x i := e | return none
    let_expr Fin n := ← whnfR (← inferType i) | return none
    sub x fun p _ => do
      let i' ← whnfR i
      match_expr i' with
      | Fin.mk _ k h => p.elem k h
      | _ => p.elem (mkApp2 (mkConst ``Fin.val) n i) (mkApp2 (mkConst ``Fin.isLt) n i)

/-- Read a term of type `Word`. -/
partial def reifyWord (e : Expr) : M Emit := do
  let e := e.consumeMData.headBeta
  let lit (c : Expr) : Emit := fun F => F.app ``WExp.get #[F.app ``Src.word #[c]]
  if ← isLiteral e then return lit e
  if let some p ← place? e then
    if p.kind matches .wires _ then throwError "wires cannot be read; use `measure`"
    return fun F => F.app ``WExp.get #[p.src F]
  let op (f : Expr) (x y : Emit) : Emit := fun F => F.app ``WExp.op #[f, x F, y F]
  let bin (f : Name) (a b : Expr) : M Emit := return op (mkConst f) (← reifyWord a) (← reifyWord b)
  let bits := Lean.mkConst ``wordBits
  let ofNat (n : Expr) : M Emit := do
    if ← isLiteral n then return lit (mkApp2 (mkConst ``BitVec.ofNat) bits n)
    if let some x := n.app2? ``BitVec.toNat then return ← reifyWord x.2
    let x ← reifyNat n
    return fun F => F.app ``WExp.ix #[x.any F]
  let shift (f : Name) (a b : Expr) : M Emit := do
    unless ← isNat (← inferType b) do return ← bin f a b
    discard <| prove "that the length of a shift fits a word" (mkNatLT b two64)
    return op (mkConst f) (← reifyWord a) (← ofNat b)
  if let .letE n t v b _ := e then
    if ← pure !v.isFVar <&&> isWord t <&&> notM (isLiteral v) then
      return ← withTemp n (← reifyWord v) fun x => reifyWord (b.instantiate1 (.fvar x.id))
    return ← reifyWord (b.instantiate1 v)
  match_expr e with
  | HAdd.hAdd _ _ _ _ a b => bin ``Op.add a b
  | HSub.hSub _ _ _ _ a b => bin ``Op.sub a b
  | HMul.hMul _ _ _ _ a b => bin ``Op.mul a b
  | HDiv.hDiv _ _ _ _ a b => bin ``Op.udiv a b
  | HMod.hMod _ _ _ _ a b => bin ``Op.urem a b
  | HAnd.hAnd _ _ _ _ a b => bin ``Op.and a b
  | HOr.hOr _ _ _ _ a b => bin ``Op.or a b
  | HXor.hXor _ _ _ _ a b => bin ``Op.xor a b
  | HShiftLeft.hShiftLeft _ _ _ _ a b => shift ``Op.shl a b
  | HShiftRight.hShiftRight _ _ _ _ a b => shift ``Op.shr a b
  | BitVec.sshiftRight _ a b => shift ``Op.sra a b
  | BitVec.rotateLeft _ a b => shift ``Op.rotl a b
  | Complement.complement _ _ a =>
    return op (mkConst ``Op.xor) (← reifyWord a) (lit (mkApp (mkConst ``BitVec.allOnes) bits))
  | Neg.neg _ _ a => return op (mkConst ``Op.sub) (lit (← mkNumeral (mkConst ``Word) 0)) (← reifyWord a)
  | Op.eval f a b => return op f (← reifyWord a) (← reifyWord b)
  | Nat.cast _ _ n => ofNat n
  | BitVec.ofNat _ n => ofNat n
  | _ =>
    let some e' ← unfold? e | throwError "cannot compute the word{indentExpr e}"
    reifyWord e'

end

/-- A way to compute `k` that no code evaluates, unless `k` is a literal or cannot be computed. -/
partial def sizeWitness? (k : Expr) : M (Option Emit) := do
  if ← isLiteral k then return none
  let (u, known) := (← get, ← (← read).literals.get)
  let rec go (e : Expr) : M Emit := do
    try reifySz e catch ex =>
      let e' ← whnfCore ((← unfoldDefinition? e).getD e)
      if e' == e then throw ex else go e'
  try
    let z ← withReader ({ · with caches := [] }) (go k)
    return some fun F => let x := z F; F.app ``Sz.mk #[k, x.getArg! 3, x.appArg!]
  catch _ => set u; return none
  finally (← read).literals.set known

/-- Read a term that must be a place. -/
def reifyPlace (e : Expr) : M PPlace := do
  let some p ← place? e | throwError "not a variable or a part of one:{indentExpr e}"
  return p

/-- Read a proposition as a condition. -/
partial def reifyCond (c : Expr) : M Emit := do
  let c := c.consumeMData
  let not (x : Emit) : Emit := fun F => F.app ``Cond.not #[x F]
  let zero (x : Expr) : M Emit := do let x ← reifyWord x; return fun F => F.app ``Cond.zero #[x F]
  let nat (f : Name) (a b : Expr) : M Emit := do
    let operand (a : Expr) : M NatExp := do
      if ← pure (a.isAppOf ``HAdd.hAdd) <&&> notM (isLiteral a) then (← reifyNat a).small else reifyNat a
    let (x, y) := (← operand a, ← operand b)
    return fun F => F.app f #[x.any F, y.any F]
  let lt (α a b : Expr) : M Emit := do
    if ← isNat α then nat ``Cond.lt a b else not <$> zero (mkApp2 (mkConst ``ult) a b)
  let eq (α a b : Expr) : M Emit := do
    if ← isNat α then return ← nat ``Cond.eq a b
    unless ← isWord α do throwError "cannot test{indentExpr c}"
    if b.int? == some 0 then zero a else zero (← mkAppM ``HXor.hXor #[a, b])
  match_expr c with
  | Not a => not <$> reifyCond a
  | Ne α a b => not <$> eq α a b
  | LT.lt α _ a b => lt α a b
  | GT.gt α _ a b => lt α b a
  | LE.le α _ a b => not <$> lt α b a
  | GE.ge α _ a b => not <$> lt α a b
  | Eq α a b => eq α a b
  | _ => throwError "cannot test{indentExpr c}"

end

end Crypto.Lang.Surface
