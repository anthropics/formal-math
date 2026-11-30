/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import CryptoMeta.Farkas
public meta import CryptoMeta.Fields
public meta import Lean.Elab.Tactic.ElabTerm
public meta import Lean.Data.RArray
public meta import Lean.Meta.Eqns
public meta import Lean.Meta.Tactic.Assumption

/-! # `index_bound`: arithmetic of indices and sizes

The tactic proves conjunctions and disjunctions of inequalities between naturals. It reads the hypotheses as polynomial
inequalities, eliminates monomials (Fourier–Motzkin, with rounding) and has the kernel check the refutation. Facts about
other functions are registered with the attribute of the same name (`Trigger`). -/

namespace Crypto.Farkas

section
variable {a b a' b' : Nat} {p q : Prop}

public theorem add_congr (ha : a = a') (hb : b = b') : a + b = a' + b' := ha ▸ hb ▸ rfl
public theorem mul_congr (ha : a = a') (hb : b = b') : a * b = a' * b' := ha ▸ hb ▸ rfl
public theorem le_congr (ha : a = a') (hb : b = b') (h : a ≤ b) : a' ≤ b' := ha ▸ hb ▸ h
public theorem lt_congr (ha : a = a') (hb : b = b') (h : a < b) : a' < b' := ha ▸ hb ▸ h
public theorem not_and_cases (h : ¬(p ∧ q)) : ¬p ∨ ¬q := Classical.not_and_iff_not_or_not.1 h
public theorem and_not_of_not_imp (h : ¬(p → q)) : p ∧ ¬q := Classical.not_imp_iff_and_not.1 h
public theorem not_left (h : ¬(p ∨ q)) : ¬p := fun hp => h (.inl hp)
public theorem not_right (h : ¬(p ∨ q)) : ¬q := fun hq => h (.inr hq)

variable (a b)

public theorem sub_spec : (a - b ≤ a ∧ a ≤ a - b + b) ∧ (a - b + b ≤ a ∨ a < b ∧ a - b ≤ 0) := by omega
public theorem div_spec : (b * (a / b) ≤ a ∧ a / b ≤ a) ∧ (a < b * (a / b) + b ∨ b ≤ 0) :=
  ⟨⟨Nat.mul_div_le .., Nat.div_le_self ..⟩, b.eq_zero_or_pos.symm.imp (Nat.lt_mul_div_succ a) Nat.le_of_eq⟩
public theorem mod_spec : b * (a / b) + a % b = a ∧ (a % b < b ∨ b ≤ 0) :=
  ⟨Nat.div_add_mod .., b.eq_zero_or_pos.symm.imp (Nat.mod_lt a) Nat.le_of_eq⟩
public theorem min_spec : (min a b ≤ a ∧ min a b ≤ b) ∧ (a ≤ min a b ∨ b ≤ min a b) := by omega
public theorem max_spec : (a ≤ max a b ∧ b ≤ max a b) ∧ (max a b ≤ a ∨ max a b ≤ b) := by omega
public theorem pow_spec : 0 < a ^ b ∨ a ≤ 0 := a.eq_zero_or_pos.symm.imp Nat.pow_pos Nat.le_of_eq

end

open Lean Meta Elab

public meta section

/-! ## Registered facts -/

/-- When a registered theorem is used. -/
inductive Trigger where
  /-- an equation, to rewrite a term that matches its left side -/
  | rewrite
  /-- for a term that matches the pattern, the first term with all variables -/
  | term (pattern : Lean.Expr)
  /-- for a variable or subterm that fits argument `i`, the last explicit one not about numbers -/
  | arg (i : Nat)
deriving Inhabited

/-- A registered theorem, found by the head symbol `key`. -/
structure Entry where
  thm : Name
  key : Name
  trigger : Trigger
deriving Inhabited

/-- The registered theorems by key: about terms, and about the inhabitants of a type. -/
structure Registry where
  terms : NameMap (Array Entry) := {}
  types : NameMap (Array Entry) := {}
  /-- a hash of the theorems -/
  stamp : UInt64 := 0
deriving Inhabited

/-- With one more theorem. -/
def Registry.insert (r : Registry) (e : Entry) : Registry :=
  let add (m : NameMap (Array Entry)) := m.insert e.key ((m.getD e.key #[]).push e)
  let r := { r with stamp := mixHash r.stamp (hash e.thm) }
  if e.trigger matches .arg _ then { r with types := add r.types } else { r with terms := add r.terms }

/-- The symbols of arithmetic and logic. -/
def isArith (e : Lean.Expr) : Bool :=
  e.getAppFn.constName?.any [``HAdd.hAdd, ``HMul.hMul, ``HSub.hSub, ``HDiv.hDiv, ``HMod.hMod, ``OfNat.ofNat,
    ``And, ``Or, ``Not, ``Eq, ``Ne, ``LE.le, ``LT.lt].contains

/-- The entries for a definition (its equations) or a theorem. -/
partial def entries (c : Name) : MetaM (Array Entry) := do
  let info ← getConstInfo c
  if isStructure (← getEnv) c then
    return ← (getStructureFields (← getEnv) c).filterMapM fun f => do
      let type := (← getConstInfo (c ++ f)).type
      return if ← isProp type then some ⟨c ++ f, c, .arg (type.getForallBinderNames.idxOf `self)⟩ else none
  unless ← isProp info.type do
    let some eqns ← getEqnsFor? c | throwError "index_bound: {c} has no equations"
    return eqns.map (⟨·, c, .rewrite⟩)
  forallTelescope info.type fun xs t => do
    let data ← xs.filterM (notM <| isProof ·)
    let pattern (e : Lean.Expr) := e.getAppFn.isConst && !isArith e && data.all (e.containsFVar ·.fvarId!)
    if let some (_, l, _) := t.eq? then if pattern l then return #[⟨c, l.getAppFn.constName!, .rewrite⟩]
    for i in (List.range xs.size).reverse do
      let d ← xs[i]!.fvarId!.getDecl
      if let some key := d.type.getAppFn.constName? then
        if d.binderInfo.isExplicit && key != ``Nat && !isArith d.type then return #[⟨c, key, .arg i⟩]
    if xs.isEmpty then return #[⟨c, .anonymous, .arg 0⟩]
    let rec find (e : Lean.Expr) : Option Lean.Expr :=
      if pattern e then some e else if isArith e then e.getAppArgs.findSome? find else none
    let some e := find t | throwError "index_bound: no term of {c} mentions all its variables"
    return #[⟨c, e.getAppFn.constName!, .term (e.abstract xs)⟩]

/-- The theorems registered for `index_bound`. -/
initialize registry : SimpleScopedEnvExtension Entry Registry ←
  registerSimpleScopedEnvExtension { initial := {}, addEntry := Registry.insert }

/-- A definition to unfold, a structure whose fields are facts, or a theorem. -/
initialize registerBuiltinAttribute {
  name := `index_bound
  descr := "a definition to unfold or a fact about sizes"
  add := fun c _ kind => MetaM.run' do for e in ← entries c do registry.add e kind }

/-! ## Elimination -/

/-- How an inequality was derived. -/
inductive Derivation where
  | fact (ineq proof : Lean.Expr)
  | add (k : Nat) (p : Derivation) (k' : Nat) (q : Derivation)
  | div (g : Nat) (p : Derivation)
  | mul (i : Nat) (p : Derivation)
deriving Inhabited

/-- Stands for the values of the variables. -/
def ctx : Lean.Expr := .fvar ⟨`_index_bound_ctx⟩

/-- Stands for the number of variable `i`, which is chosen at the end. -/
def index (i : Nat) : Lean.Expr := .fvar ⟨.num `_index_bound_var i⟩

/-- The inequality and its proof. -/
def Derivation.proof : Derivation → Lean.Expr × Lean.Expr
  | fact i p => (i, p)
  | add k p k' q =>
    let ((p, hp), (q, hq), k) := (p.proof, q.proof, mkRawNatLit k)
    if k' == 1 then (mkApp3 (mkConst ``Ineq.addMul) k p q, mkApp6 (mkConst ``Ineq.Holds.add_one) ctx k p q hp hq) else
    let (k', zero) := (mkRawNatLit k', mkApp2 (mkConst ``Ineq.const) (mkRawNatLit 0) (mkRawNatLit 0))
    (mkApp3 (mkConst ``Ineq.addMul) k p (mkApp3 (mkConst ``Ineq.addMul) k' q zero),
      mkApp7 (mkConst ``Ineq.Holds.add) ctx k p k' q hp hq)
  | div g p => unary ``Ineq.div ``Ineq.Holds.div (mkRawNatLit (g - 1)) p.proof
  | mul i p => unary ``Ineq.mul ``Ineq.Holds.mul (index i) p.proof
where
  /-- An operation with a numeric argument. -/
  unary (f thm : Name) (n : Lean.Expr) (p : Lean.Expr × Lean.Expr) : Lean.Expr × Lean.Expr :=
    (mkApp2 (mkConst f) n p.1, mkApp4 (mkConst thm) ctx n p.1 p.2)

/-- The proof of `False` from an absurd inequality. -/
def Derivation.false (d : Derivation) : Lean.Expr :=
  let (p, h) := d.proof
  mkApp4 (mkConst ``Ineq.Holds.false) ctx p h reflBoolTrue

/-- `0 ≤ const + Σ c * x` over numbered monomials, in order. -/
structure Row where
  coeffs : List (Nat × Int)
  const : Int
  why : Derivation
  /-- it depends on the negated goal -/
  goal : Bool := false
deriving Inhabited

namespace Row

/-- The coefficient of a monomial. -/
def coeff (r : Row) (x : Nat) : Int := (r.coeffs.lookup x).getD 0

/-- It cannot hold. -/
def absurd (r : Row) : Bool := r.const < 0 && r.coeffs.all (·.2 ≤ 0)

/-- It always holds. -/
def trivial (r : Row) : Bool := 0 ≤ r.const && r.coeffs.all (0 ≤ ·.2)

/-- Divided by the common factor of the coefficients. -/
def tighten (r : Row) : Row :=
  let g : Nat := r.coeffs.foldl (fun g c => g.gcd c.2.natAbs) 0
  if g ≤ 1 then r else
    { r with coeffs := r.coeffs.map fun (x, c) => (x, c / g), const := r.const / g, why := .div g r.why }

/-- Without a monomial whose coefficient is negative. -/
def drop (r : Row) (x : Nat) : Row := tighten { r with coeffs := r.coeffs.filter (·.1 != x) }

/-- `k • l + k' • l'` -/
partial def merge (k k' : Int) : List (Nat × Int) → List (Nat × Int) → List (Nat × Int)
  | [], l => l.map fun (x, c) => (x, k' * c)
  | l, [] => l.map fun (x, c) => (x, k * c)
  | l@((x, c) :: t), l'@((x', c') :: t') =>
    if x < x' then (x, k * c) :: merge k k' t l' else if x' < x then (x', k' * c') :: merge k k' l t' else
    let d := k * c + k' * c'
    if d == 0 then merge k k' t t' else (x, d) :: merge k k' t t'

/-- The combination without `x`, whose coefficients have opposite signs. -/
def resolve (r s : Row) (x : Nat) : Row :=
  let (a, b) := ((r.coeff x).natAbs, (s.coeff x).natAbs)
  let (k, k') := (b / a.gcd b, a / a.gcd b)
  tighten ⟨merge k k' r.coeffs s.coeffs, k * r.const + k' * s.const,
    if k == 1 then .add k' s.why k r.why else .add k r.why k' s.why, r.goal || s.goal⟩

end Row

/-- The numbers of positive and of negative coefficients, and whether these are all units. -/
def tally (c : Int) : Nat × Nat × Bool × Bool → Nat × Nat × Bool × Bool
  | (p, q, u, v) => if 0 < c then (p + 1, q, u && c == 1, v) else (p, q + 1, u, v && c == -1)

/-- The strongest row for each list of coefficients. -/
def strongest (rows : Array Row) : Array Row :=
  (rows.foldl (init := ({} : Std.HashMap _ Row)) fun best r =>
    if best[r.coeffs]?.all (r.const < ·.const) then best.insert r.coeffs r else best).valuesArray

/-- Fourier–Motzkin elimination; `new` are the rows not yet inspected. -/
partial def eliminate (n : Nat) (new : Array Row) (rows : Array Row := #[]) : Option Derivation := Id.run do
  if let some r := new.find? (·.absurd) then return r.why
  let rows := rows ++ new.filter (!·.trivial)
  let rows := if rows.size ≤ 40 then rows else strongest rows
  unless rows.any (·.goal) && rows.size ≤ 400 do return none
  let mut count := Array.replicate n (0, 0, true, true)
  for r in rows do
    for (x, c) in r.coeffs do count := count.modify x (tally c)
  if count.any fun (p, q, _) => p + q != 0 && p * q == 0 then
    let pure (x : Nat) := count[x]!.1 == 0
    return eliminate n <| rows.filterMap fun r =>
      if r.coeffs.any (count[·.1]!.2.1 == 0) then none
      else if r.coeffs.any (pure ·.1) then some (Row.tighten { r with coeffs := r.coeffs.filter (!pure ·.1) }) else r
  let mut x := n
  let mut cost := 0
  for ((p, q, u, v), i) in count.zipIdx do
    let c := p * q + (if u || v then 0 else 1000)
    if p != 0 && (x == n || c < cost) then x := i; cost := c
  if x == n then return none
  let (pos, rest) := rows.partition (0 < ·.coeff x)
  let (neg, rest) := rest.partition (·.coeff x < 0)
  eliminate n (neg.map (·.drop x) ++ pos.flatMap fun r => neg.map (r.resolve · x)) rest

/-- Use the equations, each given as two rows, to remove monomials with coefficient one. -/
partial def substitute (eqs : List (Row × Row)) (rows : Array Row) : Array Row :=
  match eqs with
  | [] => rows
  | (r, s) :: eqs =>
    match r.coeffs.reverse.find? (·.2.natAbs == 1) with
    | some (x, c) =>
      if s.coeff x != -c then substitute eqs ((rows.push r).push s) else
      let (pos, neg) := if 0 < c then (r, s) else (s, r)
      let sub (t : Row) := let a := t.coeff x; if a == 0 then t else t.resolve (if 0 < a then neg else pos) x
      substitute (eqs.map fun (t, u) => (sub t, sub u)) (((rows.map sub).push (neg.drop x)).push (pos.resolve neg x))
    | none => substitute eqs ((rows.push r).push s)

/-! ## Reading terms and facts -/

/-- A disjunction; `about` is the monomial it describes. -/
structure Split where
  (left right proof : Lean.Expr)
  about : Option Nat := none

/-- What is known. -/
structure Facts where
  rows : Array Row := #[]
  eqs : List (Row × Row) := []
  splits : List Split := []
  /-- equations `h : x = e` for variables `x` that are not naturals -/
  aliases : List (Lean.Expr × Lean.Expr × Lean.Expr) := []

/-- A term as a polynomial. -/
structure Poly where
  /-- as a term of type `Expr` -/
  code : Lean.Expr
  /-- the term that `code` evaluates to, and the proof that the term read equals it -/
  val : Lean.Expr
  proof : Option Lean.Expr := none
  terms : List (List Nat × Nat)
deriving Inhabited

/-- The state of the search. -/
structure State where
  atoms : Array Lean.Expr := #[]
  read : Std.HashMap Lean.Expr Poly := {}
  monomials : Array (List Nat) := #[]
  /-- facts about atoms, to be read -/
  pending : Array (Lean.Expr × Lean.Expr × Option Nat) := #[]
  facts : Facts := {}
  /-- the registered facts about the variables, with the terms they were looked up for -/
  registered : Option (Facts × Array Lean.Expr) := none
  /-- 1: the hypotheses were read; 2: the registered facts too -/
  stage : Nat := 0
  /-- the remaining number of eliminations -/
  fuel : Nat := 0

/-- The monad; the registry is absent if only built-in arithmetic is to be used. -/
abbrev M := ReaderT (Option Registry) (StateRefT State MetaM)

/-- The number of a monomial. -/
def monomial (m : List Nat) : M Nat := do
  let ms := (← get).monomials
  if let some i := ms.idxOf? m then return i
  modify fun s => { s with monomials := s.monomials.push m }
  return ms.size

/-- The instance for `e` with its statement; further arguments are looked for among `others`. -/
def Entry.instantiate (en : Entry) (e : Lean.Expr) (others : Array Lean.Expr := #[]) :
    MetaM (Option (Lean.Expr × Lean.Expr)) := do
  let c ← mkConstWithFreshMVarLevels en.thm
  let (xs, bis, t) ← forallMetaTelescope (← inferType c)
  let pattern := match en.trigger with
    | .rewrite => t.appFn!.appArg!
    | .term p => p.instantiateRev xs
    | .arg i => xs[i]?.getD e
  unless ← isDefEq pattern e do return none
  for x in xs.reverse, bi in bis.reverse do
    if ← x.mvarId!.isAssigned then continue
    let type ← instantiateMVars (← inferType x)
    if bi.isInstImplicit then
      let .some i ← trySynthInstance type | return none
      x.mvarId!.assign i
    else if ← others.anyM fun y => do isDefEq type (← inferType y) <&&> isDefEq x y then continue
    else if let some h ← findLocalDeclWithType? type then x.mvarId!.assign (.fvar h)
    else if ← pure (type.hasFVar || type.hasMVar) <||> notM (isProp type) then return none
    else
      let d ← mkDecide type
      unless (← whnfD d).isConstOf ``true do return none
      x.mvarId!.assign (mkApp3 (mkConst ``of_decide_eq_true) type d.appArg! reflBoolTrue)
  return some (← instantiateMVars (mkAppN c xs), ← instantiateMVars t)

/-- `a < b` on ℕ -/
def mkNatLT (a b : Lean.Expr) : Lean.Expr := mkApp4 (mkConst ``LT.lt [0]) (mkConst ``Nat) (mkConst ``instLTNat) a b

/-- `e = e` -/
def natRefl (e : Lean.Expr) : Lean.Expr := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Nat) e

/-- One step of evaluation that needs no registered fact. -/
def reduce? (e : Lean.Expr) : M (Option Lean.Expr) := do
  if let .fvar x := e then return (← x.getDecl).value?
  let e' ← whnfCore e
  if e' != e then return e'
  unless e.getAppFn.constName?.any (← getEnv).isProjectionFn do return ← unfoldDefinition? e
  readField? e (classes := true) fun s => do if (← read).isSome then whnfD s else whnfR s

/-- The value of a closed term. -/
def value? (e : Lean.Expr) : MetaM (Option Nat) := do
  if let (``HPow.hPow, #[_, _, _, _, a, b]) := e.getAppFnArgs then
    if let (some a, some b) := (a.nat?, b.nat?) then return if b ≤ 1024 then some (a ^ b) else none
  tryCatchRuntimeEx (withDefault do return (← whnf e).rawNatLit?) fun _ => pure none

/-- Read a term of type ℕ. -/
partial def poly (e : Lean.Expr) : M Poly := do
  let num (n : Nat) : Poly := ⟨mkApp (mkConst ``Expr.num) (mkRawNatLit n), e, none, if n == 0 then [] else [([], n)]⟩
  if let some n := e.nat? <|> e.rawNatLit? then return num n
  if let some p := (← get).read[e]? then return p
  let bin (c thm : Name) (mk : Lean.Expr → Lean.Expr → Lean.Expr) (a b : Lean.Expr)
      (terms : List (List Nat × Nat) → List (List Nat × Nat) → List (List Nat × Nat)) : M Poly := do
    let (x, y) := (← poly a, ← poly b)
    let p : Poly := ⟨mkApp2 (mkConst c) x.code y.code, e, none, terms x.terms y.terms⟩
    if x.proof.isNone && y.proof.isNone then return p
    let proof := mkApp6 (mkConst thm) a b x.val y.val (x.proof.getD (natRefl a)) (y.proof.getD (natRefl b))
    return { p with val := mk x.val y.val, proof }
  let add := bin ``Expr.add ``add_congr mkNatAdd (terms := (· ++ ·))
  let mul := bin ``Expr.mul ``mul_congr mkNatMul
    (terms := fun l l' => l.flatMap fun (m, c) => l'.map fun (m', c') => (m.merge m', c * c'))
  let step (e' h : Lean.Expr) : M Poly := do
    let p ← poly e'
    return { p with proof := some <| p.proof.elim h (mkApp6 (mkConst ``Eq.trans [1]) (mkConst ``Nat) e e' p.val h ·) }
  let atom (fact : Option Lean.Expr := none) (same : Lean.Expr → M Bool := (isDefEq · e)) : M Poly := do
    let atoms := (← get).atoms
    let var (i : Nat) : Poly := ⟨mkApp (mkConst ``Expr.var) (index i), e, none, [([i], 1)]⟩
    for (a, i) in atoms.zipIdx do
      if e.isApp && a.getAppFn == e.getAppFn then if ← same a then return var i
    modify fun s => { s with atoms := s.atoms.push e }
    let x ← monomial [atoms.size]
    let known ← ((← read).bind (·.terms.find? e.getAppFn.constName)).getD #[] |>.filterMapM fun en =>
      if en.trigger matches .term _ then en.instantiate e else pure none
    for (h, t) in (← fact.toArray.mapM fun h => return (h, ← inferType h)) ++ known do
      modify fun s => { s with pending := s.pending.push (h, t, x) }
    return var atoms.size
  let spec (thm : Name) (a b : Lean.Expr) : M Poly := do
    let (x, y, f) := (← poly a, ← poly b, e.appFn!.appFn!)
    if x.proof.isSome || y.proof.isSome then
      return ← step (mkApp2 f x.val y.val)
        (← mkCongr (← mkCongrArg f (x.proof.getD (natRefl a))) (y.proof.getD (natRefl b)))
    atom (mkApp2 (mkConst thm) a b) fun t =>
      return ((← poly t.appFn!.appArg!).code, (← poly t.appArg!).code) == (x.code, y.code)
  let other : M Poly := do
    for en in ((← read).bind (·.terms.find? e.getAppFn.constName)).getD #[] do
      if en.trigger matches .rewrite then if let some (h, t) ← en.instantiate e then return ← step t.appArg! h
    if let some e' ← reduce? e then return ← step e' (natRefl e)
    match_expr e with
    | Fin.val n i => atom (mkApp2 (mkConst ``Fin.isLt) n i)
    | BitVec.toNat n x => atom (if (← read).isSome then mkApp2 (mkConst ``BitVec.isLt) n x else none)
    | _ => atom
  let p ← do
    unless e.hasFVar || e.hasMVar do
      if let some n ← value? e then return { num n with val := mkRawNatLit n, proof := natRefl e }
    match_expr e with
    | HAdd.hAdd _ _ _ _ a b => add a b
    | Nat.add a b => add a b
    | Nat.succ a => add a (mkNatLit 1)
    | HMul.hMul _ _ _ _ a b => mul a b
    | Nat.mul a b => mul a b
    | HSub.hSub _ _ _ _ a b => spec ``sub_spec a b
    | HDiv.hDiv _ _ _ _ a b => spec ``div_spec a b
    | HMod.hMod _ _ _ _ a b => spec ``mod_spec a b
    | Min.min _ _ a b => spec ``min_spec a b
    | Max.max _ _ a b => spec ``max_spec a b
    | HPow.hPow _ _ _ _ a b =>
      match_expr b with
      | HAdd.hAdd _ _ _ _ k l =>
        step (mkNatMul (mkApp e.appFn! k) (mkApp e.appFn! l)) (mkApp3 (mkConst ``Nat.pow_add) a k l)
      | _ => spec ``pow_spec a b
    | _ => if let .mdata _ e' := e then poly e' else other
  modify fun s => { s with read := s.read.insert e p }
  return p

/-- The row for `h : a ≤ b` or `h : a < b`. -/
def row (strict : Bool) (a b h : Lean.Expr) (goal : Bool) : M Row := do
  let (x, y) := (← poly a, ← poly b)
  let h := if x.proof.isNone && y.proof.isNone then h else
    mkApp7 (mkConst (if strict then ``lt_congr else ``le_congr)) a b x.val y.val (x.proof.getD (natRefl a))
      (y.proof.getD (natRefl b)) h
  let gap : Nat := if strict then 1 else 0
  let mut r : Row := ⟨[], -gap, .fact (mkApp3 (mkConst ``Ineq.le) x.code (mkRawNatLit gap) y.code)
    (mkApp4 (mkConst (if strict then ``Ineq.Holds.of_lt else ``Ineq.Holds.of_le)) ctx x.code y.code h), goal⟩
  for (l, sign) in [(x.terms, (-1 : Int)), (y.terms, 1)] do
    for (m, c) in l do
      r ← if m.isEmpty then pure { r with const := r.const + sign * c }
        else pure { r with coeffs := Row.merge 1 (sign * c) r.coeffs [(← monomial m, 1)] }
  return r.tighten

/-- `fun h : type => k h` -/
def assuming (type : Lean.Expr) (k : Lean.Expr → M (Option Lean.Expr)) : M (Option Lean.Expr) := do
  let h := Lean.Expr.fvar (← mkFreshFVarId)
  return (← k h).map fun b => .lam `h type (b.abstract #[h]) .default

/-- Add the fact `h : t`, as far as it is arithmetic. -/
partial def Facts.add (F : Facts) (h t : Lean.Expr) (goal : Bool) (about : Option Nat := none) : M Facts := do
  let rel (strict : Bool) (α a b h : Lean.Expr) : M Facts := do
    if α.isConstOf ``Nat then
      if let (true, ``HSub.hSub, #[_, _, _, _, c, d]) := (strict, b.getAppFnArgs) then
        return ← F.add (mkApp4 (mkConst ``Nat.add_lt_of_lt_sub) a d c h) (mkNatLT (mkNatAdd a d) c) goal
      return { F with rows := F.rows.push (← row strict a b h goal) }
    let_expr Fin n := α | return F
    let val := mkApp2 (mkConst ``Fin.val) n
    return { F with rows := F.rows.push (← row strict (val a) (val b) h goal) }
  let split (p q h : Lean.Expr) : M Facts := do
    let no ← assuming q fun hq => return (← Facts.add {} hq q goal).rows.find? (·.absurd) |>.map (·.why.false)
    if let some no := no then F.add (mkApp4 (mkConst ``Or.resolve_right) p q h no) p goal
    else return { F with splits := F.splits ++ [⟨p, q, h, about⟩] }
  let ne (α a b h : Lean.Expr) : M Facts := do
    unless α.isConstOf ``Nat do return F
    split (mkNatLT a b) (mkNatLT b a) (mkApp3 (mkConst ``Nat.lt_or_gt_of_ne) a b h)
  let neg (p : Lean.Expr) : M Facts := do
    let p ← whnfR p
    let flip (strict : Bool) (α a b : Lean.Expr) : M Facts := do
      unless α.isConstOf ``Nat do return F
      rel (!strict) α b a (mkApp3 (mkConst (if strict then ``Nat.le_of_not_lt else ``Nat.lt_of_not_le)) a b h)
    match_expr p with
    | LE.le α _ a b => flip false α a b
    | LT.lt α _ a b => flip true α a b
    | Eq α a b => ne α a b h
    | Ne α a b =>
      let q := mkApp3 (mkConst ``Eq [1]) α a b
      F.add (mkApp2 (mkConst ``Classical.byContradiction) q h) q goal
    | Not q => F.add (mkApp2 (mkConst ``Classical.byContradiction) q h) q goal
    | Or p q =>
      let F ← F.add (mkApp3 (mkConst ``not_left) p q h) (mkNot p) goal
      F.add (mkApp3 (mkConst ``not_right) p q h) (mkNot q) goal
    | And p q => split (mkNot p) (mkNot q) (mkApp3 (mkConst ``not_and_cases) p q h)
    | True => F.add (mkApp h (mkConst ``True.intro)) (mkConst ``False) goal
    | _ =>
      let (true, .forallE _ p q _) := (p.isArrow, p) | return F
      unless ← isProp p do return F
      F.add (mkApp3 (mkConst ``and_not_of_not_imp) p q h) (mkAnd p (mkNot q)) goal
  let t ← whnfR t
  match_expr t with
  | And p q =>
    (← F.add (mkApp3 (mkConst ``And.left) p q h) p goal about).add (mkApp3 (mkConst ``And.right) p q h) q goal about
  | Or p q => split p q h
  | LE.le α _ a b => rel false α a b h
  | LT.lt α _ a b => rel true α a b h
  | Eq α a b =>
    unless α.isConstOf ``Nat do
      return if a.isFVar && !b.containsFVar a.fvarId! then { F with aliases := (h, a, b) :: F.aliases } else F
    let le ← row false a b (mkApp3 (mkConst ``Nat.le_of_eq) a b h) goal
    let ge ← row false b a (mkApp3 (mkConst ``Nat.le_of_eq) b a (mkApp4 (mkConst ``Eq.symm [1]) α a b h)) goal
    return { F with eqs := (le, ge) :: F.eqs }
  | Ne α a b => ne α a b h
  | Not p => neg p
  | False =>
    let zero := mkNatLit 0
    rel true (mkConst ``Nat) zero zero (mkApp2 (mkConst ``False.elim [0]) (mkNatLT zero zero) h)
  | _ => return F

/-- Add a fact that holds throughout. -/
def know (h t : Lean.Expr) (about : Option Nat := none) : M Unit := do
  let F ← (← get).facts.add h t false about
  modify ({ · with facts := F })

/-- Read the facts about new atoms. -/
partial def flush : M Unit := do
  let pending ← modifyGet fun s => (s.pending, { s with pending := #[] })
  unless pending.isEmpty do
    for (h, t, x) in pending do know h t x
    flush

/-- Read the hypotheses. -/
def readHypotheses : M Unit := do
  for d in ← getLCtx do
    unless d.isImplementationDetail || d.type.isForall || d.type.isConst do know d.toExpr (← instantiateMVars d.type)

/-- Read the registered facts about `xs` and the subterms of the atoms, except `seen`. -/
partial def readRegistered (R : Registry) (seen xs : Array Lean.Expr) : M (Array Lean.Expr) := do
  let rec parts (e : Lean.Expr) (acc : Array Lean.Expr) : Array Lean.Expr :=
    e.getAppArgs.foldl (fun acc a => if a.hasFVar && a.isApp && !acc.contains a then parts a (acc.push a) else acc) acc
  let all := (← get).atoms.foldl (fun acc a => parts a acc) (seen ++ xs)
  for x in all.extract seen.size do
    unless x.hasLooseBVars do
      for en in ((← inferType x).getAppFn.constName?.bind R.types.find?).getD #[] do
        if let some (h, t) ← en.instantiate x all then know h t
  flush
  return all

/-- A term with its views as parent structures. -/
partial def withParents (x : Lean.Expr) : MetaM (Array Lean.Expr) := do
  let type ← inferType x
  let .const c us := type.getAppFn | return #[x]
  let parents := ((getStructureInfo? (← getEnv) c).map (·.parentInfo)).getD #[]
  return #[x] ++ (← parents.flatMapM fun p => withParents (mkAppN (mkConst p.projFn us) (type.getAppArgs.push x)))

/-- The state in which the registered facts about the variables `xs` are known. -/
def registeredState (R : Registry) (xs : Array Lean.Expr) : MetaM State := do
  let read : M _ := do
    for en in R.types.getD .anonymous #[] do know (mkConst en.thm) (← inferType (mkConst en.thm))
    readRegistered R (← readRegistered R #[] (← xs.flatMapM (withParents ·))) #[]
  let (seen, s) ← read.run R |>.run {}
  return { s with facts := {}, registered := (s.facts, seen) }

/-- Recent results of `registeredState`, by registry and variables. -/
initialize recent : EnvExtension (List ((UInt64 × Array Lean.Expr) × State)) ←
  registerEnvExtension (pure []) (asyncMode := .local)

/-- Add the registered facts, also for the atoms of `goal`. -/
def useRegistered (R : Registry) (F : Facts) (seen : Array Lean.Expr) (goal : Lean.Expr) : M Unit := do
  discard <| Facts.add {} ctx goal false
  let G := (← get).facts
  modify ({ · with facts := ⟨G.rows ++ F.rows, G.eqs ++ F.eqs, G.splits ++ F.splits, []⟩ })
  for (h, x, y) in G.aliases do
    for a in (← get).atoms do
      let f := Lean.Expr.lam `x (← inferType x) (a.abstract #[x]) .default
      if ← pure f.bindingBody!.hasLooseBVars <&&> isTypeCorrect f then know (← mkCongrArg f h) (mkNatEq a (f.beta #[y]))
  discard <| readRegistered R seen #[]

/-! ## Search -/

/-- The monomials linked to the goal. -/
partial def linked (rows : Array Row) (n : Nat) : Array Bool :=
  go (mark (.replicate n false) (rows.filter (·.goal))) (rows.filter (!·.goal))
where
  /-- Mark the monomials of the rows. -/
  mark (s : Array Bool) (rows : Array Row) := rows.foldl (fun s r => r.coeffs.foldl (fun s c => s.set! c.1 true) s) s
  /-- Close under the rows. -/
  go (s : Array Bool) (rows : Array Row) :=
    let (near, far) := rows.partition (·.coeffs.any (s[·.1]!))
    if near.isEmpty then s else go (mark s near) far

/-- For each product `x * m`, the linear facts about `x` multiplied by `m`. -/
def products (rows : Array Row) : M (Array Row) := do
  let ms := (← get).monomials
  let linear := rows.filter fun r => r.coeffs.length ≤ 4 && r.coeffs.all (ms[·.1]!.length == 1)
  let mut out := #[]
  for m in ms, used in linked rows ms.size do
    unless used && 1 < m.length do continue
    for x in m.eraseDups do
      for r in linear.filter (·.coeffs.any (ms[·.1]! == [x])) do
        let m' := m.erase x
        let mut coeffs := [(← monomial m', r.const)].filter (·.2 != 0)
        for (y, c) in r.coeffs do coeffs := Row.merge 1 c coeffs [(← monomial (ms[y]!.merge m'), 1)]
        out := out.push { r with coeffs, const := 0, why := m'.foldl (fun d i => .mul i d) r.why }
  return out

/-- A proof of `False` from `F` and the general facts, whose first `done` disjunctions are used. -/
partial def refute (F : Facts) (deep multiply : Bool) (done := 0) (focus := true) : M (Option Lean.Expr) := do
  checkSystem "index_bound"
  flush
  let mut G := (← get).facts
  if !focus || F.rows.isEmpty && F.eqs.isEmpty && F.splits.isEmpty then
    let mark (r : Row) := { r with goal := true }
    G := { G with rows := G.rows.map mark, eqs := G.eqs.map (Prod.map mark mark) }
  if (← get).fuel == 0 then return none
  modify fun s => { s with fuel := s.fuel - 1 }
  let both (l : List (Row × Row)) := l.toArray.flatMap fun (r, s) => #[r, s]
  let mut rows := F.rows ++ G.rows
  let all := rows ++ both F.eqs ++ both G.eqs
  if multiply then rows := rows ++ (← products all)
  let n := (← get).monomials.size
  let near := linked (if multiply then rows ++ all else all) n
  let keep (r : Row) := r.goal || r.absurd || r.coeffs.any (near[·.1]!)
  if let some d := eliminate n (substitute ((F.eqs ++ G.eqs).filter (keep ·.1)) (rows.filter keep)) then return d.false
  let cases (s : Split) (F : Facts) (done : Nat) : M (Option Lean.Expr) := do
    let branch (p : Lean.Expr) := assuming p fun h => do refute (← F.add h p true) deep multiply done focus
    let some l ← branch s.left | return none
    unless l.bindingBody!.hasLooseBVars do return l.bindingBody!
    let some r ← branch s.right | return none
    return mkApp6 (mkConst ``Or.elim) s.left s.right (mkConst ``False) s.proof l r
  if let s :: rest := F.splits then return ← cases s { F with splits := rest } done
  unless deep do return none
  let some (s, i) := (G.splits.zipIdx.drop done).find? (·.1.about.all (near[·]!)) | return none
  cases s F (i + 1)

/-- A proof of `t`, a part of `goal`. -/
partial def prove (goal t : Lean.Expr) : M (Option Lean.Expr) := do
  let t ← whnfR t
  let both (p q : Lean.Expr) (mk : Lean.Expr) : M (Option Lean.Expr) := do
    let some hp ← prove goal p | return none
    return (← prove goal q).map (mkApp2 mk hp)
  let absurd (neg mk : Lean.Expr) : M (Option Lean.Expr) := Functor.map (mkApp mk) <$> assuming neg fun h => do
    let F ← Facts.add {} h neg true
    let attempt (deep multiply : Bool) (focus := true) := do
      modify ({ · with fuel := 40 }); refute F deep multiply 0 focus
    if (← get).stage == 0 then
      if let some pf ← attempt false false then return pf
      readHypotheses; modify ({ · with stage := 1 })
    if let some pf ← attempt false false then return pf
    let some R ← read | (← attempt false false false).elim (attempt true false) (pure ∘ some)
    if (← get).stage == 1 then
      let some (known, seen) := (← get).registered | return none
      useRegistered R known seen goal; modify ({ · with stage := 2 })
      if let some pf ← attempt false false then return pf
    if let some pf ← attempt true false then return pf
    if let some pf ← attempt false false false then return pf
    if (← get).monomials.any (1 < ·.length) then attempt true true else return none
  match_expr t with
  | True => return mkConst ``True.intro
  | And p q => both p q (mkApp2 (mkConst ``And.intro) p q)
  | Iff p q => both (← mkArrow p q) (← mkArrow q p) (mkApp2 (mkConst ``Iff.intro) p q)
  | Eq α a b =>
    if α.isConstOf ``Nat then return ← both (mkNatLE a b) (mkNatLE b a) (mkApp2 (mkConst ``Nat.le_antisymm) a b)
    let_expr Fin n := α | absurd (mkNot t) (mkApp (mkConst ``Classical.byContradiction) t)
    let val := mkApp2 (mkConst ``Fin.val) n
    return (← prove goal (mkNatEq (val a) (val b))).map (mkApp4 (mkConst ``Fin.eq_of_val_eq) n a b)
  | Not p => absurd p (mkApp (mkConst ``id [0]) t)
  | _ => absurd (mkNot t) (mkApp (mkConst ``Classical.byContradiction) t)

/-- The variables that are not shadowed and not numbers or facts about numbers. -/
def parameters (lctx : LocalContext) : Array Lean.Expr := lctx.foldl (init := #[]) fun xs d =>
  let t := d.type
  if t.getAppFn.constName?.any (![``Nat, ``BitVec, ``Prod, ``Fin].contains ·) && !d.isImplementationDetail &&
    (!isArith t || t.isEq && !(t.getArg! 0).isConstOf ``Nat) &&
    (lctx.findFromUserName? d.userName).any (·.fvarId == d.fvarId) then xs.push d.toExpr else xs

/-- A proof of `goal` from the hypotheses, `facts` and the registered facts `R`, if any. -/
def prove? (goal : Lean.Expr) (facts : Array Lean.Expr) (R : Option Registry) : MetaM (Option Lean.Expr) :=
  withNewMCtxDepth <| withReducible do
    let goal ← instantiateMVars goal
    let run (s : State) : MetaM (Option Lean.Expr) := do
      let (some pf, s) ← (do facts.forM fun h => do know h (← instantiateMVars (← inferType h))
                             prove goal goal : M _).run R |>.run s | return none
      let fvars := (collectFVars {} pf).fvarSet
      let used := (Array.range s.atoms.size).filter (fvars.contains <| index · |>.fvarId!)
      let atoms := (used.map (s.atoms[·]!)).push (mkRawNatLit 0)
      return pf.replaceFVars ((used.map index).push ctx) (((Array.range used.size).map mkRawNatLit).push
        (← (RArray.ofArray atoms (by simp [atoms])).toExpr (mkConst ``Nat) id))
    let some R := R | run {}
    let xs := parameters (← getLCtx)
    if let some s := (recent.getState (← getEnv)).lookup (R.stamp, xs) then return ← run s
    if let some pf ← run {} then return pf
    let s ← registeredState R xs
    modifyThe Core.State fun c => { c with env := recent.modifyState c.env (((R.stamp, xs), s) :: ·.take 7) }
    run s

end

end Crypto.Farkas

namespace Crypto

open Lean Meta Elab Tactic Farkas in
/-- Proves bounds on indices and sizes, also from the given facts and definitions. -/
scoped elab (name := indexBound) "index_bound" extra:((" [" term,* "]")?) : tactic => do
  liftMetaTactic1 fun g => return (← g.intros).2
  withMainContext do
  let mut (R, facts) := (registry.getState (← getEnv), #[])
  for x in extra.raw[1].getSepArgs do
    if let some (.const c _) ← Term.resolveId? x then R := (← entries c).foldl Registry.insert R
    else facts := facts.push (← Tactic.elabTerm x none)
  if ← withReducible (← getMainGoal).assumptionCore then return ← replaceMainGoal []
  let some pf ← withoutExporting (prove? (← getMainTarget) facts R)
    | throwTacticEx `index_bound (← getMainGoal) "no proof from the hypotheses and the registered facts"
  closeMainGoal `index_bound (← mkAuxTheorem (← getMainTarget) pf (zetaDelta := true)) false

end Crypto
