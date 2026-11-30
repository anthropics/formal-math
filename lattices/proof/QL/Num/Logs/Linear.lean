/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Num.Logs.Rules
public meta import Mathlib.Tactic.Linarith.Oracle.SimplexAlgorithm.PositiveVector
public import QL.Tactic.Kernel.Reflect.Tactic
public meta import QL.Tactic.Kernel.Reflect.Tactic
public meta import QL.Tactic.Num.Cast
public meta import Mathlib.Tactic.Ring.Basic
public meta import Batteries.Data.Float.Rat

/-! # The tactic `logs`: linear arithmetic over products of atoms

The polynomials here serve the search: they have rational coefficients and letters for inverses, and never enter a
proof. The identity at the end of a certificate is left to `Reflect.close`. -/

public meta section

namespace QL.Logs

open Lean Meta Elab Tactic Qq Mathlib Mathlib.Meta Mathlib.Tactic Terms Numbers

initialize registerTraceClass `logs

/-! ## Polynomials -/

/-- A sorted list of letters; `2 i` is the atom `i` and `2 i + 1` its inverse. -/
abbrev Mono := List Nat

/-- A sorted list of monomials with their coefficients. -/
abbrev Poly := List (Mono × Rat)

/-- The sum of two polynomials. -/
partial def Poly.add : Poly → Poly → Poly
  | [], q => q
  | p, [] => p
  | p@((m, c) :: p'), q@((n, d) :: q') =>
    if m == n then if c + d == 0 then add p' q' else (m, c + d) :: add p' q'
    else if m < n then (m, c) :: add p' q else (n, d) :: add p q'

/-- The product with a term. -/
def Poly.scale (p : Poly) (m : Mono) (c : Rat) : Poly :=
  if c == 0 then [] else if m.isEmpty then p.map fun (n, d) => (n, c * d)
  else (p.map fun (n, d) => (m.merge n, c * d)).mergeSort (·.1 ≤ ·.1)

/-- The product of two polynomials. -/
def Poly.mul (p q : Poly) : Poly := p.foldl (fun r (m, c) => r.add (q.scale m c)) []

/-- The difference of two polynomials. -/
def Poly.sub (p q : Poly) : Poly := p.add (q.scale [] (-1))

/-- A power. -/
def Poly.pow (p : Poly) (n : Nat) : Poly := n.fold (fun _ _ r => r.mul p) [([], 1)]

/-- The value of a constant polynomial. -/
def Poly.const? : Poly → Option Rat
  | [] => some 0
  | [([], c)] => some c
  | _ => none

/-- The quotient of two monomials. -/
def Mono.div? : Mono → Mono → Option Mono
  | n, [] => some n
  | [], _ => none
  | a :: n, b :: m => if a == b then div? n m else if a < b then (div? n (b :: m)).map (a :: ·) else none

/-! ## Facts -/

/-- A comparison `lhs ≤ rhs`, with the polynomial `rhs - lhs`. -/
structure Fact where
  rel : Ineq
  lhs : Expr
  rhs : Expr
  raw : Poly
  proof : MetaM Expr
  /-- It comes from the negated goal. -/
  goal : Bool := false
  /-- It is `a + 1 ≤ b`, from `a < b` on integers. -/
  sharp : Bool := false
  /-- It is not multiplied by other terms. -/
  alone : Bool := false

/-- The proof of `lhs ≤ rhs`. -/
def Fact.toLe (f : Fact) : MetaM Expr := do
  match f.rel with
  | .eq => mkAppM ``le_of_eq #[← f.proof]
  | .le => f.proof
  | .lt => mkAppM ``le_of_lt.real #[← f.proof]

/-- The fact and, for an equation, the equation turned round. -/
def Fact.bothWays (f : Fact) : List Fact :=
  if f.rel != .eq then [f]
  else [f, { f with lhs := f.rhs, rhs := f.lhs, raw := f.raw.scale [] (-1), proof := f.proof >>= mkEqSymm }]

/-- What is known of the sign of a term. -/
inductive Sign | pos (p : Expr) | nonneg (p : Expr) | ne (p : Expr) | none deriving Inhabited

/-- `0 ≤ x` or `0 ≤ -x` for a letter `x`, strictly or not. -/
structure LetterSign where
  neg : Bool
  strict : Bool
  proof : MetaM Expr

/-- Letters with their signs. -/
abbrev Factors := List (Nat × Option LetterSign)

/-- The sign of the product. -/
def Factors.sign (mult : Factors) : Rat := mult.foldl (fun c x => if x.2.any (·.neg) then -c else c) 1

/-- The product of `c`, the absolute values of the letters and `p`. -/
def Factors.scale (mult : Factors) (c : Rat) (p : Poly) : Poly := p.scale (mult.map (·.1)).mergeSort (mult.sign * c)

/-- A fact times a monomial whose letters have a sign. -/
structure Row where
  fact : Fact
  mult : Factors
  poly : Poly

/-- The atoms, their definitions and the facts. -/
structure State where
  /-- The rules for casts. -/
  cast : Casts
  /-- The atoms of the polynomials. -/
  atoms : Array Expr := #[]
  /-- The number of an atom. -/
  index : Std.HashMap Expr Nat := {}
  /-- The number of atoms that were visited. -/
  done : Nat := 0
  /-- The number of atoms whose marked facts were added. -/
  marked : Nat := 0
  /-- The equations that define atoms. -/
  defs : Std.HashMap Nat Fact := {}
  /-- Proofs that atoms are not zero; these cancel against their inverses. -/
  units : Std.HashMap Nat Expr := {}
  /-- Atoms whose inverse has occurred and that were not visited. -/
  inverted : List Nat := []
  /-- Known signs. -/
  signs : Std.HashMap Expr Sign := {}
  /-- The terms for whose sign all means were tried. -/
  final : Std.HashSet Expr := {}
  /-- The signs that are seen without linear arithmetic. -/
  quick : Std.HashMap Expr Sign := {}
  /-- The signs of letters. -/
  letters : Std.HashMap Nat (Option LetterSign) := {}
  /-- All facts. -/
  facts : Array Fact := #[]
  /-- The facts whose logarithm may be taken, and whether it was. -/
  hyps : Array (Fact × Bool) := #[]
  /-- The terms whose logarithm is not taken apart. -/
  leaves : Array (Expr × Poly) := #[]
  /-- The atoms `max`, `min` and `|·|`, on which cases are made. -/
  splits : Array Nat := #[]
  /-- The chosen instances of the operations. -/
  heads : Std.HashMap (Name × Expr) Expr := {}
  /-- Proofs that are written out only if they are used. -/
  later : IO.Ref (Std.HashMap MVarId (MetaM Expr))
  /-- What `positivity` said of a term in the context that ends with the given variable. -/
  asked : IO.Ref (Std.HashMap (Expr × Option FVarId) Sign)
  /-- The comparisons that were cast to `ℝ`, in the same way. -/
  lifted : IO.Ref (Std.HashMap (Expr × Option FVarId) Expr)
  /-- Whether facts are multiplied by the gaps of ranges. -/
  gaps : Bool := false
  /-- The number of cases left. -/
  fuel : Nat := 40

/-- The state in which no atom is replaced or canceled. -/
def State.plain (s : State) : State := { s with defs := {}, units := {} }

/-- The monad of the search. -/
abbrev M := StateRefT State MetaM

/-- `a * b` -/
def times (a b : Q(ℝ)) : Q(ℝ) := q($a * $b)

/-- `a + b` -/
def plus (a b : Q(ℝ)) : Q(ℝ) := q($a + $b)

/-- `a - b` -/
def less (a b : Q(ℝ)) : Q(ℝ) := q($a - $b)

/-- `a / b` -/
def divided (a b : Q(ℝ)) : Q(ℝ) := q($a / $b)

/-- `-a` -/
def minus (a : Q(ℝ)) : Q(ℝ) := q(-$a)

/-- A proof of `a = b` by `ring`, with variables in place of the atoms. -/
def byRing (s : State) (a b : Q(ℝ)) : MetaM Expr :=
  withLocalDeclsDND (s.atoms.map fun _ => (`x, q(ℝ))) fun xs => do
    let t := (q($a = $b) : Expr).replace fun e =>
      if e.isAppOf ``HAdd.hAdd || e.isAppOf ``HSub.hSub then none else s.index[e]?.map (xs[·]!)
    let g ← mkFreshExprMVar t
    try Reflect.close g.mvarId! .instances <|> AtomM.run .instances (Ring.proveEq g.mvarId!)
    catch _ => Term.TermElabM.run' do
      closeBy g.mvarId! (← `(tactic| (simp only [div_eq_mul_inv, mul_inv, inv_inv, ← inv_pow]; ring1)))
    let (xs, atoms) := (xs.zip s.atoms).filter (t.containsFVar ·.1.fvarId!) |>.unzip
    mkExpectedTypeHint (mkAppN (← mkLambdaFVars xs (← instantiateMVars g)) atoms) q($a = $b)

/-- Whether two terms are the same up to instances and reducible definitions in the arguments. -/
partial def same (a b : Expr) : MetaM Bool := do
  let (a, b) := (a.consumeMData, b.consumeMData)
  if a == b then return true
  unless a.isApp && a.getAppFn == b.getAppFn && a.getAppNumArgs == b.getAppNumArgs && !a.hasLooseBVars do return false
  let info ← getFunInfoNArgs a.getAppFn a.getAppNumArgs
  (a.getAppArgs.zip b.getAppArgs).zipIdx.allM fun ((x, y), i) => do
    if info.paramInfo[i]?.any (·.isInstImplicit) || (← isType x) then withDefault (isDefEq x y)
    else if [``HAdd.hAdd, ``Nat.succ, ``OfNat.ofNat].any (x.isAppOf ·) && (← inferType x).isConstOf ``Nat then
      same x y <||> withReducibleAndInstances (isDefEq x y)
    else same x y <||> withReducible (isDefEq x y)

/-- The number of the atom `e`. -/
def atom (e : Expr) : M Nat := do
  if let some i := (← get).index[e]? then return i
  if let some i ← (← get).atoms.findIdxM? (same e ·) then
    modify fun s => { s with index := s.index.insert e i }
    return i
  modifyGet fun s => (s.atoms.size, { s with atoms := s.atoms.push e, index := s.index.insert e s.atoms.size })

/-- The term `e` as a polynomial in atoms and their inverses. A product or power stays an atom if it would have more
than 200 terms, an exponent above 64 (8 in a denominator) or a monomial of more than 32 letters. -/
partial def parse (e : Expr) : M Poly := do
  let e := e.consumeMData
  let letter : M Poly := return [([2 * (← atom e)], 1)]
  let const (q : Rat) : Poly := if q == 0 then [] else [([], q)]
  let rec inverse (b : Expr) : M Poly := do
    if let some (.mul, _, #[x, y]) := view b then return (← inverse x).mul (← inverse y)
    if let some (.npow, #[n], #[x]) := view b then
      if let some n := n.nat?.filter (· ≤ 8) then return (← inverse x).pow n
    let (m, c) ← match ← parse b with
      | [t] => pure t
      | [] => return []
      | _ => pure ([2 * (← atom b)], 1)
    modify fun s => { s with inverted := m.map (· / 2) ++ s.inverted }
    return [((m.map (· ^^^ 1)).mergeSort, c⁻¹)]
  if let some q := numeral? e then return const q
  match view e with
  | some (.add, _, #[a, b]) => return (← parse a).add (← parse b)
  | some (.sub, _, #[a, b]) => return (← parse a).sub (← parse b)
  | some (.mul, _, #[a, b]) =>
    let (p, q) := (← parse a, ← parse b)
    if p.length * q.length > 200 then letter else return p.mul q
  | some (.div, _, #[a, b]) => return (← parse a).mul (← inverse b)
  | some (.inv, _, #[a]) => inverse a
  | some (.neg, _, #[a]) => return (← parse a).scale [] (-1)
  | some (.npow, #[n], #[a]) =>
    let some n := n.nat?.filter (· ≤ 64) | letter
    let p ← parse a
    if p.length ^ n > 200 || p.any (·.1.length * n > 32) then letter else return p.pow n
  | _ => letter

/-- The fact `lhs ≤ rhs`, `lhs < rhs` or `lhs = rhs`. -/
def mkFact (rel : Ineq) (lhs rhs : Expr) (proof : MetaM Expr) : M Fact :=
  return { rel, lhs, rhs, proof, raw := (← parse rhs).sub (← parse lhs) }

/-- The logarithms of real numbers. -/
def logarithms : List Name := [``Real.log, ``Real.logb]

/-- The logarithms of natural numbers. -/
def natLogarithms : List Name := [``Nat.clog, ``Nat.log, ``Nat.log2, ``Nat.size]

/-- The roundings to natural numbers. -/
def roundings : List Name := [``Nat.ceil, ``Nat.floor]

/-- The operations that are truncated on `ℕ`. -/
def truncated : List Name := [``HDiv.hDiv, ``HSub.hSub]

/-- The functions below which terms are read. -/
def readBelow : List Name := logarithms ++ natLogarithms ++ roundings ++ truncated ++
  [``HAdd.hAdd, ``HMul.hMul, ``HPow.hPow, ``Inv.inv, ``Neg.neg, ``Max.max, ``Min.min, ``abs, ``Real.exp, ``Real.sqrt,
    ``OfNat.ofNat, ``Nat.succ, ``Nat.cast, ``Int.cast, ``Rat.cast, ``NNReal.toReal, ``Int.ceil, ``Int.floor]

/-- For such a function, the number of arguments up to the last type or instance, and of all arguments. -/
def shape? (env : Environment) (f : Name) : Option (Nat × Nat) := do
  guard (readBelow.contains f)
  let rec count (k arity : Nat) : Expr → Nat × Nat
    | .forallE _ _ b info => count (if info.isExplicit then k else arity + 1) (arity + 1) b
    | _ => (k, arity)
  return count 0 0 (← env.find? f).type

/-- Whether one of the functions `fs` occurs in `e`. -/
def mentions (fs : List Name) (e : Expr) : Bool := (e.find? (fs.contains ·.constName)).isSome

/-- `e` with one choice of the instances of the operations; abbreviations of operations and logarithms are unfolded. -/
partial def canonical (e : Expr) : M Expr := do
  let e := e.consumeMData
  let .const f _ := e.getAppFn | return e
  let some (k, arity) := shape? (← getEnv) f | do
    let e' ← whnfR e
    if (view e').isSome || logarithms.contains (headName e') then canonical e' else pure e
  let args := e.getAppArgs
  if args.size != arity then return e
  if let (``OfNat.ofNat, some n, true) := (f, args[1]!.nat?, args[0]!.isConstOf ``Real) then
    return ← canonical (← real n)
  let types := if arity == 6 || f == ``OfNat.ofNat then mkApp args[0]! args[1]! else args[0]!
  let key := (f, if k == 0 then e.getAppFn else types)
  let head := (← get).heads.getD key (mkAppN e.getAppFn (args.extract 0 k))
  modify fun s => { s with heads := s.heads.insert key head }
  return mkAppN head (← (args.extract k).mapM canonical)

/-- The fact that `p` proves. -/
def factOf? (p : Expr) : M (Option Fact) := do
  let t ← whnfR (← instantiateMVars (← inferType p))
  let some c := (comparison? t).filter fun c => !c.negated && c.carrier.isConstOf ``Real | return none
  let (a, b) := (← canonical c.lhs, ← canonical c.rhs)
  mkFact c.rel a b (mkExpectedTypeHint p (mkApp2 t.appFn!.appFn! a b))

/-- Cancels inverses and replaces defined atoms; returns also the multiples of the equations that were used. -/
partial def reduce (s : State) (p : Poly) (used : List (Nat × Mono × Rat) := []) : Poly × List (Nat × Mono × Rat) :=
  p.foldl (init := ([], used)) fun (r, used) (m, c) =>
    let step (x : Nat) (rest : Mono) (value : Poly) :=
      let (q, used) := reduce s (value.scale rest c) ((x, rest, c) :: used)
      (r.add q, used)
    let defined (x : Nat) := x % 2 == 0 && s.defs.contains (x / 2)
    if let some x := m.find? fun x => x % 2 == 1 && m.contains (x - 1) && s.units.contains (x / 2) then
      step x ((m.erase x).erase (x - 1)) [([], 1)]
    else if let some x := (m.find? fun x => defined x && !s.units.contains (x / 2)) <|> m.find? defined then
      step x (m.erase x) (Poly.add ((s.defs[x / 2]?.map Fact.raw).getD []) [([x], 1)])
    else (r.add [(m, c)], used)

/-! ## Linear arithmetic -/

/-- Whether the row is a strict inequality. -/
def Row.strict (r : Row) : Bool := r.fact.rel == .lt && r.mult.all (·.2.any (·.strict))

/-- The fact times the letters `mult`. -/
def mkRow (s : State) (fact : Fact) (mult : Factors) : Row :=
  { fact, mult, poly := (reduce s (mult.scale 1 fact.raw)).1 }

/-- Drops the rows with a monomial that no other row can cancel. -/
partial def prune (rows : Array Row) : Array Row :=
  let signs := rows.foldl (init := ({} : Std.HashSet (Mono × Bool))) fun h r =>
    r.poly.foldl (init := h) fun h (m, c) =>
      if r.fact.rel == .eq then (h.insert (m, true)).insert (m, false) else h.insert (m, decide (0 < c))
  let kept := rows.filter fun r => r.poly.all fun (m, c) => signs.contains (m, decide (c < 0))
  if kept.size < rows.size then prune kept else kept

/-- The simplex method in floating point for `A v = e`, `v ≥ 0`, with the last unit vector `e` of length `m`: the
columns of a basis that seems to solve it. The right side is perturbed by about `δ` against cycling. -/
def basis? (m : Nat) (columns : Array (List (Nat × Float))) (δ : Float) : Option (Array Nat) := Id.run do
  let const (c : Float) : FloatArray := ⟨.replicate m c⟩
  let dot (u : FloatArray) (a : List (Nat × Float)) : Float := a.foldl (fun s (i, c) => s + u[i]! * c) 0
  let sub (u : FloatArray) (c : Float) (v : FloatArray) : FloatArray :=
    m.fold (fun i _ u => if v[i]! == 0 then u else u.set! i (u[i]! - c * v[i]!)) u
  let mut inv := (Array.range m).map ((const 0).set! · 1)
  let mut x : FloatArray := ⟨(Array.range m).map fun i => δ * (1 + (i * 7919 % 1009).toFloat / 1009)⟩
  x := x.set! (m - 1) 1
  let mut (y, basis) := (const 1, Array.replicate m none)
  for _ in [:10 * m + 50] do
    if y[m - 1]! < 1e-9 && inv.all (·[m - 1]! > -1e-9) then break
    let (j, price) := columns.size.fold (init := (0, 1e-9)) fun j _ best =>
      let p := dot y columns[j]
      if p > best.2 then (j, p) else best
    if price == 1e-9 then break
    let d := inv.map (dot · columns[j]!)
    let some r := m.fold (init := none) fun i _ (best : Option Nat) =>
        if d[i]! > 1e-9 && best.all fun r => x[i]! / d[i]! < x[r]! / d[r]! then i else best
      | break
    let row := sub (const 0) (-1 / d[r]!) inv[r]!
    let step := x[r]! / d[r]!
    for i in [:m] do
      if d[i]! != 0 && i != r then
        inv := inv.modify i (sub · d[i]! row)
        x := x.set! i (x[i]! - d[i]! * step)
    (inv, x, y, basis) := (inv.set! r row, x.set! r step, sub y price row, basis.set! r (some j))
  return if y[m - 1]! < 1e-8 then some basis.reduceOption else none

/-- Coefficients with which the rows add up to `0 < 0`. Up to 30 columns the search is exact; else it is exact on a
basis found in floating point and, if that fails, on up to 250 columns. -/
def certificate? (rows : Array Row) : MetaM (Option (Array (Row × Rat))) := do
  let columns := (prune rows).flatMap fun r => if r.fact.rel == .eq then #[(r, (1 : Rat)), (r, -1)] else #[(r, 1)]
  unless columns.any (·.1.fact.goal) do return none
  let names : Std.HashMap Mono Nat := columns.foldl (init := {}) fun h (r, _) =>
    r.poly.foldl (fun h (m, _) => h.insertIfNew m h.size) h
  let exact (columns : Array (Row × Rat)) : MetaM (Option (Array (Row × Rat))) := do
    let values := columns.zipIdx.toList.flatMap fun ((r, sign), j) => r.poly.map fun (m, c) => (names[m]!, j, sign * c)
    let A : Linarith.SimplexAlgorithm.SparseMatrix names.size columns.size :=
      Linarith.SimplexAlgorithm.UsableInSimplexAlgorithm.ofValues values
    let some v ← observing? (Linarith.SimplexAlgorithm.findPositiveVector A (columns.toList.findIdxs (·.1.strict)))
      | return none
    let den := v.foldl (fun (d : Nat) x => d.lcm x.den) 1
    return some ((columns.zip v).filterMap fun ((r, sign), c) => if c == 0 then none else some (r, sign * c * den))
  if columns.size ≤ 30 then return ← exact columns
  let scaled := columns.map fun (r, sign) =>
    let size := Rat.toFloat (r.poly.foldl (fun a (_, c) => max a c.abs) 0)
    (if r.strict then [(names.size, 1)] else []) ++ r.poly.map fun (m, c) => (names[m]!, (sign * c).toFloat / size)
  for δ in [1e-7, 1e-11] do
    let some basis := basis? (names.size + 1) scaled δ | return none
    if let some cert ← exact (basis.filterMap (columns[·]?)) then return cert
  trace[logs] "the basis in floating point fails, {columns.size} columns"
  if columns.size ≤ 250 then exact columns else return none

/-- The term that a letter stands for. -/
def letterExpr (s : State) (x : Nat) : Q(ℝ) :=
  let a : Q(ℝ) := s.atoms[x / 2]!
  if x % 2 == 0 then a else q($a⁻¹)

/-- The contradiction; `goal` proves the rows that come from the negated goal. -/
def contradiction (s : State) (cert : Array (Row × Rat)) (goal : Option Expr := none) : MetaM Expr := do
  let mut terms : Array (Bool × Expr × Expr) := #[]
  let term (f : Fact) (m : Expr) : Expr := times m (less f.rhs f.lhs)
  let mut total : Poly := []
  for (r, c) in cert do
    let p ← if r.fact.goal then goal.elim r.fact.proof pure else r.fact.proof
    total := total.add (r.mult.scale c r.fact.raw)
    if r.fact.rel == .eq then
      let m := r.mult.foldl (fun m x => times m (letterExpr s x.1)) (rat (r.mult.sign * c))
      terms := terms.push (false, term r.fact m, mkApp4 (mkConst ``term_eq) r.fact.lhs r.fact.rhs m p)
      continue
    let weak (strict : Bool) (p : Expr) : MetaM Expr :=
      if strict && !r.strict then mkAppM ``le_of_lt.real #[p] else pure p
    let mut m : Expr := rat c
    let mut hm ← weak true (mkApp (mkConst ``succ_pos) (mkRawNatLit (c.num.natAbs - 1)))
    for (x, sign) in r.mult do
      let some sign := sign | throwError "logs: a factor without sign"
      let e := if sign.neg then minus (letterExpr s x) else letterExpr s x
      let rule := mkConst (if r.strict then ``mul_pos.real else ``mul_nonneg.real)
      hm := mkApp4 rule m e hm (← weak sign.strict (← sign.proof))
      m := times m e
    let rule := mkConst (if r.strict then ``term_lt else ``term_le)
    terms := terms.push (r.strict, term r.fact m, mkApp5 rule r.fact.lhs r.fact.rhs m hm (← weak (r.fact.rel == .lt) p))
  let equations := (reduce s total).2.foldl (init := ({} : Std.HashMap Nat Poly)) fun h (x, m, c) =>
    h.insert x ((h.getD x []).add [(m, c)])
  for (x, q) in equations do
    let parts := q.map fun (m, c) => m.foldl (fun t x => times t (letterExpr s x)) (rat c)
    let first :: rest := parts | continue
    let a : Q(ℝ) := s.atoms[x / 2]!
    let cancel : Fact :=
      { rel := .eq, lhs := q($a * $a⁻¹), rhs := q((1 : ℝ)), raw := []
        proof := pure (mkApp2 (mkConst ``mul_inv_cancel₀.real) a (s.units.getD (x / 2) a)) }
    let some f := if x % 2 == 0 then s.defs[x / 2]? else some cancel | failure
    let m := rest.foldl plus first
    terms := terms.push (false, term f m, mkApp4 (mkConst ``term_eq) f.lhs f.rhs m (← f.proof))
  let some first := terms.findIdx? (·.1) | throwError "logs: no strict inequality"
  let zero : Expr := q((0 : ℝ))
  let (sum, pos) := (terms.eraseIdx! first).foldl (init := terms[first]!.2) fun (sum, pos) (strict, t, p) =>
    (plus sum t, mkApp5 (mkConst (if strict then ``add_pos.real else ``add_pos_of_pos_of_nonneg.real)) t zero sum pos p)
  return mkApp4 (mkConst ``ne_of_gt.real) sum zero pos (← byRing s sum zero)

/-- The fact `0 < 1`; its multiples give the signs of monomials. -/
def unitFact : M Fact := do
  mkFact .lt q((0 : ℝ)) q((1 : ℝ)) (pure q((zero_lt_one : (0 : ℝ) < 1)))

/-- The row that gives the sign of a monomial. -/
def signRow (mult : Factors) : M Row := return mkRow (← get).plain (← unitFact) mult

/-- The rows that can cancel a monomial of `rows`, and so on; `signs m` are the signs of the letters of `m`. -/
partial def close (signs : Mono → M (Option Factors)) (rows pool : Array Row) (seen : Std.HashSet (Mono × Bool) := {}) :
    M (Array Row × Array Row × Std.HashSet (Mono × Bool)) := do
  let mut seen' := seen
  let mut new := #[]
  for r in rows do
    for (m, c) in r.poly do
      for sign in if r.fact.rel == .eq then [true, false] else [decide (0 < c)] do
        if m.isEmpty || seen'.contains (m, sign) then continue
        seen' := seen'.insert (m, sign)
        if let some mult ← signs m then
          let row ← signRow mult
          if row.poly.all fun (_, c) => decide (c < 0) == sign then new := new.push row
  let (fits, pool) := pool.partition fun r => r.poly.any fun (m, c) =>
    seen'.contains (m, decide (c < 0)) || r.fact.rel == .eq && seen'.contains (m, decide (0 < c))
  if fits.isEmpty then return (rows ++ new, pool, seen')
  let (more, pool, seen) ← close signs fits pool seen'
  return (rows ++ new ++ more, pool, seen)

/-- A proof of `a ≤ b` or `a < b` from `rows`, by linear arithmetic; it is written out by `complete`. -/
def linear? (rows : Array Row) (strict : Bool) (a b : Expr) (signs : Mono → M (Option Factors) := fun _ => pure none)
    (rowsOf : Fact → M (Array Row) := fun f => return #[mkRow (← get) f []]) : M (Option Expr) := do
  let negated := { ← mkFact (if strict then .le else .lt) b a failure with goal := true }
  let (rows, _) ← close signs (← rowsOf negated) (rows.filter (!·.fact.goal))
  let some cert ← certificate? (rows.push (mkRow (← get) (← unitFact) [])) | return none
  let s ← get
  let compare (strict : Bool) (a b : Q(ℝ)) : Expr := if strict then q($a < $b) else q($a ≤ $b)
  let p ← mkFreshExprSyntheticOpaqueMVar (compare strict a b)
  s.later.modify (·.insert p.mvarId! <| withLocalDeclD `h (compare (!strict) b a) fun h => do
    let rule := mkConst (if strict then ``lt_of_not_ge.real else ``le_of_not_gt.real)
    return mkApp3 rule a b (← mkLambdaFVars #[h] (← contradiction s cert h)))
  return p

/-- Fills in the proofs that `linear?` has put off and that `p` uses. -/
partial def complete (p : Expr) : M Expr := do
  let later ← (← get).later.get
  let missing ← (← getMVars p).filterM fun g => return later.contains g && !(← g.isAssigned)
  for g in missing do
    if let some proof := later[g]? then g.withContext do g.assign (← proof)
  if missing.isEmpty then instantiateMVars p else complete p

end QL.Logs
