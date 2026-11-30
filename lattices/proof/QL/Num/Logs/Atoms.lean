/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Num.Logs.Linear
public import QL.Tactic.Num.Cast
public meta import QL.Tactic.Num.Cast
public meta import QL.Num.Logs.Linear
public meta import QL.Num.Interval.Tactic
public meta import Mathlib.Data.Nat.Log
public meta import Mathlib.Tactic.Positivity.Core

/-! # The tactic `logs`: signs, upper bounds and logarithms of terms -/

public meta section

namespace QL.Logs

open Lean Meta Elab Tactic Qq Mathlib Mathlib.Meta Mathlib.Tactic Terms Numbers

/-! ## Casts -/

/-- The comparison `p` as a comparison of real numbers; the negation of an inequality is turned round. It is cast once
in a context. -/
def toReal (p : Expr) : M Expr := do
  let key : Expr × Option FVarId := (p, (← getLCtx).lastDecl.map LocalDecl.fvarId)
  let lifted := (← get).lifted
  if let some q := (← lifted.get)[key]? then return q
  let q ← instantiateMVars (← liftFact (← get).cast (mkConst ``Real) (← positive p))
  lifted.modify (·.insert key q)
  return q

/-- The natural number whose cast is `e`. -/
partial def natural? (e : Expr) : Option Expr :=
  if let some n := e.nat? then mkNatLit n else
  match e.getAppFnArgs, view e with
  | (``Nat.cast, #[_, _, n]), _ => n
  | _, some (.add, _, #[a, b]) => do mkNatAdd (← natural? a) (← natural? b)
  | _, some (.mul, _, #[a, b]) => do mkNatMul (← natural? a) (← natural? b)
  | _, some (.npow, #[n], #[a]) => do mkNatPow (← natural? a) n
  | _, _ => none

/-! ## Signs -/

/-- A proof of `0 ≤ e`. -/
def Sign.nonneg? : Sign → MetaM (Option Expr)
  | .pos p => mkAppM ``le_of_lt.real #[p]
  | .nonneg p => pure p
  | _ => pure Option.none

/-- A proof of `e ≠ 0`. -/
def Sign.ne? : Sign → MetaM (Option Expr)
  | .pos p => mkAppM ``ne_of_gt.real #[p]
  | .ne p => pure p
  | _ => pure Option.none

/-- The sign that `positivity` finds; it is asked once for a term in a context. -/
def positivity (e : Q(ℝ)) : M Sign := do
  let key : Expr × Option FVarId := (e, (← getLCtx).lastDecl.map LocalDecl.fvarId)
  let asked := (← get).asked
  if let some s := (← asked.get)[key]? then return s
  let (pos, nonneg, ne) : Expr × Expr × Expr := (q(0 < $e), q(0 ≤ $e), q($e ≠ 0))
  let proof (p t : Expr) : MetaM Expr := do instantiateMVars (← mkExpectedTypeHint p t)
  let (zα, pα) : Q(Zero ℝ) × Q(PartialOrder ℝ) := (q(Real.instZero), q(Real.partialOrder))
  let s ← try
    match ← withLCtx' (← contextOf e) (withReducibleAndInstances (Positivity.core zα (some pα) e)) with
    | .positive p => pure (Sign.pos (← proof p pos))
    | .nonnegative p => pure (.nonneg (← proof p nonneg))
    | .nonzero p => pure (.ne (← proof p ne))
    | .none => pure .none
  catch _ => pure .none
  asked.modify (·.insert key s)
  return s

/-- The rule that gives `0 < op ..`. -/
def posRule? : Op → Option Name
  | .mul => ``mul_pos.real | .div => ``div_pos.real | .inv => ``inv_pos_of_pos.real | .sqrt => ``Real.sqrt_pos_of_pos
  | .npow => ``pow_pos.real | .zpow => ``zpow_pos.real | .rpow => ``Real.rpow_pos_of_pos
  | _ => none

/-- The rule that gives `0 ≤ op ..`. -/
def nonnegRule? : Op → Option Name
  | .mul => ``mul_nonneg.real | .div => ``div_nonneg.real | .inv => ``inv_nonneg_of_nonneg.real
  | .add => ``add_nonneg.real | .npow => ``pow_nonneg.real | .zpow => ``zpow_nonneg.real
  | .rpow => ``Real.rpow_nonneg
  | _ => none

/-- The rule that gives `op .. ≠ 0`. -/
def neRule? : Op → Option Name
  | .mul => ``mul_ne_zero.real | .div => ``div_ne_zero.real | .inv => ``inv_ne_zero.real
  | .npow => ``pow_ne_zero.real | .zpow => ``zpow_ne_zero.real
  | _ => none

mutual

/-- The sign of `op` applied to `args`, from the signs of these. -/
partial def signByShape (e : Expr) (op : Op) (kept args : Array Expr) (linear : Bool) : M Sign := do
  let signs ← if op == .sub || op == .max then pure #[] else args.mapM (sign · linear)
  let use (rule : Option Name) (ps : Array (Option Expr)) : OptionT MetaM Expr := do
    mkAppM (← OptionT.mk (pure rule)) (← OptionT.mk (pure (ps.mapM id)))
  let back (iff : Name) (p : Option Expr) := use ``Iff.mpr #[mkAppN (mkConst iff) args, p]
  let pos := signs.map fun | .pos p => some p | _ => none
  let nonneg ← signs.mapM (·.nonneg?)
  let ne ← signs.mapM (·.ne?)
  let kept := kept.map some
  let positive := match op with
    | .add => use ``add_pos_of_pos_of_nonneg.real #[pos[0]!, nonneg[1]!] <|>
      use ``add_pos_of_nonneg_of_pos.real #[nonneg[0]!, pos[1]!]
    | .abs => back ``abs_pos.real ne[0]!
    | _ => use (posRule? op) (pos ++ kept)
  let nonzero := if op == .neg then back ``neg_ne_zero.real ne[0]! else use (neRule? op) (kept ++ ne)
  let found ← (Sign.pos <$> positive <|> Sign.nonneg <$> use (nonnegRule? op) (nonneg ++ kept) <|>
    Sign.ne <$> nonzero).run
  let result := found.getD .none
  if result matches .none | .ne _ && [Op.sqrt, .abs, .exp, .npow, .max].contains op then
    let s ← positivity e
    unless s matches .none do return s
  return result

/-- The sign of a numeral, a cast, a logarithm or an atom. -/
partial def signOfLeaf (e : Expr) (linear : Bool) : M Sign := do
  let mut result := Sign.none
  if let some n := e.nat? then
    let same ← mkEqRefl e
    result := if n == 0 then .nonneg q(le_refl (0 : ℝ)) else if n == 1 then .pos q((zero_lt_one : (0 : ℝ) < 1))
      else .pos (mkApp3 (mkConst ``numeral_pos) e (mkRawNatLit (n - 1)) same)
  else
    let x := if e.isAppOfArity ``Nat.cast 3 then e.appArg! else e
    if logarithms.contains (headName e) then
      if e.appArg!.nat?.isSome then result ← positivity e
      if let (.none, some args) := (result, e.getAppArgs.mapM natural?) then
        let rule := if args.size == 1 then ``Real.log_natCast_nonneg else ``Real.logb_natCast_natCast_nonneg
        let p ← toReal (mkAppN (mkConst rule) args)
        result := .nonneg (← mkExpectedTypeHint p (← mkAppM ``LE.le #[q((0 : ℝ)), e]))
    else if x != e && (roundings ++ natLogarithms ++ truncated).contains (headName x) then
      result := .nonneg (mkApp (mkConst ``Nat.cast_nonneg.real) x)
      if !roundings.contains (headName x) then if let .pos p ← positivity e then result := .pos p
      if x.isAppOf ``Nat.ceil && (x.getArg! 0).isConstOf ``Real then
        if let .pos p ← sign x.appArg! linear then result := .pos (← mkAppM ``ceil_pos #[p])
    else if !x.isFVar || (← Signs.candidates x).any (· != ``NeZero.ne) then result ← positivity e
    else if x != e then result := .nonneg (mkApp (mkConst ``Nat.cast_nonneg.real) x)
  return result

/-- The sign of `e` by linear arithmetic, if it improves on `known`. -/
partial def signByFacts (e : Expr) (known : Sign) : M Sign := do
  let mut result := known
  let signs (m : Mono) : M (Option Factors) := do
    let [x] := m | return none
    return (← (← sign (letterExpr (← get) x) false).nonneg?).map fun p => [(x, some ⟨false, false, pure p⟩)]
  let rows := (← get).hyps.map fun (f, _) => { fact := { f with goal := false }, mult := [], poly := f.raw : Row }
  let linear? (strict : Bool) (a b : Expr) : M (Option Expr) := do
    let s ← modifyGet fun s => (s, s.plain)
    try linear? rows strict a b signs finally modify ({ · with defs := s.defs, units := s.units })
  if e.isAppOfArity ``Real.log 1 then
    if let some p ← linear? true (← real 1) e.appArg! then result := .pos (← mkAppM ``Real.log_pos #[p])
    else if let some p ← linear? false (← real 1) e.appArg! then result := .nonneg (← mkAppM ``Real.log_nonneg #[p])
  if let (``Real.logb, #[b, x]) := e.getAppFnArgs then
    if let some hb ← linear? true (← real 1) b then
      if let some p ← linear? true (← real 1) x then result := .pos (← mkAppM ``Real.logb_pos #[hb, p])
      else if let some p ← linear? false (← real 1) x then result := .nonneg (← mkAppM ``Real.logb_nonneg #[hb, p])
  if result matches .pos _ then pure ()
  else if let some p ← linear? true (← real 0) e then result := .pos p
  else if result matches .none then
    if let some p ← linear? false (← real 0) e then result := .nonneg p
  else if let .ne p := result then
    if let some q ← linear? false (← real 0) e then result := .pos (← mkAppM ``lt_of_le_of_ne'.real #[q, p])
  return result

/-- The sign of `e`: by its shape, by `positivity`, by linear arithmetic if `linear`. -/
partial def sign (e : Expr) (linear := true) : M Sign := do
  let recorded := (← get).signs.getD e .none
  if recorded matches .pos _ || (← get).final.contains e then return recorded
  if let (some s, false) := ((← get).quick[e]?, linear) then return s
  let mut result ← match view e with
    | some (op, kept, args) => signByShape e op kept args linear
    | none => signOfLeaf e linear
  if let (.nonneg p, .ne q) := (result, recorded) then result := .pos (← mkAppM ``lt_of_le_of_ne'.real #[p, q])
  if result matches .none then result := recorded
  if linear && !result matches .pos _ then result ← signByFacts e result
  if linear || result matches .pos _ then
    modify fun s => { s with signs := s.signs.insert e result, final := s.final.insert e }
  else modify fun s => { s with quick := s.quick.insert e result }
  return result

end

/-- Records that `e` is positive or not zero, and what follows for its factors. -/
partial def record (e : Expr) (known : Sign) : M Unit := do
  let old ← sign e false
  if old matches .pos _ && (view e).isNone then return
  let some ne ← known.ne? | do
    let .nonneg p := known | return
    if let .ne ne := old then record e (.pos (← mkAppM ``lt_of_le_of_ne'.real #[p, ne]))
    else modify fun s => { s with signs := s.signs.insert e known, quick := {}, final := {} }
  let new ← if let (.ne _, .nonneg p) := (known, old) then Sign.pos <$> mkAppM ``lt_of_le_of_ne'.real #[p, ne]
    else pure (if old matches .pos _ then old else known)
  modify fun s => { s with signs := s.signs.insert e new, quick := {}, final := {} }
  let some (op, kept, args) := view e | return
  let forth (iff : Expr) := mkAppM ``Iff.mp #[iff, ne]
  let atArgs (rule : Name) := mkAppN (mkConst rule) args
  match op with
  | .mul | .div =>
    let both ← forth (atArgs (if op == .mul then ``mul_ne_zero_iff.real else ``div_ne_zero_iff.real))
    record args[0]! (.ne (← mkAppM ``And.left #[both]))
    record args[1]! (.ne (← mkAppM ``And.right #[both]))
    if let (.mul, .pos p) := (op, new) then
      for (rule, given, other) in [(``pos_of_mul_pos_right.real, 0, 1), (``pos_of_mul_pos_left.real, 1, 0)] do
        if let .pos q ← sign args[given]! false then
          record args[other]! (.pos (← mkAppM rule #[p, ← mkAppM ``le_of_lt.real #[q]]))
  | .rpow => if let some hy ← (← sign kept[0]!).ne? then record args[0]! (.ne (← mkAppM ``ne_zero_of_rpow #[hy, ne]))
  | .npow =>
    if let some (n + 1) := kept[0]!.nat? then
      let exponent := mkApp (mkConst ``Nat.succ_ne_zero) (mkNatLit n)
      record args[0]! (.ne (mkApp4 (mkConst ``ne_zero_pow.real) args[0]! kept[0]! exponent ne))
  | .sqrt => record args[0]! (.pos (← forth (atArgs ``Real.sqrt_ne_zero')))
  | .inv => record args[0]! (.ne (← forth (← mkAppM ``Iff.ne #[atArgs ``inv_eq_zero.real])))
  | .abs => record args[0]! (.ne (← forth (atArgs ``abs_ne_zero.real)))
  | _ => pure ()

/-! ## Atoms and logarithms -/

/-- Adds the comparisons in `p`; logarithms of hypotheses may be taken later. -/
def add (p : Expr) (hyp := true) (sharp := false) (goal := false) : M Unit := do
  for q in ← conjuncts p do
    let some f ← factOf? (← if hyp then toReal q else pure q) | continue
    let f := { f with sharp, goal }
    modify fun s => { s with facts := s.facts.push f, hyps := if hyp then s.hyps.push (f, false) else s.hyps }

/-- Defines the atom `i` by the equation `p`. -/
def define (i : Nat) (p : Expr) : M Unit := do
  let some f ← factOf? p | return
  let value ← parse f.rhs
  let s ← get
  if (reduce s value).1.any (·.1.contains (2 * i)) then return
  set { s with defs := s.defs.insert i { f with lhs := s.atoms[i]!, raw := value.sub [([2 * i], 1)] } }

/-- An exponent in `ℕ` or `ℤ` as a real number: a proof of `↑n = y`. -/
def exponent (cast : Name) (n : Expr) : M Expr := do
  let e ← mkAppOptM cast #[mkConst ``Real, none, n]
  let r ← pushCasts (← get).cast e
  mkExpectedTypeHint (← r.getProof) (← mkEq e (← canonical r.expr))

/-- The logarithm of `e`. -/
def mkLog (e : Expr) : Expr := mkApp (mkConst ``Real.log) e

/-- The equation that takes `log e` apart. -/
def expand? (e : Expr) : M (Option Expr) := do
  if e.nat? == some 1 then return mkConst ``Real.log_one
  let some (op, kept, args) := view e | return none
  let a := args[0]?.getD kept[0]!
  match op with
  | .mul | .div =>
    let (some ha, some hb) := (← (← sign a).ne?, ← (← sign args[1]!).ne?) | return none
    mkAppM (if op == .mul then ``Real.log_mul else ``Real.log_div) #[ha, hb]
  | .npow => mkAppM ``Log.npow #[a, ← exponent ``Nat.cast kept[0]!]
  | .zpow => mkAppM ``Log.zpow #[a, ← exponent ``Int.cast kept[0]!]
  | .rpow => if let .pos p ← sign a then mkAppM ``Real.log_rpow #[p, kept[0]!] else return none
  | .sqrt => (← (← sign a).nonneg?).mapM fun p => mkAppM ``Real.log_sqrt #[p]
  | .inv => return mkApp (mkConst ``Real.log_inv) a
  | .exp => return mkApp (mkConst ``Real.log_exp) a
  | .abs => return mkApp (mkConst ``Real.log_abs) a
  | .neg => return mkApp (mkConst ``Real.log_neg_eq_log) a
  | _ => return none

/-- A proof of `Up 1 e u`: `u = log e` if `e ≠ 0`; else the least of the bounds by the hypotheses and by the shape
of `e`. -/
partial def up (e : Expr) (visited : List Expr := []) (exact := true) : M Expr := do
  if exact then if (← (← sign e).ne?).isSome then return mkApp (mkConst ``Up.self) e
  let hyps := (← get).hyps.toList.flatMap (·.1.bothWays)
  let facts := if exact && !visited.contains e then hyps else []
  let found := (← facts.filterMapM (byFact e · (e :: visited))) ++ (← byShape e visited).toList
  let first :: others := found | return mkApp (mkConst ``Up.self) e
  others.foldlM (fun p q => mkAppM ``Up.min #[p, q]) first
where
  /-- The bound by a hypothesis `e ≤ b`, `|e| ≤ b` or `c e + .. ≤ b`. -/
  byFact (e : Expr) (f : Fact) (visited : List Expr) : M (Option Expr) := do
    let (a, b) := (f.lhs, f.rhs)
    if e.occurs b then return none
    if a == e then
      return ← (← (← sign e).nonneg?).mapM fun p => do mkAppM ``Up.of_le #[p, ← f.toLe, ← up b visited]
    if a.isAppOfArity ``abs 4 && a.appArg! == e then return ← mkAppM ``Up.of_abs_le #[← f.toLe, ← up b visited]
    let ([(x, 1)], none, true) := (← parse e, view e, e.occurs a) | return none
    let some c := ((← parse a).lookup x).filter (0 < ·) | return none
    let bound ← canonical (divided b (rat c))
    let (some p, some q) := (← (← sign e).nonneg?, ← (← sign (less bound e)).nonneg?) | return none
    mkAppM ``Up.of_sub_nonneg #[p, q, ← up bound visited]
  /-- The bound by the operation or the logarithm at the head. -/
  byShape (e : Expr) (visited : List Expr) : M (Option Expr) := do
    if e.isAppOf ``Real.log || e.isAppOf ``Real.logb && e.appFn!.appArg!.nat? == some 2 then
      return ← (← (← sign e).nonneg?).mapM fun p => do
        mkAppM (if e.isAppOf ``Real.log then ``Up.of_log else ``Up.of_logb) #[p, ← up e.appArg! visited]
    let some (op, kept, args) := view e | return none
    let parts (rule : Name) : M (Option Expr) := do mkAppM rule (← args.mapM (up · visited))
    match op with
    | .mul => parts ``Up.mul
    | .max => parts ``Up.max
    | .sqrt => parts ``Up.sqrt
    | .abs => parts ``Up.abs
    | .neg => parts ``Up.neg
    | .div => (← (← sign args[1]!).ne?).mapM fun hb => do mkAppM ``Up.div #[← up args[0]! visited, hb]
    | .npow => mkAppM ``Up.npow #[← exponent ``Nat.cast kept[0]!, ← up args[0]! visited]
    | .rpow => (← (← sign kept[0]!).nonneg?).mapM fun hy => do mkAppM ``Up.rpow #[hy, ← up args[0]! visited]
    | .add | .sub =>
      let (j, p) ← sum e visited false
      if j == 1 then return p
      let cast ← mkAppOptM ``Nat.cast #[mkConst ``Real, none, mkNatAdd (mkNatLit (j - 1)) (mkNatLit 1)]
      mkAppM ``Up.count #[mkNatLit (j - 1), ← mkExpectedTypeHint (← mkEqRefl cast) (← mkEq cast (← real j)), p]
    | _ => return none
  /-- The bound of a sum, with the number of its terms. -/
  sum (e : Expr) (visited : List Expr) (inner := true) : M (Nat × Expr) := do
    let some (op, _, #[a, b]) := view e | return (1, ← up e visited)
    unless op == .add || op == .sub do return (1, ← up e visited)
    if inner && (← get).hyps.any fun (f, _) => f.goal && e.occurs f.lhs then return (1, ← up e visited)
    let (i, ha) ← sum a visited
    if op == .sub then
      if let (some h, some hb) := (← (← sign e).nonneg?, ← (← sign b).nonneg?) then
        return (i, ← mkAppM ``Up.sub_nonneg #[h, hb, ha])
    let (j, hb) ← sum b visited
    return (i + j, ← mkAppM (if op == .add then ``Up.add else ``Up.sub) #[ha, hb])

/-- Adds the facts marked `@[num f]` on the term `x` whose hypotheses are signs. Bounds of a constant are read as `≤`:
in floating point, two strict ones that lie close together pass for a contradiction. -/
def addFactsOn (x : Expr) (hyp := true) : M Unit := do
  let side (g : MVarId) : M Unit := do
    let t ← instantiateMVars (← g.getType)
    let bySign : M Unit := do
      let some { rel := .le, negated := false, carrier, lhs, rhs } := comparison? t | failure
      guard (carrier.isConstOf ``Real && lhs.nat? == some 0)
      g.assign (← mkExpectedTypeHint (← (← (← sign (← canonical rhs)).nonneg?).getDM failure) t)
    bySign <|> do (closeBy g (← `(tactic| num_sign))).run'
  for fact in ← factsOn (headName x) do
    let some p ← (some <$> factAt fact x side) <|> pure none | continue
    let weak ← if x.hasFVar then pure none else (observing? (mkAppM ``le_of_lt.real #[p]) : MetaM _)
    add (weak.getD p) hyp

/-- The prime factors below `1000`, and the rest. -/
def factors (n : Nat) : List Nat := Id.run do
  let mut (n, out) := (n, [])
  for p in [2:1000] do
    while n % p == 0 && n > 0 do (n, out) := (n / p, p :: out)
  return if n > 1 then n :: out else out

/-- The best fractions on either side of `x` with denominators up to `bound`, by continued fractions. -/
def convergents (x : Float) (bound : Nat) : List (Nat × Nat) := Id.run do
  let mut (x, out) := (x, [(1, 0), (0, 1)])
  for _ in [:20] do
    let (h, k) :: (h', k') :: _ := out | break
    let a := x.floor.toUInt64.toNat
    if a * k + k' > bound then return [(h, k), ((bound - k') / k * h + h', (bound - k') / k * k + k')]
    (x, out) := (1 / (x - x.floor), (a * h + h', a * k + k') :: out)
  return out.filter (·.2 > 0) |>.dropLast

/-- `log c` for a number `c`: by its prime factors, and `log p` between two multiples of `log 2` with denominators up
to 1000 (50 for `p ≥ 1000`). The kernel compares two powers, which is cheaper than an enclosure by `interval`. -/
def numeral (i : Nat) (c : Expr) (q : Rat) : M Unit := do
  if q ≤ 0 then return
  if c.nat? == some 2 then return ← addFactsOn (mkLog c) false
  if let (some p, [_]) := (c.nat?, factors q.num.toNat) then
    let near := convergents (Float.log2 p.toFloat) (if p < 1000 then 1000 else 50)
    let (k, n) := (near.find? fun (k, n) => 2 ^ k ≤ p ^ n).getD (0, 1)
    let (k', n') := (near.find? fun (k, n) => p ^ n ≤ 2 ^ k).getD (p.log2 + 1, 1)
    let tests := #[eagerReflBoolTrue, eagerReflBoolTrue]
    return ← add (mkAppN (mkConst ``Log.prime) (#[p, n, k, n', k'].map mkNatLit ++ tests ++ #[c, ← mkEqRefl c])) false
  let product (n : Nat) : MetaM Expr := do
    (factors n).eraseDups.foldlM (init := ← real 1) fun r p => do
      return times r (← mkAppM ``HPow.hPow #[← real p, mkNatLit ((factors n).count p)])
  define i (← mkAppM ``Log.congr #[← byRing (← get) c (divided (← product q.num.toNat) (← product q.den))])

/-- Tangents of the logarithm, for `p : 0 < a`. -/
def addTangents (a p : Expr) : M Unit := do
  for (f, _) in (← get).hyps do
    if f.rhs == a && f.rel != .eq && (← parse f.lhs).const?.any (1 < ·) then
      if let .pos q ← sign f.lhs then add (← mkAppM ``Real.log_le_log_add #[p, q]) false
  add (← mkAppM ``Real.log_le_sub_one_of_pos #[p]) false
  add (← mkAppM ``Real.log_le_tangent_exp_one #[p]) false

/-- The equation `log a = log (c b)`, if `a` is a multiple of a term `b` whose logarithm was met before. -/
def asMultiple? (a : Expr) (raw : Poly) : M (Option Expr) := do
  let normal (p : Poly) := p.scale [] p.head!.2.abs⁻¹
  let some (b, p) := (← get).leaves.find? (normal ·.2 == normal raw) | return none
  let c := raw.head!.2 / p.head!.2
  unless c == 1 || (← (← sign b).ne?).isSome do return none
  let factor := rat c
  mkAppM ``Log.congr #[← byRing (← get) a (if c == 1 then b else times factor b)]

/-- Sums are compared term by term with the terms whose logarithm was met before. -/
def compareLeaves (a : Expr) (raw : Poly) : M Unit := do
  for (b, p) in (← get).leaves do
    for (x, px, y, py) in [(a, raw, b, p), (b, p, a, raw)] do
      let some ratios := px.mapM fun (m, c) => (py.lookup m).map (c / ·) | continue
      let c := ratios.foldl max 0
      if px.length < 2 || c == 0 then continue
      let bound ← canonical (times (rat c) y)
      if let (.pos hx, some h) := (← sign x, ← (← sign (less bound x)).nonneg?) then
        add (← mkAppM ``Log.le_of_sub_nonneg #[hx, h]) false

/-- Lower bounds of `log a` for a maximum, a sum or a difference `a`. -/
def addLowerBounds (a : Expr) : M Unit := do
  let some (op, _, #[x, y]) := view a | return
  let gap? (lo hi : Expr) : M (Option Expr) := do (← sign (less hi lo)).nonneg?
  if let some p ← gap? (← real 1) a then add (← mkAppM ``Log.nonneg #[p]) false
  if op == .max then
    if let .pos p ← sign x then add (← mkAppM ``Log.le_max #[y, p]) false
    if let .pos p ← sign y then add (← mkAppM ``Log.le_max' #[x, p]) false
  else if op == .add then
    if let (.pos p, some q) := (← sign x, ← (← sign y).nonneg?) then add (← mkAppM ``Log.le_add #[p, q]) false
    if let (some p, .pos q) := (← (← sign x).nonneg?, ← sign y) then add (← mkAppM ``Log.le_add' #[p, q]) false
  else if let (some p, some q) := (← gap? q((1 / 2 : ℝ)) a, ← gap? a (← real 1)) then
    add (← mkAppM ``Log.chord #[p, q]) false

/-- What is known of `log a` if no rule takes it apart. -/
def leaf (i : Nat) (a : Expr) : M Unit := do
  let raw ← parse a
  if let some q := raw.const? then return ← numeral i a q
  if let some p ← asMultiple? a raw then return ← define i p
  compareLeaves a raw
  modify fun s => { s with leaves := s.leaves.push (a, raw) }
  if (natural? a).isSome then if let some p ← (← sign (mkLog a) false).nonneg? then add p false
  let known ← sign a
  if let (some p, some _) := (← known.ne?, view a) then
    add (← mkAppM ``Up.abs_log_le #[p, ← up a (exact := false)]) false
  if a.isConstOf ``Real.pi then return ← add (mkConst ``Log.pi) false
  let .pos p := known | do
    let bound ← up a
    unless bound.isAppOf ``Up.self do add (← mkAppM ``Up.log_le_max #[bound]) false
  addTangents a p
  addLowerBounds a

/-- The functions of which `visit` takes care, when the signs of their arguments are known. -/
def visited : List Name := logarithms ++ roundings ++ [``Real.exp, ``Real.pi, ``Real.sqrt, ``abs]

/-- The ranges `c ≤ e` that are marked `@[sign]`, and the facts that are marked `@[num f]`. -/
def addMarked (e : Expr) : M Unit := do
  let x := uncast e
  if visited.contains (headName x) then return
  for fact in ← Signs.candidates x do
    let some p ← (observing? (Signs.factAt fact x) : MetaM _) | continue
    let some c := (← proved? p).filter fun c => !c.negated && c.lhs.nat? != some 0 | continue
    add (← if c.carrier.isConstOf ``Nat then sharpen p else pure p)
  unless ← Signs.isOperation x.getAppFn do addFactsOn x

/-- Adds the marked facts on the new atoms. -/
partial def markAll : M Unit := do
  let s ← get
  let some e := s.atoms[s.marked]? | return
  set { s with marked := s.marked + 1 }
  addMarked e
  markAll

/-- The value of a constant, in floating point. -/
def approximate : Expr → Option Float := evaluate Rat.toFloat fun go e =>
  match e.getAppFnArgs, view e with
  | (``Real.pi, _), _ => some 3.141592653589793
  | (``Real.log, #[a]), _ => (go a).map Float.log
  | _, some (.exp, #[a], _) => (go a).map Float.exp
  | _, some (.sqrt, _, #[a]) => (go a).map Float.sqrt
  | _, some (.npow, #[k], #[a]) | _, some (.rpow, #[k], #[a]) => return (← go a).pow (← go k)
  | _, _ => none

/-- Bounds to six digits of a constant between `10⁻⁶` and `10⁶`, proved by `interval` if they are used. -/
def addConstant (e : Expr) : M Unit := do
  let some x := approximate e | return
  unless 1e-6 < x && x < 1e6 do return
  let digits := (x * 1e12).toUInt64.toNat
  let unit := 10 ^ (Nat.log 10 digits - 5)
  for (n, below) in [(digits / unit - 1, true), (digits / unit + 2, false)] do
    let c := rat ((n * unit : Nat) / (10 ^ 12 : Nat))
    let (a, b) := if below then (c, e) else (e, c)
    let f ← mkFact .le a b do (Interval.prove [] (← mkAppM ``LE.le #[a, b])).run'
    modify fun s => { s with facts := s.facts.push f }

/-- What is known of the inverse of the atom `e ≠ 0`. -/
def visitInverse (e : Q(ℝ)) : M Unit := do
  addConstant q($e⁻¹)
  for (f, _) in (← get).hyps do
    if f.rhs == e && f.rel == .le && f.raw.length == 2 then
      if let (some _, .pos p) := ((← parse f.lhs).const?, ← sign f.lhs) then
        add (← mkAppM ``inv_anti₀.real #[p, ← f.proof])

/-- What is known of the atom `i`. -/
def visit (i : Nat) : M Unit := do
  let e := (← get).atoms[i]!
  match e.getAppFnArgs with
  | (``Real.log, #[a]) =>
    let some p ← expand? a | leaf i a
    let vanishes ← if let some (.npow, _, #[b]) := view a then (·.isNone) <$> (← sign b).ne? else pure false
    if vanishes then leaf i a *> add p false else define i p
  | (``Real.logb, #[b, x]) => define i (mkApp2 (mkConst ``Log.logb) b x)
  | (``HPow.hPow, #[_, k, _, _, a, n]) =>
    if let (true, ``HAdd.hAdd, #[_, _, _, _, m, n]) := (k.isConstOf ``Nat, n.getAppFnArgs) then
      define i (mkApp3 (mkConst ``pow_add.real) a m n)
  | (``Real.exp, _) => addConstant e
  | (``Real.sqrt, #[a]) =>
    addConstant e
    if let some p ← (← sign a).nonneg? then add (← mkAppM ``Real.mul_self_sqrt #[p]) false
    if let (.pos p, true) := (← sign e, e.hasFVar) then
      let old := (← get).facts.size
      addTangents e p
      modify fun s => { s with facts := s.facts.mapIdx fun j f => if j < old then f else { f with alone := true } }
  | (``Real.pi, _) => addFactsOn e
  | (``abs, _) | (``Max.max, _) | (``Min.min, _) =>
    addFactsOn e false
    modify fun s => { s with splits := s.splits.push i }
  | (``HAdd.hAdd, _) | (``HSub.hSub, _) =>
    let f : Fact := { rel := .eq, lhs := e, rhs := e, proof := mkEqRefl e, raw := (← parse e).sub [([2 * i], 1)] }
    modify fun s => { s with defs := s.defs.insert i f }
  | (``Nat.cast, #[_, _, n]) =>
    if let .pos p ← sign e false then add (← mkAppM ``one_le_cast #[p])
    if (roundings ++ truncated).contains (headName n) then addFactsOn n
  | _ => pure ()

end QL.Logs
