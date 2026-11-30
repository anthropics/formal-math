/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Num.Logs.Atoms
public meta import QL.Num.Logs.Atoms

/-! # The tactic `logs`

It closes a comparison of products, quotients, powers, roots, exponentials and logarithms. The goal is negated;
logarithms are taken of the comparisons in the context; a contradiction is sought by linear arithmetic over the
products of exponents and logarithms. -/

public meta section

namespace QL.Logs

open Lean Meta Elab Tactic Qq Mathlib Mathlib.Meta Mathlib.Tactic Terms Numbers

/-- Visits the new atoms. -/
partial def visitAll : M Unit := do
  markAll
  let s ← get
  if let some x := s.inverted.getLast? then
    modify fun s => { s with inverted := s.inverted.dropLast }
    unless s.units.contains x do
      if let some p ← (← sign s.atoms[x]!).ne? then
        modify fun s => { s with units := s.units.insert x p }
        visitInverse s.atoms[x]!
    visitAll
  else if s.done < s.atoms.size then
    modify fun s => { s with done := s.done + 1 }
    visit s.done
    visitAll

/-- The terms below the products, powers and sums of `e`, and whether an exponent is not a numeral. -/
partial def below (e : Expr) : List Expr × Bool :=
  match view e with
  | some (op, kept, args) =>
    let parts := args.toList.map below
    ((if [Op.add, .sub, .max].contains op then [e] else []) ++ parts.flatMap (·.1),
      kept.any (·.nat?.isNone) || op == .sqrt || parts.any (·.2))
  | none => ([e], false)

/-- Takes the logarithm of the hypotheses that speak of a term whose logarithm occurs. -/
partial def takeLogs (ofGoal : Bool) : M Unit := do
  visitAll
  let s ← get
  let some j ← s.hyps.findIdxM? fun (f, done) => do
      if done || f.goal && !ofGoal || f.lhs.isConstOf ``Real.pi || f.rhs.isConstOf ``Real.pi then return false
      let (l, r) := (below f.lhs, below f.rhs)
      if (f.goal || l.2 || r.2) && !f.sharp then return true
      (l.1 ++ r.1).anyM fun x => do
        let p ← parse x
        return s.leaves.any (·.2 == p)
    | return
  let some (f, _) := s.hyps[j]? | return
  modify fun s => { s with hyps := s.hyps.set! j (f, true) }
  if f.rel == .eq then add (← mkAppM ``Log.congr #[← f.proof]) false
  else if let .pos p ← sign f.lhs then
    for x in (below f.rhs).1 do if (view x).isNone then discard (parse x)
    visitAll
    let rule := if f.rel == .le then ``Up.log_le else ``Up.log_lt
    add (← mkAppM rule #[p, ← f.proof, ← up f.rhs]) false (goal := f.goal)
  takeLogs ofGoal

/-- A hypothesis `x = t` defines the atom `x`, unless `t` is a sum and a power of `x` above the third occurs. -/
def substitute (f : Fact) : M Unit := do
  unless f.rel == .eq do return
  for f in f.bothWays do
    let (a, b) := (f.lhs, f.rhs)
    let [([x], 1)] ← parse a | continue
    let s ← get
    if x % 2 == 1 || s.defs.contains (x / 2) || (reduce s (← parse b)).1.any (·.1.any (· / 2 == x / 2)) then continue
    if s.facts.any (·.raw.any (·.1.count x > 3)) && (← parse b).length > 1 then continue
    unless a.isFVar || a.isAppOfArity ``Nat.cast 3 || a.isAppOfArity ``Int.cast 3 do continue
    return ← define (x / 2) (← f.proof)

/-- Two powers with the same logarithm are one atom; with opposite logarithms, inverse to each other. At most 8 powers
are compared. -/
def identifyPowers : M Unit := do
  let powers := (← get).atoms.zipIdx.filter fun (e, _) => (view e).any fun (op, _) => op == .npow || op == .rpow
  if powers.size < 2 || powers.size > 8 then return
  let mut seen : Array (Expr × Expr × Poly) := #[]
  for (e, i) in powers do
    let .pos p ← sign e | continue
    let raw ← parse (mkLog e)
    visitAll
    let value := (reduce (← get) raw).1
    let some (e', p') ← seen.findSomeM? fun (e', p', v) => do
        if v == value then return some (e', p')
        if v != value.scale [] (-1) then return none
        let inv ← canonical (← mkAppM ``Inv.inv #[e'])
        discard (parse (mkLog inv))
        visitAll
        return some (inv, ← mkAppM ``inv_pos_of_pos.real #[p'])
      | seen := seen.push (e, p, value)
    let le? (a b : Expr) := linear? #[] false (mkLog a) (mkLog b)
    if let (some h, some h') := (← le? e e', ← le? e' e) then
      define i (← mkAppM ``Log.inj #[p, p', h, h'])

/-! ## The search -/

/-- The sign of a letter that its term shows. -/
def termSign (x : Nat) (linear := true) : M (Option LetterSign) := do
  match ← sign (letterExpr (← get) x) linear with
  | .pos p => return some ⟨false, true, pure p⟩
  | .nonneg p => return some ⟨false, false, pure p⟩
  | _ => return none

/-- A fact as rows: as it is, with the denominators cleared, with common positive factors divided out. -/
def rowsOf (f : Fact) : M (Array Row) := do
  let mut r := mkRow (← get) f []
  let mut out := if r.poly.any (·.1.any (· % 2 == 1)) then #[r] else #[]
  for _ in [:2] do
    for x in (r.poly.flatMap (·.1)).eraseDups do
      if x % 2 == 0 || !(← get).units.contains (x / 2) then continue
      let sign ← termSign (x - 1)
      if f.rel != .eq && !sign.any (·.strict) then continue
      let k := r.poly.foldl (fun k (m, _) => max k (m.count x)) 0
      r := mkRow (← get) f (r.mult ++ List.replicate k (x - 1, sign))
  if r.poly.isEmpty && f.rel != .lt then return #[]
  out := out.push r
  let mut divided := r
  for x in (r.poly.head?.map (·.1)).getD [] do
    if x % 2 == 1 || !divided.poly.all (·.1.contains x) then continue
    let .pos p ← sign (← get).atoms[x / 2]! | continue
    let ne ← mkAppM ``ne_of_gt.real #[p]
    modify fun s => { s with units := s.units.insert (x / 2) ne }
    divided := mkRow (← get) f (divided.mult ++ [(x + 1, ← termSign (x + 1))])
  return if divided.mult.length > r.mult.length then out.push divided else out

/-- All facts as rows, without repetition. -/
def baseRows : M (Array Row) := do
  let mut out := #[]
  for f in (← get).facts do
    for r in ← rowsOf f do
      unless out.any fun q : Row => q.poly == r.poly && q.fact.rel == f.rel && !f.goal do out := out.push r
  return out

/-- Iterated logarithms: `0 ≤ log a` if `1 ≤ a` follows for a term `a` with logarithms. -/
def addIterated : M Unit := do
  for (a, _) in (← get).leaves do
    unless mentions logarithms a do continue
    if let some p ← linear? (← baseRows) false q((1 : ℝ)) a (rowsOf := rowsOf) then
      add (← mkAppM ``Real.log_nonneg #[p]) false

/-- The sign of a letter, by its term or by linear arithmetic from `base`. -/
def letterSign (base : Array Row) (x : Nat) : M (Option LetterSign) := do
  if let some s := (← get).letters[x]? then return s
  let e := letterExpr (← get) x
  let mut result ← if e.isAppOf ``Real.log && !(e.appArg!.nat?.any (1 < ·)) then pure none else termSign x
  if result.isNone && x % 2 == 0 then
    let zero ← real 0
    result ← if let some p ← linear? base true zero e then pure (some ⟨false, true, pure p⟩)
      else if let some p ← linear? base false zero e then pure (some ⟨false, false, pure p⟩)
      else if let some p ← linear? base false e zero then
        pure (some ⟨true, false, mkAppM ``neg_nonneg_of_nonpos.real #[p]⟩)
      else pure none
  modify fun s => { s with letters := s.letters.insert x result }
  return result

/-- The letters of `m` with their signs. -/
def signed (base : Array Row) (m : Mono) : M (Option Factors) := do
  let mut out := []
  for x in m do
    let some s ← letterSign base x | return none
    out := (x, some s) :: out
  return out

/-! ## Products of rows with terms of known sign -/

/-- The new rows, and the pairs of the number of a row and a monomial that were multiplied so far. -/
abbrev Products := StateRefT (Array Row × Std.HashSet (Nat × Mono)) M

/-- Whether the row number `j` was multiplied by `m`. -/
def made (j : Nat) (m : Mono) : Products Bool := return (← get).2.contains (j, m)

/-- Multiplies the row `r`, number `j`, by the monomial `m`, whose letters have the signs `mult`. -/
def multiply (r : Row) (j : Nat) (m : Mono) (mult : Factors) : Products Unit := do
  if ← made j m then return
  let row := mkRow (← getThe State) r.fact (r.mult ++ mult)
  modify fun (out, made) => (out.push row, made.insert (j, m))

/-- By the sums that occur as denominators. -/
def byDenominators (base : Array Row) : Products Unit := do
  for (x, _) in (← getThe State).units do
    let s ← getThe State
    unless s.defs.contains x && !s.atoms[x]!.isAppOf ``Real.log do continue
    let some sign ← termSign (2 * x) | continue
    for r in base, j in [:base.size] do multiply r j [2 * x] [(2 * x, sign)]

/-- By the logarithms of compound bases that occur beside an exponent. -/
def byLogarithms (base : Array Row) : Products Unit := do
  for (_, f) in (← getThe State).defs do
    for (ν, _) in f.raw do
      for x in if ν.length < 2 then [] else ν do
        let s ← getThe State
        unless (reduce s [([x], 1)]).1.length > 1 && s.atoms[x / 2]!.isAppOf ``Real.log do continue
        let some sign ← letterSign base x | continue
        let parts := (reduce (← getThe State) [(ν.erase x, 1)]).1.map (·.1)
        for r in base, j in [:base.size] do
          if r.poly.any fun (μ, _) => !μ.isEmpty && parts.contains μ then multiply r j [x] [(x, sign)]

/-- By monomials such that the product cancels a monomial in `wanted` of 2 to 4 letters; about 400 products at most. -/
def byWanted (base : Array Row) (wanted : List (Mono × Bool)) : Products Unit := do
  for (ν, sign) in wanted do
    if ν.length < 2 || ν.length > 4 then continue
    for r in base, j in [:base.size] do
      for (μ, c) in r.poly do
        let some m := if μ.isEmpty then none else ν.div? μ | continue
        if m.isEmpty || r.fact.alone || (← made j m) || (← get).1.size > 400 then continue
        let some mult ← if r.fact.rel == .eq then pure (some (m.map (·, none))) else signed base m | continue
        if r.fact.rel == .eq || decide (Factors.sign mult * c < 0) == sign then multiply r j m mult

/-- By the gaps `x - c` of ranges `c ≤ x`. -/
def byGaps (base : Array Row) (wanted : List (Mono × Bool)) : Products Unit := do
  for b in base do
    let ([([], _), ([x], _)], [], false) := (b.poly, b.mult, b.fact.rel == .eq || b.fact.alone) | continue
    unless (← getThe State).atoms[x / 2]!.hasFVar do continue
    let i ← atom (less b.fact.rhs b.fact.lhs)
    visitAll
    let sign : LetterSign := ⟨false, false, do mkAppM ``sub_nonneg_of_le.real #[← b.fact.toLe]⟩
    for r in base, j in [:base.size] do
      if r.fact.rel == .eq || r.fact.alone || r.poly.length > 3 then continue
      if r.poly.any fun (μ, _) => !μ.isEmpty && wanted.any (·.1 == μ.merge [x]) then
        multiply r j [2 * i] [(2 * i, sign)]

/-- The products of the rows of `base` that are not in `made`. -/
def products (base : Array Row) (wanted : List (Mono × Bool)) (made : Std.HashSet (Nat × Mono)) :
    M (Array Row × Std.HashSet (Nat × Mono)) := do
  let all : Products Unit := do
    byDenominators base
    byLogarithms base
    byWanted base wanted
    if (← getThe State).gaps then byGaps base wanted
  return (← all.run (#[], made)).2

/-! ## Contradictions -/

/-- A contradiction: by linear arithmetic with `rounds` rounds of products, else by cases on `max`, `min`, `|·|`. -/
partial def refute (rounds : Nat) : M Expr := do
  if (← get).fuel == 0 then throwError "logs: too many cases"
  modify fun s => { s with
    fuel := s.fuel - 1, letters := s.letters.filter fun x sign => sign.isSome || !s.atoms[x / 2]!.isAppOf ``Real.log }
  let base ← baseRows
  let signs (m : Mono) : M (Option Factors) := do
    if let [x] := m then return (← termSign x false).map fun s => [(x, some s)] else signed base m
  let (goals, pool) := base.partition (·.fact.goal)
  let mut (rows, pool, seen) ← close signs (goals.push (mkRow (← get) (← unitFact) [])) pool
  let mut (made, used) : Std.HashSet (Nat × Mono) × Std.HashSet (Mono × Bool) := ({}, {})
  for round in [:rounds + 1] do
    trace[logs] "round {round}: {rows.size} rows, {(prune rows).size} after pruning"
    if let some cert ← certificate? rows then return ← contradiction (← get) cert
    if round == rounds then break
    let (new, made') ← products base (seen.toList.filter (!used.contains ·)) made
    let far := pool.toList.flatMap fun r => r.poly.map fun (m, c) => (m, decide (0 < c))
    let near := base.map fun r => if pool.any (·.poly == r.poly) then { r with poly := [] } else r
    let (new', made') ← products near far made'
    let new := new ++ new'
    if new.isEmpty then break
    (made, used) := (made', seen)
    let (more, pool', seen') ← close signs new pool seen
    (rows, pool, seen) := (rows ++ more, pool', seen')
  let s ← get
  let wanted (i : Nat) := !s.defs.contains i && rows.any fun r => r.poly.any fun (m, c) =>
    m.contains (2 * i) && (decide (c < 0) == s.atoms[i]!.isAppOf ``Min.min || r.fact.rel == .eq)
  let isAbs (i : Nat) := s.atoms[i]!.isAppOf ``abs
  let some i := s.splits.find? (fun i => !isAbs i && wanted i) <|> s.splits.find? wanted | do
    let facts ← base.mapM fun r => do return (← inferType (← r.fact.proof))
    throwError "logs: no contradiction among{indentD (MessageData.joinSep (facts.toList.map toMessageData) "\n")}"
  let e := s.atoms[i]!
  trace[logs] "cases on {e}"
  let args := if isAbs i then #[e.appArg!] else #[e.appFn!.appArg!, e.appArg!]
  let values := if isAbs i then args.push (minus e.appArg!) else args
  let cases ← values.mapM fun a => do
    withLocalDeclD `h (← mkEq e a) fun h => do
      define i h
      let p ← refute rounds
      modify fun s' => { s with fuel := s'.fuel }
      mkLambdaFVars #[h] p
  let rule :=
    if isAbs i then ``abs_choice.real else if e.isAppOf ``Max.max then ``max_choice.real else ``min_choice.real
  mkAppM ``Or.elim (#[mkAppN (mkConst rule) args] ++ cases)

/-- The logarithm of the negated goal, as a comparison of two sums whose logarithm is taken once more. -/
def again : M Unit := do
  let s ← get
  let some f := s.facts.findRev? (·.goal) | failure
  let some r := (← rowsOf f).back? | failure
  let isPower (x : Nat) := (view s.atoms[x / 2]!).any fun (op, _) => [Op.npow, .rpow, .exp, .sqrt].contains op
  guard (r.poly.any (·.1.any isPower))
  let side (p : Poly) : M Expr := do
    let terms := p.map fun (m, c) => m.foldl (fun t x => times t (letterExpr s x)) (rat c.abs)
    canonical (terms.tail.foldl plus (← terms.head?.getDM failure))
  let (big, small) := r.poly.partition (0 < ·.2)
  let some p ← linear? #[{ r with fact.goal := false }] r.strict (← side small) (← side big) | failure
  add p (goal := true)

/-- If the small side of the negated goal may vanish: cases on a factor `x = 0` or `0 < x`, then `rest`. -/
partial def byVanishing (rest : M Expr) : M Expr := do
  let some (f, _) := (← get).hyps.find? fun (f, _) => f.goal && !f.sharp | failure
  if (← sign f.lhs) matches .pos _ then return ← rest
  let some (x, p) ← ((below f.lhs).1 ++ (below f.rhs).1).findSomeM? fun x => do
      if let (none, .nonneg p) := (view x, ← sign x) then return some (x, p) else return none
    | failure
  let s ← get
  let zero ← withLocalDeclD `h (← mkEq x q((0 : ℝ))) fun h => do
    let bySimp : M Expr := do
      let refuted ← Term.TermElabM.run' do
        proveBy (← mkArrow (← inferType (← f.proof)) (mkConst ``False))
          (← `(tactic| (simp [$(← Term.exprToSyntax h):term]; first | done | positivity)))
      return mkApp refuted (← f.proof)
    mkLambdaFVars #[h] (← (do define (← atom x) h; refute 0) <|> bySimp)
  set { s with final := {} }
  let pos ← withLocalDeclD `h (← mkAppM ``LT.lt #[q((0 : ℝ)), x]) fun h => do
    record x (.pos h)
    mkLambdaFVars #[h] (← byVanishing rest)
  mkAppM ``Or.elim #[← mkAppM ``LE.le.eq_or_lt'.real #[p], zero, pos]

/-- The terms below the arithmetic of `e`, each as its head and its variables. -/
partial def keys (env : Environment) (e : Expr) : List (Expr × Array FVarId) :=
  let e := e.consumeMData.headBeta
  if !e.hasFVar then []
  else if let some c := comparison? e then keys env c.lhs ++ keys env c.rhs
  else if let some (k, _) := (shape? env (headName e)).filter (·.2 == e.getAppNumArgs) then
    (e.getAppArgs.extract k).toList.flatMap (keys env)
  else [(e.getAppFn, (collectFVars {} e).fvarIds)]

/-- Adds the comparisons of `pool` that speak of a known term (if `wide`: of a known variable), and so on. -/
partial def addRelevant (h : Expr) (wide : Bool) (pool : Array Expr) : M Unit := do
  let keys := keys (← getEnv)
  let known := (← get).atoms.toList.flatMap keys
  let near ← pool.filterM fun p => do
    let k := keys (← instantiateMVars (← inferType p))
    return p == h || k.isEmpty || k.any fun (f, xs) => known.any fun (g, ys) => (wide || f == g) && xs.any ys.contains
  if near.isEmpty then return
  let old := (← get).hyps.size
  for p in near do
    let some c ← proved? p | continue
    if c.isNe then
      let q ← toReal p
      if let some c := (← proved? q).filter fun c => c.carrier.isConstOf ``Real && c.rhs.nat? == some 0 then
        record (← canonical c.lhs) (.ne q)
    add p (goal := p == h)
    let q ← sharpen p
    if q != p then add q (sharp := true) (goal := p == h)
  for (f, _) in (← get).hyps.extract old do
    for x in (below f.lhs).1 ++ (below f.rhs).1 do if (view x).isNone then discard (parse x)
  markAll
  addRelevant h wide (pool.filter (!near.contains ·))

/-- Records the signs that the hypotheses give to their large sides. -/
def recordSigns : M Unit := do
  for (f, _) in (← get).hyps.reverse ++ (← get).hyps do
    let mut known ← sign f.lhs false
    if known matches .none && (view f.lhs).isSome then known ← sign f.lhs
    if f.rel == .eq then if let .pos p ← sign f.rhs false then
      record f.lhs (.pos (← mkAppM ``lt_of_lt_of_le.real #[p, ← mkAppM ``ge_of_eq #[← f.proof]]))
    if let .pos p := known then
      record f.rhs (.pos (← mkAppM ``lt_of_lt_of_le.real #[p, ← f.toLe]))
    else if let .nonneg p := known then
      if f.rel == .lt then record f.rhs (.pos (← mkAppM ``lt_of_le_of_lt.real #[p, ← f.proof]))
      else if f.rel == .le then record f.rhs (.nonneg (← mkAppM ``le_trans.real #[p, ← f.proof]))
  modify fun s => { s with final := {} }

/-- Proves `False` from the context, in which `h` is the negated goal: with one round of products, with two, with the
gaps of ranges (8 cases at most), with a second logarithm; at last from the wider choice of hypotheses. -/
def run (h : Expr) : MetaM Expr := do
  let pool := #[h] ++ (← comparisons).filter (· != h)
  let act (wide : Bool) : M Expr := do
    addRelevant h wide pool
    recordSigns
    let attempt (ofGoal : Bool) : M Expr := do
      takeLogs ofGoal
      for (f, _) in (← get).hyps do substitute f
      identifyPowers
      addIterated
      firstAttempt (refute 1) [refute 2, modify ({ · with gaps := true, fuel := 8 }) *> refute 1,
        again *> takeLogs true *> refute 1]
    let hyps := (← get).hyps
    let additive := hyps.all fun (f, _) => !f.goal || !(below f.lhs).2 && !(below f.rhs).2 &&
      [f.lhs, f.rhs].any (mentions (logarithms ++ natLogarithms))
    let vanishes := !(← hyps.allM fun (f, _) => return !f.goal || f.sharp || (← sign f.lhs) matches .pos _)
    complete <| ← firstAttempt (attempt !additive) <|
      (if additive then [attempt true] else []) ++ if vanishes then [byVanishing (attempt true)] else []
  let start : State :=
    { cast := ← castContext, later := ← IO.mkRef {}, asked := ← IO.mkRef {}, lifted := ← IO.mkRef {} }
  let read (wide : Bool) := (·.2.hyps.size) <$> (addRelevant h wide pool).run start
  try (act false).run' start catch e => if (← read false) < (← read true) then (act true).run' start else throw e

/-- `logs` closes a comparison of products, quotients, powers, roots, exponentials and logarithms (or a conjunction of
such, under `∀`) from the comparisons in the context. `logs [h, a ≤ b, f]` first adds a fact, adds a comparison (proved
by `logs`, `num` or `nlinarith`), or unfolds a definition. By itself it uses: ranges marked `@[sign]` or `@[num f]`;
`log x ≤ x - 1`, `log x ≤ 0.368 x`, the tangent at `c` if `c ≤ x` is given, the chord on `[1/2, 1]`; bounds of `log 2`,
`π` and `log p / log 2` for primes; a sum of `k` terms is at most `k` times the largest; the ranges of `⌈·⌉`, `⌊·⌋`,
`clog`, `Nat.log`, `size` and of `/`, `-` on `ℕ`; products of a fact with terms of known sign; `log x ≤ x`;
two sums compared term by term. It makes cases on `max`, `min`, `|·|` and on a factor that may vanish (the zero case by
linear arithmetic or `simp`), and takes the logarithm of the goal twice if powers stand in an exponent. -/
syntax (name := logsTac) "logs" (" [" term,* "]")? : tactic

elab_rules : tactic
  | `(tactic| logs $[[$hs,*]]?) => focus do
    for (h : Term) in (hs.map (·.getElems)).getD #[] do
      evalTactic <| ← match ← readArgument h with
        | .definition _ => `(tactic| simp -failIfUnchanged only [$h:term] at *)
        | .statement _ => `(tactic| have : $h := by first | logs | num | nlinarith)
        | .fact _ => `(tactic| have := $h)
    onParts (← `(Parser.Tactic.tacticSeq| first | apply And.intro | apply le_antisymm)) do
      let g ← getMainGoal
      let t ← whnfR (← instantiateMVars (← g.getType))
      let [g] ← g.apply (← mkConstWithFreshMVarLevels (if t.isAppOf ``LE.le then ``le_of_not_gt else ``lt_of_not_ge))
        | throwError "logs: the goal is not a comparison"
      let (h, g) ← g.intro1
      g.withContext do g.assign (← run (.fvar h))
      replaceMainGoal []

end QL.Logs
