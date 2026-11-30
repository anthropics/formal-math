/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Analysis.Asymp.Tactic.Steps
public import QL.Analysis.Asymp.Tactic.Attr
public import QL.Tactic.Num.Basic
public meta import Mathlib.Tactic.NormNum.Core
public meta import Mathlib.Tactic.Ring.Basic
public meta import Qq

/-! # The tactic `asymp`: the state of the search, constants, linear forms -/

public meta section

namespace QL.Asymp

open Lean Meta Elab Tactic Qq Filter Terms
open Numbers (value?)

initialize
  registerTraceClass `asymp
  registerTraceClass `asymp.error

/-- Proves a comparison of constants. -/
syntax "asymp_const" : tactic

/-- Proves a side condition at one point. -/
syntax "asymp_point" : tactic

/-! ## The limits of the search -/

/-- The number of questions in one attempt. -/
def maxSteps : Nat := 700

/-- Powers up to this exponent are read as products. -/
def maxExponent : Nat := 4

/-- A product is multiplied out as long as it has at most this number of terms. -/
def maxTerms : Nat := 30

/-- Exponents with more iterated logarithms are not compared. -/
def maxLogDepth : Nat := 3

/-- One more term of a sum is replaced by a bound if at most this number of terms were. -/
def maxReplaced : Nat := 4

/-! ## The state -/

/-- What a fact says of a term `t`, with the other side `r`: `t` against `r` (`eq`, `le`, `lt`, `ge`, `gt`, `bigO`,
`littleO`, `equiv`), `r` against `t` (`bigOSymm`, `littleOSymm`), `|t| ≤ r` (`absLe`), `|t - r| ≤ w` (`near`), `t → c`
(`lim`), `t → ∞` (`top`), `t / r → c` (`slope`), `t / r → ∞` (`ratio`). -/
inductive Kind
  | eq | le | lt | ge | gt | bigO | littleO | equiv | bigOSymm | littleOSymm | absLe | near | lim | top | slope | ratio
  deriving BEq, Hashable

/-- A hypothesis or lemma on functions; `keys` are the heads of the terms that its parts speak of. -/
structure Fact where
  proof : Expr
  keys : Array (Name × Kind)
  /-- It may speak of compound terms. -/
  wide : Bool
  /-- It is a lemma marked `asymp_fact`. -/
  registered : Bool

/-- The other side `r` of what a fact says of a term, with the proof. -/
structure Item where
  r : Q(ℝ)
  proof : Expr
  /-- It comes from a lemma marked `asymp_fact`. -/
  registered : Bool

/-- The questions of the search, by the names of the functions that answer them; `strict` is `lead` with a constant that
is not zero. Of an error term `δ` also `δ = 0` (`null`), `δ ≤ 0` (`nonpos`), `δ ≤ C` (`cap`), `-δ ≤ C` (`capNeg`). -/
inductive Question
  | unfolded | top | pos | nonneg | lead | strict | same | up | less | within | ev | null | nonpos | cap | capNeg
  deriving BEq, Hashable, Repr

/-- The filter `l` and its variable `x`. -/
structure Ctx where
  l : Expr
  x : Expr
  /-- The context of the constants. -/
  base : LocalContext × LocalInstances
  /-- Terms `φ x`, each with a filter `l₀` and a proof that `φ` tends to `l₀`. -/
  maps : Array (Expr × Expr × Expr)
  /-- Local hypotheses on `x` with their proofs. -/
  hyps : Array (Expr × Expr)
  facts : Array Fact
  /-- The simp set `asymp_norm`. -/
  norm : Simp.Context
  /-- The simp set `asymp_arith`. -/
  arith : Simp.Context
  /-- The comparisons of constants tried so far. -/
  signs : IO.Ref (Std.HashMap Expr (Option Expr))
  /-- The steps that are left. -/
  fuel : IO.Ref Nat
  /-- Products are multiplied out (the second attempt). -/
  expand : Bool

/-- What the search remembers. -/
structure St where
  /-- Answers, or the depth of an open question. -/
  memo : Std.HashMap (Question × Expr) (Option Expr ⊕ Nat) := {}
  /-- The items, by kind and term. -/
  items : Std.HashMap (Kind × Expr) (Array Item) := {}
  /-- The error terms, of which only the recorded properties are known. -/
  deltas : Std.HashSet Expr := {}
  /-- The number of open questions. -/
  depth : Nat := 0
  /-- The least depth of an open question that was met. -/
  cut : Option Nat := none

/-- The monad of the search. -/
abbrev M := ReaderT Ctx (StateRefT St TermElabM)

/-- A linear form: constants with the terms that they multiply. -/
abbrev Lin := Array (Q(ℝ) × Q(ℝ))

/-- What `decide` proves of a sum `S`: `S → -∞`, `S ≤ C exp M`, `S ≤ -c exp M`, `S < 0`, `S ≤ 0`. -/
inductive Aim | bot | cap (m : Q(ℝ)) | low (m : Q(ℝ)) | neg | nonpos

/-- Runs `act`; on failure the metavariables are reset, what was remembered stays. -/
def att {α} (act : M α) : M (Option α) := do
  let s ← getMCtx
  try return some (← act) catch e =>
    if (← (← read).fuel.get) == 0 then throw e
    if ← isTracingEnabledFor `asymp.error then
      unless (← e.toMessageData.toString) == "failed" do trace[asymp.error] e.toMessageData
    setMCtx s
    return none

/-- The result of the first action that succeeds. -/
def firstOf {α} (acts : List (M α)) : M α := do
  for a in acts do if let some r ← att a then return r
  failure

/-- Counts a step. -/
def burn : M Unit := do
  if (← (← read).fuel.modifyGet fun n => (n - 1, n - 1)) == 0 then throwError "asymp: the search is too long"

/-- Remembers the result; a failure that is due to a question still open further up is not remembered. -/
def memo (tag : Question) (key : Expr) (act : M Expr) : M Expr := do
  let least (a b : Option Nat) := a.merge min b
  match (← get).memo[(tag, key)]? with
  | some (.inl r) => r.getDM failure
  | some (.inr d) => modify (fun s => { s with cut := least s.cut d }); failure
  | none =>
    if (← get).deltas.contains key then failure
    burn
    let ⟨d, old⟩ := ((← get).depth, (← get).cut)
    modify fun s => { s with memo := s.memo.insert (tag, key) (.inr d), depth := d + 1, cut := none }
    let r ← att act
    trace[asymp] "{String.ofList (List.replicate d ' ')}{repr tag} {key}: {r.isSome}"
    modify fun s =>
      let outer := s.cut.filter (· < d)
      let memo := if r.isNone && outer.isSome then s.memo.erase (tag, key) else s.memo.insert (tag, key) (.inl r)
      { s with memo, depth := d, cut := least old outer }
    r.getDM failure

/-- Declares the error term `δ` with its known properties. -/
def record (δ : Expr) (props : List (Question × Expr)) : M Unit := modify fun s =>
  { s with deltas := s.deltas.insert δ, memo := props.foldl (fun m (t, p) => m.insert (t, δ) (.inl p)) s.memo }

/-- The remembered answer to a question. -/
def recorded (tag : Question) (δ : Expr) : M Expr := do
  let some (.inl (some p)) := (← get).memo[(tag, δ)]? | failure
  return p

/-- Whether `e` depends on the variable of the filter. -/
def moves (e : Expr) : M Bool := return e.containsFVar (← read).x.fvarId!

/-- `e` as a function of the variable, with the proofs of the local hypotheses put in. -/
def lam (e : Expr) : M Expr := do
  let c ← read
  mkLambdaFVars #[c.x] ((← instantiateMVars e).replaceFVars (c.hyps.map (·.1)) (c.hyps.map (·.2)))

/-- The function `f` at the variable. -/
def body (f : Expr) : M Expr := do Core.betaReduce ((← instantiateMVars f).beta #[(← read).x])

/-- The lemma `n` on the filter of the context, applied to its explicit arguments. -/
def app (n : Name) (args : List Expr) : M Expr := do
  let l := (← read).l
  instantiate (← mkConstWithFreshMVarLevels n) (side := fun _ => failure) fun r => do
    for m in r.args do if (← m.mvarId!.getTag) == `l then discard <| isDefEq m l
    for m in r.explicit, a in args do unless ← isDefEq m a do throwError "asymp: {n} does not apply to {a}"

/-- From a proof at the variable, `∀ᶠ x in l, p x`. -/
def always (pf : Expr) : M Expr := do mkAppOptM ``Eventually.of_forall #[none, none, (← read).l, ← lam pf]

/-- From an implication `p₁ → … → q` at the variable and proofs of `∀ᶠ x in l, pᵢ x`, a proof of `∀ᶠ x in l, q x`. -/
def lift (step : Expr) (hs : List Expr) : M Expr := do
  hs.foldlM (fun step h => mkAppM ``Eventually.mp #[h, step]) (← always step)

/-- The statement `∀ᶠ x in l, p`. -/
def eventually (p : Expr) : M Expr := do mkAppM ``Filter.Eventually #[← lam p, (← read).l]

/-- The proof `pf`, read as a proof of `∀ᶠ x in l, p`. -/
def claim (p : Expr) (pf : M Expr) : M Expr := do mkExpectedTypeHint (← pf) (← eventually p)

/-- An argument of the statement that `pf` proves, counted from the end. -/
def arg (pf : Expr) (fromEnd : Nat) : M Expr := do
  return (← whnfR (← instantiateMVars (← inferType pf))).getRevArg! fromEnd

/-- The exponent of a judgment. -/
def scale (pf : Expr) : M Q(ℝ) := do body (← arg pf 0)

/-- The constant of a judgment `Lead` or `Above`. -/
def coeff (pf : Expr) : M Q(ℝ) := arg pf 1

/-- `∀ x, a = b` by `ring`. -/
def ringEq (a b : Q(ℝ)) : M Expr := do
  lam (← proveBy q($a = $b) (← `(tactic| first | ring1 | (simp only [div_eq_mul_inv, mul_inv, inv_inv]; ring1))))

/-- The statement that `aim` holds of `e`. -/
def Aim.statement (aim : Aim) (e : Q(ℝ)) : M Expr := do
  let l := (← read).l
  match aim with
  | .bot => mkAppM ``Tendsto #[← lam e, l, q(atBot (α := ℝ))]
  | .cap m => mkAppM ``Cap #[l, ← lam e, ← lam m]
  | .low m => mkAppM ``Low #[l, ← lam q(-$e), ← lam m]
  | .neg => eventually q($e < 0)
  | .nonpos => eventually q($e ≤ 0)

/-- `aim` holds of `e`, from the proof `h` that it holds of `e'`, if `e = e'` by `ring`. -/
def Aim.congr (aim : Aim) (e e' : Q(ℝ)) (h : Expr) : M Expr := do
  let motive ← withLocalDeclD `f (← inferType (← lam e)) fun f => do
    mkLambdaFVars #[f] (← aim.statement (mkApp f (← read).x))
  mkExpectedTypeHint (← mkEqMPR (← mkCongrArg motive (← mkFunExt (← ringEq e e'))) h) (← aim.statement e)

/-- The normal form `asymp_norm` of a term. -/
def normalize (e : Expr) : M Simp.Result := return (← simp e (← read).norm).1

/-- The proof `pf` as a proof of the simplified statement. -/
def normalized (ctx : Simp.Context) (pf : Expr) : MetaM Expr := do
  (← simp (← instantiateMVars (← inferType pf)) ctx).1.mkEqMP pf

/-! ## Constants -/

/-- Simplifies a constant. -/
def plain (c : Expr) : M Simp.Result := do
  return (← att (Mathlib.Meta.NormNum.deriveSimp (← read).arith (useSimp := true) (e := c))).getD { expr := c }

/-- Proves `p` by `tac`, once, in the context of the constants. -/
def once (p : Expr) (tac : Syntax) : M (Option Expr) := do
  let ctx ← read
  if let some r := (← ctx.signs.get)[mkApp p (mkNatLit tac.getKind.hash.toNat)]? then return r
  let r ← att <| withLCtx ctx.base.1 ctx.base.2 do
    let casts ← IO.mkRef #[]
    p.forEachWhere (fun e => e.isAppOfArity ``Nat.cast 3 && (e.getArg! 0).isConstOf ``Real && !e.hasLooseBVars) fun e =>
      have k : Q(ℕ) := e.appArg!
      casts.modify (·.push q(Nat.cast_nonneg (α := ℝ) $k))
    let goal ← mkArrowN (← (← casts.get).mapM (inferType ·)) p
    return mkAppN (← proveBy goal (← `(tactic| (intros; $(⟨tac⟩))))) (← casts.get)
  trace[asymp] "sign {p}: {r.isSome}"
  ctx.signs.modify (·.insert (mkApp p (mkNatLit tac.getKind.hash.toNat)) r)
  return r

/-- Proves `p c`, a comparison of the constant `c` with zero that holds for a value `v` if `test v`. -/
def sign (c : Q(ℝ)) (p : Q(ℝ → Prop)) (test : ℚ → Bool) : M Expr := do
  if let some v := value? c then
    guard (test v)
    return ← (← once (p.beta #[c]) (← `(tactic| norm_num))).getDM failure
  let r ← plain c
  let (side, a) : ℚ × Q(ℝ) := if r.expr.isAppOfArity ``Neg.neg 3 then (-1, r.expr.appArg!) else (1, r.expr)
  if (← once q(0 < $a) (← `(tactic| num_sign))).isSome then guard (test side)
  else if (← once q(0 ≤ $a) (← `(tactic| num_sign))).isSome then guard (test side || test 0)
  let some h ← once (p.beta #[r.expr]) (← `(tactic| asymp_const)) | failure
  mkExpectedTypeHint (← mkEqMPR (← mkCongrArg p (← r.getProof)) h) (p.beta #[c])

/-- `0 < c` -/
def isPos (c : Q(ℝ)) : M Expr := sign c q((0 < ·)) (0 < ·)

/-- `c < 0` -/
def isNeg (c : Q(ℝ)) : M Expr := sign c q((· < 0)) (· < 0)

/-- `c = 0` -/
def isZero (c : Q(ℝ)) : M Expr := sign c q((· = 0)) (· == 0)

/-- `0 ≤ c` -/
def isNonneg (c : Q(ℝ)) : M Expr := sign c q((0 ≤ ·)) (0 ≤ ·)

/-- `c ≤ 0` -/
def isNonpos (c : Q(ℝ)) : M Expr := sign c q((· ≤ 0)) (· ≤ 0)

/-- `c ≠ 0` -/
def isNe (c : Q(ℝ)) : M Expr := sign c q((· ≠ 0)) (· != 0)

/-- Simplifies the constant of a leading term. -/
def tidy (pf : Expr) : M Expr := do
  if (← coeff pf).nat?.isSome then return pf
  let r ← plain (← coeff pf)
  if r.proof?.isNone then return pf else app ``Lead.cast [pf, ← r.getProof]

/-! ## Linear forms and products -/

/-- `a * b`, without a factor `1`. -/
def times (a b : Q(ℝ)) : Q(ℝ) := if a.nat? == some 1 then b else if b.nat? == some 1 then a else q($a * $b)

/-- A term `a * t` of a linear form. -/
def Lin.term : Q(ℝ) × Q(ℝ) → Q(ℝ) | (a, t) => q($a * $t)

/-- A linear form that is not empty, as a sum. -/
def Lin.sum (s : Lin) : Q(ℝ) := s.pop.foldr (fun t r => q($(Lin.term t) + $r)) (Lin.term s.back!)

/-- Adds `a * t` to a linear form. -/
def Lin.push (s : Lin) (a t : Q(ℝ)) : MetaM Lin := do
  let some i ← s.findIdxM? fun u => pure (u.2 == t) <||> withReducible (isDefEq u.2 t) | return Array.push s (a, t)
  return s.modify i fun (b, u) => (q($b + $a), u)

/-- Combines proofs for the terms of a sum. -/
def Lin.fold (rule : Name) (pfs : Array Expr) : M Expr := pfs.pop.foldrM (fun p r => app rule [p, r]) pfs.back!

/-- A product as constant, numerators and denominators. -/
partial def factors (e : Q(ℝ)) (up : Bool) (acc : Q(ℝ) × Array Q(ℝ) × Array Q(ℝ)) :
    M (Q(ℝ) × Array Q(ℝ) × Array Q(ℝ)) := do
  let (c, num, den) := acc
  unless ← moves e do return (times c (if up then e else q($e⁻¹)), num, den)
  match e.getAppFnArgs with
  | (``HMul.hMul, #[_, _, _, _, a, b]) => factors b up (← factors a up acc)
  | (``HDiv.hDiv, #[_, _, _, _, a, b]) => factors b (!up) (← factors a up acc)
  | (``Inv.inv, #[_, _, a]) => factors a (!up) acc
  | (``Neg.neg, #[_, _, a]) => factors a up (times q(-1) c, num, den)
  | (``HPow.hPow, #[_, β, _, _, a, k]) =>
    if let (true, some k) := (β.isConstOf ``Nat, k.nat?.filter (· ≤ maxExponent)) then
      (List.range k).foldlM (fun acc _ => factors a up acc) acc
    else return if up then (c, num.push e, den) else (c, num, den.push e)
  | _ => return if up then (c, num.push e, den) else (c, num, den.push e)

/-- The quotient of two products, with the factors in a fixed order. -/
def product (num den : Array Q(ℝ)) : Q(ℝ) :=
  let prod (a : Array Q(ℝ)) : Q(ℝ) := (a.qsort Expr.lt).foldl times q(1)
  if den.isEmpty then prod num else q($(prod num) / $(prod den))

/-- The number of logarithms at the head. -/
partial def logDepth (e : Expr) : Nat := if e.isAppOfArity ``Real.log 1 then logDepth e.appArg! + 1 else 0

/-- The term below the logarithms at the head. -/
partial def logRoot (e : Expr) : Expr := if e.isAppOfArity ``Real.log 1 then logRoot e.appArg! else e

/-- Iterated logarithms of two different terms. -/
def apart (a b : Expr) : Bool := logDepth a > 0 && logDepth b > 0 && logRoot a != logRoot b

end QL.Asymp
