/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Analysis.Asymp.Tactic.Facts
public meta import QL.Analysis.Asymp.Tactic.Facts

/-! # The search behind the tactic `asymp`

Every function gets a leading term `c exp L` (`lead`); two exponents are compared by writing their difference as a
linear form (`lin`) and finding the term that dominates (`decide`), which compares exponents one level down. -/

public meta section

namespace QL.Asymp

open Lean Meta Elab Tactic Qq Filter Terms
open Numbers (uncast value?)

/-- The sign of `t - r`, from `t ≤ r` (or `r ≤ t`, if not `upper`). -/
def signed (t r : Q(ℝ)) (upper : Bool) (h : Expr) : M (Question × Expr) :=
  if upper then return (.nonpos, ← lift q((sub_nonpos_of_le : $t ≤ $r → _)) [h])
  else return (.nonneg, ← lift q((sub_nonneg_of_le : $r ≤ $t → _)) [h])

/-- `a ≤ b` from `a < b`. -/
def weaken (a b : Q(ℝ)) (h : Expr) : M Expr := lift q((le_of_lt : $a < $b → _)) [h]

mutual

/-- `φ x` tends to `l₀`. -/
partial def along (φ l₀ : Expr) : M Expr := do
  for (ψ, l₁, pf) in (← read).maps do
    if ← withReducible (isDefEq φ ψ <&&> isDefEq l₀ l₁) then return pf
  guard (l₀.isAppOf ``atTop)
  let α ← whnfR (← inferType φ)
  if α.isConstOf ``Real then return ← top φ
  guard (α.isConstOf ``Nat)
  let r ← normalize (let k : Q(ℕ) := φ; q(($k : ℝ)))
  app ``atTop_of_natCast [← app ``Tendsto.congr [← lam (← mkEqSymm (← r.getProof)), ← top r.expr]]

/-- Closes the variables of a leaf, and proves it along the filter of the context. -/
partial def Leaf.close (f : Leaf) (i : Nat) (prems : Array Expr) (k : Array Expr → M Expr) : M Expr := do
  let some m := f.vars[i]? | k prems
  if ← m.mvarId!.isAssigned then return ← f.close (i + 1) prems k
  let t ← instantiateMVars (← inferType m)
  guard !t.hasExprMVar
  if (← isClass? t).isSome then m.mvarId!.assign (← synthInstance t)
  else if !(← moves t) then
    guard (← isProp t)
    m.mvarId!.assign (← withLCtx (← read).base.1 (← read).base.2 (point t))
  else
    guard (← isProp t)
    return ← withLocalDeclD `h t fun h => do
      m.mvarId!.assign h
      f.close (i + 1) (prems.push h) k
  f.close (i + 1) prems k

/-- What the facts say of `t` in the given kind. -/
partial def items (t : Expr) (kind : Kind) : M (Array Item) := do
  let index := (kind, t)
  if let some r := (← get).items[index]? then return r
  modify fun s => { s with items := s.items.insert index #[] }
  let mut out := #[]
  for fact in (← read).facts do
    unless fact.speaksOf t kind do continue
    let s ← getMCtx
    for f in ← leaves fact.proof do
      let (limit, sides) ← f.sides
      for (pattern, kind', other) in sides do
        if kind' != kind || key pattern != key t then continue
        let s ← getMCtx
        let item ← att do
          guard (fact.registered || atomic pattern || (fact.wide && !atomic other && !(← closed t)))
          guard (← withTransparency .instances (isDefEq pattern t))
          let open' ← f.close 0 #[] fun prems => do mkLambdaFVars prems (← instantiateMVars f.proof)
          let pf ← do
            if let some (y, l₀, rule) := limit then
              guard !(← moves open')
              mkAppM rule #[open', ← along (← instantiateMVars y) l₀]
            else
              premises (← always open') (← inferType open') fun p => do
                let some (y, l₀, h₀) := f.along | ev p
                unless ← withReducible (isDefEq p (← body' h₀ y)) do return ← ev p
                mkAppM ``Tendsto.eventually #[← along (← instantiateMVars y) l₀, h₀]
          let pf ← instantiateMVars (← normalized (← read).norm pf)
          guard !pf.hasExprMVar
          let x := (← read).x
          let ty ← whnfR (← inferType pf)
          let ty := if ty.isAppOf ``Filter.Eventually then (ty.getArg! 1).beta #[x] else ty
          let some (_, _, r) := (Asymp.sides ty (·.beta #[x])).find? (·.2.1 == kind) | failure
          return { r, proof := pf, registered := fact.registered : Item }
        setMCtx s
        if let some item := item then out := out.push item
    setMCtx s
  modify fun s => { s with items := s.items.insert index out }
  return out
where body' (h₀ y : Expr) : M Expr := return ((← whnfR (← inferType h₀)).getArg! 1).beta #[y]

/-- Runs `k` on the items of the given kinds until it succeeds. -/
partial def anyItem (t : Expr) (kinds : List Kind) (k : Item → M Expr) : M Expr := do
  for kind in kinds do
    for i in ← items t kind do if let some r ← att (k i) then return r
  failure

/-- A hypothesis speaks of the compound term `e`: it is not taken apart. -/
partial def named (e : Expr) : M Bool := do
  unless (← read).facts.any fun f => !f.registered && f.speaksOf e do return false
  [.le, .lt, .ge, .gt, .absLe, .near, .slope, .ratio, .bigO, .bigOSymm, .littleO, .littleOSymm, .equiv].anyM
    fun k : Kind => return (← items e k).any (!·.registered)

/-- Adds `s * e` to a linear form; the terms `seen` are not unfolded again. -/
partial def lin (s e : Q(ℝ)) (acc : Lin) (seen : List Expr := []) : M Lin := do
  unless ← moves e do return ← acc.push (times s e) q(1)
  if (← get).deltas.contains e then return ← acc.push s e
  unless ← named e do
    match e.getAppFnArgs with
    | (``HAdd.hAdd, #[_, _, _, _, a, b]) => return ← lin s b (← lin s a acc seen) seen
    | (``HSub.hSub, #[_, _, _, _, a, b]) => return ← lin q(-$s) b (← lin s a acc seen) seen
    | _ => pure ()
    let (c, num, den) ← factors e true (q(1), #[], #[])
    if num.size == 1 && den.isEmpty then
      if num[0]! != e then return ← lin (times s c) num[0]! acc seen
    else if (← read).expand then
      let terms ← num.foldlM (init := #[(times s c, #[])]) fun terms f => do
        let parts ← lin q(1) f #[] seen
        let parts := if terms.size * parts.size ≤ maxTerms then parts else #[(q(1), f)]
        terms.flatMapM fun (a, fs) => parts.mapM fun (b, u) => do
          let whole := (← get).deltas.contains u || u.isAppOf ``HDiv.hDiv
          let (_, us, _) ← if whole then pure (q(1), #[u], #[]) else factors u true (q(1), #[], #[])
          return (times a b, fs ++ us)
      return ← terms.foldlM (fun acc (a, fs) => acc.push a (product fs den)) acc
    else return ← acc.push (times s c) (product num den)
  let some r ← att (do guard !(seen.contains e); unfolded e) | acc.push s e
  (← lin s r acc (e :: seen)).push s q($e - $r)

/-- A term `r` such that `e - r` is a recorded error term. -/
partial def unfolded (e : Q(ℝ)) : M Q(ℝ) := memo .unfolded e <| firstOf [
  anyItem e [.eq] fun i => do
    have r : Q(ℝ) := i.r
    if e.isAppOf ``Real.log then guard !((← get).deltas.contains e.appArg! || (← named e.appArg!))
    record q($e - $r) [(.null, ← lift q((sub_eq_zero_of_eq : $e = $r → _)) [i.proof])]
    return r,
  anyItem e [.near] fun i => do
    have r : Q(ℝ) := i.r
    let w := (← whnfR (← body ((← arg i.proof 1)))).appArg!
    let mut props := [(.up, ← app ``Up.of_abs_le [i.proof, ← up w])]
    for j in ← items e .ge do if j.r == r then props := (← signed e r false j.proof) :: props
    for j in ← items e .le do if j.r == r then props := (← signed e r true j.proof) :: props
    record q($e - $r) props
    return r,
  do
    let_expr Real.log u := e | failure
    guard !(← named e)
    let h ← lead u true
    let ⟨c, L⟩ : Q(ℝ) × Q(ℝ) := (← coeff h, ← scale h)
    if L == e then
      return ← firstUp u fun upper => firstLow u fun lower => do
        have ⟨L, L'⟩ : Q(ℝ) × Q(ℝ) := (← scale upper, ← scale lower)
        guard !(← (← terms q($L - $L')).anyM (moves ·.2))
        record q($e - $L) [(.up, ← app ``Up.log_near [upper, ← app ``Low.mono [lower, ← within L L']])]
        return L
    let δ ← if c.nat? == some 1 then app ``Lead.log_sub_one [h] else app ``Lead.log_sub [h, ← isPos c]
    have r : Q(ℝ) := if c.nat? == some 1 then L else q($L + Real.log $c)
    record q($e - $r) [(.lead, δ), (.up, ← app ``Lead.up [δ])]
    return r]

/-- The linear form of `e`, without the terms that cancel. -/
partial def terms (e : Q(ℝ)) : M Lin := do
  let s ← if e.isAppOfArity ``HSub.hSub 6 then lin q(-1) e.appArg! (← lin q(1) e.appFn!.appArg! #[]) else lin q(1) e #[]
  let s ← s.filterM fun (a, _) => do
    match value? a with
    | some v => return v != 0
    | none =>
      if (a.find? fun e => e.isAppOf ``HAdd.hAdd || e.isAppOf ``HSub.hSub).isNone then return true
      return (← once q($a = 0) (← `(tactic| ring1))).isNone
  return if s.isEmpty then #[(q(0), q(1))] else s

/-- `e → ∞` -/
partial def top (e : Q(ℝ)) : M Expr := memo .top e do
  for (φ, l₀, pf) in (← read).maps do
    if l₀.isAppOf ``atTop && uncast e == φ then
      return ← if e == φ then pure pf else app ``natCast_atTop [pf]
  firstOf [
    anyItem e [.top] (pure ·.proof),
    do let_expr Real.log u := e | failure
       app ``log_atTop [← top u],
    do app ``atTop_of_neg [← decide .bot q(-$e) []],
    firstLow e fun h => do app ``Low.atTop [h, ← top (← scale h)]]

/-- `0 < e` -/
partial def pos (e : Q(ℝ)) : M Expr := memo .pos e <| claim q(0 < $e) <| firstOf [
  do always (← proveBy q(0 < $e) (← `(tactic| num_sign))),
  anyItem e [.gt] fun ⟨r, h, _⟩ => do lift q((lt_of_le_of_lt : 0 ≤ $r → $r < $e → _)) [← nonneg r, h],
  anyItem e [.top] fun i => app ``pos_of_atTop [i.proof],
  do let h ← lead e true; app ``Lead.pos [h, ← isPos (← coeff h)],
  firstLow e fun h => app ``Low.pos [h],
  do guard ((← read).facts.any fun f => !f.registered && f.speaksOf q(Real.log $e))
     lift q(fun (h : 0 < Real.log $e) (h0 : 0 ≤ $e) => one_pos.trans ((Real.log_pos_iff h0).1 h))
       [← firstLow q(Real.log $e) fun h => app ``Low.pos [h], ← nonneg e],
  do let_expr Real.log u := e | failure
     have u : Q(ℝ) := u
     lift q(fun h : 1 - $u < 0 => Real.log_pos (sub_neg.1 h)) [← decide .neg q(1 - $u) []],
  do guard (isSum e); lift q((neg_lt_zero (a := $e)).1) [← decide .neg q(-$e) []]]

/-- `0 ≤ e` -/
partial def nonneg (e : Q(ℝ)) : M Expr := memo .nonneg e <| claim q(0 ≤ $e) <| firstOf [
  do always (← proveBy q(0 ≤ $e) (← `(tactic| num_sign))),
  anyItem e [.ge] fun ⟨r, h, _⟩ => do lift q((le_trans : 0 ≤ $r → $r ≤ $e → _)) [← nonneg r, h],
  do weaken q(0) e (← pos e),
  do match e.getAppFnArgs with
     | (``HMul.hMul, #[_, _, _, _, (a : Q(ℝ)), (b : Q(ℝ))]) =>
       lift q((mul_nonneg : 0 ≤ $a → 0 ≤ $b → _)) [← nonneg a, ← nonneg b]
     | (``HDiv.hDiv, #[_, _, _, _, (a : Q(ℝ)), (b : Q(ℝ))]) =>
       lift q((div_nonneg : 0 ≤ $a → 0 ≤ $b → _)) [← nonneg a, ← nonneg b]
     | (``Real.log, #[(u : Q(ℝ))]) =>
       lift q(fun h : 1 - $u ≤ 0 => Real.log_nonneg (sub_nonpos.1 h)) [← decide .nonpos q(1 - $u) []]
     | _ => guard (isSum e); lift q((neg_nonpos (a := $e)).1) [← decide .nonpos q(-$e) []]]

/-- The leading term of `e`; with `strict` its constant is not zero. -/
partial def lead (e : Q(ℝ)) (strict : Bool := false) : M Expr := do
  if (← get).deltas.contains e then
    if strict then discard <| recorded .top e
    return ← firstOf [recorded .lead e, do app ``Lead.of_eq_zero [← recorded .null e, ← lam q(0 : ℝ)]]
  memo (if strict then .strict else .lead) e do
  let checked (h : M Expr) : M Expr := do
    let h ← tidy (← h)
    if strict then discard <| isNe (← coeff h)
    return h
  unless ← moves e do return ← checked (app ``Lead.const [e])
  let withLead (rule : Name) (i : Item) : M Expr := do
    let h ← lead i.r true
    app rule [i.proof, h, ← isNe (← coeff h)]
  let whole : M Expr := do app ``Lead.self [← pos e]
  if (← read).maps.any (fun m => m.1 == uncast e && m.2.1.isAppOf ``atTop) then
    return ← app ``Lead.self [← app ``pos_of_atTop [← top e]]
  firstOf [
    anyItem e [.eq] fun i => do guard !(e.isAppOf ``Real.log); app ``Lead.congr' [← lead i.r strict, i.proof],
    anyItem e [.equiv] fun i => do app ``Lead.of_isEquivalent [i.proof, ← lead i.r strict],
    anyItem e [.slope] fun i => checked (withLead ``Lead.of_div i),
    anyItem e [.lim] fun i => checked (app ``Lead.of_tendsto [i.proof]),
    anyItem e [.ratio] fun i => do
      let ω ← body (← arg i.proof 2)
      let h ← app ``Lead.self [← app ``pos_of_atTop [i.proof]]
      record ω [(.top, i.proof), (.lead, h), (.up, ← app ``Lead.up [h])]
      withLead ``Lead.of_div_atTop i,
    anyItem e [.littleO] fun i => checked do app ``Up.of_isLittleO [i.proof, ← up i.r],
    do guard !(← named e); checked (byShape e strict),
    do guard (isSum e || atomic e || e.isAppOf ``Real.log || (← named e)); whole]

/-- The leading term of `e` from those of its parts. -/
partial def byShape (e : Q(ℝ)) (strict : Bool) : M Expr := do
  let variable_ (rule : Name) (a k : Expr) : M Expr := do
    let h ← app rule [← pos a, ← lam k]
    app ``Lead.congr_scale [h, ← lam (← (← normalize (← scale h)).getProof)]
  match e.getAppFnArgs with
  | (``HMul.hMul, #[_, _, _, _, a, b]) => app ``Lead.mul [← lead a strict, ← lead b strict]
  | (``HDiv.hDiv, #[_, _, _, _, a, b]) =>
    let h ← lead b true
    app ``Lead.div [← lead a strict, h, ← isNe (← coeff h)]
  | (``Inv.inv, #[_, _, a]) => let h ← lead a true; app ``Lead.inv [h, ← isNe (← coeff h)]
  | (``Neg.neg, #[_, _, a]) => app ``Lead.neg [← lead a strict]
  | (``abs, #[_, _, _, a]) => app ``Lead.abs [← lead a strict]
  | (``Real.sqrt, #[a]) => app ``Lead.sqrt [← lead a strict]
  | (``Real.exp, #[a]) => app ``Lead.exp [← lam a]
  | (``HPow.hPow, #[_, β, _, _, a, k]) =>
    if β.isConstOf ``Nat then
      if ← moves k then variable_ ``Lead.pow_var a k else
        let h ← app ``Lead.pow [← lead a strict, k]
        app ``Lead.congr_scale [h, ← lam (← (← normalize (← scale h)).getProof)]
    else if β.isConstOf ``Int then variable_ ``Lead.zpow_var a k
    else if ← moves k then variable_ ``Lead.rpow_var a k
    else let h ← lead a true; app ``Lead.rpow [h, ← isPos (← coeff h), k]
  | (``max, #[_, _, a, b]) | (``min, #[_, _, a, b]) =>
    let m ← largest #[a, b]
    app (if e.isAppOf ``max then ``Lead.max else ``Lead.min) [← leadAt a m, ← leadAt b m]
  | _ =>
    let s ← terms e
    if s.size == 1 && s[0]!.2 == e then
      let_expr Real.log u := e | failure
      return ← app ``Lead.self [← app ``pos_of_atTop [← app ``log_atTop [← top u]]]
    let sum : M Expr := do
      let h ← tidy (← sumAt e s (← largest (s.map (·.2))))
      if strict || e.isAppOf ``Real.log then discard <| isNe (← coeff h)
      return h
    let small : M Expr := do
      let_expr Real.log u := e | failure
      have u : Q(ℝ) := u
      let h ← lead q($u - 1) strict
      let m ← scale h
      app ``Lead.log_of_sub_one [h, ← decide .bot m []]
    firstOf [sum, small, do guard !strict; sumAt e s (← largest (s.map (·.2)))]

/-- The largest exponent among the leading terms. -/
partial def largest (ts : Array Q(ℝ)) : M Q(ℝ) := do
  let ms ← ts.filterMapM fun t => att do guard (← att (recorded .null t)).isNone; scale (← lead t)
  let some m := ms[0]? | return q(0)
  ms.foldlM (init := m) fun m m' => return if m != m' && (← att (less m m')).isSome then m' else m

/-- `e = (c + o(1)) exp m`, term by term along its linear form `s`. -/
partial def sumAt (e : Q(ℝ)) (s : Lin) (m : Q(ℝ)) : M Expr := do
  let pfs ← s.mapM fun (a, t) => firstOf [do app ``Lead.const_mul [← atomAt t m, a],
    do app ``Lead.zero_mul [← isZero a, ← lam t, ← lam m]]
  app ``Lead.congr' [← Lin.fold ``Lead.add pfs, ← always ((← ringEq e s.sum).beta #[(← read).x])]

/-- `e = (c + o(1)) exp m` -/
partial def leadAt (e m : Q(ℝ)) : M Expr := do tidy (← sumAt e (← terms e) m)

/-- `t = (c + o(1)) exp m` for one term; `c = 0` if `t` is of smaller order. -/
partial def atomAt (t m : Q(ℝ)) : M Expr := firstOf [
  do app ``Lead.of_eq_zero [← recorded .null t, ← lam m],
  do let h ← lead t
     let L ← scale h
     if L == m then return h
     firstOf [do app ``Up.lead [← app ``Lead.up [h], ← less L m],
       do tidy (← app ``Lead.rescale [h, ← same L m]),
       do app ``Lead.zero_mono [h, ← isZero (← coeff h), ← within L m]],
  do guard (← att (lead t)).isNone
     let h ← up t
     app ``Up.lead [h, ← less (← scale h) m]]

/-- `a - b` converges. -/
partial def same (a b : Q(ℝ)) : M Expr := memo .same (mkApp a b) do
  let s ← terms q($a - $b)
  for (c, t) in s do
    if let some h ← att (lead t) then if (← scale h) == q(Real.log $t) then discard <| isZero c
  tidy (← sumAt q($a - $b) s q(0))

/-- `e = O(exp L)` -/
partial def up (e : Q(ℝ)) : M Expr := memo .up e <| firstOf [do app ``Lead.up [← lead e], firstUp e pure]

/-- Runs `k` on the upper bounds of `e` that come from facts and from the shape of `e`. -/
partial def firstUp (e : Q(ℝ)) (k : Expr → M Expr) : M Expr := firstOf [
  do guard (!(e.isAppOf ``HMul.hMul || e.isAppOf ``HDiv.hDiv) || (← named e))
     firstOf ((← bounds e true).toList.map fun (r, h) => do k (← app ``Up.of_le [h, ← nonneg e, ← up r])),
  anyItem e [.absLe] fun i => do k (← app ``Up.of_abs_le [i.proof, ← up i.r]),
  anyItem e [.bigO] fun i => do k (← app ``Up.of_isBigO [i.proof, ← up i.r]),
  do k (← match e.getAppFnArgs with
    | (``HAdd.hAdd, #[_, _, _, _, a, b]) => app ``Up.add [← up a, ← up b]
    | (``HSub.hSub, #[_, _, _, _, a, b]) => app ``Up.sub [← up a, ← up b]
    | (``max, #[_, _, a, b]) => app ``Up.max [← up a, ← up b]
    | (``min, #[_, _, a, b]) => app ``Up.min [← up a, ← up b]
    | (``HMul.hMul, #[_, _, _, _, a, b]) => app ``Up.mul [← up a, ← up b]
    | (``HDiv.hDiv, #[_, _, _, _, a, b]) => do let h ← lead b true; app ``Up.div [← up a, h, ← isNe (← coeff h)]
    | (``Neg.neg, #[_, _, a]) => app ``Up.neg [← up a]
    | (``abs, #[_, _, _, a]) => app ``Up.abs [← up a]
    | (``Real.sqrt, #[a]) => app ``Up.sqrt [← up a]
    | (``HPow.hPow, #[_, β, _, _, a, p]) => do
      guard !(← moves p)
      if β.isConstOf ``Nat then app ``Up.pow [← up a, p] else app ``Up.rpow [← up a, ← isNonneg p]
    | (``Real.log, #[u]) => firstUp u fun h => do app ``Up.log [h, ← nonneg e, ← up (← scale h)]
    | _ => failure)]

/-- Runs `k` on the positive lower bounds of `e` that come from facts. -/
partial def firstLow (e : Q(ℝ)) (k : Expr → M Expr) : M Expr := firstOf [
  anyItem e [.ge] fun i => do k (← app ``Low.of_le [← low i.r, i.proof]),
  anyItem e [.gt] fun i => do k (← app ``Low.of_le [← low i.r, ← weaken i.r e i.proof]),
  anyItem e [.bigOSymm] fun i => do
    let h ← lead i.r true
    k (← app ``Low.of_isBigO [i.proof, ← nonneg e, h, ← isNe (← coeff h)])]

/-- `e ≥ c exp L` with `c > 0`, from the leading term. -/
partial def low (e : Q(ℝ)) : M Expr := do
  let h ← lead e true
  app ``Lead.low [h, ← isPos (← coeff h)]

/-- `a - b → -∞`, that is `exp a = o(exp b)`. -/
partial def less (a b : Q(ℝ)) : M Expr := memo .less (mkApp a b) do
  guard (a != b && logDepth a ≤ maxLogDepth && (← att (recorded .less (mkApp b a))).isNone)
  if b.nat? == some 0 && a.isAppOf ``Real.log then guard (← att (top a)).isNone
  let rec chain (a : Expr) : M Expr := do
    let_expr Real.log u := a | failure
    let h ← app ``less_log [← top u]
    if u == b then return h else app ``Less.trans [h, ← chain u]
  if logDepth a > logDepth b then if let some h ← att (chain a) then return h
  guard !(logDepth b > logDepth a && (b.find? (· == a)).isSome && logDepth a > 0)
  decide .bot q($a - $b) [] (apart a b)

/-- `a - b` is bounded above, that is `exp a = O(exp b)`. -/
partial def within (a b : Q(ℝ)) : M Expr := memo .within (mkApp a b) do
  guard (logDepth a ≤ maxLogDepth && (← att (recorded .less (mkApp b a))).isNone)
  if b.nat? == some 0 && a.isAppOf ``Real.log then guard (← att (top a)).isNone
  decide (.cap q(0)) q($a - $b) [] (apart a b)

/-- `a * t ≤ 0` -/
partial def nonposTerm (a t : Q(ℝ)) : M Expr := claim q($a * $t ≤ 0) <| firstOf [
  do have h : Q($a ≤ 0) := ← isNonpos a
     lift q((mul_nonpos_of_nonpos_of_nonneg $h : 0 ≤ $t → _)) [← nonneg t],
  do have h : Q(0 ≤ $a) := ← isNonneg a
     lift q((mul_nonpos_of_nonneg_of_nonpos $h : $t ≤ 0 → _)) [← recorded .nonpos t],
  do lift q(fun h : $t = 0 => (mul_eq_zero_of_right $a h).le) [← recorded .null t],
  do have h : Q($a = 0) := ← isZero a
     always q((mul_eq_zero_of_left $h $t).le)]

/-- `a * t ≤ C exp L` for some exponent `L`. -/
partial def capTerm (a t : Q(ℝ)) : M Expr := firstOf [
  do app ``Cap.const_mul [← recorded .cap t, ← isNonneg a],
  do app ``Cap.nonpos_mul [← recorded .capNeg t, ← isNonpos a],
  do app ``Up.cap [← app ``Up.const_mul [← up t, a]]]

/-- `∑ s ≤ -c exp m` for an exponent `m` on which `k` succeeds. -/
partial def dominated (s : Lin) (k : Expr → M Expr) : M Expr := do
  let mut tried := #[]
  for (a, t) in s do
    let some h ← att (lead t) | continue
    let ⟨c, m⟩ : Q(ℝ) × Q(ℝ) := (← coeff h, ← scale h)
    if tried.contains m || (← att (isNeg (times a c))).isNone then continue
    tried := tried.push m
    let r ← att do
      let pfs ← s.mapM fun (a, t) => firstOf [
        do app ``Lead.above [← app ``Lead.const_mul [← atomAt t m, a]],
        do app ``Above.of_nonpos [← nonposTerm a t, ← lam m],
        do let h ← capTerm a t; app ``Cap.above [h, ← less (← scale h) m]]
      let h ← Lin.fold ``Above.add pfs
      k (← app ``Above.low [h, ← isNeg (← coeff h)])
    if let some r := r then return r
  failure

/-- Proves `aim` of a linear form term by term. -/
partial def direct (aim : Aim) (s : Lin) : M Expr := do
  let caps (s : Lin) (m : Q(ℝ)) : M Expr := do
    Lin.fold ``Cap.add (← s.mapM fun (a, t) => firstOf [do app ``Cap.of_nonpos [← nonposTerm a t, ← lam m],
      do let h ← capTerm a t; if (← scale h) == m then pure h else app ``Cap.mono [h, ← within (← scale h) m]])
  let negative := dominated s fun h => app ``Low.neg [h]
  match aim with
  | .neg => negative
  | .nonpos =>
    let add (t : Q(ℝ) × Q(ℝ)) : Q(ℝ) × Expr → M (Q(ℝ) × Expr) | (sum, h) => do
      have u : Q(ℝ) := Lin.term t
      return (q($u + $sum), ← lift q((add_nonpos : $u ≤ 0 → $sum ≤ 0 → _)) [← nonposTerm t.1 t.2, h])
    firstOf [do return (← s.pop.foldrM add (Lin.term s.back!, ← nonposTerm s.back!.1 s.back!.2)).2,
      do weaken s.sum q(0) (← negative)]
  | .low m => dominated s fun h => do app ``Low.mono [h, ← within m (← scale h)]
  | .cap m => firstOf [caps s m, do app ``Cap.of_nonpos [← weaken s.sum q(0) (← negative), ← lam m]]
  | .bot =>
    let (moving, rest) := (← s.filterM (moves ·.2), ← s.filterM fun t => return !(← moves t.2))
    let #[(a, t)] := moving | dominated s fun h => do app ``Low.atBot [h, ← top (← scale h)]
    let shaped : M Expr := do
      let h ← low t
      guard ((← scale h) != q(Real.log $t))
      app ``Low.atTop [h, ← top (← scale h)]
    let h ← app ``atBot_mul [← isNeg a, ← firstOf [shaped, top t]]
    if rest.isEmpty then return h
    let h ← app ``Cap.atBot_add [h, ← caps rest q(0)]
    aim.congr s.sum (← body (← arg h 2)) h

/-- Exact bounds `t ≤ r` (or `r ≤ t`, if not `upper`). -/
partial def bounds (t : Q(ℝ)) (upper : Bool) : M (Array (Q(ℝ) × Expr)) := withIncRecDepth do
  unless ← moves t do return #[]
  let ordered (u r : Q(ℝ)) : Q(ℝ) × Q(ℝ) := if upper then (u, r) else (r, u)
  let weak ← (← items t (if upper then .le else .ge)).mapM fun i => pure (i.r, i.proof)
  let strong ← (← items t (if upper then .lt else .gt)).mapM fun i =>
    return (i.r, ← weaken (ordered t i.r).1 (ordered t i.r).2 i.proof)
  let abs ← if upper then items t .absLe else pure #[]
  let abs ← abs.mapM fun ⟨r, h, _⟩ => return (r, ← lift q((le_of_abs_le : |$t| ≤ $r → _)) [h])
  let mut out : Array (Q(ℝ) × Expr) := weak ++ strong ++ abs
  if let (``Real.log, #[u]) := t.getAppFnArgs then
    for (r, h) in ← bounds u upper do
      let (a, b) := ordered u r
      if let some h0 ← att (pos a) then
        out := out.push (q(Real.log $r), ← lift q((Real.log_le_log : 0 < $a → $a ≤ $b → _)) [h0, h])
  if let (``HPow.hPow, #[_, β, _, _, u, p]) := t.getAppFnArgs then
    for (r, h) in ← bounds u upper do
      let (a, b) := ordered u r
      let power ← att do
        if β.isConstOf ``Nat then
          have k : Q(ℕ) := p
          lift q(fun (h0 : 0 ≤ $a) (h : $a ≤ $b) => pow_le_pow_left₀ h0 h $k) [← nonneg a, h]
        else
          guard (β.isConstOf ``Real)
          have z : Q(ℝ) := p
          lift q((Real.rpow_le_rpow : 0 ≤ $a → $a ≤ $b → 0 ≤ $z → _)) [← nonneg a, h, ← nonneg z]
      if let some h := power then out := out.push (mkApp2 t.appFn!.appFn! r p, h)
  if t.isAppOf ``HMul.hMul || t.isAppOf ``HDiv.hDiv then
    let (c, num, den) ← factors t true (q(1), #[], #[])
    for i in [0:num.size] do
      have u : Q(ℝ) := num[i]!
      have w : Q(ℝ) := times c (product (num.eraseIdx! i) den)
      for (r, h) in ← bounds u upper do
        let some h0 ← att (nonneg w) | break
        have e : Q($t = $u * $w) := (← ringEq t q($u * $w)).beta #[(← read).x]
        let step : Expr :=
          if upper then q(fun (h : $u ≤ $r) (h0 : 0 ≤ $w) => ($e).trans_le (mul_le_mul_of_nonneg_right h h0))
          else q(fun (h : $r ≤ $u) (h0 : 0 ≤ $w) => (mul_le_mul_of_nonneg_right h h0).trans_eq ($e).symm)
        out := out.push (q($r * $w), ← lift step [h, h0])
  out.mapM fun (r, h) => do
    let (a, b) := ordered t r
    return (r, ← claim q($a ≤ $b) (pure h))

/-- The terms `r + δ` that may replace `t` in a bound from above (or from below). -/
partial def replacements (t : Q(ℝ)) (upper : Bool) : M (Array Q(ℝ)) := do
  let mut out : Array Q(ℝ) := #[]
  for (r, h) in ← bounds t upper do
    record q($t - $r) [← signed t r upper h]
    out := out.push q($r + ($t - $r))
  let_expr Real.log u := t | return out
  let found ← IO.mkRef out
  let keep (h : Expr) (tag : Question) : M Expr := do
    let δ ← body (← arg h 1)
    have δ : Q(ℝ) := if upper then δ else δ.appArg!
    have r : Q(ℝ) := δ.appArg!
    record δ [(tag, h)]
    found.modify (·.push q($r + $δ))
    failure
  let large (h : Expr) (c : ℤ) : M Expr := do
    have δ : Q(ℝ) := ← body (← arg h 2)
    let self ← app ``Lead.self [← app ``pos_of_atTop [h]]
    record δ [(.top, h), (.lead, self), (.up, ← app ``Lead.up [self]),
      (.nonneg, ← weaken q(0) δ (← app ``pos_of_atTop [h]))]
    have ⟨p, r⟩ : Q(ℝ) × Q(ℝ) := (δ.appFn!.appArg!, δ.appArg!)
    found.modify (·.push (if c < 0 then q($p - $δ) else q($r + $δ)))
    failure
  if upper then
    discard <| att do let h ← lead u; large (← app ``Lead.sub_log_atTop [h, ← isZero (← coeff h), ← pos u]) (-1)
    discard <| att <| firstUp u fun h => do
      keep (← firstOf [do app ``Up.log_sub [h, ← pos u], app ``Up.log_sub_max [h]]) .cap
  else
    discard <| att <| anyItem u [.littleOSymm] fun i => do
      let h ← lead i.r true
      large (← app ``Lead.atTop_of_isLittleO [i.proof, ← nonneg u, h, ← isNe (← coeff h)]) 1
    discard <| att <| firstLow u fun h => do keep (← app ``Low.log_sub [h]) .capNeg
  found.get

/-- Proves `aim` of `e`: directly (unless `indirect`), by cases on a maximum, or after a term that is not among the
`used` ones is replaced by a bound. -/
partial def decide (aim : Aim) (e : Q(ℝ)) (used : List Expr) (indirect := false) : M Expr := do
  let s ← terms e
  let isHidden (a t : Q(ℝ)) : M Bool := do
    let sum := t.isAppOf ``max || (t.isAppOf ``Real.log && isSum t.appArg!)
    return sum && (← moves t) && !used.contains t && (← att (isPos a)).isSome
  let hidden ← s.anyM fun (a, t) => isHidden a t
  burn
  let directly : M Expr := do aim.congr e s.sum (← direct aim s)
  if !hidden && !indirect then if let some h ← att directly then return h
  guard (used.length ≤ maxReplaced)
  let changed (i : Nat) (u : Q(ℝ)) : Q(ℝ) := Lin.sum (s.set! i (s[i]!.1, u))
  for i in [0:s.size] do
    let (a, t) := s[i]!
    if used.contains t || (← get).deltas.contains t || !(← moves t) then continue
    if hidden && !(← isHidden a t) then continue
    let some upper ← att (firstOf [isNonneg a *> pure true, isNonpos a *> pure false]) | continue
    if t.isAppOfArity (if upper then ``max else ``min) 4 then
      let (u, v) := (t.getArg! 2, t.getArg! 3)
      let choice ← lam (← mkAppM (if upper then ``max_choice else ``min_choice) #[u, v])
      let (cases, F) ← withLocalDeclD `y q(ℝ) fun y => do
        have c : Q(ℝ) := changed i y
        let (cases, F) : Name × Expr := match aim with
          | .bot => (``atBot_of_cases, c) | .cap _ => (``Cap.of_cases, c) | .low _ => (``Low.of_cases, c)
          | .neg => (``eventually_of_cases, q($c < 0)) | .nonpos => (``eventually_of_cases, q($c ≤ 0))
        return (cases, ← lam (← mkLambdaFVars #[y] F))
      let h ← app cases [F, choice, ← decide aim (changed i u) used, ← decide aim (changed i v) used]
      return ← aim.congr e s.sum h
    for u in ← replacements t upper do
      if let some h ← att (decide aim (changed i u) (t :: used)) then return ← aim.congr e (changed i u) h
  if hidden then directly else failure

/-- `∀ᶠ x in l, p` -/
partial def ev (p : Expr) : M Expr := memo .ev p do
  let p ← instantiateMVars p
  unless ← moves p do return ← always (← withLCtx (← read).base.1 (← read).base.2 (point p))
  let r ← normalize p
  if r.expr != p then return ← lift (← mkAppM ``Eq.mpr #[← r.getProof]) [← ev r.expr]
  let compare (a b : Q(ℝ)) (aim : Aim) (sub logs : Expr) : M Expr := firstOf [do lift sub [← decide aim q($a - $b) []],
    do lift logs [← pos a, ← pos b, ← decide aim q(Real.log $a - Real.log $b) []]]
  let fields : M Expr := do
    guard (isStructure (← getEnv) (headName p))
    let mk ← ctorOf p
    premises (← always mk) (← inferType mk) ev
  let shape : M Expr := do
    match p.getAppFnArgs with
    | (``LE.le, #[.const ``Real _, _, (a : Q(ℝ)), (b : Q(ℝ))]) =>
      if a.nat? == some 0 then nonneg b else
        compare a b .nonpos q((sub_nonpos (a := $a) (b := $b)).1) q(fun (ha : 0 < $a) (hb : 0 < $b)
          (h : Real.log $a - Real.log $b ≤ 0) => (Real.log_le_log_iff ha hb).1 (sub_nonpos.1 h))
    | (``LT.lt, #[.const ``Real _, _, (a : Q(ℝ)), (b : Q(ℝ))]) =>
      if a.nat? == some 0 then pos b else
        compare a b .neg q((sub_neg (a := $a) (b := $b)).1) q(fun (ha : 0 < $a) (hb : 0 < $b)
          (h : Real.log $a - Real.log $b < 0) => (Real.log_lt_log_iff ha hb).1 (sub_neg.1 h))
    | (``Ne, #[.const ``Real _, a, b]) =>
      guard (b.nat? == some 0)
      let h ← lead a true
      app ``Lead.ne [h, ← isNe (← coeff h)]
    | _ => if p.isForall then refine p else if p.isLet then ev (← zetaReduce p) else fields
  firstOf [shape, do guard !(p.isForall || p.isAppOf ``And); always (← point p)]

/-- Discharges the premises of `pf : ∀ᶠ x in l, t`. -/
partial def premises (pf t : Expr) (prove : Expr → M Expr) : M Expr := do
  if t.isArrow then premises (← mkAppM ``Eventually.mp #[← prove t.bindingDomain!, pf]) t.bindingBody! prove
  else pure pf

/-- `∀ᶠ x in l, ∀ y, p`, along the filter on pairs. -/
partial def refine (p : Expr) : M Expr := do
  let .forallE _ d b _ := p | failure
  let ctx ← read
  let prop ← isProp d
  let family ← lam d
  let ι ← mkAppM (if prop then ``Subtype else ``Sigma) #[family]
  withLocalDeclD `z ι fun z => do
  let x ← mkAppM (if prop then ``Subtype.val else ``Sigma.fst) #[z]
  let y ← mkAppM (if prop then ``Subtype.property else ``Sigma.snd) #[z]
  let φ ← mkLambdaFVars #[z] x
  let l ← mkAppM ``Filter.comap #[φ, ctx.l]
  let hφ ← mkAppOptM ``tendsto_comap #[none, none, φ, ctx.l]
  let move (e : Expr) : Expr := e.replaceFVar ctx.x x
  let maps ← ctx.maps.mapM fun (ψ, l₀, h) => return (move ψ, l₀, ← mkAppM ``tendsto_along #[hφ, h])
  let new ← if prop then pure #[← mkExpectedTypeHint y (move d)] else pure #[]
  let old := ctx.hyps.map (move ·.2) ++ new
  withLocalDeclsDND (← old.mapM fun h => return (`h, ← inferType h)) fun hs => do
  let global := ctx.facts.filter (!·.proof.containsFVar ctx.x.fvarId!)
  let facts := global ++ (← old.mapM (mkFact · true false))
  let maps := maps.push (z, l, ← mkAppM ``tendsto_of_le #[← mkAppM ``le_refl #[l]])
  let inner := { ctx with l, x := z, maps, hyps := hs.zip old, facts }
  let h ← (ev (move (b.instantiate1 y)) inner).run' {}
  let P ← lam (.lam `y d b .default)
  mkAppOptM (if prop then ``eventually_imp else ``eventually_forall) #[none, ctx.l, family, P, h]

end

end QL.Asymp
