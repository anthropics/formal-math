/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Poly.Tactic.Size.Facts
public import QL.Poly.Tactic.Enc.Derive
public import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import PaperDetails.Common.Code
import PaperDefs.Common.Encodings
public import PaperDetails.Common.Enumeration

/-! # The tactic `size`

It bounds a number, mostly a `leafCount`, along the rules marked `@[size]` and the facts at hand, until the bound speaks
of the situation alone (goals `Small` and `PBd`, which `poly` finishes) or of the parts of the right side
(inequalities). -/

public section

namespace QL

/-- `PBd.of_ext` for a function of the situation and the object. -/
theorem PBd.of_ext_fun {Γ : Ctx} {α : Γ.ι → Type} [∀ i, Enc (α i)] {P : ∀ i, α i → Prop} {n : ∀ i, α i → ℕ}
    (h : PBd (Γ.ext α P) fun p => n p.1 p.2.1) (hs : Small Γ α P) : Γ.Bdd fun i m => ∀ a, P i a → n i a ≤ m :=
  h.of_ext hs

end QL

end

public meta section

namespace QL.SizeTac

open Lean Meta Elab Tactic Terms PolyTac

/-- `poly` proves `p`. All calls in one search have the same hypotheses, so each starts from what the earlier ones
have learned. -/
def byPoly (p : Expr) : M Expr := do
  let e ← read
  let memory ← IO.mkRef (← get).poly
  let walk (g : MVarId) : PolyM (List MVarId) := do
    set (← memory.get)
    let gs ← withReader ({ · with trial := true }) (go g)
    let { failed, facts, parts, given, .. } ← get
    memory.set { failed, facts, parts, given }
    return gs
  try
    withLCtx e.outer.1 e.outer.2 <| withOptions (fun o => size.calls.set o (size.calls.get o + 1)) do
      byRun p (PolyTac.run (e.defs.map (⟨·⟩)) walk)
  finally
    let poly ← memory.get
    modify ({ · with poly })

/-- The number or the list of the elements of a sum or a product of types, of which nothing is assumed. -/
def composite (i t : Expr) : M Bool := do
  let s := if t.isAppOfArity ``leafCount 3 then t.appArg! else t
  unless s.isAppOfArity ``Enumeration.list 2 || s.isAppOfArity ``Enumeration.card 2 do return false
  let ι ← whnfR s.appFn!.appArg!
  unless [``Sum, ``Prod, ``Option].any ι.isAppOf do return false
  (← read).facts.allM fun (_, p) => do
    let .lam _ _ l _ := p.getAppArgs.back?.getD p | pure true
    unless p.isAppOf ``Poly && l.isAppOfArity ``Enumeration.list 2 do return true
    return (← whnfR (l.appFn!.appArg!.instantiate1 i)).getAppFn != ι.getAppFn

/-- Whether `t` may stand in the bound. -/
partial def leaf (t : Expr) : M Bool := do
  if t.nat?.isSome then return true
  let e ← read
  let some (Γ, i) := e.sit | return e.lax || t.occurs e.rhs
  if ← isBad t then return false
  if e.lax then return true
  if let some r := (← get).leaves[t]? then return r.isSome
  if [``HAdd.hAdd, ``HMul.hMul, ``Max.max].any t.isAppOf then return ← leaf t.appFn!.appArg! <&&> leaf t.appArg!
  if ← composite i t then return false
  let r ← firstOf [some <$> byPoly (mkApp2 (.const ``PBd []) Γ (← mkLambdaFVars #[i] t)), pure none]
  trace[size] "leaf {t}: {r.isSome}"
  modify fun st => { st with leaves := st.leaves.insert t r }
  return r.isSome

/-- The proof that the bound `b` is polynomial, and the goals that are left. -/
partial def polynomial (Γ i b : Expr) : M (Expr × List MVarId) := do
  if b.nat?.isSome then return (← mkAppOptM ``PBd.const #[Γ, b], [])
  if let some (some p) := (← get).leaves[b]? then return (p, [])
  for (op, rule) in [(``HAdd.hAdd, ``PBd.add), (``HMul.hMul, ``PBd.mul), (``Max.max, ``PBd.max)] do
    if b.isAppOf op then
      let (p, gs) ← polynomial Γ i b.appFn!.appArg!
      let (q, gs') ← polynomial Γ i b.appArg!
      return (← mkAppM rule #[p, q], gs ++ gs')
  let e ← read
  let g ← withLCtx e.outer.1 e.outer.2 do
    mkFreshExprSyntheticOpaqueMVar
      (mkApp2 (.const ``PBd []) Γ (.lam `i (situations Γ) (b.abstract #[i]) .default))
  modify fun st => { st with leaves := st.leaves.insert b g }
  return (g, [g.mvarId!])

/-- A situation `j` of `Δ` below the present one, the fact that it carries, and how bounds are carried up. -/
structure Below where
  (Δ j : Expr)
  fact : Option Expr
  up : Expr → MetaM Expr

/-- The situations below the situation `i`. -/
partial def below (Γ i : Expr) (up : Expr → MetaM Expr := pure) : MetaM (List Below) := do
  let Δ ← showCtx Γ
  unless isLayer Δ do return [⟨Γ, i, none, up⟩]
  let further (h : Expr) : MetaM Expr := do
    let r ← openedConst (if isSub Δ then ``PBd.weakenSub else ``PBd.weaken)
    unless ← isDefEq (r.concl.getArg! 0) Γ <&&> isDefEq r.args.back! h do failure
    up (← instantiateMVars r.proof)
  return ⟨Γ, i, condition Δ i, up⟩ :: (← below (Δ.getArg! 0) (beneath Δ i) further)

/-- The sizes of the situations and the numbers that are known to be bounded, as sums of their parts. -/
def knownSums (js : List Below) (hyps : List Expr) : M (List Expr) := do
  let mut out := []
  for s in js do
    let mut known :=
      [(← mkAppOptM ``PBd.sz #[s.Δ], mkApp2 (.const ``Ctx.sz []) s.Δ s.j,
        ← whnfCore (.app (.proj ``Ctx 2 (← whnf s.Δ)) s.j))]
    for h in hyps do
      let p ← instantiateMVars (← inferType h)
      if p.isAppOf ``PBd && p.getArg! 0 == s.Δ then
        let n := p.appArg!.beta #[s.j]
        let sum := (← unfoldDefinition? n).getD n
        known := (h, n, if (summands n).length > 1 then n else sum) :: known
    for (h, n, sum) in known do
      if let some h ← observing? (m := MetaM) (s.up h) then
        modify fun st => { st with leaves := st.leaves.insert n h }
        out := (← mkExpectedTypeHint (← mkEqRefl n) (← mkEq sum n)) :: out
  return out

/-- The size `leafCount x` of an object of one of our types as the sum of the sizes of its parts. -/
def parts (t : Expr) : MetaM Expr := do
  let some n := (← whnfR (t.getArg! 0)).getAppFn.constName? | failure
  unless ours n && n != ``BinaryTree || n == ``Prod || n == ``Sigma do failure
  let some e ← unfoldEnc (mkAppN (.const ``Enc.enc []) t.getAppArgs) | failure
  unless e.isAppOf ``Enc.enc || e.isAppOf ``BinaryTree.cons do failure
  sizes e

/-- The unknown objects, and parts of them, that `t` reads. -/
partial def atoms (t : Expr) (found : Array Expr := #[]) : M (Array Expr) := do
  unless ← isBad t do return found
  if ← isAtom t then return if found.contains t then found else found.push t
  match t with
  | .app .. => t.getAppArgs.foldlM (fun r a => atoms a r) (← atoms t.getAppFn found)
  | .lam _ d b _ | .forallE _ d b _ => atoms b (← atoms d found)
  | .mdata _ b | .proj _ _ b => atoms b found
  | .letE _ _ v b _ => atoms b (← atoms v found)
  | _ => return found

/-- The term without the types of its sizes and lengths. -/
partial def bare (t : Expr) : Expr := t.replace fun s =>
  if s.isAppOfArity ``leafCount 3 || s.isAppOfArity ``List.length 2 then
    some (mkApp (.const s.getAppFn.constName! []) (bare s.appArg!))
  else none

/-- The situation `ms[0]` of an extended context as a situation, an object and a fact that are to be found. -/
def extend (ms : Array Expr) (bis : Array BinderInfo) : MetaM (List (Expr × BinderInfo)) := do
  let ι ← inferType ms[0]!
  unless ι.isAppOfArity ``Ctx.ι 1 do failure
  let Δ ← showCtx ι.appArg!
  unless Δ.isAppOf ``Ctx.ext do failure
  let i ← mkFreshExprMVar (situations (Δ.getArg! 0))
  let y ← mkFreshExprMVar ((Δ.getArg! 1).beta #[i])
  let hy ← mkFreshExprMVar ((Δ.getArg! 3).beta #[i, y])
  let family := (← whnfR ι).appArg!
  let z ← mkAppOptM ``Subtype.mk #[none, (family.beta #[i]).appArg!, y, hy]
  ms[0]!.mvarId!.assign (← mkAppOptM ``Sigma.mk #[none, family, i, z])
  return (ms.zip bis).toList ++ [(i, .default), (hy, .default)]

/-- The sizes in `b` as sums of the sizes of the parts, as far as that goes. -/
partial def expand (b : Expr) (found : Array Hypothesis := #[]) : MetaM (Array Hypothesis) := do
  let fresh (s : Expr) :=
    !s.hasLooseBVars && (asLeafCount s).isAppOfArity ``leafCount 3 && !found.any (·.type.appFn!.appArg! == s)
  let some s := (b :: found.toList.map (·.type.appArg!)).findSome? (·.find? fresh) | return found
  let positive : Hypothesis := ⟨`h, ← mkAppM ``GT.gt #[s, mkNatLit 0], ← mkAppM ``BinaryTree.size_pos
    #[mkAppN (.const ``Enc.enc []) (asLeafCount s).getAppArgs], .default, .default⟩
  let some u ← observing? (parts (asLeafCount s)) | expand b (found.push positive)
  expand b (found.push { positive with type := ← mkEq s u, value := ← mkEqRefl s })

/-- The type that the answers to a query have. -/
partial def answers (α : Expr) : MetaM Expr := do
  let β ← whnfR α
  unless β.isAppOf ``Interface.Answer || β.getAppFn.isProj do return β
  let f := β.getAppFn
  let S := if f.isProj then f.projExpr! else β.getArg! 0
  let S' ← whnf S
  if S' == S then return β
  answers (mkAppN (.proj ``Interface 1 S') (if f.isProj then β.getAppArgs else β.getAppArgs.extract 1))

/-- The size of an answer to a query, at the type that the answers have. -/
def plainType (t : Expr) : MetaM Expr := do
  unless t.isAppOfArity ``leafCount 3 && (t.getArg! 0).headBeta.isAppOf ``Interface.Answer do return t
  let β ← answers (t.getArg! 0)
  let some inst ← synthInstance? (mkApp (.const ``Enc []) β) | return t
  return if ← isDefEq inst (t.getArg! 1) then mkLeafCount β inst t.appArg! else t

mutual

/-- A bound for `t` and the proof of `t ≤ b`. -/
partial def bound (t : Expr) : M (Expr × Expr) := do
  let t ← plainType (asLeafCount (← instantiateMVars t).headBeta.cleanupAnnotations)
  let refl : M (Expr × Expr) := return (t, ← mkAppM ``Nat.le_refl #[t])
  if ← leaf t then refl else if (← read).give && !(← isBad t) then firstOf [step t, refl] else step t

/-- From `h : t ≤ u` on. -/
partial def via (h u : Expr) : M (Expr × Expr) := do
  let (b, pf) ← bound u
  return (b, ← mkAppM ``Nat.le_trans #[h, pf])

/-- A bound other than `t` itself. -/
partial def step (t : Expr) : M (Expr × Expr) := do
  let e ← read
  let again (s : Expr) := s == bare t || t.isAppOf ``HPow.hPow && s.isAppOf ``HPow.hPow && s.appArg! == t.appArg!
  if e.path.any again || e.path.length > pathLength then failure
  let key := (bare t, e.lax, e.facts.back?.map (·.1))
  if let some r := (← get).known[key]? then return ← r.elim failure pure
  try
    let (b, pf) ← explore t
    let b ← instantiateMVars b
    let r := (b, ← mkExpectedTypeHint (← instantiateMVars pf) (← mkAppM ``LE.le #[t, b]))
    modify fun s => { s with known := s.known.insert key r }
    return r
  catch ex =>
    modify fun s => { s with known := s.known.insert key none }
    throw ex

/-- Facts, then rules, then the remaining ways. -/
partial def explore (t : Expr) : M (Expr × Expr) := do
  let e ← read
  modify fun s => { s with fuel := s.fuel - 1 }
  if (← get).fuel == 0 then throwError "size: search too long"
  trace[size] "{e.path.length} {t}"
  withReader (fun e => { e with path := bare t :: e.path }) do
  let equal := e.facts.toList.map fun (h, p) => do
    let some (h, a, b) ← subst? h p isLocal | failure
    let some (u, pf) ← rewriteWith t h a b | failure
    via (← mkAppM ``Nat.le_of_eq #[pf]) u
  let rules ← withReducible ((sizeExt.getState (← getEnv)).getMatch t)
  let rules := (rules.qsort fun a b => a.2 > b.2).toList
  let last ← rules.findM? fun (n, _) => do
    forallTelescope (← getConstVal n).type fun xs c => pure (c.isAppOf ``Eq) <&&> xs.allM (notM <| isProof ·)
  let rules := last.elim rules fun r => rules.takeWhile (· != r) ++ [r]
  let rule (n : Name) : M (Expr × Expr) := do useFact (← mkConstWithFreshMVarLevels n) t
  let made ← pure (t.isAppOfArity ``leafCount 3) <&&> notM (isPart t.appArg! <||> isConstructorApp t.appArg!)
  firstOf (equal ++ e.facts.toList.map (fun (h, p) => direct h p t) ++ [small t] ++
    (if made then [computed t] else []) ++ rules.map (rule ·.1) ++ [whole t, unfold t] ++
    if rules.isEmpty then [given t, computed t] else [])

/-- A listed definition or an abbreviation is unfolded. -/
partial def unfold (t : Expr) : M (Expr × Expr) := do
  let ds := (← read).defs.map (·.getId)
  let u ← Core.betaReduce (← deltaExpand t ds.contains)
  let u ← if u != t || !t.isAppOfArity ``leafCount 3 then pure u else
    let v ← if ← isPart t.appArg! then pure t.appArg! else whnfR t.appArg!
    if v != t.appArg! then pure (mkApp t.appFn! v) else parts t
  if u == t then failure
  let (b, pf) ← bound u
  return (b, ← mkExpectedTypeHint pf (← mkAppM ``LE.le #[t, b]))

/-- The fact `h : p` bounds `t`. -/
partial def direct (h p t : Expr) : M (Expr × Expr) := do
  if p.isForall then
    unless (sides? p.getForallBody.headBeta).isSome do failure
    return ← firstOf [useFact h t, useFact h t true]
  let some (a, b) := sides? p | failure
  let same (a : Expr) := withReducible (isDefEq (asLeafCount a) t)
  if ← same a then via (← toLe h p) b
  else if ← (summands a).anyM (same ·) then via (← byTac (← mkAppM ``LE.le #[t, b]) (← `(tactic| omega)) #[(h, p)]) b
  else if ← pure (p.isAppOf ``Eq) <&&> same b <&&> (isAtom t <||> notM (isBad a)) then
    via (← mkAppM ``Nat.le_of_eq #[← mkEqSymm h]) a
  else failure

/-- A rule or a general fact bounds `t`. -/
partial def useFact (h t : Expr) (further := false) : M (Expr × Expr) := do
  let (ms, bis, c) ← withReducible (forallMetaTelescope (← inferType h))
  let ms ← if further then extend ms bis else pure (ms.zip bis).toList
  let c ← instantiateMVars c.headBeta
  let some (a, b) := sides? c | failure
  if ← pure a.isMVar <&&> notM (isAtom t) then failure
  unless ← withReducible (isDefEq (asLeafCount a) t) do failure
  premises ms b do via (← toLe (mkAppN h (ms.toArray.extract 0 bis.size |>.map (·.1))) c) b

/-- The premises `ms` of a rule with the right side `b`, then `k`. -/
partial def premises {α : Type} (ms : List (Expr × BinderInfo)) (b : Expr) (k : M α) (late := false) : M α := do
  let (m, bi) :: ms := ms | k
  if ← m.mvarId!.isAssigned then return ← premises ms b k late
  let p ← instantiateMVars (← inferType m)
  if bi.isInstImplicit && !p.hasExprMVar then
    m.mvarId!.assign (← synthInstance p); return ← premises ms b k late
  unless ← isProp p do
    unless late do return ← premises ms b (premises [(m, bi)] b k true)
    let some (Γ, i) := (← read).sit | failure
    return ← firstOf ((← below Γ i).map fun s => do
      unless ← isDefEq m s.j do failure
      premises ms b k late)
  if !late && p.hasExprMVar && [``Poly, ``PBd, ``Small].any (← judgment p).isAppOf then
    return ← premises ms b (premises [(m, bi)] b k true)
  prove p b fun pf => do m.mvarId!.assign pf; premises ms b k late

/-- Prove `p`, which may have unknowns, then `k`. -/
partial def prove {α : Type} (p b : Expr) (k : Expr → M α) : M α := do
  let p := (← whnfR (← Core.betaReduce (← instantiateMVars p))).cleanupAnnotations
  if p.isConstOf ``True then return ← k (.const ``True.intro [])
  if p.isAppOfArity ``And 2 then
    return ← prove p.appFn!.appArg! b fun x => prove p.appArg! b fun y =>
      k (mkApp4 (.const ``And.intro []) p.appFn!.appArg! p.appArg! x y)
  if p.isAppOfArity ``Exists 2 then
    let w ← mkFreshExprMVar p.appFn!.appArg!
    return ← prove (p.appArg!.beta #[w]) b fun x => do k (← packing p.appFn!.appArg! p.appArg! w x)
  let body := p.getForallBody
  if body.isAppOfArity ``LE.le 4 && (body.getArg! 0).isConstOf ``Nat && body.appArg!.getAppFn.isMVar then
    let v := body.appArg!
    let lax := ((← instantiateMVars b).replace fun s => if s.isAppOf ``leafCount || s.isAppOf ``Nat.size then
      some (mkNatLit 0) else none).find? (· == v.getAppFn) |>.isNone
    let (r, pf) ← under p fun q => do
      if lax then withReader (fun e => { e with lax := true }) (step (asLeafCount q.appFn!.appArg!))
        else bound q.appFn!.appArg!
    unless ← isDefEq v r do failure
    return ← k pf
  let facts := (← read).facts.toList.map fun (h, q) => do
    if ← withReducible (isDefEq p q) then return ← k h
    unless q.isForall && !p.isForall && q.getForallBody.getAppFn == p.getAppFn && (← read).back < backDepth do
      failure
    let (ms, bis, c) ← withReducible (forallMetaTelescope q)
    unless ← withReducible (isDefEq p c) do failure
    withReader (fun e => { e with back := e.back + 1 }) (premises (ms.zip bis).toList b (k (mkAppN h ms)))
  let judge : M α := do
    let f := (← judgment p).getAppFn
    if p.hasExprMVar then failure
    if f.isConstOf ``Small then k (← bySearch p)
    else if [``Poly, ``PBd].any f.isConstOf then k (← byPoly p) else failure
  let inside : M α := do
    unless p.isForall do failure
    k (← under p fun q => prove q b fun x => return (x, ← mkExpectedTypeHint x q)).2
  let opened : M α := do
    unless ours (headName p) do failure
    prove (← unfoldDefinition p) b fun x => do k (← mkExpectedTypeHint x p)
  let arith : M α := do
    if ← pure (p.hasExprMVar || p.isForall) <||> (pure (p.isAppOf ``Membership.mem) <&&> isBad p) then failure
    let hs := (← read).facts.filter fun (_, q) => !q.isForall && [``LE.le, ``LT.lt, ``Eq, ``Ne].any q.isAppOf
    k (← byTac p (← `(tactic| first | omega | positivity | (simp; done) | fail)) hs)
  let same : M α := do
    let some (_, x, y) := p.eq? | failure
    unless ← withReducible (isDefEq x y) do failure
    k (← mkEqRefl x)
  firstOf (facts ++ [same, judge, inside, opened, arith])

/-- `Small` by a search of its own; at most three of them are nested. -/
partial def bySearch (p : Expr) : M Expr := do
  let e ← read
  if e.depth > 2 then failure
  withLCtx e.outer.1 e.outer.2 do
    let m ← mkFreshExprSyntheticOpaqueMVar p
    unless (← search m.mvarId! e.defs (e.depth + 1)).isEmpty do failure
    instantiateMVars m

/-- The statement `h` is to be opened before the situation is fixed. -/
partial def request {α : Type} (h : Expr) : M α := do
  let h ← instantiateMVars h
  let p ← inferType h
  if h.hasExprMVar || (← get).asked.contains p then failure
  modify fun s => { s with asked := s.asked.push p, ask := some h }
  failure

/-- A rule that concludes `Small`. -/
partial def small (t : Expr) : M (Expr × Expr) := do
  let e ← read
  let some (Γ, i) := e.sit | failure
  unless t.isAppOfArity ``leafCount 3 do failure
  let α := t.getArg! 0
  if ← isBad α then failure
  let rules ← withReducible ((sizeExt.getState (← getEnv)).getMatch (mkApp (.const ``Small []) α))
  let rules ← (rules.qsort fun a b => a.2 > b.2).mapM (mkConstWithFreshMVarLevels ·.1)
  let given := e.facts.filterMap fun (h, p) => if p.getForallBody.isAppOf ``Small then some h else none
  firstOf <| (given ++ rules).toList.map fun r => do
    let type ← instantiateMVars (← inferType r)
    let (ms, bis, c) ← withLCtx e.outer.1 e.outer.2 do withReducible (forallMetaTelescope type)
    unless ← withReducibleAndInstances (isDefEq (c.getArg! 0) Γ <&&> isDefEq (c.getArg! 1) (← mkLambdaFVars #[i] α) <&&>
      isDefEq (c.getArg! 2) (← mkLambdaFVars #[i] (t.getArg! 1))) do failure
    prove (mkApp2 c.appArg! i t.appArg!) (mkNatLit 0) fun _ =>
      let facts := e.facts.filter fun f => !(e.bad.push i).any fun x => x.occurs f.1
      withLCtx e.outer.1 e.outer.2 <| withReader (fun e => { e with facts }) do
        premises (ms.zip bis).toList (mkNatLit 0) (request (mkAppN r ms))

/-- A part is bounded by the whole. -/
partial def whole (t : Expr) : M (Expr × Expr) := do
  let s := if t.isAppOfArity ``leafCount 3 then t.appArg! else t
  let some (y, _) := field? (← getEnv) s | failure
  unless ← isAtom y do failure
  let u ← mkAppM ``leafCount #[y]
  if (← read).path.contains (bare u) then failure
  let h ← byTac (← mkAppM ``LE.le #[t, ← parts u])
    (← `(tactic| (simp only [leafCount, enc_un, BinaryTree.size_ofUnary]; omega)))
  via (← mkExpectedTypeHint h (← mkAppM ``LE.le #[t, u])) u

/-- A bound that holds when a small object is given. -/
partial def given (t : Expr) : M (Expr × Expr) := do
  let e ← read
  unless t.isApp && t.appFn!.isFVar && t.appArg!.isAppOf ``Sigma.mk do failure
  let some (h, p) := e.facts.find? fun (_, p) => p.isAppOf ``PBd && p.appArg! == t.appFn! | failure
  let Δ ← showCtx (p.getArg! 0)
  let hs ← bySearch (mkAppN (.const ``Small []) Δ.getAppArgs)
  withLCtx e.outer.1 e.outer.2 do request (← mkAppOptM ``PBd.of_ext (Δ.getAppArgs.map some ++ #[none, h, hs]))

/-- A number that is computed from small unknown objects; this is tried in the two outermost searches only. -/
partial def computed (t : Expr) : M (Expr × Expr) := do
  let e ← read
  let some (Γ, i) := e.sit | failure
  if e.depth > 1 || [``HAdd.hAdd, ``HMul.hMul, ``HPow.hPow, ``Max.max].any t.isAppOf then failure
  let ys ← atoms t
  if ys.isEmpty || ys.contains t || t.isAppOf ``Nat.size then failure
  if ← ys.anyM fun y => do
    isBad (← inferType y) <||> (do return e.path.contains (mkApp (.const ``leafCount []) (bare y))) then failure
  let y ← mkTuple ys
  let α ← inferType y
  let (P, f, known) ← withLocalDeclD `y α fun z => do
    let parts := (← members z ys.size).toArray
    let put (p : Expr) : Expr := p.replace fun s => (ys.idxOf? s).map (parts[·]!)
    let known ← e.facts.filterM fun (_, p) => pure (put p != p) <&&> notM (isBad (put p)) <&&> isTypeCorrect (put p)
    return (← mkLambdaFVars #[i, z] (mkAndN (known.toList.map (put ·.2))), ← mkLambdaFVars #[i, z] (put t), known)
  let A ← mkLambdaFVars #[i] α
  for (h, p) in e.facts do
    if let .forallE _ _ (.forallE _ _ (.forallE _ q c _) _) _ := p then
      if c.hasLooseBVar 0 || !c.isAppOfArity ``LE.le 4 then continue
      let c := (c.lowerLooseBVars 1 1).instantiate #[y, i]
      if ← withReducible (isDefEq (q.instantiate #[y, i]) (P.beta #[i, y]) <&&> isDefEq c.appFn!.appArg! t) then
        let last := known.back?.elim (.const ``True.intro []) (·.1)
        let all ← known.pop.foldrM (fun a b => mkAppM ``And.intro #[a.1, b]) last
        return (c.appArg!, ← mkExpectedTypeHint (mkApp3 h i y all) (← mkAppM ``LE.le #[t, c.appArg!]))
  let I ← mkLambdaFVars #[i] (← synthInstance (mkApp (.const ``Enc []) α))
  let Δ := mkApp4 (.const ``Ctx.ext []) Γ A I P
  let n ← family Δ fun p => return f.beta #[beneath Δ p, newest p]
  let hn ← byPoly (mkApp2 (.const ``PBd []) Δ n)
  let hs ← bySearch (mkApp4 (.const ``Small []) Γ A I P)
  withLCtx e.outer.1 e.outer.2 do request (← mkAppOptM ``PBd.of_ext_fun #[Γ, A, I, P, f, hn, hs])

/-- The goals that `size` leaves of `g`. -/
partial def search (g : MVarId) (defs : Array Ident) (depth := 0) : TacticM (List MVarId) := do
  let (_, g) ← g.intros
  let splits ← withReducible ((sizeExt.getState (← getEnv)).getMatch (.const ``Small []))
  for (n, _) in splits do
    let Γ := (← getConstVal n).type.getForallBody.getArg! 0
    if ((← instantiateMVars (← g.getType)).getAppArgs[0]?.any (·.getAppFn == Γ.getAppFn)) then
      if let some gs ← observing? (m := MetaM) (g.applyConst n) then return (← gs.mapM (search · defs depth)).flatten
  let mut g := g
  let opening (g : MVarId) (h : Expr) : TacticM MVarId := g.withContext do
    let (v, g) ← (← g.assert `h (← Core.betaReduce (← whnfD (← inferType h))) h).intro1
    let #[s] ← g.cases v | failure
    let #[s] ← s.mvarId.cases s.fields[1]!.fvarId! | failure
    return s.mvarId
  for h in ← g.withContext getLocalHyps do
    if (← g.withContext do whnfR (← instantiateMVars (← inferType h))).isAppOf ``Small then g ← opening g h
  let mut st : St := {}
  repeat
    let s ← Tactic.saveState
    let (r, st') ← (attempt g defs depth false |>.run st)
    if let some gs := r then return gs
    st := { st' with ask := none, known := {}, leaves := {}, poly := { st'.poly with failed := {} } }
    if let some h := st'.ask then g ← opening g h
    else
      s.restore
      if depth == 0 then if let (some gs, _) ← (attempt g defs depth true |>.run st) then return gs
      throwError "size: no bound found"
  failure

/-- One search. -/
partial def attempt (g : MVarId) (defs : Array Ident) (depth : Nat) (give : Bool) :
    StateRefT St TacticM (Option (List MVarId)) := g.withContext do
  let ty := (← whnfR (← instantiateMVars (← g.getType))).cleanupAnnotations
  let hyps := (← getLocalHyps).toList.map (·, 0)
  let e : Env := { outer := (← getLCtx, ← getLocalInstances), defs, depth, give }
  try
    if let some (a, b) := sides? ty then
      let known ← expand b
      let rhs := mkAndN (ty.appFn!.app b :: known.toList.map (·.type.appArg!))
      let (u, pf) ← (withFacts hyps (bound a)).run
        { e with rhs := rhs.replace fun s => if s == a then some b else none }
      let (_, g) ← g.assertHypotheses known
      return some (← Tactic.run (← g.assert `bd (← mkAppM ``LE.le #[a, u]) pf) (evalTactic (← `(tactic| (intro bd; first
        | exact bd | omega | (refine bd.trans ?_; clear bd; first | gcongr | (ring_nf; omega) | nlinarith | skip))))))
    let Γ := ty.getArg! 0
    let (m, h, gs, pf) ← withLocalDeclD `i (situations Γ) fun i => do
      let js ← below Γ i
      let go (k : M (Expr × Expr)) : StateRefT St TacticM _ := do
        let k := js.foldr (fun s k => do withFacts (← factsAt s.j) k) k
        let e := { e with sit := (Γ, i) }
        let sums ← (knownSums js (hyps.map (·.1))).run e
        let (b, pf) ← (withFacts (hyps ++ (sums ++ js.filterMap (·.fact)).map (·, 0)) k).run e
        let (h, gs) ← (polynomial Γ i (← instantiateMVars b)).run e
        return (← mkLambdaFVars #[i] b, h, gs, ← mkLambdaFVars #[i] pf)
      if ty.isAppOf ``PBd then go (bound (ty.appArg!.beta #[i]))
      else withLocalDeclD `a ((ty.getArg! 1).beta #[i]) fun a => do
        let t := mkLeafCount ((ty.getArg! 1).beta #[i]) ((ty.getArg! 2).beta #[i]) a
        let p ← mkArrow (ty.appArg!.beta #[i, a]) (← mkAppM ``LE.le #[t, t])
        go do
          let (b, pf) ← withReader (fun e => { e with bad := #[a] }) (under p fun _ => bound t)
          return (b, ← mkLambdaFVars #[a] pf)
    g.assign (← if ty.isAppOf ``PBd then mkAppOptM ``PBd.of_le #[Γ, ty.appArg!, m, h, pf]
      else mkAppOptM ``Small.of_le #[Γ, ty.getArg! 1, ty.getArg! 2, ty.appArg!, m, h, pf])
    return some gs
  catch ex => trace[size] "{ex.toMessageData}"; return none

end

/-- `size [f, h]` may unfold `f` and use `h`. It calls `poly`, which may call it once more. -/
syntax (name := sizeTac) "size" (" [" term,* "]")? : tactic

elab_rules : tactic | `(tactic| size $[[$ts,*]]?) => withMainContext do
  if size.calls.get (← getOptions) > 1 then failure
  let mut defs := #[]
  let mut extra := #[]
  for t in (ts.map (·.getElems)).getD #[] do
    let e ← Term.withoutErrToSorry (elabTerm (← if t.raw.isIdent then `(@$(⟨t⟩)) else pure t) none)
    if ← isProof e then extra := extra.push { userName := `h, type := ← inferType e, value := e }
      else defs := defs.push (mkIdent e.getAppFn.constName!)
  let (_, g) ← (← getMainGoal).assertHypotheses extra
  let some gs ← withinHeartbeats (size.budget.get (← getOptions)) (search g defs)
    | throwError "size: no bound found in time"
  replaceMainGoal gs

end QL.SizeTac
