/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import QL.Extract.Declare
import QL.Extract.Equations
import QL.Extract.Hold

/-! # Reading programs and constants off proofs

`extract T` declares, for the theorem `T` and every theorem with data that its proof uses, the definition `T.xdata` and
the theorem `T.xby`: the statement of `T` with the data put in. The kernel checks these theorems. A proof that cannot be
read is an error, and nothing is declared for it.

A fact `Poly Γ a` on a variable `Γ`, or such an argument of a rule, whose program has a loop or runs a given routine and
would be run more than once, is computed once and held (`QL/Extract/Hold`). After `keep` or `enter`, in a context that
is given by its definition, and where a statement has several programs, the proof itself says what is kept. -/

namespace QL.Named

open Lean Meta Terms

/-- An implication follows from its form with data, if the hypothesis holds with some data. -/
theorem implies_of_data.{u, v} {T B : Prop} {D : Type u} {D' : Type v} {P : D → Prop} {Q : D' → Prop} (f : D → D')
    (recall : T → ∃ d, P d) (forget : ∀ d, Q d → B) (F : ∀ d, P d → Q (f d)) : (T → B) ∧ ∀ d, P d → Q (f d) :=
  ⟨fun x => (recall x).elim fun d h => forget _ (F d h), F⟩

/-- An implication, written without a binder, so that the conclusion is the same term here and elsewhere. -/
abbrev Implies (T B : Prop) : Prop := T → B

/-- An implication with its data. -/
abbrev ImpliesBy.{u, v} (T B : Prop) {D : Type u} {D' : Type v} (P : D → Prop) (Q : D' → Prop) (f : D → D') : Prop :=
  (T → B) ∧ ∀ d, P d → Q (f d)

theorem ImpliesBy.forget.{u, v} (T B : Prop) {D : Type u} {D' : Type v} (P : D → Prop) (Q : D' → Prop) (f : D → D')
    (h : ImpliesBy T B P Q f) : Implies T B := h.1

/-- The data and the proof that stand for a hypothesis. -/
abbrev Map := PersistentHashMap FVarId (Expr × Expr)

/-- Data that are not determined yet. -/
def hole (D : Expr) : MetaM Expr := withLCtx {} {} (mkFreshExprMVar D)

/-- Makes the data of two branches equal by filling holes, if possible. The data of two different rules are compared by
evaluation only if `evaluate` is set. -/
partial def unify (evaluate : Bool) (a b : Expr) : MetaM Bool := do
  let a ← instantiateMVars a; let b ← instantiateMVars b
  if a == b then return true
  if a.isMVar then if b.occurs a || a.occurs b then return false else a.mvarId!.assign b; return true
  if b.isMVar then return ← unify evaluate b a
  if (a.hasExprMVar || b.hasExprMVar) && a.isApp && b.isApp then
    return (← unify evaluate a.appFn! b.appFn!) && (← unify evaluate a.appArg! b.appArg!)
  let rule (e : Expr) := e.getAppFn.constName?.filter isData
  if !evaluate && (rule a).isSome && (rule b).isSome && rule a != rule b then return false
  withNewMCtxDepth (isDefEq a b)

/-- `d`, which may not depend on the `xs`. -/
def ensureFree (d : Expr) (xs : Array Expr) : MetaM Expr := do
  let d ← instantiateMVars d
  if !reads xs d then return d
  let d ← zetaReduce d
  if !reads xs d then return d
  throwError "the data depend on {xs}:{indentExpr d}"

/-- The proof of the theorem that `e` applies. That of a subroutine is the proof of its rule, with the arguments not yet
put in. -/
def proofOf (e : Expr) : MetaM Expr := do
  let p ← unfoldHead e
  unless isCore e.getAppFn.constName! do return p
  return mkAppN (Share.unshare (← instantiateValueLevelParams (← getConstInfo p.getAppFn.constName!)
    p.getAppFn.constLevels! (allowOpaque := true))) p.getAppArgs

/-- If the last step of `v`, the proof of the conclusion `A` of `c` at `xs`, chooses the better of two bounds for what
is computed, the proof in which the rest is the rule `c.xinner`: the choice is then made at each call of `c`. -/
partial def peel (c : Name) (us : List Name) (xs : Array Expr) (A v : Expr) (ys : Array Expr := #[]) :
    MetaM (Option Expr) := do
  let v := v.consumeMData.headBeta
  if let .letE n T e b _ := v then return ← withLetDecl n T e fun y => peel c us xs A (b.instantiate1 y) (ys.push y)
  unless v.getAppFn.constName?.any (inlineAttr.hasTag (← getEnv)) do return none
  let some j ← v.getAppArgs.findIdxM? fun a => do isProof a <&&> withReducible (isDefEq (← inferType a) A)
    | return none
  let n ← aux c `xinner
  unless (← getEnv).contains n do
    addTheorem n us (← mkForallFVars xs A) (← mkLambdaFVars xs (← mkLetFVars ys (v.getArg! j)))
  mkLetFVars ys (mkAppN v.getAppFn (v.getAppArgs.set! j (mkAppN (mkConst n (us.map mkLevelParam)) xs)))

/-- `T` as a function type. -/
def toForall (T : Expr) : MetaM Expr := do
  let T ← norm T
  if T.isForall then return T else whnfD T

/-- The step of the induction `J.sound` for the proof `e` of `J xs` by the constructor `k`. -/
def soundStep (k : ConstructorVal) (xs : Array Expr) (e : Expr) : MetaM Expr := do
  let sound := mkConst (k.induct ++ `sound)
  let induction := (← unfoldHead (mkAppN sound (xs.push e))).headBeta.consumeMData
  unless induction.isAppOf (mkRecName k.induct) do throwError "not an induction{indentExpr induction}"
  let fields := e.getAppArgs[k.numParams:].toArray
  let mut (T, hyps) := (← instantiateForall k.type e.getAppArgs[:k.numParams], #[])
  for f in fields do
    if T.bindingDomain!.isAppOf k.induct then hyps := hyps.push (mkAppN sound (T.bindingDomain!.getAppArgs.push f))
    T := T.bindingBody!.instantiate1 f
  return (induction.getArg! (k.numParams + 1 + k.cidx)).beta (fields ++ hyps)

/-- The recursor at another universe of the motive. -/
def recAt (c : Name) (us : List Level) (u : Level) : MetaM Expr := do
  let info ← getConstInfoRec c
  let large := info.levelParams.length > (← getConstInfoInduct info.getMajorInduct).levelParams.length
  return mkConst c (if large then u :: us.tail else us)

/-- Stands for a theorem with the conclusion `A` that could not be read, so that the rest of the proof is still looked
at. The result is never declared. -/
def unreadable (A : Expr) : M (Expr × Expr) := do
  modify fun s => { s with gaps := s.gaps + 1 }
  return (← defaultOf (← dataType A).get!, mkConst ``True.intro)

/-- The statement `B`, the predicate `byPred B` and the passage from it to `B`; implications have no binder. -/
partial def forms (B : Expr) : M (Expr × Expr × Expr) := do
  let D' := (← dataType B).get!
  if let .forallE _ T C _ := ← norm B then
    if !C.hasLooseBVars && (← isProp T) && (← role T) == .data then
      let (C', Q, _) ← forms C
      let (D, E) := ((← dataType T).get!, (← dataType C).get!)
      let us := [← dataLevel D, ← dataLevel E]
      let at_ (c : Name) (P : Expr) := mkAppN (mkConst c us) #[T, C', D, E, P, Q]
      let P ← byPred T
      return (mkApp2 (mkConst ``Implies) T C', at_ ``ImpliesBy P, at_ ``ImpliesBy.forget P)
  let Q ← byPred B
  withLocalDeclD `d D' fun d => withLocalDeclD `h (Q.beta #[d]) fun h => do
    return (B, Q, (← mkLambdaFVars #[d, h] (← forget B d h)).eta)

/-- `implies_of_data` for the implication from `x : T` to `B` with the data `f`, up to its last argument. So the proof of
the implication is not written out again beside its translation. -/
def implication (T B x f : Expr) : M (Option Expr) := do
  unless (← isProp T) && (← isProp B) && !x.occurs B do return none
  let (D, D') := ((← dataType T).get!, (← dataType B).get!)
  let some back ← (try some <$> recall T x catch _ => pure none) | return none
  let (B, Q, drop) ← forms B
  return mkAppN (mkConst ``implies_of_data [← dataLevel D, ← dataLevel D'])
    #[T, B, D, D', ← byPred T, Q, f, (← mkLambdaFVars #[x] back).eta, drop]

/-- For a constant that is translated once for all its uses: the role of each argument, and whether it is a proof. A
theorem on `Ctx.After J` or `DEx J` for a variable `J` is none: the data of `J` are known only at the place of use. -/
def roles? (info : ConstantInfo) : M (Option (Array (Role × Bool))) := do
  if let some r := (← get).roles.find? info.name then return r
  let r ← forallTelescope info.type fun xs b => do
    let generic := info.type.find? fun e => [``Ctx.After, ``DEx].any (e.isAppOfArity · 2) && e.appArg!.isBVar
    if (← dataType b).isNone || generic.isSome then return none
    return some (← xs.mapM fun x => do let t ← inferType x; return (← role t, ← isProp t))
  modify fun s => { s with roles := s.roles.insert info.name r }
  return r

/-- The translation `x` of the call `e` of a rule; a call that a proof repeats is translated once. -/
def once (e : Expr) (x : M (Expr × Expr)) : M (Expr × Expr) := do
  if let some r := (← get).calls[e]? then return r
  let (d, p) ← x
  let r := (← instantiateMVars d, ← instantiateMVars p)
  unless r.1.hasExprMVar || r.2.hasExprMVar do modify fun s => { s with calls := s.calls.insert e r }
  return r

mutual

/-- The data of the term `e` of type `A`, and a proof of `byType A d e`. -/
partial def tr (m : Map) (e A : Expr) : M (Expr × Expr) := do
  checkSystem "extract"
  match e with
  | .mdata _ e => tr m e A
  | .lam .. =>
    let .forallE n T b bi ← toForall A | throwError "function expected{indentExpr A}"
    withLocalDecl n bi T fun x => do
      let e' := e.bindingBody!.instantiate1 x
      let b := b.instantiate1 x
      match ← role T with
      | .dropped => let (d, p) ← tr m e' b; return (← ensureFree d #[x], ← mkLambdaFVars #[x] p)
      | .kept => let (d, p) ← tr m e' b; return (← mkLambdaFVars #[x] d, ← mkLambdaFVars #[x] p)
      | .data =>
        withData m x T fun m dx hx close => do
          let (d, p) ← tr m e' b
          let d ← mkLambdaFVars #[dx] (← ensureFree (← close d) #[x, hx])
          let p ← mkLambdaFVars (if ← isProp T then #[dx, hx] else #[x, dx, hx]) (← close p)
          if let some both ← implication T b x d then return (d, mkApp both p)
          let t ← byType A d
          let t ← if t.isAppOf ``And then pure t else whnfD t
          return (d, mkApp4 (mkConst ``And.intro) (t.getArg! 0) (t.getArg! 1) e p)
  | .letE n T v b _ => fact m n v T A b.instantiate1
  | _ =>
    let args := e.getAppArgs
    match e.getAppFn with
    | .mdata _ f => tr m (mkAppN f args) A
    | .lam _ T b _ => fact m generic args[0]! T A fun x => mkAppN (b.instantiate1 x) args[1:]
    | .letE n T v b _ => fact m n v T A fun x => mkAppN (b.instantiate1 x) args
    | f@(.fvar x) =>
      let some (d, p) := m.find? x | throwError "no data for{indentExpr e}"
      apply m d p (← inferType f) args
    | f@(.proj S i s) =>
      let s' ← whnfCore s
      if let some v ← (do
          let .const c _ := s'.getAppFn | return none
          let some (.ctorInfo k) := (← getEnv).find? c | return none
          return s'.getAppArgs[k.numParams + i]?) then return ← tr m (mkAppN v args) A
      let T ← inferType s
      if (← dataType T).isNone then return ← tr m (mkAppN (.proj S i (← unfoldHead s)) args) A
      let (d, p) ← tr m s T
      let fs ← (← fieldTypes S s).mapM fun (_, t) => return (← dataType t).isSome
      let n := fs.count true; let j := (fs.extract 0 i).count true
      let p := if S == ``And then .proj S i p else andPart p (j + 1) (n + 1)
      apply m (part d j n) p (← inferType f) args
    | .const c us => const m e A c us args
    | _ => throwError "cannot translate{indentExpr e}"

/-- A variable `x` with data: `close` removes it from a term if it is a proof. -/
partial def withData {α : Type} [Inhabited α] (m : Map) (x T : Expr) (k : Map → Expr → Expr → (Expr → M Expr) → M α) :
    M α := do
  withLocalDeclD `d (← dataType T).get! fun d => do
  withLocalDeclD `h (← byType T d x) fun h => do
    let prop ← isProp T
    k (m.insert x.fvarId! (d, h)) d h fun p => do
      let p ← instantiateMVars p
      if prop && x.occurs p then return p.replaceFVar x (← forget T d h) else return p

/-- `let n : T := v` before the proof `b n`; the fact is held if it was found to be run more than once. -/
partial def fact (m : Map) (n : Name) (v T A : Expr) (b : Expr → Expr) : M (Expr × Expr) := do
  unless ← pure (n != kept) <&&> fits T A do return ← bind m n v T A fun m x => tr m (b x) A
  let c := (← get).reading
  let n ← factName (← holdable T).get!.2
  let held := ((← get).held.find? c).any (·.contains n)
  bind m (if held then `d else n) v T A fun m x => do
    let shared ← if held && !v.isFVar then observing? (hold c x (b x) A) else pure none
    tr m (shared.getD (b x)) A

/-- `let n : T := v`. The proof does not see the value of the data, so that the kernel does not evaluate them; where `A`
takes its data apart, it is stated again under the binder for the same reason. -/
partial def bind (m : Map) (n : Name) (v T A : Expr) (k : Map → Expr → M (Expr × Expr)) : M (Expr × Expr) := do
  if T.isConstOf ``Ctx && !v.isFVar then
    return ← withLetDecl n T v fun x => do
      let (d, p) ← k m x
      return ((← instantiateMVars d).replaceFVar x v, ← mkLetFVars #[x] p)
  unless ← isProp T do return ← k m v
  let some D ← dataType T | withLocalDeclD `h T fun x => do
    let (d, p) ← k m x
    return ((← instantiateMVars d).replaceFVar x v, mkApp (← mkLambdaFVars #[x] p) v)
  if v.isFVar || (← norm T).isForall then return ← k m v
  let (dv, pv) ← tr m v T
  withLocalDeclD `h T fun x => withLocalDeclD `d D fun dx => do withLocalDeclD `h (← byType T dx) fun hx => do
    let (d, p) ← k (m.insert x.fvarId! (dx, hx)) x
    let p ← instantiateMVars p
    let p ← if x.occurs p then p.replaceFVar x <$> forget T dx hx else pure p
    let d := (← instantiateMVars d).replaceFVar x v
    unless dx.occurs d do return (d, mkApp2 (← mkLambdaFVars #[dx, hx] p) dv pv)
    let bound (v : Expr) := Expr.letE n D v (d.abstract #[dx]) false
    let form ← norm A
    let apart := form.isForall || form.isLet || [``And, ``Exists, ``DEx].any form.isAppOf
    let p ← if apart then mkExpectedTypeHint p (← byType A (bound dx)) else pure p
    return (bound dv, mkApp2 (← mkLambdaFVars #[dx, hx] p) dv pv)

/-- The proofs with data among the arguments `a` of a function of type `T` are translated once; `k` gets variables in
their place, and where it reads such a variable as a proof, this comes from the translation. -/
partial def fields (m : Map) (T : Expr) (a done : Array Expr) (k : Map → Array Expr → M (Expr × Expr)) :
    M (Expr × Expr) := do
  let some v := a[done.size]? | k m done
  let .forallE _ t b _ := T | throwError "function expected"
  if v.isFVar || (← norm t).isForall || !(← isProp t) || (← dataType t).isNone then
    return ← fields m (b.instantiate1 v) a (done.push v) k
  let (dv, pv) ← tr m v t
  withLocalDeclD `h t fun x => do
    let (d, p) ← fields (m.insert x.fvarId! (dv, pv)) (b.instantiate1 x) a (done.push x) k
    return ((← instantiateMVars d).replaceFVar x v, (← instantiateMVars p).replaceFVar x (← forget t dv pv))

/-- `tr` for a function with the data `d` and the proof `p`, applied to `args`. -/
partial def apply (m : Map) (d p T : Expr) (args : Array Expr) : M (Expr × Expr) := do
  let mut (d, p, T) := (d, p, T)
  for a in args do
    let .forallE _ t b _ ← toForall T | throwError "function expected{indentExpr T}"
    match ← role t with
    | .dropped => p := mkApp p a
    | .kept => d := (mkApp d a).headBeta; p := mkApp p a
    | .data =>
      let (da, pa) ← tr m a t
      let da ← remembered da (← dataType t).get!
      d := (mkApp d da).headBeta
      p := if ← isProp t then mkApp2 (.proj ``And 1 p) da pa else mkApp3 (.proj ``And 1 p) a da pa
    T := b.instantiate1 a
  return (d, p)

/-- `tr` for an application of the constant `c`. -/
partial def const (m : Map) (e A : Expr) (c : Name) (us : List Level) (a : Array Expr) : M (Expr × Expr) := do
  let upTo (n : Nat) (k : M (Expr × Expr)) : M (Expr × Expr) := do
    if a.size < n then return ← tr m (← etaExpand e) A
    let (d, p) ← k
    if a.size == n then return (d, p) else apply m d p (← inferType (mkAppN e.getAppFn a[:n])) a[n:]
  let cast (X Y h x : Expr) (back : Bool) : M (Expr × Expr) := do
    let (d, p) ← tr m x (if back then Y else X)
    return (d, mkApp4 (mkConst (if back then ``Eq.mpr else ``Eq.mp) [0]) (← byType X d) (← byType Y d) (← trEq h d) p)
  if c == ``Eq.mpr then return ← upTo 4 (cast a[0]! a[1]! a[2]! a[3]! true)
  if c == ``Eq.mp || c == ``cast then return ← upTo 4 (cast a[0]! a[1]! a[2]! a[3]! false)
  if c == ``Poly.const && a.size == 4 && a[1]!.isProp then
    return ← tr m (← mkAppOptM ``Poly.const_prop #[a[0]!, a[3]!, none]) A
  if c == ``letFun then return ← tr m (mkAppN (mkApp a[3]! a[2]!) a[4:]) A
  if c == ``Exists.intro then
    let (d, p) ← tr m a[3]! (mkApp a[1]! a[2]!)
    return (d, mkApp4 e.getAppFn a[0]! (← lift a[1]! d) a[2]! p)
  if c == ``DEx.intro then
    let t := mkApp a[1]! a[2]!
    let some D ← dataType t | return (a[2]!, a[3]!)
    let (d, p) ← tr m a[3]! t
    return ((← tuple [(a[2]!, a[0]!), (d, D)]).1, p)
  if let .str J "sound" := c then if soundAttr.hasTag (← getEnv) J then
    let n := (← getConstInfo J).type.getNumHeadForalls
    return ← upTo (n + 1) do
      let (d, p) ← tr m a[n]! (mkAppN (mkConst J) a[:n])
      return (d, .proj ``And 1 p)
  match ← getConstInfo c with
  | .ctorInfo k =>
    if soundAttr.hasTag (← getEnv) k.induct && a.size == k.numParams + k.numFields then
      let xs := (← norm (← inferType e)).getAppArgs
      if let some A' ← soundTo k.induct xs e then
        return ← fields m (← inferType e.getAppFn) a #[] fun m a => do
          let e := mkAppN e.getAppFn a
          let (d, p) ← tr m (← soundStep k xs e) A'
          return (d, mkApp4 (mkConst ``And.intro) A (← byType A' d) e p)
    let mut T ← instantiateForall (← inferType e.getAppFn) a[:k.numParams]
    if a.size < k.numParams + k.numFields then return ← tr m (← etaExpand e) A
    let mut ds := #[]
    let mut ps := #[]
    let mut plain := mkAppN e.getAppFn a[:k.numParams]
    for v in a[k.numParams:] do
      let .forallE _ t b _ := T | throwError "function expected"
      if let some D ← dataType t then
        let (d, p) ← tr m v t
        ds := ds.push (d, D); ps := ps.push (p, ← byType t d v)
        plain := mkApp plain (← if (← norm t).isForall || !(← isProp t) then pure v else forget t d p)
      else
        plain := mkApp plain v
        if k.induct == ``And then ps := ps.push (v, t)
      T := b.instantiate1 v
    let first ← if k.induct == ``And then pure [] else
      if ← isProp T then pure [(plain, T)] else pure [(mkConst ``True.intro, mkConst ``True)]
    return ((← tuple ds.toList).1, (andIntro (first ++ ps.toList)).1)
  | .recInfo r => upTo (r.getMajorIdx + 1) (recursor m r us a[:r.getMajorIdx + 1])
  | info =>
    let some roles ← roles? info | tr m (← unfoldHead e) A
    upTo roles.size <| once (mkAppN e.getAppFn a[:roles.size]) do
      let used ← translate c
      let mut T ← inferType e.getAppFn
      let mut bs := #[]
      let mut data := #[]
      for (r, prop) in roles, v in a, j in [:roles.size] do
        let .forallE _ t b _ := T | throwError "function expected"
        unless r == .data && prop do bs := bs.push v
        if r == .data then
          let t := t.instantiateRevRange 0 j a
          let (d, p) ← tr m v t
          bs := (bs.push (← remembered d (← dataType t).get!)).push p
          data := data.push (j, bs[bs.size - 2]!)
        T := b
      let some used := used | unreadable (T.instantiateRevRange 0 roles.size a)
      let held ← byValue c ((used.instantiateLevelParams info.levelParams us).beta bs) data
      let (c, used) := (← held.bindM fun held => return (← translate held).map (held, ·)).getD (c, used)
      if let some j := (← getEnv).find? (← aux c `xsame) then
        return (follow bs j.value!.rawNatLit?.get!, mkAppN (mkConst (← aux c `xby) us) bs)
      let mut d := (used.instantiateLevelParams info.levelParams us).beta bs
      while d.isLambda do d := d.bindingBody!
      return (mkAppN d.getAppFn (← d.getAppArgs.mapM fun a => readField a), mkAppN (mkConst (← aux c `xby) us) bs)

/-- `tr` for a case distinction or an induction. A major premise with data is taken apart; else the branches are
translated, and their data may depend on the case of a term, but not of a proof. -/
partial def recursor (m : Map) (r : RecursorVal) (us : List Level) (a : Array Expr) : M (Expr × Expr) := do
  let major := a.back!
  let params := a.extract 0 r.numParams
  let motive := a[r.numParams]!
  let minors := a.extract (r.numParams + 1) (r.numParams + 1 + r.numMinors)
  let tail := a.extract (r.numParams + 1 + r.numMinors) a.size
  let A := motive.beta tail
  if r.numMotives != 1 then throwError "mutual recursion"
  let some D ← dataType A | throwError "the motive carries no data{indentExpr motive}"
  let S := r.getMajorInduct
  if S == ``Eq && (← isProp A) && a[1]! == motive.beta #[a[1]!, ← mkEqRefl a[1]!] then
    return ← tr m (mkApp4 (mkConst ``Eq.mp [0]) a[1]! a[4]! a[5]! a[3]!) A
  let T ← inferType major
  if (← dataType T).isSome || S == ``DEx then
    return ← bind m `d major T A fun m x => do
      if S == ``Exists then
        let (dx, px) ← tr m x T
        withLocalDeclD `w a[0]! fun w => withLocalDeclD `h (mkApp a[1]! w).headBeta fun h => do
        withLocalDeclD `h (← byType (mkApp a[1]! w) dx) fun h' => do
          let (d, p) ← tr (m.insert h.fvarId! (dx, h')) (minors[0]!.beta #[w, h]) A
          let back ← forget (mkApp a[1]! w) dx h'
          let d ← ensureFree d #[w, h]
          let p := (← instantiateMVars p).replaceFVar h back
          return (d, mkApp5 (mkConst ``Exists.elim us) a[0]! (← lift a[1]! dx) (← byType A d) px
            (← mkLambdaFVars #[w, h'] p))
      else if S == ``DEx then
        let (dx, px) ← tr m x T
        let t := (mkApp a[1]! (fst dx)).headBeta
        if (← dataType T).get! == a[0]! then return ← tr m (minors[0]!.beta #[dx, px]) A
        withLocalDeclD `h t fun h => do
          let (d, p) ← tr (m.insert h.fvarId! (snd dx, px)) (minors[0]!.beta #[fst dx, h]) A
          return (d, (← instantiateMVars p).replaceFVar h (← forget t (snd dx) px))
      else tr m (minors[0]!.beta ((← fieldTypes S x).map (·.1))) A
  let recT ← instantiateForall (← inferType (mkConst r.name us)) params
  let .forallE _ mT recT _ := recT | throwError "function expected"
  let run (dOf : Array Expr → Expr) : M (Expr × Array (Expr × Expr × Expr)) :=
    withLocalDeclD `C mT fun C => do
      let motive' ← forallTelescope mT fun xs _ => do mkLambdaFVars xs (← byType (motive.beta xs) (dOf xs))
      let mut t := recT.instantiate1 C
      let mut out := #[]
      for minor in minors do
        let .forallE _ mt b _ := t | throwError "function expected"
        t := b
        out := out.push (← branch m C motive D dOf mt minor #[] #[] #[] #[])
      return (motive', out)
  let d ← hole D
  let (motive', out) ← run fun _ => d
  let proof ← isProp T
  if ← out.allM fun (b, _, _) => do if b.isConstOf `none then pure false else unify proof d b then
    return (← instantiateMVars d,
      ← instantiateMVars (mkAppN (← recAt r.name us 0) (params.push motive' ++ out.map (·.2.2) ++ tail)))
  if proof then throwError "the data depend on the case of{indentExpr major}"
  let ds ← out.mapM (instantiateMVars ·.2.1)
  let constant ← forallTelescope mT fun xs _ => mkLambdaFVars xs D
  let f := mkAppN (← recAt r.name us (← dataLevel D).succ) (params.push constant ++ ds)
  let (motive', out) ← run (mkAppN f)
  return (mkAppN f tail, mkAppN (← recAt r.name us 0) (params.push motive' ++ out.map (·.2.2) ++ tail))

/-- A branch: its data if they depend on no variable of the branch (a hole if they are those of the induction
hypothesis), its data as a function of these variables, its proof. -/
partial def branch (m : Map) (C motive D : Expr) (dOf : Array Expr → Expr) (t minor : Expr) (xs ds ps vs : Array Expr) :
    M (Expr × Expr × Expr) := do
  match t with
  | .forallE n T b bi =>
    if T.getAppFn == C then
      let T' := motive.beta T.getAppArgs
      withLocalDecl n bi T' fun x => withLocalDeclD `d D fun dx => do
      withLocalDeclD n (← byType T' dx) fun hx =>
        branch (m.insert x.fvarId! (dx, hx)) C motive D dOf (b.instantiate1 x) (minor.beta #[x])
          (xs.push x) (ds.push dx) (ps.push hx) (vs.push (dOf T.getAppArgs))
    else
      if C.occurs T then throwError "recursion under a binder"
      withLocalDecl n bi T fun x =>
        branch m C motive D dOf (b.instantiate1 x) (minor.beta #[x]) (xs.push x) (ds.push x) (ps.push x) (vs.push x)
  | _ =>
    let (d, p) ← tr m minor (motive.beta t.getAppArgs)
    let d ← instantiateMVars d
    let mut p ← instantiateMVars p
    for x in xs, dx in ds, hx in ps do
      if x != hx && x.occurs p then p := p.replaceFVar x (← forget (← inferType x) dx hx)
    p := p.replaceFVars ds vs
    for hx in ps.reverse do
      p := .lam (← hx.fvarId!.getUserName) ((← inferType hx).replaceFVars ds vs) (p.abstract #[hx]) .default
    let plain ← if !reads ds d then pure d else do
      let d ← zetaReduce d
      if ds.contains d && !xs.contains d then hole D else pure (if !reads ds d then d else mkConst `none)
    return (plain, ← mkLambdaFVars ds d, p)

/-- Reads the proof of the rule. A heavy rule becomes a subroutine. Facts that are run more than once are found at the
first reading and held at the second. -/
partial def readRule (m : Map) (r : Rule) : M Unit := do
  let ⟨c, _, xs, _, A, self, _⟩ := r
  let gaps := (← get).gaps
  let rule ← if isCore c then headName <$> unfoldHead self else pure c
  let read (e : Expr) : M (Expr × Expr) := do
    let outer ← get
    modify ({ · with reading := rule, calls := {} })
    try tr m e A finally modify ({ · with reading := outer.reading, calls := outer.calls })
  let finish (w : Option Nat) : Expr × Expr → M Unit := fun (d, p) => do
    if (← get).gaps == gaps then declare r d p w else modify fun s => { s with unread := s.unread.insert c }
  for x in xs do
    let some (d, _) := m.find? x.fvarId! | continue
    unless onlyBounds (← inferType d) || (← holdable (← inferType x)).isSome do
      modify fun s => { s with routines := s.routines.insert d.fvarId! }
  let e ← proofOf self
  let (d, p) ← read e
  let d ← instantiateMVars d
  let known := ((← get).held.find? rule).getD {}
  let (_, ⟨_, facts⟩) ← (runs d).run {}
  let w ← weigh d
  let large := w > heavy && !isCore c && !isHeld c
  if let some peeled ← (if large then peel c r.levels xs A e else pure none) then return ← finish none (← read peeled)
  modify fun s => { s with held := s.held.insert rule (known ∪ facts) }
  if let some call ← (if large then factor c xs A w else pure none) then return ← finish none (← read call)
  let same := facts.all known.contains
  if same && known.isEmpty then return ← finish w (d, p)
  try finish w (← if same then pure (d, p) else read e)
  catch _ =>
    modify fun s => { s with held := s.held.erase rule }
    finish none (← read e)

/-- Declares `c.xdata` and `c.xby`, or nothing if the proof of `c` cannot be read. -/
partial def translate (c : Name) : M (Option Expr) := do
  if let some u := (← get).used.find? c then return u
  if (← get).unread.contains c then return none
  let info ← getConstInfo c
  let us := info.levelParams
  unless (← getEnv).contains (← aux c `xby) do
    withLCtx {} {} <| withNewMCtxDepth <| forallTelescope info.type fun xs A => do
      let self := mkAppN (mkConst c (us.map mkLevelParam)) xs
      let rec go (i : Nat) (m : Map) (bs : Array Expr) (close : Expr → M Expr) : M Unit := do
        if h : i < xs.size then
          let T ← inferType xs[i]
          if (← role T) == .data then
            withData m xs[i] T fun m d h cl => do
              go (i + 1) m ((if ← isProp T then bs else bs.push xs[i]) ++ #[d, h]) fun p => close p >>= cl
          else go (i + 1) m (bs.push xs[i]) close
        else
          try
            readRule m ⟨c, us, xs, bs, A, self, close⟩
          catch ex =>
            modify fun s => { s with failed := s.failed.insert c ex.toMessageData, unread := s.unread.insert c }
      go 0 {} #[] instantiateMVars
    if (← get).unread.contains c then return none
  let u ← forallTelescope (← getConstInfo (← aux c `xby)).type fun xs b => do
    if let some j := (← getEnv).find? (← aux c `xsame) then return j.value!
    let n ← aux c `xdata
    let k := (← getConstInfo n).type.getNumHeadForalls -
      (← forallTelescope info.type fun _ A => return (← dataType A).get!.getNumHeadForalls)
    let some t := (b :: (← xs.toList.mapM (inferType ·))).findSome? (·.find? (·.isAppOfArity n k))
      | throwError "no data in {c}.xby"
    mkLambdaFVars xs t
  modify fun s => { s with used := s.used.insert c u }
  return u

end

open Elab Command

/-- Runs `x` without limits on time and depth. -/
def unlimited (x : TermElabM Unit) : CommandElabM Unit :=
  withScope (fun s => { s with opts := (maxHeartbeats.set s.opts 0).setBool `Elab.async false }) <|
    liftTermElabM <| withOptions (maxRecDepth.set · 100000) x

instance : Inhabited Info := ⟨{}⟩

/-- What the translation has found in this file. -/
initialize found : EnvExtension Info ← registerEnvExtension (pure {})

/-- Declares `T.xdata` and `T.xby` for the given theorems and those that they use; reports what could not be read. -/
def readOff (ts : Array Ident) (seed : M Unit := pure ()) : CommandElabM Unit := unlimited do
  let ns ← ts.mapM fun t => realizeGlobalConstNoOverloadWithInfo t
  let (_, s) ← withTransparency .default <| (do seed; ns.forM fun n => discard (translate n) : M Unit).run
    (found.getState (← getEnv))
  for (n, e) in s.failed do logError m!"{n}: {e}"
  modifyEnv (found.setState · { s with failed := {} })

@[inherit_doc readOff] elab "extract " ts:ident* : command => readOff ts

end QL.Named
