/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import QL.Extract.Factor
import QL.Extract.Memo
import QL.Poly.Given.Held

/-! # What is run more than once is computed once

A proof that uses a fact `Poly Γ a` twice, or in the body of a loop, would give a program that computes `a` each time.
The uses are counted in the data; such a fact is computed at its place and read from `Γ.holding` from then on. -/

namespace QL

variable {Γ Δ : Ctx} {v : Γ.ι → BinaryTree}

theorem PolyT.held (h : PolyT Γ v) : PolyT (Γ.holding v) v := ⟨Computes.inp.tl, h.size⟩

theorem Ctx.Le.hold (h : PolyT Γ v) : Γ.Le (Γ.holding v) fun i => i := .on (Computes.inp.cons h.computes)

theorem PBd.holding (h : PBd Γ fun i => (Γ.inp i).size) (hv : PolyT Γ v) :
    PBd (Γ.holding v) fun i => ((Γ.holding v).inp i).size := h.add hv.size

theorem Ctx.Le.underSub {φ : Δ.ι → Γ.ι} {R : Γ.ι → Prop} (h : Δ.Le Γ φ) :
    (Δ.sub fun j => R (φ j)).Le (Γ.sub R) fun p => ⟨φ p.1, p.2⟩ := h.sub.toSub (·.2)

end QL

namespace QL.Named

open Lean Meta Terms PolyTac

/-! ## How often a program is run -/

/-- For each variable, how often its program is run; `2` stands for all larger numbers, and the variable without a name
for the loops. -/
abbrev Runs := List (FVarId × Nat)

/-- The runs of `r`, and `k` times those of `s`. -/
def Runs.add (r : Runs) (k : Nat) (s : Runs) : Runs :=
  if k == 0 then r else s.foldl (init := r) fun r (x, n) =>
    (x, min 2 (k * n + (r.lookup x).getD 0)) :: r.filter (·.1 != x)

/-- Whether a loop is run. -/
def Runs.loops (r : Runs) : Bool := (r.lookup default).isSome

/-- Whether a loop is run, or a given program that does more than read a value. -/
def Runs.costly (r : Runs) : M Bool := return r.loops || r.any ((← get).routines.contains ·.1)

/-- The name of the `let` for a fact that can be held. It is told by the trees `v` of which it speaks, whatever the
context is. -/
def factName (v : Expr) : MetaM Name := do
  let lctx ← getLCtx
  return .num `fact (hash (v.replace fun e =>
    if e.isAppOfArity ``Ctx.ι 1 then some (mkConst ``Unit)
    else if e.isFVar then some (mkConst (lctx.getFVar! e).userName.eraseMacroScopes) else none)).toNat

/-- The number of programs in data of the type `D`. -/
partial def programsIn (D : Expr) : Nat :=
  if D.isConstOf ``BinaryTree then 1 else if D.isForall then programsIn D.bindingBody!
  else (D.getAppArgs.map programsIn).sum

/-- Whether data of the type `D` are made of bounds and numbers alone. -/
def onlyBounds (D : Expr) : Bool :=
  (D.find? fun e => e.isFVar || e.isConst && !([``Pol, ``Nat, ``Prod].any e.isConstOf)).isNone

/-- The terms that have been counted, and the facts that are to be held. -/
structure Count where
  seen : Std.HashMap Expr Runs := {}
  facts : NameSet := {}

mutual

/-- The runs of the programs in the data `d`. A fact that is run more than once counts once: it is to be held. -/
partial def runs (d : Expr) : StateRefT Count M Runs := do
  if let some r := (← get).seen[d]? then return r
  let under (n : Name) (t b : Expr) : StateRefT Count M (Nat × Runs) := withLocalDeclD n t fun x => do
    let r ← runs (b.instantiate1 x)
    return ((r.lookup x.fvarId!).getD 0, r.filter (·.1 != x.fvarId!))
  let r ← match d with
    | .fvar x => pure [(x, 1)]
    | .mdata _ e => runs e
    | .proj _ _ s => if onlyBounds (← inferType d) then pure [] else runs s
    | .lam n t b _ => (·.2) <$> under n t b
    | .letE n t v b _ =>
      let (k, r) ← under n t b
      let value ← runs v
      let held := k > 1 && n.getPrefix == `fact && (← value.costly)
      if held then modify fun s => { s with facts := s.facts.insert n }
      pure (r.add (if held then 1 else k) value)
    | .app .. | .const .. =>
      let f := d.getAppFn
      let (ks, loops) ← if let .const c _ := f then profile c else pure (#[], false)
      let head ← if f.isConst then pure (if loops then [(default, 1)] else []) else runs f
      d.getAppArgs.zipIdx.foldlM (init := head) fun r (a, j) => do
        if ks[j]? == some 0 then pure r else return Runs.add r (ks.getD j 2) (← runs a)
    | _ => pure []
  modify fun s => { s with seen := s.seen.insert d r }
  return r

/-- How often the value of `c` runs each argument, and whether it has a loop of its own. -/
partial def profile (c : Name) : M (Array Nat × Bool) := do
  if let some p := (← get).profile.find? c then return p
  let p ← match ← getConstInfo c with
    | .ctorInfo k => pure (.replicate (k.numParams + k.numFields) 1, false)
    | .defnInfo v =>
      if c == ``BinaryTree.loop then pure (#[], true)
      else if c == ``BinaryTree.quote || !(ours c || isData c) then pure (#[], false)
      else lambdaTelescope v.value fun xs b => do
        let r ← if onlyBounds (← inferType b) then pure [] else (runs b).run' {}
        return (xs.map fun x => (r.lookup x.fvarId!).getD 0, Runs.loops r)
    | _ => pure (#[], false)
  modify fun s => { s with profile := s.profile.insert c p }
  return p

end

/-! ## A fact is held -/

/-- The name of a context that was put in for a variable: the terms below it do not rest on its definition. -/
def generic : Name := `generic

/-- The context of the statement `T` and the trees of which it speaks, if it says that they are computed, in a context
that can be replaced. -/
def holdable (T : Expr) : MetaM (Option (Expr × Expr)) := do
  let some T ← expose [``Poly, ``PolyT].contains T | return none
  let Γ := T.getArg! 0
  let .fvar x := Γ | return none
  if (← x.isLetVar) && (← x.getUserName) != generic then return none
  return some (Γ, ← if T.isAppOf ``PolyT then pure (T.getArg! 1) else
    family Γ fun i => pure (mkEnc ((T.getArg! 1).beta #[i]) ((T.getArg! 2).beta #[i]) ((T.getArg! 3).beta #[i])))

/-- The statement `A` with the variable `Γ` in the place of its value. -/
def named (Γ A : Expr) : MetaM Expr :=
  return (← Γ.fvarId!.getValue?).elim A fun value => A.replace fun e => if e == value then some Γ else none

/-- Whether a fact `T` can be held in a proof of `A`: this speaks of one program, in the same situations. -/
def fits (T A : Expr) : M Bool := do
  let some (Γ, _) ← holdable T | return false
  return (← dataType A).any (programsIn · == 1) && Γ.occurs (← named Γ A)

/-- From `o : Δ.Le Γ _` to the layers `C` over `Δ` and the same layers over `Γ`. -/
partial def along (c : Name) (Γ Δ o C : Expr) : M Expr := do
  if C == Δ then return o
  let layer ← showCtx C
  unless isLayer layer && Δ.occurs C do throwError "another situation"
  callRule c (if isSub layer then ``Ctx.Le.underSub else ``Ctx.Le.under) [← along c Γ Δ o (layer.getArg! 0)]
    (mkApp3 (mkConst ``Ctx.Le) C (C.replaceFVar Δ Γ) (← family C pure))

/-- The name of the facts that `hold` states; they are not held again. -/
def kept : Name := .num `kept 0

/-- The proof `b` of `A`, in which the object of the hypothesis `x` is computed first and then read. The other facts
pass to the context that holds it; a bound for the size of the input grows by that of the object, and is stated as a
fact. It is used to prove `c`. -/
def hold (c : Name) (x b A : Expr) : M Expr := do
  let T ← norm (← inferType x)
  let some (Γ, v) ← holdable T | throwError "not a fact that can be held"
  let A ← named Γ A
  let held ← callRule c ``PolyT.held [x]
  withLetDecl generic (mkConst ``Ctx) ((← inferType held).getArg! 0) fun Δ => do
  let le (Θ Θ' : Expr) := return mkApp3 (mkConst ``Ctx.Le) Θ Θ' (← family Θ pure)
  withLocalDeclD `down (← le Δ Γ) fun down => withLocalDeclD kept (T.replaceFVar Γ Δ) fun read => do
  let pass (Γ Δ o : Expr) (S : Name) (B p : Expr) : M Expr := do
    if S == ``PBd then
      return ← if ← isDefEq (← inferType p) B then mkExpectedTypeHint p B else callRule c ``PBd.holding [p, x] B
    let some C ← ctxOf? B | throwError "no situation"
    unless S == ``Ctx.Le do return ← callRule c (S ++ `le) [p, ← along c Γ Δ o C] B
    callRule c ``Ctx.Le.trans (← if Δ.occurs C then ([·, p]) <$> along c Γ Δ o C else pure [p, down]) B
  let mut (olds, news) := (#[Γ, x], #[Δ, read])
  let mut sizes := #[]
  for y in ← sortFVarIds (← (collectFVars {} b).addDependencies).fvarIds do
    let d ← y.getDecl
    let type ← norm d.type
    if olds.contains d.toExpr || neutral Γ type && !d.value?.any Γ.occurs then continue
    unless !d.isLet && (← isProp type) do throwError "an object that depends on the situation"
    let new := type.replaceFVars olds news
    let passed ← carry (pass Γ Δ down) type new d.toExpr
    let name ← if x.occurs passed then .fvar <$> mkFreshFVarId else pure passed
    if name != passed then sizes := sizes.push (name, new, passed)
    (olds, news) := (olds.push d.toExpr, news.push name)
  let up ← mkExpectedTypeHint (← callRule c ``Ctx.Le.hold [x]) (← le Γ Δ)
  let A' := A.replaceFVar Γ Δ
  let have_ (y value e : Expr) : MetaM Expr := do
    return .letE (← y.fvarId!.getUserName) (← inferType y) value (e.abstract #[y]) true
  withLocalDeclD kept A' fun h => do
    let e ← have_ h (b.replaceFVars olds news) (← carry (pass Δ Γ up) A' A h)
    let e := sizes.foldr (init := e) fun (y, type, value) e => .letE kept type value (e.abstract #[y]) true
    mkLetFVars #[Δ] (← have_ down (mkApp2 (mkConst ``Ctx.Le.holding) Γ v) (← have_ read held e))

/-- For the call of the rule `c` with the data `call`, in which `data` are those of the numbered hypotheses: the same
rule in the form that first computes the costly arguments that would be run more than once. -/
def byValue (c : Name) (call : Expr) (data : Array (Nat × Expr)) : M (Option Name) := do
  let call := call.getLambdaBody
  let .const n _ := call.getAppFn | return none
  unless isData n do return none
  let (ks, _) ← profile n
  let js ← data.filterMapM fun (j, d) => do
    unless (call.getAppArgs.zip ks).contains (d, 2) do return none
    return if ← (← (runs (← instantiateMVars d)).run' {}).costly then some j else none
  if js.isEmpty then return none
  let info ← getConstInfo c
  withLCtx {} {} <| withNewMCtxDepth <| forallTelescope info.type fun xs A => do
    let js ← js.filterM fun j => do fits (← inferType xs[j]!) A
    let name ← aux c (.mkSimple s!"xheld{(js.map (2 ^ ·)).sum}")
    if js.isEmpty || (← get).unheld.contains name then return none
    if (← getEnv).contains name then return name
    let plain := mkAppN (mkConst c (info.levelParams.map mkLevelParam)) xs
    let e ← js.foldrM (init := plain) fun j e => try hold c xs[j]! e A catch _ => pure e
    try
      if e == plain then failure
      addTheorem name info.levelParams info.type (← mkLambdaFVars xs e)
      return name
    catch _ =>
      modify fun s => { s with unheld := s.unheld.insert name }
      return none

end QL.Named
