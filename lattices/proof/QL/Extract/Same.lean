/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import QL.Extract.Command
import QL.Quantum.Texts.Jobs.Closing

/-! # Programs that do not depend on a parameter

`same T` proves that the programs among the data `T.xdata` are the same for all values of the numbers on which the data
depend: the theorem `T.xdata.same1…1`. It follows the definitions of the data; the kernel checks the proofs. -/

namespace QL.Named

open Lean Meta

/-- `a` and `b` are related by `r`. -/
structure Same {α : Type} (r : α → α → Prop) (a b : α) : Prop where
  out : r a b

namespace Same

variable {α β : Type} {r : α → α → Prop} {s : β → β → Prop}

/-- Nothing is asked of numbers and bounds. -/
def any (α : Type) : α → α → Prop := fun _ _ => True
/-- Both components are related. -/
def both (r : α → α → Prop) (s : β → β → Prop) : α × β → α × β → Prop := fun a b => Same r a.1 b.1 ∧ Same s a.2 b.2
/-- Related arguments give related values. -/
def arrow (r : α → α → Prop) (s : β → β → Prop) : (α → β) → (α → β) → Prop :=
  fun f g => ∀ x y, Same r x y → Same s (f x) (g y)
/-- Of the source of a program of the trusted machine only the code counts, not the level and the number of rounds. -/
def code : Machine.Source → Machine.Source → Prop := fun a b => a.code = b.code

theorem top (a b : α) : Same (any α) a b := ⟨trivial⟩
theorem eq (a : α) : Same Eq a a := ⟨rfl⟩
theorem refl_both (h : ∀ a, Same r a a) (h' : ∀ b, Same s b b) (p) : Same (both r s) p p := ⟨h _, h' _⟩
theorem refl_arrow (h' : ∀ b, Same s b b) (f : α → β) : Same (arrow Eq s) f f := ⟨fun _ _ e => e.out ▸ h' _⟩
theorem pair {a a' b b'} (h : Same r a a') (h' : Same s b b') : Same (both r s) (a, b) (a', b') := ⟨h, h'⟩
theorem refl_code (a) : Same code a a := ⟨rfl⟩
theorem source {c c' a a' l l'} (h : Same Eq c c') : Same code ⟨c, a, l⟩ ⟨c', a', l'⟩ := ⟨h.out⟩
theorem fst {p p'} (h : Same (both r s) p p') : Same r p.1 p'.1 := h.out.1
theorem snd {p p'} (h : Same (both r s) p p') : Same s p.2 p'.2 := h.out.2
theorem lam {f g : α → β} (h : ∀ x y, Same r x y → Same s (f x) (g y)) : Same (arrow r s) f g := ⟨h⟩
theorem lam_eq {f g : α → β} (h : ∀ x, Same s (f x) (g x)) : Same (arrow Eq s) f g := ⟨fun _ _ e => e.out ▸ h _⟩
theorem app {f g : α → β} {a b} (h : Same (arrow r s) f g) (h' : Same r a b) : Same s (f a) (g b) := h.out _ _ h'
theorem keep {a b} (h : Same r a b) : Same r (keep a) (keep b) := h
theorem memo {n n' k k'} {v v' : Unit → α} (h : Same r (v ()) (v' ())) : Same r (memo n k v) (memo n' k' v') := h
theorem remember {q} {f g : α → β} (h : Same q f g) : Same (both q (any Unit)) (remember f) (remember g) :=
  pair h (top ..)

end Same

/-- Whether the data of type `T` contain a program. -/
partial def hasCode (T : Expr) : Bool :=
  match T with
  | .forallE _ _ b _ => hasCode b
  | _ => T.isConstOf ``BinaryTree || T.isConstOf ``Machine.Source || T.isAppOfArity ``Prod 2 &&
    (hasCode (T.getArg! 0) || hasCode (T.getArg! 1))

/-- The relation between data of type `T`: equal programs. The programs that a function of a natural number
returns are to be the same for all numbers. -/
partial def relOf (T : Expr) : Expr :=
  if !hasCode T then mkApp (mkConst ``Same.any) T else
  match T with
  | .forallE _ a b _ => mkApp4 (mkConst ``Same.arrow) a b (domOf a) (relOf b)
  | _ => if T.isConstOf ``BinaryTree then mkApp (mkConst ``Eq [1]) T else
    if T.isConstOf ``Machine.Source then mkConst ``Same.code else
    mkApp4 (mkConst ``Same.both) (T.getArg! 0) (T.getArg! 1) (relOf (T.getArg! 0)) (relOf (T.getArg! 1))
where domOf (a : Expr) : Expr := if keptType a && !a.isConstOf ``Nat || a.isConstOf ``Unit then
  mkApp (mkConst ``Eq [1]) a else relOf a

/-- A proof that the relation is reflexive, if no function of data occurs. -/
partial def reflOf (T : Expr) : Option Expr :=
  if !hasCode T then some (.lam `a T (mkApp3 (mkConst ``Same.top) T (.bvar 0) (.bvar 0)) .default) else
  match T with
  | .forallE _ a b _ => if (relOf.domOf a).isAppOf ``Eq then
      (reflOf b).map (mkApp4 (mkConst ``Same.refl_arrow) a b (relOf b)) else none
  | _ => if T.isConstOf ``BinaryTree then some (mkApp (mkConst ``Same.eq) T) else
    if T.isConstOf ``Machine.Source then some (mkConst ``Same.refl_code) else do
    let a := T.getArg! 0; let b := T.getArg! 1
    return mkApp6 (mkConst ``Same.refl_both) a b (relOf a) (relOf b) (← reflOf a) (← reflOf b)

/-- The variables that differ on the two sides: the left one, the right one, and the proof that they are related. -/
structure Two where
  l : Array Expr := #[]
  r : Array Expr := #[]
  h : Array Expr := #[]

/-- Whether `e` mentions a variable that differs. -/
def Two.moves (t : Two) (e : Expr) : Bool := e.hasFVar && Terms.reads t.l e
/-- The right side of `e`. -/
def Two.right (t : Two) (e : Expr) : Expr := e.replaceFVars t.l t.r

/-- The type of `e`, with abbreviations at the head unfolded. -/
def typeOf (e : Expr) : MetaM Expr := do
  let T ← instantiateMVars (← inferType e)
  return (← whnfR T).cleanupAnnotations

/-- The statement `Same r a b`. -/
def sameType (T r a b : Expr) : Expr := mkApp4 (mkConst ``Same) T r a b

/-- A further variable that differs, related by `r`. -/
def withTwo {α : Type} (t : Two) (T r : Expr) (k : Two → Expr → Expr → Expr → MetaM α) : MetaM α :=
  withLocalDeclD `x T fun x => withLocalDeclD `y T fun y => withLocalDeclD `h (sameType T r x y) fun h =>
    k ⟨t.l.push x, t.r.push y, t.h.push h⟩ x y h

mutual

/-- A proof that `e` and its right side are related. -/
partial def walk (t : Two) (e : Expr) : MetaM Expr := do
  checkSystem "same"
  let T ← typeOf e
  if !hasCode T then return mkApp3 (mkConst ``Same.top) T e (t.right e)
  if !t.moves e then if let some p := reflOf T then return mkApp p e
  match e with
  | .mdata _ e => walk t e
  | .fvar _ =>
    let some i := t.l.idxOf? e | throwError "no relation for {e}"
    return t.h[i]!
  | .lam _ A b _ =>
    let B := T.bindingBody!
    let r := relOf.domOf A
    if r.isAppOf ``Eq then withLocalDeclD `x A fun x => do
      return mkApp6 (mkConst ``Same.lam_eq) A B (relOf B) e (t.right e)
        (← mkLambdaFVars #[x] (← walk t (b.instantiate1 x)))
    else withTwo t A r fun t' x y h => do
      return mkApp7 (mkConst ``Same.lam) A B r (relOf B) e (t.right e)
        (← mkLambdaFVars #[x, y, h] (← walk t' (b.instantiate1 x)))
  | .letE _ A v b _ =>
    if !t.moves v && (reflOf A).isSome then withLocalDeclD `x A fun x => do
      return mkApp (← mkLambdaFVars #[x] (← walk t (b.instantiate1 x))) v
    else
      let pv ← walk t v
      withTwo t A (relOf A) fun t' x y h => do
        return mkApp3 (← mkLambdaFVars #[x, y, h] (← walk t' (b.instantiate1 x))) v (t.right v) pv
  | .proj ``Prod i s =>
    let S ← typeOf s
    return mkApp7 (mkConst (if i == 0 then ``Same.fst else ``Same.snd)) (S.getArg! 0) (S.getArg! 1)
      (relOf (S.getArg! 0)) (relOf (S.getArg! 1)) s (t.right s) (← walk t s)
  | _ =>
    let a := e.getAppArgs
    let rest (n : Nat) (p : Expr) : MetaM Expr := do
      let mut p := p
      let mut f := mkAppN e.getAppFn a[:n]
      for x in a[n:] do
        let .forallE _ A B _ ← typeOf f | throwError "function expected{indentExpr f}"
        let r := relOf.domOf A
        let px ← if r.isAppOf ``Eq && !A.isConstOf ``BinaryTree then do
            if t.moves x then throwError "a function of a number is applied to{indentExpr x}\nin{indentExpr e}"
            pure (mkApp2 (mkConst ``Same.eq) A x)
          else walk t x
        p := mkAppN (mkConst ``Same.app) #[A, B, r, relOf B, f, t.right f, x, t.right x, p, px]
        f := mkApp f x
      return p
    match e.getAppFn with
    | .const c us =>
      if c == ``keep then
        return ← rest 2 (mkApp5 (mkConst ``Same.keep) a[0]! (relOf a[0]!) a[1]! (t.right a[1]!) (← walk t a[1]!))
      if c == ``memo then
        return ← rest 4 (mkAppN (mkConst ``Same.memo) #[a[0]!, relOf a[0]!, a[1]!, t.right a[1]!, a[2]!, t.right a[2]!,
          a[3]!, t.right a[3]!, ← walk t (a[3]!.beta #[mkConst ``Unit.unit])])
      if c == ``remember then
        return mkApp6 (mkConst ``Same.remember) a[0]! a[1]! (relOf (T.getArg! 0)) a[2]! (t.right a[2]!) (← walk t a[2]!)
      if c == ``Prod.mk then
        return mkAppN (mkConst ``Same.pair) #[a[0]!, a[1]!, relOf a[0]!, relOf a[1]!, a[2]!, t.right a[2]!, a[3]!,
          t.right a[3]!, ← walk t a[2]!, ← walk t a[3]!]
      if c == ``Machine.Source.mk then
        return mkAppN (mkConst ``Same.source) #[a[0]!, t.right a[0]!, a[1]!, t.right a[1]!, a[2]!, t.right a[2]!,
          ← walk t a[0]!]
      if T.isConstOf ``BinaryTree && (← a.allM fun x => return !t.moves x || (← typeOf x).isConstOf ``BinaryTree) then
        let mut p ← mkEqRefl e.getAppFn
        for x in a do
          p ← if t.moves x then mkCongr p (.proj ``Same 0 (← walk t x)) else mkCongrFun p x
        return mkApp5 (mkConst ``Same.mk) T (relOf T) e (t.right e) p
      let .defnInfo d ← getConstInfo c | throwError "cannot follow{indentExpr e}"
      let n := d.value.getNumHeadLambdas
      if a.size < n then return ← walk t (← etaExpand e)
      let mut bs := #[]
      let mut pat := #[]
      for x in a[:n] do
        let X ← typeOf x
        let two := t.moves x || hasCode X && (reflOf X).isNone
        pat := pat.push two
        if two then bs := bs ++ #[x, t.right x, ← walk t x] else bs := bs.push x
      rest n (mkAppN (mkConst (← sameOf d pat) us) bs)
    | .lam .. => walk t e.headBeta
    | f => if a.isEmpty then throwError "cannot follow{indentExpr e}" else rest 0 (← walk t f)

/-- The theorem for the definition `d`; `pat` says which arguments differ. -/
partial def sameOf (d : DefinitionVal) (pat : Array Bool) : MetaM Name := do
  let n := d.name ++ .mkSimple ("same" ++ String.ofList (pat.toList.map fun b => if b then '1' else '0'))
  if (← getEnv).contains n then return n
  let rec go (i : Nat) (v : Expr) (t : Two) (xs bs : Array Expr) : MetaM Unit := do
    if i < pat.size then
      let A := v.bindingDomain!.cleanupAnnotations
      if pat[i]! then
        unless (← inferType A) == mkSort 1 && !t.moves A do throwError "the argument {i} of {d.name} differs"
        withTwo t A (relOf A) fun t x y h => go (i + 1) (v.bindingBody!.instantiate1 x) t (xs.push x) (bs ++ #[x, y, h])
      else withLocalDeclD `x A fun x => go (i + 1) (v.bindingBody!.instantiate1 x) t (xs.push x) (bs.push x)
    else
      let e := mkAppN (mkConst d.name (d.levelParams.map mkLevelParam)) xs
      let T ← typeOf e
      addTheorem n d.levelParams (← mkForallFVars bs (sameType T (relOf T) e (t.right e)))
        (← mkLambdaFVars bs (← walk t v))
  withLCtx {} {} (go 0 d.value {} #[] #[])
  return n

end

open Elab Command in
/-- For a theorem `T` whose data depend on numbers only: declares `T.xdata.same1…1`, which says that the programs among
the data do not depend on them. -/
elab "same " ts:ident* : command => unlimited do
  for t in ts do
    let c ← realizeGlobalConstNoOverloadWithInfo t
    let .defnInfo d ← getConstInfo (← aux c `xdata) | throwError "no data"
    let n ← sameOf d (.replicate d.value.getNumHeadLambdas true)
    modifyEnv (addAlias · (short c `xdata ++ .mkSimple n.getString!) n)

end QL.Named
