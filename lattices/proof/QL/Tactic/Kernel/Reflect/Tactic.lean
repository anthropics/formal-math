/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Tactic.Kernel.Reflect.Sound
public meta import QL.Tactic.Kernel.Reflect.Sound
public meta import QLMeta.Terms
public meta import Mathlib.Tactic.Ring.Basic

/-! # The tactic `ring1` by reflection

`ring1` first tries to close an equation by reflection: both sides are read as terms, and the kernel compares their
normal forms. Such a proof is as long as the equation. Where this fails, Mathlib's `ring1` runs. -/

public meta section

namespace QL.Reflect

open Lean hiding Term
open Meta Elab Tactic Mathlib.Tactic Terms

/-- The operations that are read: those of semirings, rings or fields. -/
inductive Kind | semiring | ring | field
  deriving BEq

/-- The term as an expression; numbers are raw literals. -/
def Term.toExpr : Term → Expr
  | .zero => mkConst ``Term.zero
  | .one => mkConst ``Term.one
  | .nat k => mkApp (mkConst ``Term.nat) (mkRawNatLit k)
  | .atom i => mkApp (mkConst ``Term.atom) (mkRawNatLit i)
  | .add a b => mkApp2 (mkConst ``Term.add) a.toExpr b.toExpr
  | .mul a b => mkApp2 (mkConst ``Term.mul) a.toExpr b.toExpr
  | .pow a k => mkApp2 (mkConst ``Term.pow) a.toExpr (mkRawNatLit k)
  | .neg a => mkApp (mkConst ``Term.neg) a.toExpr
  | .sub a b => mkApp2 (mkConst ``Term.sub) a.toExpr b.toExpr
  | .div a b => mkApp2 (mkConst ``Term.div) a.toExpr b.toExpr
  | .inv a => mkApp (mkConst ``Term.inv) a.toExpr
  | .decimal m e => mkApp2 (mkConst ``Term.decimal) (mkRawNatLit m) (mkRawNatLit e)

/-- Whether the term has a division. -/
def Term.divides : Term → Bool
  | .div .. | .inv _ | .decimal .. => true
  | .add a b | .mul a b | .sub a b => a.divides || b.divides
  | .pow a _ | .neg a => a.divides
  | _ => false

/-- The numbers of the atoms: they and the numbers of their inverses pass the test `prime`. -/
def numbers : Array Nat := (Array.range 6000).filter fun p => prime p && prime (gap + 1 + p)

/-- Reads `e` as a term of type `α`. A sum is an atom if it is inverted (`below`) or, with `whole`, the base of a
power. -/
partial def read (kind : Kind) (whole : Bool) (α e : Expr) (below : Bool) : AtomM Term := do
  let atom : AtomM Term := do
    let some i := numbers[(← AtomM.addAtom e).1]? | throwError "too many atoms"
    return .atom i
  let go (e : Expr) (below : Bool) := read kind whole α e below
  let ring := kind != .semiring
  let field := kind == .field
  let e := e.consumeMData
  if let some (op, kept, args) := view e then
    unless e.getArg! 0 == α && (args.size == 1 || e.getArg! 1 == α) do return ← atom
    match op, kept, args with
    | .add, _, #[a, b] => if below then atom else return .add (← go a false) (← go b false)
    | .sub, _, #[a, b] => if ring && !below then return .sub (← go a false) (← go b false) else atom
    | .mul, _, #[a, b] => return .mul (← go a below) (← go b below)
    | .div, _, #[a, b] => if field then return .div (← go a below) (← go b true) else atom
    | .neg, _, #[a] => if ring then return .neg (← go a below) else atom
    | .inv, _, #[a] => if field then return .inv (← go a true) else atom
    | .npow, #[k], #[a] =>
      let some n := k.numeral? | atom
      return .pow (← go a (below || whole && n > 2)) n
    | _, _, _ => atom
  else match_expr e with
  | OfNat.ofNat _ k _ =>
    match k.rawNatLit? with
    | some 0 => if below then atom else return .zero
    | some 1 => return .one
    | some k => return .nat k
    | none => atom
  | Nat.cast _ _ k =>
    let some n := k.numeral?.filter (!below || · != 0) | atom
    return .nat n
  | OfScientific.ofScientific _ _ m s d =>
    let (some m, some d, true) := (m.numeral?, d.numeral?, s.isConstOf ``true && field && !below) | atom
    return .decimal m d
  | _ => atom

/-- Closes the equation `g` by reflection, if both sides have the same normal form. -/
def close (g : MVarId) (atoms : TransparencyMode := .reducible) : MetaM Unit := g.withContext do
  let T ← instantiateMVars (← g.getType)
  let some (α, l, r) := T.consumeMData.eq? | throwError "not an equation"
  if T.hasExprMVar then throwError "unknown terms"
  let u ← getDecLevel α
  let inst (c : Name) := synthInstance? (mkApp (mkConst c [u]) α)
  let field ← OptionT.run do
    let F ← OptionT.mk (inst ``Field)
    return mkApp3 (mkConst ``field_eq [u]) α F (← OptionT.mk do synthInstance? (← mkAppOptM ``CharZero #[α, none]))
  let ring := (← inst ``CommRing).map (mkApp2 (mkConst ``ring_eq [u]) α)
  let kind := if field.isSome then Kind.field else if ring.isSome then .ring else .semiring
  let attempt (whole : Bool) : MetaM Unit := AtomM.run atoms do
    let (a, b) := (← read kind whole α l false, ← read kind whole α r false)
    let (x, y) := (a.fractions.1, b.fractions.1)
    unless (x.1.mul (.natCast y.2)).toPoly == (y.1.mul (.natCast x.2)).toPoly do throwError "the normal forms differ"
    let rule ← (if a.divides || b.divides then field else ring).getDM do
      mkApp2 (mkConst ``semiring_eq [u]) α <$> synthInstance (mkApp (mkConst ``CommSemiring [u]) α)
    let atoms := (← get).atoms
    let ρ ← (if h : 0 < atoms.size then remap (numbers[·]!) id (.ofArray atoms h) else .leaf l).toExpr α id
    g.assign (← mkExpectedTypeHint (mkApp4 rule ρ a.toExpr b.toExpr eagerReflBoolTrue) T)
  attempt true <|> attempt false

/-- Closes an equation by reflection. -/
elab "reflect" : tactic => liftMetaMAtMain (close ·)

elab_rules : tactic
  | `(tactic| ring1) => do
    evalTactic (← `(tactic| first
      | reflect
      | (simp only [pow_add, pow_mul', mul_pow, div_pow, inv_pow, one_pow] <;> reflect)))

end QL.Reflect
