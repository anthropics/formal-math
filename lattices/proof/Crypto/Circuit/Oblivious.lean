/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Crypto.Lang.Laws
import Crypto.Util.ByRecursor

/-! # Oblivious statements

Each read-only variable of a statement is classical or quantum (`Modes`); the writable ones are all quantum. A statement
is oblivious if the cells it touches and the number of rounds it makes depend on classical variables only, and its
operations on quantum words are bitwise. -/

namespace Crypto

/-- For some classical names of `Θ`, a coherent name of `Θ'` of the same widths. -/
public abbrev QSig.Lift {Ω Ξ Ω' Ξ' : Type} (Θ : QSig Ω Ξ) (Θ' : QSig Ω' Ξ') : Type :=
  (o : Ω) → Option {o' : Ξ' // Θ'.a o' = Θ.inW o ∧ Θ'.b o' = Θ.outW o ∧ 0 < Θ'.block o'}

/-- The functions `F` answer the lifted names as `O` does. -/
@[expose] public def QSig.Lift.Agree {Ω Ξ Ω' Ξ' : Type} {Θ : QSig Ω Ξ} {Θ' : QSig Ω' Ξ'} (ξ : Θ.Lift Θ')
    (O : (o : Ω) → BitVec (Θ.inW o) → BitVec (Θ.outW o)) (F : Θ'.QOracle) : Prop :=
  ∀ o o', ξ o = some o' → ∀ x, O o x = (F o'.1 (x.cast o'.2.1.symm)).cast o'.2.2.1

namespace Lang

variable {Ω Ξ Ω' Ξ' : Type} {Θ : QSig Ω Ξ} {Θ' : QSig Ω' Ξ'} {R W R' W' Γ : Ctx} {Q Q' : List Shape} {k : Kind} {n : ℕ}

/-- The kinds that can be kept on wires. -/
@[expose, simp] public def Kind.Wired : Kind → Prop
  | data _ => True
  | idx _ | nat _ => False

/-- The word operations that are carried out on wires. -/
public inductive Bitwise : Type where
  | and
  | or
  | xor
  deriving DecidableEq

/-- The operation of the machine. -/
@[expose, simp] public def Bitwise.op : Bitwise → Op
  | and => .and
  | or => .or
  | xor => .xor

/-- The bitwise operation that it is, if any. -/
@[expose, simp] public def Bitwise.of? : Op → Option Bitwise
  | .and => some and
  | .or => some or
  | .xor => some xor
  | _ => none

public theorem Bitwise.op_get {f : Op} (h : (of? f).isSome) : ((of? f).get h).op = f := by
  cases f <;> first | rfl | cases h

public theorem Bitwise.eval_comm (f : Bitwise) (x y : Word) : f.op.eval x y = f.op.eval y x := by
  cases f; exacts [x.and_comm y, x.or_comm y, x.xor_comm y]

/-- Which variables are on wires. -/
public inductive Modes : Ctx → Type where
  | nil : Modes []
  | cons {k : Kind} {Γ : Ctx} (quantum : Bool) (β : Modes Γ) : Modes (k :: Γ)

/-- Whether the variable is on wires. -/
@[expose, simp] public def Modes.get : {Γ : Ctx} → {k : Kind} → Modes Γ → Var Γ k → Bool
  | _, _, cons b _, .z => b
  | _, _, cons _ β, .s v => β.get v

/-- All variables are classical. -/
@[expose, simp] public def Modes.classical : (R : Ctx) → Modes R
  | [] => .nil
  | _ :: R => .cons false (classical R)

@[simp] public theorem Modes.get_classical {k : Kind} (v : Var R k) : (classical R).get v = false := by
  induction v <;> simp [*]

section
variable (β : Modes R)

/-- The variable is classical. -/
@[expose, simp] public def Ref.Static : {k : Kind} → Ref R W k → Prop
  | .data _, .r v => β.get v = false
  | .data _, .w _ => False
  | .idx _, _ | .nat _, _ => True

/-- It reads classical variables only. -/
public abbrev Ix.Static (e : Ix R W) : Prop := e.All (Ref.Static β)

/-- Its indices are classical. -/
@[expose, simp] public def Step.Static : {s t : Shape} → Step R W s t → Prop
  | _, _, elem i _ | _, _, slice _ i _ => i.e.Static β
  | _, _, fst | _, _, snd _ | _, _, iso _ | _, _, sized _ => True

/-- Its indices are classical. -/
@[expose, simp] public def Path.Static {k₀ : Kind} : {k : Kind} → Path R W k₀ k → Prop
  | _, nil => True
  | _, snoc p st => p.Static ∧ st.Static β
termination_by structural _ p => p

/-- Its indices are classical. -/
@[expose, simp] public def Src.Static : {k : Kind} → Src R W k → Prop
  | _, r p | _, w p => p.path.Static β
  | _, word _ | _, idx _ | _, nat _ => True

by_recursor
/-- It is on wires. -/
@[expose, simp] public def Src.quantum : {k : Kind} → Src R W k → Bool
  | _, r p => β.get p.v
  | _, w _ => true
  | _, word _ | _, idx _ | _, nat _ => false

by_recursor
/-- It reads wires. -/
@[expose, simp] public def WExp.quantum : WExp R W → Bool
  | get a => a.quantum β
  | ix _ => false
  | op _ x y => x.quantum || y.quantum

/-- Its indices are classical, and the operations on wires are bitwise. -/
@[expose, simp] public def WExp.Static : WExp R W → Prop
  | get a => a.Static β
  | ix e => e.e.Static β
  | op f x y => x.Static ∧ y.Static ∧ ((op f x y).quantum β → (Bitwise.of? f).isSome)

/-- Its indices are classical. -/
@[expose, simp] public def Exp.Static : {k : Kind} → Exp R W k → Prop
  | _, word e => e.Static β
  | _, idx i .. => i.e.Static β
  | _, nat _ | _, zero .. => True

by_recursor
/-- It reads wires. -/
@[expose, simp] public def Exp.quantum : {k : Kind} → Exp R W k → Bool
  | _, word e => e.quantum β
  | _, idx .. | _, nat _ | _, zero .. => false

/-- Its indices are classical, and it compares classical naturals only. -/
@[expose, simp] public def Cond.Static : Cond R W → Prop
  | zero e => e.Static β
  | eq x y | lt x y => x.e.Static β ∧ y.e.Static β
  | not c => c.Static

/-- Its indices are classical. -/
@[expose, simp] public def ReadArg.Static : {k : Kind} → ReadArg R W n k → Prop
  | _, fix a => a.Static β
  | _, inR a | _, inW a => a.walk.whole.Static β
  | _, index .. => True

by_recursor
/-- It is on wires. -/
@[expose, simp] public def ReadArg.quantum : {k : Kind} → ReadArg R W n k → Bool
  | _, fix a => a.quantum β
  | _, inR a => β.get a.v
  | _, inW _ => true
  | _, index .. => false

by_recursor
/-- Which read-only variables of the callee are held on qubits. -/
@[expose, simp] public def Args.modes : {R' : Ctx} → Args (ReadArg R W n) R' → Modes R'
  | _, nil => .nil
  | _, cons a σ => .cons (a.quantum β) σ.modes

/-- Classical indices; in each round the arguments read from writable variables are distinct. -/
@[expose, simp] public def LoopArgs.Static (σ : LoopArgs R W Q n R' W' Q') : Prop :=
  σ.r.All (ReadArg.Static β) ∧ σ.w.All (·.walk.whole.Static β) ∧
    ∀ r w i, ((σ.at i).r.toList (Src.span r w)).reduceOption.Pairwise Span.Apart

end

namespace Stmt

variable (ξ : Θ.Lift Θ') {β : Modes R}

by_recursor
/-- Cells touched and rounds made are classical; the only effects are calls lifted by `ξ`. -/
@[expose, simp] public def Oblivious : {R W : Ctx} → {Q : List Shape} → Stmt Θ R W Q → Modes R → Prop
  | _, _, _, skip, _ => True
  | _, _, _, seq S T, β => S.Oblivious β ∧ T.Oblivious β
  | _, _, _, set p e, β => p.path.Static β ∧ e.Static β
  | _, _, _, ite c S T, β => c.Static β ∧ S.Oblivious β ∧ T.Oblivious β
  | _, _, _, letR e S, β => e.Static β ∧ S.Oblivious (.cons (e.quantum β) β)
  | _, _, _, letW (k := k) e S, β => e.Static β ∧ k.Wired ∧ S.Oblivious β
  | _, _, _, invoke σ _ S, β => σ.once.Static β ∧ S.Oblivious (σ.once.r.modes β)
  | _, _, _, each _ σ _ S stop, β => σ.Static β ∧ S.Oblivious (σ.r.modes β) ∧ stop = none
  | _, _, _, call o p .., β => p.path.Static β ∧ (ξ o).isSome
  | _, _, _, narrow .., _ | _, _, _, gate .., _ | _, _, _, qcall .., _ | _, _, _, measure .., _ | _, _, _, fresh .., _
  | _, _, _, prim _, _ => False
termination_by structural _ _ _ S => S

end Stmt

end Lang

end Crypto
