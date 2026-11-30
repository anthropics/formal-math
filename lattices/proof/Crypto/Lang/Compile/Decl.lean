/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Crypto.Lang.Compile.Slots
import Crypto.Util.ByRecursor

/-! # Storing values; new variables and new wires -/

namespace Crypto.Lang

open Asm

variable {R W : Ctx} {Q : List Shape} (E : Env) (A : Bounds) {Ω Ξ α : Type}
  [Add α] [Mul α] [Max α] [Min α] [Magnitude α]

/-- The slot that walks over the `n` cells at `a`. -/
@[expose] public def fillSlots (a : Access) (n : Arith) : Slots := ⟨[], [.walk false true a (.lit 1) n], [], []⟩

namespace Exp

by_recursor
/-- What the value asks for. -/
@[expose] public def demand : {k : Kind} → Exp R W k → (ν : Numbers α R W := by exact .self) → Demand α
  | _, word e, ν => e.demand ν
  | _, idx i .., ν => ⟨i.e.ops, false, i.e.peak ν, i.e.addend false ν⟩
  | _, nat z, ν => ⟨z.e.ops, false, z.e.peak ν, z.e.addend false ν⟩
  | _, zero _ z, ν => ⟨z.e.ops, false, z.e.peak ν, z.e.addend true ν⟩

by_recursor eager
/-- The straight-line code that stores the value at `a`, or the number of memory cells to clear. -/
@[expose] public def plan (td ta : ℕ) (fresh : Bool) (a : Access) : {k : Kind} → Exp R W k → Block ⊕ Arith
  | _, word e => .inl (a.store fresh (e.erase E) td ta)
  | _, idx i _ _ => .inl (a.store fresh (i.e.erase E) td ta)
  | _, nat z => .inl (a.store fresh (z.e.erase E) td ta)
  | _, zero _ z => match a.loc with
    | .mem _ => .inr (z.e.erase E)
    | _ => .inl (a.store fresh (.lit 0) td ta)

eager_def
/-- The code that stores the value at `a`, with the free registers of `E'`. -/
@[expose] public def store {k : Kind} (E' : Env) (fresh : Bool) (a : Access) (e : Exp R W k) : Code Ω Ξ :=
  match e.plan E E'.nd E'.na fresh a with
  | .inl b => b.code
  | .inr n => (fillSlots a n).loop E' (.atom (.st (.reg E'.na) (.lit 0)))

@[simp] public theorem avoids_store {k : Kind} (E' : Env) (fresh : Bool) (a : Access) (e : Exp R W k) (q n) :
    (e.store E E' fresh a : Code Ω Ξ).Avoids q n := by
  unfold store; split <;> simp

/-- Its steps, on values at most `T` and addends at most `N`. -/
@[expose] public def storeCost {k : Kind} (E' : Env) (fresh : Bool) (a : Access) (e : Exp R W k) (T N : ℕ) : ℕ :=
  match e.plan E E'.nd E'.na fresh a with
  | .inl b => b.cost T N
  | .inr n => (fillSlots a n).loopCost E' T (N, 1) k.size 1

by_recursor
/-- The cells of stack a variable with this initial value takes. -/
@[expose] public def stack : {k : Kind} → Exp R W k → ℕ
  | _, zero s _ => s.size
  | _, _ => 0

/-- The location of a read-only number: nowhere, a data register or an address register. -/
@[expose] public def numLoc (data : Bool) : Arith → Loc
  | .lit n => .lit n
  | _ => if data then .reg E.nd else .areg E.na

by_recursor eager
/-- The location of a new variable with this initial value. -/
@[expose] public def loc (writable : Bool) : {k : Kind} → Exp R W k → Loc
  | _, word e => if writable then .reg E.nd else numLoc E true (e.erase E)
  | _, idx i small _ =>
    if writable then (if small then .reg E.nd else .areg E.na)
    else numLoc E (small || (i.e.erase E).isWord) (i.e.erase E)
  | _, nat z => if writable then .areg E.na else numLoc E false (z.e.erase E)
  | _, zero .. => .mem E.top

by_recursor eager
/-- The code that moves the stack top past the new variable, and the environment after it. -/
@[expose] public def alloc : {k : Kind} → Exp R W k → Block × Env
  | _, zero _ z =>
    let b := (Access.mk (.mem E.top) (z.e.erase E)).bind E.na E.nd (E.na + 1)
    (b.1, { E with top := b.2.base, na := E.na + 1 })
  | _, _ => ([], { E with nd := E.nd + 1, na := E.na + 1 })

variable {k : Kind} (writable : Bool) (e : Exp R W k)

eager_def
/-- The code that declares a variable and stores its initial value. -/
@[expose] public def declare : Code Ω Ξ :=
  (e.alloc E).1.andThen (e.store E (e.alloc E).2 true ⟨e.loc E writable, .lit 0⟩)

@[simp] public theorem avoids_declare (q n) : (e.declare E writable : Code Ω Ξ).Avoids q n := by simp [declare]

/-- Its steps. -/
@[expose] public def declareCost : ℕ :=
  let T := (A.push e.stack).upTo e.demand.peak
  (e.alloc E).1.cost T e.demand.addend +
    e.storeCost E (e.alloc E).2 true ⟨e.loc E writable, .lit 0⟩ T e.demand.addend

eager_def
/-- The environment in the scope of a new read-only variable. -/
@[expose] public def envR : Env := { (e.alloc E).2 with R := e.loc E false :: E.R }

eager_def
/-- The environment in the scope of a new writable variable. -/
@[expose] public def envW : Env := { (e.alloc E).2 with W := e.loc E true :: E.W }

end Exp

/-! ## Qubits -/

eager_def
/-- The operands of a gate, in address registers from `E.na` on. -/
@[expose] public def gateSlots {n : ℕ} (q : Fin n → Wires R W Q .one) : Slots :=
  ⟨[], [], List.ofFn fun j => .fixed ((q j).erase E), []⟩

/-- What the code that points at the qubits of a gate asks for. -/
@[expose] public def gateDemand {n : ℕ} (q : Fin n → Wires R W Q .one) (ν : Numbers α R W := by exact .self) :
    Demand α :=
  let d := Demand.join fun f => (List.ofFn q).map (f <| ·.path.demand ν)
  { d with size := 2 * d.size }

/-- The wires in scope, moved up by `z` to make room for new ones. -/
@[expose] public def freshSlots (z : Arith) : Slots := ⟨[], [], E.Q.map fun l => .fixed ⟨.mem l.base, z⟩, []⟩

/-- The environment in the scope of `z` new wires; one more address register holds their number. -/
@[expose] public def Env.fresh (z : Arith) : Env :=
  let E' := (freshSlots E z).env E
  { E' with R := E.R, W := E.W, Q := .mem (.lit 0) :: E'.Q, na := E'.na + 1 }

public theorem Env.length_fresh {s : Shape} (hE : E.Q.length = Q.length) (z : Arith) :
    (E.fresh z).Q.length = (s :: Q).length := by
  simp [Env.fresh, Slots.env, freshSlots, hE, length_mapSlots]

/-- Run `c`, compiled for `E.fresh z`, on `z` new wires. -/
@[expose] public def freshCode (z : Arith) (c : Code Ω Ξ) : Code Ω Ξ :=
  let k := z.addr ((freshSlots E z).env E).nd ((freshSlots E z).env E).na
  ((freshSlots E z).block E Slot.setup ++ k.1).andThen (.alloc k.2 c)

/-- The steps around `c`. -/
@[expose] public def freshCost {k : ℕ} (z : Sz R W k) : ℕ :=
  let x := z.e.erase E
  ((freshSlots E x).block E Slot.setup ++ (x.addr ((freshSlots E x).env E).nd ((freshSlots E x).env E).na).1).cost
    ((A.fresh k).upTo z.e.peak) (z.e.addend true) + Code.allocCost k

/-- The data register a measurement is made into, and the code that moves the outcome to `a`. -/
@[expose] public def Access.measureInto (a : Access) : ℕ × Block :=
  match a.loc with
  | .reg r => (r, [])
  | _ => (E.nd, a.store false (.reg E.nd) (E.nd + 1) E.na)

end Crypto.Lang
