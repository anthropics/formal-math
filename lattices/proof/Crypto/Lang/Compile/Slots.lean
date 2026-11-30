/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Crypto.Lang.Compile.Erase
import Crypto.Util.ByRecursor

/-! # Arguments in registers; loops over them -/

namespace Crypto.Lang

open Asm Magnitude

variable {R W : Ctx} {Q : List Shape} (E : Env) {α : Type}
  [Add α] [Mul α] [Max α] [Min α] [Magnitude α]

/-- An argument with its types dropped. -/
public inductive Slot : Type where
  | fixed (a : Access)
  /-- an address register over `len` cells from `a` in strides of `z`: a pointer or an `index` -/
  | walk (index up : Bool) (a : Access) (z len : Arith)
  /-- a data register that counts the `n` rounds -/
  | count (up : Bool) (n : Arith)

/-- An index over `n` rounds. -/
@[expose] public def Slot.index (up small : Bool) (n : Arith) : Slot :=
  if small then count up n else walk true up ⟨.mem (.lit 0), .lit 0⟩ (.lit 1) n

variable {n : ℕ} (c : Arith)

section
variable {Γ : Ctx} {k₀ k : Kind} {s : Shape}

by_recursor eager
/-- The slot in a loop of `c` rounds, within what is kept at `l`. -/
@[expose] public def Walk.erase (l : Loc) : {k : Kind} → Walk R W n k₀ k → Slot
  | _, fix p => .fixed (p.erase E l)
  | _, cur up p z => .walk false up (p.erase E l) (z.z.e.erase E) (z.scale E c)

by_recursor
/-- What it asks for before the first round, the count of rounds asking for `m`. -/
@[expose] public def Walk.demand (m : Demand α) :
    {k : Kind} → Walk R W n k₀ k → (ν : Numbers α R W := by exact .self) → Demand α
  | _, fix p, ν => p.demand ν
  | _, cur _ p z, ν => let d := p.demand ν
    ⟨d.size + (2 * z.z.e.ops + m.size + 3), false, max d.peak (z.z.e.peak ν), d.addend + z.addend m.addend ν⟩

by_recursor
/-- What it asks for in each round. -/
@[expose] public def Walk.perRound : {k : Kind} → Walk R W n k₀ k → (ν : Numbers α R W := by exact .self) → Demand α
  | _, fix _, _ => ⟨0, true, num 0, num 0⟩
  | _, cur _ _ z, ν => ⟨0, z.z.e.copyFree true, num 0, z.z.e.addend true ν⟩

eager_def
/-- The slot in a loop of `c` rounds, the context being kept at `L`. -/
@[expose] public def PlaceArg.erase (L : List Loc) (a : PlaceArg R W Γ n k) : Slot := a.walk.erase E c (a.v.loc L)

eager_def
/-- The slot in a loop of `c` rounds. -/
@[expose] public def WireArg.erase (a : WireArg R W Q n s) : Slot := a.walk.erase E c (E.pointer a.v)

end

by_recursor eager
@[expose, inherit_doc WireArg.erase] public def ReadArg.erase : {k : Kind} → ReadArg R W n k → Slot
  | _, fix p => .fixed (p.erase E)
  | _, inR a => a.erase E c E.R
  | _, inW a => a.erase E c E.W
  | _, index up small _ => .index up small c

by_recursor
@[expose, inherit_doc Walk.demand] public def ReadArg.demand (m : Demand α) :
    {k : Kind} → ReadArg R W n k → (ν : Numbers α R W := by exact .self) → Demand α
  | _, fix p, ν => p.demand ν
  | _, inR a, ν | _, inW a, ν => a.walk.demand m ν
  | _, index .., _ => ⟨m.size + 5, false, m.peak, m.addend⟩

by_recursor
@[expose, inherit_doc Walk.perRound]
public def ReadArg.perRound : {k : Kind} → ReadArg R W n k → (ν : Numbers α R W := by exact .self) → Demand α
  | _, fix _, _ => ⟨0, true, num 0, num 0⟩
  | _, inR a, ν | _, inW a, ν => a.walk.perRound ν
  | _, index .., _ => ⟨0, true, num 0, num 1⟩

namespace Slot

/-! A slot owns data register `d` and address register `t`; temporaries start at `td`, `ta`. -/

variable (d t td ta : ℕ)

by_recursor
/-- Where the callee finds the argument. -/
@[expose] public def loc : Slot → Loc
  | fixed a => (a.bind t 0 0).2
  | walk index .. => if index then .areg t else .mem (.reg t)
  | count .. => .reg d

by_recursor
/-- The code before the first round. -/
@[expose] public def setup : Slot → Block
  | fixed a => (a.bind t td ta).1
  | walk _ up a _ len => (if up then a else a.shift len).addr.toA t td ta
  | count up n => (if up then .lit 0 else n).toD d td ta

/-- The code before each round: step down. -/
@[expose] public def before : Slot → Block
  | walk _ false _ z _ => z.subFrom t td ta
  | count false _ => [.atom (.op .sub d (.reg d) (.lit 1))]
  | _ => []

/-- The code after each round: step up. -/
@[expose] public def after : Slot → Block
  | walk _ true _ z _ => z.addTo t td ta
  | count true _ => [.atom (.op .add d (.reg d) (.lit 1))]
  | _ => []

/-- A test for the end of the loop, if the slot offers one, prepared in address register `e`. -/
@[expose] public def exit (e : ℕ) : Slot → Option (Block × Test)
  | walk _ up a (.lit (_ + 1)) len =>
    let b := (if up then a.shift len else a).bind e td ta
    some (b.1, .eq (.reg t) b.2.base)
  | count false _ => some ([], .zero d)
  | _ => none

end Slot

by_recursor
/-- `f` of each slot with its registers, numbered from `d` and `t`. -/
@[expose] public def mapSlots {β : Type} (f : ℕ → ℕ → Slot → β) : (d t : ℕ) → List Slot → List β
  | _, _, [] => []
  | d, t, s :: l => f d t s :: mapSlots f (d + 1) (t + 1) l

public theorem length_mapSlots {β : Type} {d t : ℕ} {l : List Slot} (g : ℕ → ℕ → Slot → β) :
    (mapSlots g d t l).length = l.length := by
  induction l generalizing d t <;> simp [mapSlots, *]

/-- The slots of a call or a loop. -/
public structure Slots : Type where
  (r w q : List Slot)
  /-- a round counter, for a loop in which no argument tells the end -/
  extra : List Slot := []

namespace Slots

variable (σ : Slots)

/-- All of them, in the order of their registers. -/
@[expose] public def all : List Slot := σ.r ++ (σ.w ++ (σ.q ++ σ.extra))

/-- The callee's environment; one more address register is kept for the end of the loop. -/
@[expose] public def env : Env where
  R := mapSlots Slot.loc E.nd E.na σ.r
  W := mapSlots Slot.loc (E.nd + σ.r.length) (E.na + σ.r.length) σ.w
  Q := mapSlots Slot.loc (E.nd + σ.r.length + σ.w.length) (E.na + σ.r.length + σ.w.length) σ.q
  top := E.top
  nd := E.nd + σ.all.length
  na := E.na + σ.all.length + 1

/-- One piece of code for each slot. -/
@[expose] public def block (f : (d t td ta : ℕ) → Slot → Block) : Block :=
  let k := σ.all.length
  (mapSlots (fun d t => f d t (E.nd + k) (E.na + k + 1)) E.nd E.na σ.all).flatten

/-- The first test for the end of the loop that a slot offers. -/
@[expose] public def exit : Option (Block × Test) :=
  let k := σ.all.length
  (mapSlots (fun d t => Slot.exit d t (E.nd + k) (E.na + k + 1) (E.na + k)) E.nd E.na σ.all).findSome? id

/-- With a counter of the `c` rounds if needed. -/
@[expose] public def withCounter : Slots :=
  if (σ.exit E).isSome then σ else { σ with extra := [.index false c.isWord c] }

end Slots

variable {R' W' : Ctx} {Q' : List Shape}

eager_def
/-- The slots of the arguments in a loop of `c` rounds, and others. -/
@[expose] public def LoopArgs.slotsWith (σ : LoopArgs R W Q n R' W' Q') (extra : List Slot) : Slots :=
  ⟨σ.r.toList (ReadArg.erase E c), σ.w.toList (PlaceArg.erase E c E.W), σ.q.toList (WireArg.erase E c), extra⟩

eager_def
/-- The slots of a loop of `c` rounds. -/
@[expose] public def LoopArgs.slots (σ : LoopArgs R W Q n R' W' Q') : Slots := (σ.slotsWith E c []).withCounter E c

section
variable (σ : LoopArgs R W Q n R' W' Q')

/-- What the arguments ask for before the first round, the count of rounds asking for `m`. -/
@[expose] public def LoopArgs.before (m : Demand α) (ν : Numbers α R W := by exact .self) : Demand α :=
  .join fun f => σ.r.toList (f <| ·.demand m ν) ++ σ.w.toList (f <| ·.walk.demand m ν) ++
    σ.q.toList (f <| ·.walk.demand m ν)

/-- What they ask for in each round. -/
@[expose] public def LoopArgs.during (ν : Numbers α R W := by exact .self) : Demand α :=
  .join fun f => σ.r.toList (f <| ·.perRound ν) ++ σ.w.toList (f <| ·.walk.perRound ν) ++
    σ.q.toList (f <| ·.walk.perRound ν)

/-- The code of a loop of `c` rounds before the first round. -/
@[expose] public def LoopArgs.setup (c : Sz R W n) (ν : Numbers α R W := by exact .self) : Demand α :=
  let d := σ.before ⟨c.e.ops, false, ν.size c, c.e.addend true ν⟩ ν
  ⟨4 * (d.size + (c.e.ops + 5)) + 1, false, max (ν.size c) (max (c.e.peak ν) d.peak), max (c.e.addend true ν) d.addend⟩

/-- Its code around each round. -/
@[expose] public def LoopArgs.round (c : Sz R W n) (ν : Numbers α R W := by exact .self) : Demand α :=
  ⟨(σ.setup c ν).size, (σ.during ν).copyFree, num 0, max (num 1) (σ.during ν).addend⟩

end

eager_def
/-- The slots of a call. -/
@[expose] public def Actuals.slots (σ : Actuals R W Q R' W' Q') : Slots := σ.once.slotsWith E (.lit 1) []

/-- The code that passes the arguments of a call. -/
@[expose] public def Actuals.setup (σ : Actuals R W Q R' W' Q') (ν : Numbers α R W := by exact .self) : Demand α :=
  let d := σ.once.before ⟨1, true, num 1, num 1⟩ ν
  ⟨2 * d.size, d.copyFree, d.peak, max (num 1) d.addend⟩

/-! ## Loops -/

variable {Ω Ξ : Type}

/-- Make the test for the end of a loop hold. -/
@[expose] public def leave : Test → Block
  | .eq (.reg t) b => [.atom (.acopy t b)]
  | .zero d => [.atom (.mov d (.lit 0))]
  | _ => []

/-- The loop over the slots `σ` that is left as soon as `g` holds. -/
@[expose] public def Slots.loopUntil (σ : Slots) (g : Guard) (body : Code Ω Ξ) : Code Ω Ξ :=
  let x := (σ.exit E).getD ([], .always)
  (σ.block E Slot.setup ++ x.1).andThen <| .whileNot x.2 <| (σ.block E Slot.before).andThen <|
    g.ite (leave x.2).code (.seq body (σ.block E Slot.after).code)

/-- The loop that makes all its rounds. -/
@[expose] public def Slots.loop (σ : Slots) (body : Code Ω Ξ) : Code Ω Ξ := σ.loopUntil E (.const false) body

@[simp] public theorem Slots.avoids_loop (σ : Slots) (body : Code Ω Ξ) (q n) :
    (σ.loop E body).Avoids q n ↔ body.Avoids q n := by
  simp [loop, loopUntil, Guard.ite, Guard.const]

eager_def
/-- The loop, with or without a test that leaves it, both parts in the environment of the body. -/
@[expose] public def Slots.rounds (σ : Slots) (stop : Option (Env → Guard)) (body : Env → Code Ω Ξ) : Code Ω Ξ :=
  stop.elim (σ.loop E) (fun g => σ.loopUntil E (g (σ.env E))) (body (σ.env E))

public theorem Slots.avoids_loopUntil (σ : Slots) (g : Guard) {body : Code Ω Ξ} {q n} (h : body.Avoids q n) :
    (σ.loopUntil E g body).Avoids q n := by
  simpa [loopUntil] using g.avoids_ite (by simp) (by simpa)

/-- Its steps for `n` rounds of `body` steps; `N` bounds the addends before and in the rounds. -/
@[expose] public def Slots.loopCost (σ : Slots) (T : ℕ) (N : ℕ × ℕ) (n body : ℕ) : ℕ :=
  let x := (σ.exit E).getD ([], .always)
  (σ.block E Slot.setup ++ x.1).cost T N.1 + x.2.size +
    n * ((σ.block E Slot.before).cost T N.2 + body + (σ.block E Slot.after).cost T N.2 + x.2.size + 1)

end Crypto.Lang
