/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Crypto.Lang.Syntax.Window
public import Crypto.Asm.WriteSet
public import Crypto.Asm.Macro
public import Crypto.Comp.Simulate
import Crypto.Util.ByRecursor

/-! # Where variables are kept, and when a store represents their values -/

namespace Crypto.Lang

open Asm
open Prog (Store)

/-- Where a variable is kept. -/
public inductive Loc : Type where
  /-- nowhere: the compiler knows its value -/
  | lit (n : ℕ)
  /-- in a data register -/
  | reg (r : ℕ)
  /-- in an address register -/
  | areg (r : ℕ)
  /-- in memory (or, for wires, in qubits) from address `b` on -/
  | mem (b : AOp)

/-- The locations of the three contexts, the stack top and the first free registers. -/
public structure Env : Type where
  (R W Q : List Loc)
  top : AOp
  (nd na : ℕ)

/-- Bounds on addresses; only the steps depend on them. -/
public structure Bounds : Type where
  /-- the variables in memory end, and the stack starts, at or below it -/
  mem : ℕ
  /-- the variables on wires end at or below it -/
  wires : ℕ

namespace Bounds

variable (A : Bounds) (n : ℕ)

/-- A bound on the addresses and on the naturals up to `n`. -/
@[expose] public def upTo : ℕ := max (max A.mem A.wires) n

/-- The bounds in the scope of `n` more cells on the stack. -/
public abbrev push : Bounds := { A with mem := A.mem + n }

/-- The bounds in the scope of `n` new wires. -/
public abbrev fresh : Bounds := { A with wires := A.wires + n }

end Bounds

eager_def
/-- The location of a variable. -/
@[expose] public def Var.loc {κ : Type} {Γ : List κ} {k : κ} (v : Var Γ k) (L : List Loc) : Loc := L.getD v.ix (.lit 0)

by_recursor
/-- The base address of a location in memory. -/
@[expose] public def Loc.base : Loc → AOp
  | mem b => b
  | _ => .lit 0

/-- Where a number is found: in a cell, or as a literal. -/
public abbrev Spot : Type := Cell ⊕ ℕ

/-- The number found there. -/
@[expose] public def Spot.get (C : Store) : Spot → ℕ := Sum.elim (Cell.get C) id

/-- The cells among the first `n` spots `g`. -/
@[expose] public def cellsAt (g : ℕ → Spot) (n : ℕ) : Set Cell := {x | ∃ j < n, g j = .inl x}

/-- Cell `j` of a location. -/
@[expose] public def Loc.site (C : Store) (j : ℕ) : Loc → Spot
  | lit n => .inr n
  | reg r => .inl (.data, r + j)
  | areg r => .inl (.addr, r + j)
  | mem b => .inl (.mem, b.eval C.aregs + j)

/-- Cell `j` of variable `i` of a context kept at `L`. -/
@[expose] public def site (L : List Loc) (C : Store) (i j : ℕ) : Spot := (L.getD i (.lit 0)).site C j

/-- A variable of kind `k` may be kept at `l`; a size is a literal or in an address register. -/
@[expose] public def Loc.Suits (l : Loc) : Kind → Prop
  | .data s => s = .one ∨ ∃ b, l = mem b
  | .idx _ => ∀ b, l ≠ mem b
  | .nat _ => (∀ b, l ≠ mem b) ∧ ∀ d, l ≠ reg d

/-- Every value of kind `k` can be stored at `l`. -/
@[expose] public def Loc.Writable (l : Loc) (k : Kind) : Prop :=
  (∀ n, l ≠ lit n) ∧ ∀ m, k = .idx m → m ≤ 2 ^ 64 ∨ ∃ r, l = areg r

/-- The location's base register is not among the cells `S`. -/
@[expose] public def Loc.Stable (l : Loc) (S : Set Cell) : Prop := ∀ r, l = mem (.reg r) → (.addr, r) ∉ S

/-- The location's first `n` cells, if in memory, end at or below `T`. -/
@[expose] public def Loc.EndsBy (l : Loc) (C : Store) (n T : ℕ) : Prop := ∀ b, l = mem b → b.eval C.aregs + n ≤ T

/-- The location suits the kind and, in memory, ends at or below `T`. -/
public structure Loc.Laid (l : Loc) (k : Kind) (C : Store) (T : ℕ) : Prop where
  suits : l.Suits k
  endsBy : l.EndsBy C k.size T

/-- The same for the locations `L` of a context. -/
@[expose] public def Ctx.Laid (Γ : Ctx) (L : List Loc) (C : Store) (T : ℕ) : Prop :=
  ∀ ⦃k⦄ (v : Var Γ k), (v.loc L).Laid k C T

/-- The locations `L` hold the value `g` of the context. -/
@[expose] public def Ctx.Holds (Γ : Ctx) (L : List Loc) (C : Store) (g : Γ.Val) : Prop :=
  ∀ i, ∀ j < Γ.sizeAt i, (site L C i j).get C = Ctx.flat g i j

/-- The cells of a context's variables. -/
@[expose] public def Ctx.cells (Γ : Ctx) (L : List Loc) (C : Store) : Set Cell :=
  {x | ∃ i, ∃ j < Γ.sizeAt i, site L C i j = .inl x}

/-- The value `g` is kept at `L`, in memory up to `T`; no base register is in `S` and no cell in `O`. -/
public structure Ctx.Kept (Γ : Ctx) (L : List Loc) (C : Store) (g : Γ.Val) (T : ℕ) (S O : Set Cell) : Prop where
  holds : Γ.Holds L C g
  laid : Γ.Laid L C T
  stable : ∀ l ∈ L, l.Stable S
  out : Disjoint (Γ.cells L C) O

/-- The machine's qubit that is wire `j` of `Q`. -/
@[expose] public def window (C : Store) : (Q : List Shape) → List Loc → ℕ → ℕ
  | s :: Q, l :: L, j => if j < s.size then l.base.eval C.aregs + j else window C Q L (j - s.size)
  | _, _, j => j

namespace Env

variable (E : Env) (C : Store) (n : ℕ)

/-- The free registers, the result register and the first `n` cells of the stack. -/
@[expose] public def scratch : Set Cell
  | (.data, r) => E.nd ≤ r
  | (.addr, r) => E.na ≤ r ∨ r = 0
  | (.mem, a) => E.top.eval C.aregs ≤ a ∧ a < E.top.eval C.aregs + n

/-- What a statement with writable context `W` and `n` cells of stack may write. -/
@[expose] public def writes (W : Ctx) : Set Cell := W.cells E.W C ∪ E.scratch C n

/-- The store `C`, with `wd` qubits and `n` free cells of stack, represents `r` and `w`. -/
public structure Models (A : Bounds) (wd : ℕ) {R W : Ctx} (Q : List Shape) (r : R.Val) (w : W.Val) : Prop where
  keptR : R.Kept E.R C r A.mem (E.writes C n W) (E.writes C n W)
  keptW : W.Kept E.W C w A.mem (E.writes C n W) (E.scratch C n)
  writable : ∀ {k} (v : Var W k), (v.loc E.W).Writable k
  injW : ∀ i, ∀ j < W.sizeAt i, ∀ i', ∀ j' < W.sizeAt i', site E.W C i j = site E.W C i' j' → i = i' ∧ j = j'
  stableTop : (Loc.mem E.top).Stable (E.writes C n W)
  boundTop : E.top.eval C.aregs ≤ A.mem
  na_pos : 0 < E.na
  stableQ : ∀ l ∈ E.Q, l.Stable (E.writes C n W)
  boundQ : ∀ {s} (v : Var Q s), (v.loc E.Q).base.eval C.aregs + s.size ≤ A.wires
  lengthQ : E.Q.length = Q.length
  placed : Comp.IsPlacement (numQubits Q) wd (Comp.placement (window C Q E.Q) (numQubits Q) wd)

end Env

/-- All addresses stay at most `T` with `stack` more cells and `ancillas` more qubits. -/
public structure Bounds.Within (A : Bounds) (T stack ancillas : ℕ) : Prop where
  mem : A.mem + stack ≤ T
  wires : A.wires + ancillas ≤ T

namespace Bounds

variable {A : Bounds} {T n stack anc stack' anc' : ℕ}

public theorem le_upTo : n ≤ A.upTo n := le_max_right ..

public theorem within_upTo : A.Within (A.upTo n) 0 0 :=
  ⟨le_max_of_le_left (le_max_left ..), le_max_of_le_left (le_max_right ..)⟩

public theorem Within.mono (h : A.Within T stack anc) (hs : stack' ≤ stack) (ha : anc' ≤ anc) :
    A.Within T stack' anc' :=
  ⟨(Nat.add_le_add_left hs _).trans h.mem, (Nat.add_le_add_left ha _).trans h.wires⟩

public theorem Within.raise {T' : ℕ} (h : A.Within T stack anc) (hT : T ≤ T') : A.Within T' stack anc :=
  ⟨h.mem.trans hT, h.wires.trans hT⟩

public theorem Within.upTo_le (h : A.Within T stack anc) (hn : n ≤ T) : A.upTo n ≤ T :=
  max_le (max_le (le_of_add_le_left h.mem) (le_of_add_le_left h.wires)) hn

public theorem Within.push (h : A.Within T (n + stack) anc) : (A.push n).Within T stack anc :=
  ⟨Nat.add_assoc .. ▸ h.mem, h.wires⟩

public theorem Within.fresh (h : A.Within T stack (n + anc)) : (A.fresh n).Within T stack anc :=
  ⟨h.mem, Nat.add_assoc .. ▸ h.wires⟩

end Bounds

end Crypto.Lang
