/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Crypto.Lang.Compile.Decl
import Crypto.Util.ByRecursor
import Crypto.Words.Memory

/-! # Layouts of whole programs

A layout gives each variable of the outermost contexts a home: a size computed from the level, a counter, or a stretch
of memory. The stretches follow each other from the first cell of the input on, and the stack follows them, unless it
changes places with one of them, whose size is then never computed. -/

namespace Crypto.Lang

open Asm
open Prog (Store)

/-- A literal, or the value computed into address register `t`. -/
@[expose] public def operand (td t : ℕ) : Arith → Block × AOp
  | .lit v => ([], .lit v)
  | e => (e.toA t td (t + 1), .reg t)

public theorem operand_snd (td t : ℕ) (e : Arith) :
    (∃ v, (operand td t e).2 = .lit v) ∨ (operand td t e).2 = .reg t := by
  unfold operand; split
  exacts [.inl ⟨_, rfl⟩, .inr rfl]

/-- The location of the number an operand holds. -/
@[expose, simp] public def Loc.ofOperand : AOp → Loc
  | .lit v => .lit v
  | .reg a => .areg a

eager_def
/-- The size at position `i` as an operand. -/
@[expose] public def Env.size (E : Env) (i : ℕ) : AOp :=
  match E.R.getD i (.lit 0) with
  | .areg a => .reg a
  | .lit k => .lit k
  | _ => .lit 0

eager_def
/-- Point address register 0 at the source. -/
@[expose] public def Src.ret {R W : Ctx} {m : ℕ} (p : Src R W (.vec m)) (E : Env) : Block :=
  (p.erase E).addr.assignA 0 E.nd E.na

/-- The steps for entering and leaving a guest with the names of `Θ` that reads `ℓ` words and returns `m`. -/
@[expose] public def frameSteps {Ω Ξ : Type} [Fintype Ω] (Θ : QSig Ω Ξ) (ℓ m : ℕ) (A : Bounds) : ℕ :=
  2 + ℓ + m + Prog.frameWords Θ.inW Θ.outW A.mem ℓ m

/-- The home of a variable at level `n`; the flag says whether it may be written. -/
public inductive Home (n : ℕ) : Bool → Kind → Type where
  | len {k : ℕ} (e : LenExpr) (h : e.eval n = k := by rfl) : Home n false (.nat k)
  /-- an index in an address register, zero at first -/
  | counter {k : ℕ} : Home n true (.idx (k + 1))
  /-- the next cells of memory -/
  | mem {b : Bool} {s : Shape} (size : LenExpr) (h : size.eval n = s.size) : Home n b (.data s)
  /-- the cells after all others; a stack of at most `stack` cells takes its place -/
  | beyond {s : Shape} (stack : LenExpr) : Home n true (.data s)

export Prog (memOf mem_start memFrom memFrom_memFrom memFrom_zero memFrom_memOf)

/-- The words of a bit string, at the start of the input. -/
@[simp] public theorem read_memOf_toWords {a m : ℕ} (x : BitVec m) (l : List Word) (h : a ≤ words m) :
    (Shape.vec a .one).read (memOf (toWords x ++ l)) 0 = wordsOfBits a x := by
  funext i
  have : i < words m := i.2.trans_le h
  simp [memOf, toWords, wordsOfBits, List.getElem?_append_left, this]

/-- The words of a bit string, read back from the memory that holds them. -/
public theorem read_memOf_words {m : ℕ} (x : BitVec m) :
    (Shape.vec (words m) .one).read (memOf (toWords x)) 0 = wordsOfBits _ x :=
  List.append_nil (toWords x) ▸ read_memOf_toWords x [] le_rfl

variable {n : ℕ} {b : Bool} {k : Kind} {Γ R W : Ctx} {Q : List Shape}

namespace Home

/-- The cells it takes in its place. -/
@[expose, simp] public def cells : {k : Kind} → Home n b k → ℕ
  | _, len .. | _, counter => 0
  | .data s, mem .. => s.size
  | _, beyond z => z.eval n

by_recursor
/-- Whether it has changed places with the stack. -/
@[expose, simp] public def far : {k : Kind} → Home n b k → Bool
  | _, beyond _ => true
  | _, len .. | _, counter | _, mem .. => false

/-- The largest number handled to find it. -/
@[expose] public def reach : {k : Kind} → Home n b k → ℕ
  | _, len e .. | _, mem e .. | _, beyond e => e.reach n
  | _, counter => 0

/-- Whether the variable lives in memory, and the formula for the size in its place. -/
@[expose] public def formula : {k : Kind} → Home n b k → Bool × LenExpr
  | _, len e .. => (false, e)
  | _, counter => (false, .const 0)
  | _, mem e .. | _, beyond e => (true, e)

/-- A bound on its cells and on the numbers handled to find it, monotone in the level. -/
@[expose] public def peak : {k : Kind} → Home n b k → ℕ
  | _, len e .. | _, mem e .. | _, beyond e => e.peak n
  | _, counter => 0

/-- The address, if its place is at `a` and the later variables take `rest` cells. -/
@[expose, simp] public def addr (a rest : ℕ) : {k : Kind} → Home n b k → ℕ
  | _, beyond z => a + z.eval n + rest
  | _, len .. | _, counter | _, mem .. => a

/-- The value found in `μ`, which begins at its place. -/
@[expose, simp] public def read (μ : ℕ → Word) (rest : ℕ) : {k : Kind} → Home n b k → k.Val
  | _, len .. => ()
  | _, counter => ⟨0, Nat.succ_pos _⟩
  | .data s, mem .. => s.read μ 0
  | .data s, beyond z => s.read μ (z.eval n + rest)

by_recursor eager
/-- The code that sets address register `t`, the place, and the free address after `a`. -/
@[expose] public def load (a : AOp) (t : ℕ) : {k : Kind} → Home n b k → Block × Loc × AOp
  | _, len e .. => let x := operand 0 t (e.arith (.areg 1)); (x.1, .ofOperand x.2, a)
  | _, counter => ([.atom (.aset t (.lit 0))], .areg t, a)
  | _, mem z .. | _, beyond z =>
    let x := operand 0 t ((Arith.ofAOp a).mkAdd (z.arith (.areg 1))); (x.1, .mem a, x.2)

end Home

/-- Homes for the variables of a context. -/
public abbrev Homes (n : ℕ) (b : Bool) (Γ : Ctx) : Type := Args (Home n b) Γ

namespace Homes

/-- The cells they take. -/
@[expose, simp] public def cells : {Γ : Ctx} → Homes n b Γ → ℕ
  | _, .nil => 0
  | _, .cons h σ => h.cells + cells σ

/-- The cells beyond them. -/
@[expose, simp] public def beyond : {Γ : Ctx} → Homes n b Γ → ℕ
  | _, .nil => 0
  | k :: _, .cons h σ => (bif h.far then k.size else 0) + beyond σ

/-- The bottom of the stack, the first free address being `a`. -/
@[expose, simp] public def free : {Γ : Ctx} → Homes n b Γ → ℕ → ℕ
  | _, .nil, a => a
  | _, .cons h σ, a => bif h.far then a else free σ (a + h.cells)

/-- At most one variable has changed places with the stack, which has room for `room` cells. -/
@[expose] public def Room : {Γ : Ctx} → Homes n b Γ → (room : ℕ∞) → Prop
  | _, .nil, _ => True
  | _, .cons h σ, room => bif h.far then room ≤ h.cells ∧ Room σ ⊤ else Room σ room

/-- The largest number handled to find a size. -/
@[expose] public def reach : {Γ : Ctx} → Homes n b Γ → ℕ
  | _, .nil => 0
  | _, .cons h σ => max h.reach (reach σ)

/-- A bound on the cells and on the numbers handled. -/
@[expose] public def peak : {Γ : Ctx} → Homes n b Γ → ℕ
  | _, .nil => 0
  | _, .cons h σ => h.peak + peak σ

/-- The values found in `μ`. -/
@[expose, simp] public def read : {Γ : Ctx} → Homes n b Γ → (ℕ → Word) → Γ.Val
  | _, .nil, _ => ()
  | _, .cons h σ, μ => (h.read μ (cells σ), read σ (memFrom h.cells μ))

/-- The address of a variable, the first free address being `a`. -/
@[expose, simp] public def start : {Γ : Ctx} → Homes n b Γ → ℕ → Var Γ k → ℕ
  | _, .cons h σ, a, .z => h.addr a (cells σ)
  | _, .cons h σ, a, .s v => start σ (a + h.cells) v

by_recursor eager
/-- The code, the locations and the next free address. -/
@[expose] public def load : {Γ : Ctx} → Homes n b Γ → AOp → ℕ → Block × List Loc × AOp
  | _, .nil, a, _ => ([], [], a)
  | _, .cons h σ, a, t =>
    let x := h.load a t
    let y := load σ x.2.2 (t + 1)
    (x.1 ++ y.1, (bif h.far then .mem y.2.2 else x.2.1) :: y.2.1, bif h.far then a else y.2.2)

public theorem cells_le_peak (σ : Homes n b Γ) : σ.cells ≤ σ.peak := by
  induction σ with
  | nil => rfl
  | cons h _ ih =>
    refine Nat.add_le_add ?_ ih
    cases h; exacts [Nat.zero_le _, le_rfl, ‹_ = _›.ge.trans (LenExpr.eval_le_peak ..), LenExpr.eval_le_peak ..]

public theorem reach_le_peak (σ : Homes n b Γ) : σ.reach ≤ σ.peak := by
  induction σ with
  | nil => rfl
  | cons h _ ih =>
    exact max_le (le_add_right (by cases h <;> first | exact LenExpr.reach_le_peak .. | rfl)) (le_add_left ih)

public theorem Room.mono {σ : Homes n b Γ} {room room' : ℕ∞} (h : σ.Room room) (le : room' ≤ room) : σ.Room room' := by
  induction σ with
  | nil => trivial
  | cons x _ ih => cases x <;> first | exact ih h | exact ⟨le.trans h.1, h.2⟩

/-- With unbounded room every variable is in its place. -/
public theorem Room.near {σ : Homes n b Γ} (h : σ.Room ⊤) :
    σ.beyond = 0 ∧ (∀ a, σ.free a = a + σ.cells) ∧ ∀ {k} (v : Var Γ k), (σ.get v).far = false := by
  induction σ with
  | nil => exact ⟨rfl, fun _ => rfl, nofun⟩
  | cons x _ ih =>
    cases x
    case beyond => exact absurd h.1 (by simp)
    all_goals exact ⟨(Nat.zero_add _).trans (ih h).1, fun _ => ((ih h).2.1 _).trans (Nat.add_assoc ..),
      fun | .z => rfl | .s v => (ih h).2.2 v⟩

public theorem room_of_readOnly (σ : Homes n false Γ) : σ.Room ⊤ := by
  induction σ with
  | nil => trivial
  | cons x _ ih => cases x <;> exact ih

theorem load_congr {n' : ℕ} {Γ' : Ctx} (σ : Homes n b Γ) (σ' : Homes n' b Γ')
    (same : σ.toList (fun h => (h.formula, h.far)) = σ'.toList fun h => (h.formula, h.far)) :
    Γ.length = Γ'.length ∧ ∀ a t, σ.load a t = σ'.load a t := by
  induction σ generalizing Γ' with
  | nil => cases σ' <;> first | exact ⟨rfl, fun _ _ => rfl⟩ | cases same
  | cons v σ ih =>
    cases σ' with
    | nil => cases same
    | cons v' σ' =>
      obtain ⟨one, rest⟩ := List.cons.inj same
      have first (a t) : v.load a t = v'.load a t := by cases v <;> cases v' <;> cases one <;> rfl
      exact ⟨congrArg (· + 1) (ih σ' rest).1,
        fun a t => by simp only [load, first, (ih σ' rest).2, (Prod.mk.inj one).2]⟩

end Homes

public theorem Homes.read_len {n k : ℕ} {Γ : Ctx} (e : LenExpr) (h : e.eval n = k) (σ : Homes n false Γ) (μ) :
    Homes.read (.cons (.len e h) σ) μ = ((), σ.read μ) := by
  simp

public theorem Homes.start_succ {n a ℓ : ℕ} {Γ : Ctx} {k : Kind} (σ : Homes n true Γ) {u : Var Γ (.vec ℓ)}
    {v : Var Γ k} (h : v.ix = u.ix + 1) (hu : (σ.get u).far = false) (hv : (σ.get v).far = false) :
    σ.start a v = σ.start a u + ℓ := by
  induction σ generalizing a with
  | nil => cases u
  | cons x σ ih =>
    cases v with
    | z => cases h
    | s v =>
      cases u with
      | s u => exact ih (Nat.succ.inj h) hu hv
      | z => rcases v with _ | _ <;> rcases σ with _ | ⟨y, _⟩ <;> cases x <;> cases y <;> simp_all

/-- The homes of the outermost variables: `R`, which includes the input, then `W`; the stack may take `room` cells. -/
public structure Layout (n : ℕ) (R W : Ctx) (room : ℕ∞ := ⊤) : Type where
  r : Homes n false R
  w : Homes n true W
  roomy : w.Room room := by trivial

namespace Layout

variable {room : ℕ∞} (L : Layout n R W room) (o : ℕ) (Q : List Shape)

/-! The memory starts at address `o`; the qubits, if any, are one variable. Address register 0 points at the result and
1 to 4 hold the parameters, so the layout takes those from 5 on. -/

eager_def
/-- The code that computes the sizes and addresses. -/
@[expose] public def block : Block :=
  (L.r.load (.lit o) 5).1 ++ (L.w.load (L.r.load (.lit o) 5).2.2 (5 + R.length)).1

eager_def
/-- The environment it establishes. -/
@[expose] public def env : Env :=
  let x := L.r.load (.lit o) 5
  let y := L.w.load x.2.2 (5 + R.length)
  ⟨x.2.1, y.2.1, Q.map fun _ => .mem (.lit 0), y.2.2, 0, 5 + R.length + W.length⟩

/-- What the code of the layout depends on. -/
@[expose] public def formulas : List ((Bool × LenExpr) × Bool) × List ((Bool × LenExpr) × Bool) :=
  (L.r.toList fun h => (h.formula, h.far), L.w.toList fun h => (h.formula, h.far))

/-- Layouts with the same formulas have the same code, whatever the levels. -/
public theorem code_congr {n' : ℕ} {R' W' : Ctx} {room'} {L : Layout n R W room} {L' : Layout n' R' W' room'}
    (same : L.formulas = L'.formulas) (o : ℕ) :
    L.block o = L'.block o ∧ ∀ Q Q' : List Shape, Q.length = Q'.length → L.env o Q = L'.env o Q' := by
  obtain ⟨sizes, read⟩ := Homes.load_congr L.r L'.r (congrArg Prod.fst same)
  obtain ⟨areas, written⟩ := Homes.load_congr L.w L'.w (congrArg Prod.snd same)
  refine ⟨by simp only [block, sizes, read, written], fun Q Q' wires => ?_⟩
  simp only [env, sizes, read, areas, written, List.map_const', wires]

/-- The end of the layout. -/
@[expose] public def top : ℕ := o + L.r.cells + L.w.cells

/-- The cells of the writable variables and of a stack of `stack` cells. -/
public abbrev workspace (stack : ℕ) : Set ℕ := Set.Ico (o + L.r.cells) (L.top o + L.w.beyond + stack)

/-- The bounds on addresses. -/
@[expose] public def bounds : Bounds := ⟨L.top o + L.w.beyond, numQubits Q⟩

public theorem workspace_eq (L : Layout n R W) (stack : ℕ) :
    L.workspace o stack = Set.Ico (o + L.r.cells) (L.top o + stack) := by
  rw [workspace, L.roomy.near.1, Nat.add_zero]

public theorem bounds_mem (L : Layout n R W) : (L.bounds o Q).mem = L.top o := congrArg (_ + ·) L.roomy.near.1

/-- The largest number that `block` handles. -/
@[expose] public def reach : ℕ := max (L.top o) (max L.r.reach L.w.reach)

public theorem reach_le_peak : L.reach o ≤ o + L.r.peak + L.w.peak := by
  have := L.r.cells_le_peak; have := L.w.cells_le_peak; have := L.r.reach_le_peak; have := L.w.reach_le_peak
  simp only [reach, top]; omega

/-- The steps of `block`. -/
@[expose] public def cost : ℕ := (L.block o).cost (L.reach o)

/-- The address of a writable variable. -/
@[expose, simp] public def addr (v : Var W k) : ℕ := L.w.start (o + L.r.cells) v

/-- The value of `R` in the memory `μ`. -/
public abbrev readR (μ : ℕ → Word) : R.Val := L.r.read μ

/-- The value of `W` in the memory `μ`. -/
public abbrev readW (μ : ℕ → Word) : W.Val := L.w.read (memFrom L.r.cells μ)

/-- The store is laid out and represents `r`, `w`. -/
public structure Ready (stack wd : ℕ) (C : Store) (r : R.Val) (w : W.Val) : Prop where
  models : (L.env o Q).Models C stack (L.bounds o Q) wd Q r w
  base : ∀ {s} (v : Var W (.data s)), (v.loc (L.env o Q).W).base.eval C.aregs = L.addr o v
  inMem : ∀ {s} (v : Var W (.data s)), ∃ c, v.loc (L.env o Q).W = .mem c
  params : ∀ a < 5, a ≠ 0 → (.addr, a) ∉ (L.env o Q).writes C stack W
  mem : ∀ a, (.mem, a) ∈ (L.env o Q).writes C stack W → a ∈ L.workspace o stack
  window : Comp.placement (window C Q (L.env o Q).Q) (numQubits Q) wd = Comp.placement id (numQubits Q) wd

end Layout

end Crypto.Lang
