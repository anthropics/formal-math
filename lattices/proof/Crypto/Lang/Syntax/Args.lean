/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Crypto.Lang.Syntax.Entries
public import Mathlib.Data.List.ReduceOption
import Crypto.Util.ByRecursor

/-! # Arguments of calls and loops

Arguments are passed by reference; writable ones overlap nothing else and wires are distinct (`Actuals.Apart`). -/

namespace Crypto.Lang

variable {R W R' W' : Ctx} {Q Q' : List Shape} {n : ℕ}

/-- The cells `lo, …, lo + len - 1` of the variable at position `root`. -/
public structure Span : Type where
  (root lo len : ℕ)

/-- No common cell. -/
@[expose, simp] public def Span.Apart (a b : Span) : Prop :=
  a.root ≠ b.root ∨ a.lo + a.len ≤ b.lo ∨ b.lo + b.len ≤ a.lo

public theorem Span.Apart.symm {a b : Span} (h : a.Apart b) : b.Apart a := by
  simp only [Apart] at *; omega

public theorem Span.apart_of_root {a b : Span} (h : a.root.beq b.root = false) : a.Apart b :=
  .inl (Nat.ne_of_beq_eq_false h)

/-- The span holds cell `j` of variable `i`. -/
public abbrev Span.Has (a : Span) (i j : ℕ) : Prop := i = a.root ∧ a.lo ≤ j ∧ j < a.lo + a.len

/-- The cells of a place. -/
@[expose, simp] public def Place.span {Γ : Ctx} {k : Kind} (r : R.Val) (w : W.Val) (p : Place R W Γ k) : Span :=
  ⟨p.v.ix, p.path.offset r w, k.size⟩

by_recursor
/-- The writable cells a source reads, if any. -/
@[expose, simp] public def Src.span (r : R.Val) (w : W.Val) : {k : Kind} → Src R W k → Option Span
  | _, .w p => some (p.span r w)
  | _, _ => none

/-- The qubits of a wire place. -/
public abbrev Wires.span {s : Shape} (r : R.Val) (w : W.Val) (p : Wires R W Q s) : Span :=
  ⟨p.v.ix, p.path.offset r w, s.size⟩

by_recursor
/-- The caller's qubit that is the callee's qubit `j`. -/
@[expose, simp] public def Args.window (r : R.Val) (w : W.Val) : {Q' : List Shape} → Args (Wires R W Q) Q' → ℕ → ℕ
  | _, nil, j => j
  | s :: _, cons p σ, j => if j < s.size then p.first r w + j else σ.window r w (j - s.size)

by_recursor
/-- Write values back to places, whose indices are evaluated at `r`, `w₀`. -/
@[expose, simp] public def Args.put (r : R.Val) (w₀ : W.Val) :
    {Γ : Ctx} → Args (Place R W W) Γ → Γ.Val → W.Val → W.Val
  | _, nil, _, w => w
  | _, cons p σ, x, w => σ.put r w₀ x.2 (p.put r w₀ w x.1)

/-- The actual parameters for a callee with contexts `R'`, `W'`, `Q'`. -/
public structure Actuals (R W : Ctx) (Q : List Shape) (R' W' : Ctx) (Q' : List Shape) : Type 1 where
  r : Args (Src R W) R'
  w : Args (Place R W W) W'
  q : Args (Wires R W Q) Q' := by exact .nil

/-- Writable arguments overlap neither each other nor a read argument; wires are distinct. -/
@[expose, simp, implicit_reducible]
public def Actuals.Apart (σ : Actuals R W Q R' W' Q') (r : R.Val) (w : W.Val) : Prop :=
  (σ.w.toList (Place.span r w)).Pairwise Span.Apart ∧ (σ.q.toList (Wires.span r w)).Pairwise Span.Apart ∧
    ∀ a ∈ (σ.r.toList (Src.span r w)).reduceOption, ∀ b ∈ σ.w.toList (Place.span r w), a.Apart b

by_recursor
/-- The entry visited in round `i`, counting up or down. -/
@[expose, simp] public def dir : (up : Bool) → Fin n → Fin n
  | true, i => i
  | false, i => i.rev

/-- The step to the entry visited in round `i`. -/
public abbrev Stride.at {s : Shape} (z : Stride R W n s) (up : Bool) (i : Fin n) : Step R W (.vec n s) s :=
  .elem (Num.lit (dir up i) (dir up i).2) z

/-- A path in a loop of `n` rounds: fixed, or a cursor over the entries of a vector. -/
public inductive Walk (R W : Ctx) (n : ℕ) (k₀ : Kind) : Kind → Type 1 where
  | fix {k : Kind} (p : Path R W k₀ k) : Walk R W n k₀ k
  | cur {s : Shape} (up : Bool) (p : Path R W k₀ (.data (.vec n s))) (z : Stride R W n s) : Walk R W n k₀ (.data s)

section
variable {Γ : Ctx} {k₀ k : Kind} {s : Shape}

by_recursor
/-- The path in round `i`. -/
@[expose, simp] public def Walk.at (i : Fin n) : {k : Kind} → Walk R W n k₀ k → Path R W k₀ k
  | _, fix p => p
  | _, cur up p z => p.snoc (z.at up i)

by_recursor
/-- The kind of what it ranges over in all rounds. -/
@[expose, simp, implicit_reducible] public def Walk.kind : {k : Kind} → Walk R W n k₀ k → Kind
  | k, fix _ => k
  | .data s, cur .. => .data (.vec n s)

/-- The path to what it ranges over in all rounds. -/
@[expose, simp] public def Walk.whole : (a : Walk R W n k₀ k) → Path R W k₀ a.kind
  | fix p | cur _ p _ => p

/-- A place of `Γ` as an argument of a loop. -/
public structure PlaceArg (R W Γ : Ctx) (n : ℕ) (k : Kind) : Type 1 where
  {kind : Kind}
  v : Var Γ kind
  walk : Walk R W n kind k

/-- Wires as an argument of a loop. -/
public structure WireArg (R W : Ctx) (Q : List Shape) (n : ℕ) (s : Shape) : Type 1 where
  {shape : Shape}
  v : Var Q shape
  walk : Walk R W n (.data shape) (.data s)

/-- The same in all rounds. -/
public abbrev PlaceArg.fix (p : Place R W Γ k) : PlaceArg R W Γ n k := ⟨p.v, .fix p.path⟩

@[inherit_doc PlaceArg.fix] public abbrev WireArg.fix (p : Wires R W Q s) : WireArg R W Q n s := ⟨p.v, .fix p.path⟩

/-- The entries of a vector, counting up or down. -/
public abbrev PlaceArg.cur (up : Bool) (p : Place R W Γ (.data (.vec n s))) (z : Stride R W n s) :
    PlaceArg R W Γ n (.data s) :=
  ⟨p.v, .cur up p.path z⟩

@[inherit_doc PlaceArg.cur]
public abbrev WireArg.cur (up : Bool) (p : Wires R W Q (.vec n s)) (z : Stride R W n s) : WireArg R W Q n s :=
  ⟨p.v, .cur up p.path z⟩

by_recursor
/-- The argument in round `i`. -/
@[expose, simp] public def PlaceArg.at (i : Fin n) : PlaceArg R W Γ n k → Place R W Γ k
  | ⟨v, a⟩ => ⟨v, a.at i⟩

by_recursor
@[expose, simp, inherit_doc PlaceArg.at] public def WireArg.at (i : Fin n) : WireArg R W Q n s → Wires R W Q s
  | ⟨v, a⟩ => ⟨v, a.at i⟩

/-- What it ranges over in all rounds. -/
public abbrev PlaceArg.whole (a : PlaceArg R W Γ n k) : Place R W Γ a.walk.kind := ⟨a.v, a.walk.whole⟩

end

/-- A writable argument of a loop. -/
public abbrev WriteArg (R W : Ctx) : ℕ → Kind → Type 1 := PlaceArg R W W

/-- A read argument of a loop: fixed, a place of either context, or the number of the round. -/
public inductive ReadArg (R W : Ctx) (n : ℕ) : Kind → Type 1 where
  | fix {k : Kind} (p : Src R W k) : ReadArg R W n k
  | inR {k : Kind} (a : PlaceArg R W R n k) : ReadArg R W n k
  | inW {k : Kind} (a : PlaceArg R W W n k) : ReadArg R W n k
  /-- `small`: kept in a data register -/
  | index (up : Bool := true) (small : Bool := false) (fits : small → n < 2 ^ 64 := by simp) : ReadArg R W n (.idx n)

by_recursor
@[expose, simp, inherit_doc PlaceArg.at] public def ReadArg.at (i : Fin n) : {k : Kind} → ReadArg R W n k → Src R W k
  | _, fix p => p
  | _, inR a => .r (a.at i)
  | _, inW a => .w (a.at i)
  | _, index up _ _ => .idx (dir up i)

/-- The arguments of a loop of `n` rounds whose body has contexts `R'`, `W'`, `Q'`. -/
public structure LoopArgs (R W : Ctx) (Q : List Shape) (n : ℕ) (R' W' : Ctx) (Q' : List Shape) : Type 1 where
  r : Args (ReadArg R W n) R'
  w : Args (WriteArg R W n) W'
  q : Args (WireArg R W Q n) Q' := by exact .nil

/-- The actual parameters of round `i`. -/
@[expose, simps] public def LoopArgs.at (σ : LoopArgs R W Q n R' W' Q') (i : Fin n) : Actuals R W Q R' W' Q' :=
  ⟨σ.r.map (ReadArg.at i), σ.w.map (PlaceArg.at i), σ.q.map (WireArg.at i)⟩

/-- A call as a loop of one round. -/
@[expose, simp] public def Actuals.once (σ : Actuals R W Q R' W' Q') : LoopArgs R W Q 1 R' W' Q' :=
  ⟨σ.r.map .fix, σ.w.map .fix, σ.q.map .fix⟩

@[simp] public theorem Actuals.once_at (σ : Actuals R W Q R' W' Q') (i : Fin 1) : σ.once.at i = σ := by
  simp only [once, LoopArgs.at]
  congr 1 <;> exact (Args.map_map _ fun _ _ => rfl).trans (Args.map_id _)

public theorem LoopArgs.eq_nil (σ : LoopArgs R W Q n R' W' Q') (h : Q = []) : Q' = [] := by
  obtain ⟨-, -, _ | ⟨a, -⟩⟩ := σ
  exacts [rfl, absurd h a.v.ne_nil]

public theorem Actuals.eq_nil (σ : Actuals R W Q R' W' Q') : Q = [] → Q' = [] := σ.once.eq_nil

end Crypto.Lang
