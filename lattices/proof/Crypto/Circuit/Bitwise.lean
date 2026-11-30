/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Crypto.Circuit.Basic
public import Crypto.Lang.Proc

/-! # Bitwise gates on registers and classical words; the AND ladder -/

namespace Crypto.Lang

variable {Ω Ξ : Type} {Θ : QSig Ω Ξ} {n : ℕ}

public section

open Lean Meta in
/-- `splice_slice`, whatever the form of the bound. -/
simproc [simp, den] spliceSlice (splice _ _ (slice _ _ _ _)) := fun e => do
  let_expr splice α n o l f g := e | return .continue
  let_expr slice _ _ o' _ h f' := g | return .continue
  unless ← withReducible (isDefEq o o' <&&> isDefEq f f') do return .continue
  return .done { expr := f, proof? := mkApp6 (mkConst ``splice_slice) α n o l h f }

end

theorem forall_lt_succ (P : Fin n → Prop) [DecidablePred P] (i : Fin n) :
    decide (∀ j : Fin n, j.1 < i + 1 → P j) = (decide (∀ j : Fin n, j.1 < i → P j) && decide (P i)) := by
  simp only [Nat.lt_succ_iff_lt_or_eq, ← Fin.ext_iff, or_imp, forall_and, forall_eq, Bool.decide_and]

namespace Circ

/-- `y := y ⊕ x` -/
@[expose] public circuit xorVec {n : ℕ} (size n) (wire y x : vec n) :=
  for b in y, a in x do CNOT a b

/-- `y := ¬y` -/
@[expose] public circuit notVec {n : ℕ} (size n) (wire y : vec n) :=
  for b in y do X b

/-- `y := y ⊕ v` for the low bits of a classical word. -/
@[expose] public circuit xorWord {n : ℕ} (h : n ≤ 64 := by index_bound) (size n) (in v : word) (wire y : vec n) :=
  for b in y, i in range n do
    if (v >>> i) &&& 1 ≠ 0 then X b

/-- `t := t ⊕ (x ∧ y)` -/
@[expose] public circuit andVec {n : ℕ} (size n) (wire t x y : vec n) :=
  for c in t, a in x, b in y do CCX a b c

/-- `t := t ⊕ (x ∨ y)` -/
@[expose] public circuit orVec {n : ℕ} (size n) (wire t x y : vec n) :=
  for c in t, a in x, b in y do
    CNOT a c; CNOT b c; CCX a b c

/-- `t := t ⊕ c` -/
@[expose] public circuit copyBit (wire t : qubit) (wire c : vec 1) :=
  CNOT c[0] t

/-- `t := t ⊕ (x ∧ v)` for a classical word `v`. -/
@[expose] public circuit andWord {n : ℕ} (h : n ≤ 64 := by index_bound) (size n) (in v : word) (wire t x : vec n) :=
  for b in t, a in x, i in range n do
    if (v >>> i) &&& 1 ≠ 0 then CNOT a b

/-- `t := t ⊕ x ⊕ y` -/
@[expose] public circuit xorVec₂ {n : ℕ} (size n) (wire t x y : vec n) :=
  for c in t, a in x, b in y do
    CNOT a c; CNOT b c

/-- `t := t ⊕ (¬x ∧ y)` -/
@[expose] public circuit andNotVec {n : ℕ} (size n) (wire t x y : vec n) :=
  for c in t, a in x, b in y do
    CNOT b c; CCX a b c

/-- `t := t ⊕ [x ≠ 0]` -/
@[expose] public circuit nonzero {n : ℕ} (size n) (wire t : qubit) (wire c : vec (n + 1)) (wire x : vec n) :=
  X c[0]
  for u in c[0 ..+ n], v in c[1 ..+ n], a in x do
    CNOT u v; CCX u a v
  CNOT c[n] t; X t

variable (F : Θ.QOracle)

@[simp, den] public theorem perm_xorVec (r q) : (xorVec (n := n)).perm F r q = (fun i => q.1 i ^^ q.2.1 i, q.2.1, ()) :=
  foldl_entry (·, q.2.1, ()) (fun i b => b ^^ q.2.1 i) (fun _ _ => by run_proc []) q.1

@[simp, den] public theorem perm_notVec (r q) : (notVec (n := n)).perm F r q = (fun i => !q.1 i, ()) :=
  foldl_entry (·, ()) (fun _ b => !b) (fun _ _ => by run_proc []) q.1

theorem shiftRight_and_one_eq_zero (v : Word) (i : ℕ) : (v >>> i &&& 1 = 0) ↔ v.getLsbD i = false := by
  rw [shiftRight_and_one]; exact bitW_eq_zero

@[simp, den] public theorem perm_xorWord (h r q) :
    (xorWord (n := n) h).perm F r q = (fun i => q.1 i ^^ r.2.1.getLsbD i, ()) :=
  foldl_entry (·, ()) (fun i b => b ^^ r.2.1.getLsbD i) (fun _ i => by
    run_proc [shiftRight_and_one_eq_zero]; cases r.2.1.getLsbD i <;> simp) q.1

variable (t x y : Fin n → Bool) (v : Word)

@[den] public theorem perm_andVec : andVec.perm F {} (t, x, y, ()) = (fun i => t i ^^ (x i && y i), x, y, ()) :=
  foldl_entry (·, x, y, ()) (fun i b => b ^^ (x i && y i)) (fun _ _ => by run_proc []) t

@[den] public theorem perm_orVec : orVec.perm F {} (t, x, y, ()) = (fun i => t i ^^ (x i || y i), x, y, ()) :=
  foldl_entry (·, x, y, ()) (fun i b => b ^^ (x i || y i))
    (fun _ _ => by run_proc [show ∀ t a b, (t ^^ a ^^ b ^^ (a && b)) = (t ^^ (a || b)) by decide]) t

@[den] public theorem perm_andWord (h) :
    (andWord h).perm F ((), v, ()) (t, x, ()) = (fun i => t i ^^ (x i && v.getLsbD i), x, ()) :=
  foldl_entry (·, x, ()) (fun i b => b ^^ (x i && v.getLsbD i)) (fun _ i => by
    run_proc [shiftRight_and_one_eq_zero]; cases v.getLsbD i <;> simp) t

@[den] public theorem perm_xorVec₂ : xorVec₂.perm F {} (t, x, y, ()) = (fun i => t i ^^ (x i ^^ y i), x, y, ()) :=
  foldl_entry (·, x, y, ()) (fun i b => b ^^ (x i ^^ y i)) (fun _ _ => by run_proc [Bool.xor_assoc]) t

@[den] public theorem perm_andNotVec :
    andNotVec.perm F {} (t, x, y, ()) = (fun i => t i ^^ (!x i && y i), x, y, ()) :=
  foldl_entry (·, x, y, ()) (fun i b => b ^^ (!x i && y i))
    (fun _ _ => by run_proc [show ∀ t a b, (t ^^ b ^^ (a && b)) = (t ^^ (!a && b)) by decide]) t

public theorem perm_nonzero (b : Bool) : ∃ c,
    nonzero.perm F {} (b, fun _ => false, x, ()) = (b ^^ decide (x ≠ fun _ => false), c, x, ()) := by
  run_proc [nonzero, splice_slice, splice_update_slice]
  rw [foldl_ladder (·, x, ()) (fun k => decide (∀ j : Fin n, j.1 < k → x j = false)) (fun c i hc hc' => by
    simp only [slice, Nat.zero_add, hc, hc', forall_lt_succ]
    cases x i <;> simp) (fun j => by simp only [Function.update_apply, Fin.ext_iff]; simp)]
  exact ⟨_, congrArg (·, _) (by simp only [funext_iff, ne_eq, decide_not]; simp)⟩

end Circ

end Crypto.Lang
