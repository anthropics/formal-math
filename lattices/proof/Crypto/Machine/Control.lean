/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Crypto.Machine.CallCost
import Mathlib.Data.List.GetD

/-! # Control states, field by field: what going on, a call, a return and a write do to them -/

namespace Crypto.Prog

variable {Ω₀ Ξ₀ χ : Type}

/-- The first activation of guest `A` of `a`, on `k` qubits from `top` and store number `store`. -/
public abbrev Act.guest (a : Act Ω₀ Ξ₀) {Ω' Ξ' : Type} (ar : Arity Ω' Ξ') (A : Prog Ω' Ξ')
    (h : Ω' → Binding a.Ω a.Ξ a.Ω) (hq : Ξ' → Binding a.Ω a.Ξ a.Ξ) (buf top k store : ℕ) : Act Ω₀ Ξ₀ :=
  ⟨A, 0, (top + ·), k, store, fun o => a.link a.names buf (ar.inLen o) (ar.outLen o) (h o),
    fun o => a.link a.qnames buf (ar.inLen (ar.emb o)) (ar.outLen (ar.emb o)) (hq o)⟩

/-- An activation of the outermost program: the first store, every name the oracle of that name. -/
public abbrev Act.root (P : Prog Ω₀ Ξ₀) (pc : ℕ) (win : ℕ → ℕ) (w : ℕ) : Act Ω₀ Ξ₀ :=
  ⟨P, pc, win, w, 0, .oracle, .oracle⟩

theorem fp_getD_le (l : List Store) (i : ℕ) : (l.getD i {}).fp ≤ (l.map Store.fp).sum := by
  rcases Nat.lt_or_ge i l.length with hi | hi
  · rw [List.getD_eq_getElem _ _ hi]
    exact List.le_sum_of_mem (List.mem_map_of_mem (List.getElem_mem hi))
  · rw [List.getD_eq_default _ _ hi]; simp [Store.fp]

namespace Control

variable (c : Control Ω₀ Ξ₀ χ) (C : Store) (t : ℕ) (h : Act Ω₀ Ξ₀) (dst bits k m i buf : ℕ) (new : List Store)
  (p : StackFrame Ω₀ Ξ₀) (ws : List Word)

/-- The qubits of all guests that have not returned. -/
@[expose] public def qubits : ℕ := (c.stack.map (·.qubits)).sum

/-- The stores of all guests that have not returned. -/
@[expose] public def guests : ℕ := (c.stack.map (·.stores)).sum

/-- The space that the stack frames hold, stores aside. -/
@[expose] public def held : ℕ := (c.stack.map fun p => p.qubits + p.record).sum

/-- The words that the stack frames will write when they return. -/
@[expose] public def owed : ℕ := (c.stack.map fun p => words p.bits).sum

/-- The live stores are the first one and those that the stack frames record. -/
@[expose] public def Balanced : Prop := c.stores.length = c.guests + 1

@[ext] public theorem ext {c d : Control Ω₀ Ξ₀ χ} (a : c.a = d.a) (stack : c.stack = d.stack)
    (stores : c.stores = d.stores) (side : c.side = d.side) : c = d := by
  cases c; cases d; cases a; cases stack; cases stores; cases side; rfl

@[simp] public theorem advance_a : (c.advance C t).a = c.a.goto t := rfl
@[simp] public theorem advance_stack : (c.advance C t).stack = c.stack := rfl
@[simp] public theorem advance_stores : (c.advance C t).stores = c.stores.set c.a.store C := rfl
@[simp] public theorem advance_qubits : (c.advance C t).qubits = c.qubits := rfl
@[simp] public theorem push_a : (c.push h dst bits new k m).a = h := rfl
@[simp] public theorem push_stack :
    (c.push h dst bits new k m).stack = ⟨c.a, dst, bits, new.length, k, m⟩ :: c.stack := rfl
@[simp] public theorem push_stores : (c.push h dst bits new k m).stores = c.stores ++ new := rfl
@[simp] public theorem push_qubits : (c.push h dst bits new k m).qubits = k + c.qubits := rfl
@[simp] public theorem write_a : (c.write i buf ws).a = c.a := rfl
@[simp] public theorem write_stack : (c.write i buf ws).stack = c.stack := rfl
@[simp] public theorem write_stores : (c.write i buf ws).stores = c.stores.modify i (·.write buf ws) := rfl
@[simp] public theorem write_side : (c.write i buf ws).side = c.side := rfl
@[simp] public theorem write_qubits : (c.write i buf ws).qubits = c.qubits := rfl
@[simp] public theorem pop_a : (c.pop p).a = p.caller.goto (p.caller.pc + 1) := rfl
@[simp] public theorem pop_stack : (c.pop p).stack = c.stack.tail := rfl

/-- After a return: the stores that remain, the caller's with the result. -/
public theorem pop_stores : (c.pop p).stores = (c.stores.take (c.stores.length - p.stores)).set p.caller.store
    (((c.stores.take (c.stores.length - p.stores)).getD p.caller.store {}).write p.dst
      (toWords (c.C.result p.bits))) := rfl

variable {c p} in
public theorem pop_qubits {st : List (StackFrame Ω₀ Ξ₀)} (e : c.stack = p :: st) :
    (c.pop p).qubits + p.qubits = c.qubits := by
  simp [qubits, e, Nat.add_comm]

variable {c} in
/-- The store just written is the running one, if its number is in range. -/
public theorem advance_C (hc : c.a.store < c.stores.length) : (c.advance C t).C = C := by
  simp [Control.C, hc]

/-- The running store is one of those counted. -/
public theorem fp_C_le : c.C.fp ≤ c.fp := (fp_getD_le ..).trans (Nat.le_add_right ..)

/-- The qubits of the guests are counted. -/
public theorem qubits_le_fp : c.qubits ≤ c.fp :=
  (List.sum_le_sum fun _ _ => Nat.le_add_right ..).trans (Nat.le_add_left ..)

variable {c p}

public theorem Balanced.stores_ne_nil (hc : c.Balanced) : c.stores ≠ [] :=
  List.ne_nil_of_length_eq_add_one hc

public theorem Balanced.advance (hc : c.Balanced) : (c.advance C t).Balanced := by
  simpa [Balanced, guests] using hc

public theorem Balanced.write (hc : c.Balanced) : (c.write i buf ws).Balanced := by
  simpa [Balanced, guests] using hc

public theorem Balanced.push (hc : c.Balanced) : (c.push h dst bits new k m).Balanced := by
  simp only [Balanced, guests, push_stores, push_stack, List.length_append, List.map_cons, List.sum_cons] at *; omega

public theorem Balanced.pop (hc : c.Balanced) {st : List (StackFrame Ω₀ Ξ₀)} (e : c.stack = p :: st) :
    (c.pop p).Balanced := by
  simp only [Balanced, guests, pop_stores, pop_stack, e, List.length_set, List.length_take, List.map_cons,
    List.sum_cons, List.tail_cons] at *
  omega

end Control

end Crypto.Prog
