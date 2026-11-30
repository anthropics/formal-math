/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import CryptoConsistency.Simulation.Interpreter.Instructions
import Crypto.Words.WriteAt

/-! # What the command for an instruction must do (`Simulates`); the plain instructions (`simulates_plain`) -/

namespace Crypto.Complexity.Interpreter

open Commands Cmd Flat
open Function (update update_apply)

variable {X : Type}

/-- Given the reply `m`, the command for `ι` leads from the state for `s` to that for its successor. If the successor
has size `Z`, the size grows by two blocks of that size at most; the turns are those for the cells moved and for the
window of the successor. -/
@[expose] public def Simulates (Z : ℕ) (x : X) (s : Flat.State) (m : Bool) (ι : Instruction) : Prop :=
  let last := encode { pc := x, taken := ι.taken s } (ι.act s m)
  SizeLe Z last → Grows numSize (2 * (Z + 1)) (effect ι) (encode { pc := x, reply := m } s) last
    (ι.moved s + (ι.act s m).win.w)

variable {x : X} {v : Flags X} {s : Flat.State} {u : ℕ}

/-- A change of store `u` changes its three tables. -/
public theorem encode_upd (f : Prog.Store → Prog.Store) : encode v (s.upd u f) = { encode v s with
    tab := update (update (update (tables s) (.mem u) (wordTab (f (s.store u)).mem)) (.areg u) (f (s.store u)).aregs)
      (.dreg u) (wordTab (f (s.store u)).regs) } := by
  refine NumState.ext rfl rfl (funext fun t => ?_) rfl rfl rfl rfl
  cases t <;> simp [tables, Flat.State.upd, update_apply] <;> split <;> rfl

/-- The tables of store `u` are named by the state, so that writing them back is seen to change nothing. -/
theorem tables_store (u : ℕ) : (s.store u).aregs = tables s (.areg u) ∧
    wordTab (s.store u).regs = tables s (.dreg u) ∧ wordTab (s.store u).mem = tables s (.mem u) ∧
    (∀ d, tables s (.dreg u) d = ((s.store u).regs d).toNat) ∧ ∀ a, tables s (.mem u) a = ((s.store u).mem a).toNat :=
  ⟨rfl, rfl, rfl, fun _ => rfl, fun _ => rfl⟩

theorem wordTab_update (M : ℕ → Word) (a : ℕ) (w : Word) : wordTab (update M a w) = update (wordTab M) a w.toNat :=
  Function.comp_update BitVec.toNat ..

/-- The instructions that neither call, return nor load a long number: they change at most one entry of a store. -/
@[expose] public def plain : Instruction → Bool
  | .atom _ (.ald ..) | .call .. | .qcall .. | .enter .. | .ret .. => false
  | _ => true

/-- The command for a plain instruction is a line, which evaluates to the next state. -/
theorem eval_effect {ι : Instruction} (h : plain ι = true) (m : Bool) :
    (effect ι).eval nums (encode { pc := x, reply := m } s) = encode { pc := x, taken := ι.taken s } (ι.act s m) := by
  cases ι with
  | atom u a =>
    rw [Instruction.act, encode_upd]
    cases a
    case ald => cases h
    all_goals simp [effect, eval, eval_tidy, scratchRegs, Prog.Atom.act, writeAt_single_eq_update, wordTab_update,
      Instruction.taken, tables_store u, Function.update_comm, -BitVec.toNat_ofNat]
  | measure u =>
    rw [Instruction.act, encode_upd]
    cases m <;> simp [effect, eval, eval_tidy, scratchRegs, writeAt_single_eq_update, wordTab_update,
      Instruction.taken, tables_store u, numbers]
  | jmp | qgate => simp [effect, eval_tidy, Instruction.act, Instruction.taken]
  | aje u | jz u =>
    simp [effect, eval, eval_tidy, scratchRegs, Instruction.act, Instruction.taken, tables, BitVec.toNat_eq]
  | _ => cases h

/-- The plain instructions do what the flat machine does. -/
public theorem simulates_plain {ι : Instruction} (h : plain ι = true) {Z m} : Simulates Z x s m ι := fun _ =>
  have line : (effect ι : Command X).loopFree = true := by
    rcases ι with ⟨_, _ | _⟩ | _ <;> simp_all [plain, effect, loopFree]
  (Grows.loopFree line).as (Nat.zero_le _) (Nat.zero_le _) (eval_effect h _)

end Crypto.Complexity.Interpreter
