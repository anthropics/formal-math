/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Machine.Table.Machine.Step

/-! # The lengths of the blocks that a transition moves -/

public section

namespace QL.ProgramTable

open Crypto

variable {T : Table} {M : ℕ} {a : ℕ × List Word} {s : Config}

/-- The words that an instruction loads into an address register. -/
@[expose] def Instruction.moves (i : Instruction) (S : Memory) : ℕ := if i.kind = .ald then S.areg i.c else 0

/-- The greatest length that the next instruction names; the machine charges for it now. -/
@[expose] def Config.need (T : Table) (s : Config) : ℕ :=
  match s.ins T with
  | none => 0
  | some i =>
    if i.kind = .callName then (s.port i.a).elim 0 fun x => max x.1.queryWidth x.1.answerWidth else
    if i.kind = .callText then max (s.S.areg i.b) (s.S.areg i.c) else i.moves s.S

/-- The most words that a later return will copy; the machine has charged for them at the call. -/
@[expose] def Config.due (s : Config) : ℕ := (s.stack.map fun d => words d.bits).foldr max 0

theorem Config.bits_le {d stack} (e : s.stack = d :: stack) (due : s.due ≤ M) : d.bits ≤ 64 * M := by
  simp only [Config.due, e, List.map_cons, List.foldr_cons, max_le_iff, words, wordBits] at due
  omega

theorem due_step {A : ℕ} (due : s.due ≤ A) (need : s.need T ≤ A) : (step T M a s).due ≤ A := by
  have push {bits} (h : words bits ≤ A) : max (words bits) s.due ≤ A := max_le h due
  unfold Config.need at need
  unfold step
  split
  · unfold Config.back
    split
    · next e => exact (max_le_iff.1 (by simpa only [Config.due, e, List.map_cons, List.foldr_cons] using due)).2
    · exact due
  rename_i i hi
  rw [hi] at need
  dsimp only at need
  split_ifs at need ⊢
  · unfold Config.call
    split
    · next e => exact push (by simp only [e, Option.elim_some, words, wordBits] at need ⊢; omega)
    · exact due
  · exact push (by simp only [words, wordBits]; omega)
  · unfold Config.qcall
    split
    · dsimp only
      split
      exacts [push (bits := 0) (Nat.zero_le _), due]
    · exact due
  · exact due

/-- The bound `M` cuts nothing if it is not below the lengths that the transition uses. -/
theorem step_congr {A M' : ℕ} (due : s.due ≤ A) (need : s.need T ≤ A) (hM : A ≤ M) (hM' : A ≤ M') :
    step T M a s = step T M' a s := by
  have whole {n} (hn : n ≤ A) : cap M n = cap M' n := (min_eq_left (hn.trans hM)).trans (min_eq_left
    (hn.trans hM')).symm
  unfold Config.need at need
  unfold step
  split
  · unfold Config.back
    split
    · next e =>
      rw [cap, cap, min_eq_left (Config.bits_le e (due.trans hM)), min_eq_left (Config.bits_le e (due.trans hM'))]
    · rfl
  rename_i i hi
  rw [hi] at need
  dsimp only at need
  split_ifs at need ⊢
  · unfold Config.call
    split
    · next e => rw [whole ((le_max_left ..).trans (by simpa only [e, Option.elim_some] using need))]
    · rfl
  · simp only [Config.enter, whole ((le_max_left ..).trans need)]
  · rfl
  · by_cases moving : i.kind = .ald
    · rw [Instruction.act, Instruction.act, whole ((ite_eq_left moving).ge.trans need)]
    · simp only [Instruction.act, moving, ite_false]

end QL.ProgramTable
