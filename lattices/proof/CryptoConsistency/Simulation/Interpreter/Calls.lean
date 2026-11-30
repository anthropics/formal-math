/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import CryptoConsistency.Simulation.Interpreter.Plain
import CryptoConsistency.Simulation.Interpreter.Blocks
import Crypto.Machine.State
import Crypto.Words.Memory

/-! # The instructions that move blocks: long loads, calls, the return; all instructions (`simulates`) -/

namespace Crypto.Complexity.Interpreter

open Commands Cmd Flat
open Function (update update_apply)

variable {X : Type} {x : X} {Z : ℕ} {s : Flat.State} {m : Bool} {g u ν d : ℕ}

/-- Closes an equation between one number, or one table, of two states. -/
local macro "entry" : tactic => `(tactic|
  simp [numbers, tables, cleared, scratchRegs, Flat.State.upd, Flat.State.push, update_apply] <;>
    grind [winTab, writeAt_range])

/-- Two states are compared number by number and table by table. -/
local macro "entries" "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  simp [eval, eval_tidy, filled, -NumState.mk.injEq, -cleared_update, -new_update, $ls,*]
  refine NumState.ext ?_ (funext fun r => by cases r <;> entry) (funext fun t => by cases t <;> entry) ?_ ?_ ?_ ?_ <;>
    entry))

/-- The load of a long number. -/
theorem simulates_ald (a p l : ℕ) : Simulates Z x s m (.atom u (.ald a p l)) := fun small => by
  rw [Instruction.act, encode_upd] at small ⊢
  refine .as (.line (by simp [loopFree]) <| .andLine (grows_loadWords (Z := Z) (M := (s.store u).mem)
    (v := (s.store u).aregs p) (n := (s.store u).aregs l) (by simp [eval, numbers, tables])
    (by simpa [Prog.Atom.act] using (small.tab (.areg u)).lt a)) (by simp [loopFree]))
    (by omega) (by grind [Instruction.moved, Prog.Atom.cost]) ?_
  entries [loaded, length_readWords, Prog.Atom.act, writeAt_single_eq_update, Instruction.taken]

/-- The return. -/
theorem simulates_ret (h : u ≠ g) : Simulates Z x s m (.ret u g d) := fun small => by
  simp only [Instruction.act, encode_upd] at small ⊢
  refine .as (.line (by simp [loopFree]) <| grows_copyBits (Z := Z) (by simpa) (s.store u).mem (s.store g).mem
    ((s.store u).aregs 0) (s.frame d).dst (s.frame d).bits (by simp [eval, numbers, tables])
    (by simpa using! small.tab (.mem g))) (by omega) (Nat.le_add_right ..) ?_
  entries [Instruction.taken]

/-- The call of code that answers a classical name. -/
theorem simulates_call (h : u ≠ g) (i o r : ℕ) : Simulates Z x s m (.call g u ν d i o r) := fun small => by
  simp only [Instruction.act, encode_upd] at small ⊢
  have query : words ((s.link ν).regs i) = (s.link ν).regs i / 64 + if (s.link ν).regs i % 64 = 0 then 0 else 1 := by
    grind [words]
  have low : (s.link ν).regs i % 64 % 2 ^ 64 = (s.link ν).regs i % 64 := by omega
  have width : tables s (.saved ν) i = (s.link ν).regs i := rfl
  refine .as (.line (by simp [loopFree, noteCaller]) <| grows_copyBits (Z := Z) (by simpa using h.symm)
    (s.store g).mem (s.store u).mem ((s.store g).aregs r) (s.link ν).buf ((s.link ν).regs i) ?_
    (by simpa using! small.tab (.mem u))) (by omega) (Nat.le_add_right ..) ?_ <;>
    by_cases whole : (s.link ν).regs i % 64 = 0
  iterate 2 simp [eval, noteCaller, numbers, tables, BitVec.toNat_eq, low, whole]
  all_goals entries [noteCaller, BitVec.toNat_eq, width, low, whole, Instruction.taken]

/-- A coherent call whose block of `k` qubits from `v` fits the window, from the state after the test. -/
theorem grows_fits {k v : ℕ} (fits : v + k ≤ s.win.w) {c : Flags X} {num : Reg → ℕ}
    (ready : c.req = .none ∧ cleared num = numbers s ∧ num .src = v ∧ num .cnt = k ∧ num .dst = 0) {s' : Flat.State}
    (hs : s' = s.push d 0 0 0 ((s.link ν).host.lend k fun i => s.win.pos (v + i)))
    (small : TabSizeLe Z (winTab s'.win)) : Grows numSize (2 * (Z + 1)) (noteLending d ;; lend ν)
      { encode c s with num := num } (encode { pc := c.pc, taken := c.taken } s') s'.win.w := by
  obtain ⟨req, hn, src, cnt, dst⟩ := ready
  have ⟨width, host⟩ : num .width = s.win.w ∧ num (.hostW ν) = (s.link ν).host.w :=
    have kept r (hr : r ∉ scratchRegs) : num r = numbers s r := hn ▸ (ite_eq_right hr).symm
    ⟨kept _ (by simp [scratchRegs]), kept _ (by simp [scratchRegs])⟩
  subst hs
  refine .as (.line rfl <| grows_lend (by simpa [eval, noteLending, noteCaller])
    (by simp [eval, noteLending, noteCaller, tables]) ?_ small) le_rfl
    (by simp [eval, noteLending, noteCaller, cnt, host, Flat.State.push, Window.lend]) ?_
  · simp [eval, noteLending, noteCaller, src, cnt, host, tables, Flat.State.push, Window.lend]; grind [winTab]
  · simp [eval, eval_tidy, noteLending, noteCaller, hn, cnt, width, host, req, scratchRegs, Window.lend]
    exact ⟨funext fun r => by cases r <;> entry, funext fun t => by cases t <;> entry, rfl⟩

/-- The coherent call. -/
theorem simulates_qcall (i o r : ℕ) : Simulates Z x s m (.qcall g ν d i o r) := fun small => by
  have read : tables s (.saved ν) = (s.link ν).regs ∧ tables s (.areg g) r = (s.store g).aregs r ∧
    numbers s .width = s.win.w ∧ numbers s .dst = 0 := ⟨rfl, rfl, rfl, rfl⟩
  cases taken : (Instruction.qcall g ν d i o r).taken s <;>
    simp only [Instruction.act, taken, ite_true, Bool.false_eq_true, ite_false] at small ⊢
  · have fits := of_decide_eq_false taken
    refine .as (.line (by simp [loopFree]) <| .no (by simp [eval, read]; omega) (.loopFree (by simp)))
      (Nat.zero_le _) (Nat.zero_le _) ?_
    simp [eval, eval_tidy, read, scratchRegs]; omega
  · have fits := of_decide_eq_true taken
    refine .mono (.line (by simp [loopFree]) <| .yes (by simp [eval, read]; omega) ?_) (Nat.le_add_left ..)
    simp only [eval, eval_fetch, eval_atMost (r' := .width) nofun, NumOp.step]
    refine (grows_fits fits.2 (by simp [read, scratchRegs]) rfl (small.tab .win)).as le_rfl le_rfl ?_
    simp [read]; omega

variable {r : ℕ} {fr : Callee.Frame}

theorem eval_noteLink (v : Flags X) :
    (noteLink u ν fr r).eval nums (encode v s) = encode v (s.noteLink u ν fr r) := by
  entries [noteLink, Flat.State.noteLink]

/-- The store of a new guest: a copy of its input, its level, no data. -/
theorem tables_guest (C : Prog.Store) (v ℓ lv : ℕ) :
    wordTab (C.guest v ℓ lv).mem = writeAt (fun _ => 0) 0 ((List.range ℓ).map fun j => wordTab C.mem (v + j)) ∧
      (C.guest v ℓ lv).aregs = update (fun _ => 0) 1 lv ∧ wordTab (C.guest v ℓ lv).regs = fun _ => 0 :=
  ⟨funext fun i => by simp [wordTab, writeAt_range, apply_ite BitVec.toNat], writeAt_single_eq_update .., rfl⟩

theorem eval_fresh (rk : Option ℕ) (a : State X) : (fresh .width u rk).eval nums a =
    { a with num := update (update a.num .key (rk.getD (a.num .key))) .width (rk.elim 0 (a.tab (.areg u))) } := by
  cases rk <;> simp [fresh, eval]

/-- The call of a guest. -/
theorem simulates_enter (h : u ≠ ν) : Simulates Z x s m (.enter u ν d fr r) := fun small => by
  generalize hk : s.granted u fr = k
  have wide : ((Instruction.enter u ν d fr r).act s m).win.w = k := hk
  rw [wide]
  simp only [Instruction.act, encode_upd, tables_guest, hk] at small ⊢
  have ⟨bank, width, dst, win, areg, mem⟩ : let s' := s.noteLink u ν fr r
      numbers s' .bank = s.width ∧ numbers s' .width = s.win.w ∧ numbers s' .dst = 0 ∧ tables s' .win = winTab s.win ∧
        tables s' (.areg u) = (s.store u).aregs ∧ tables s' (.mem u) = wordTab (s.store u).mem :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  rw [Flat.State.granted] at hk
  -- the line sets up the guest's store; then its input is copied and its window opened
  refine .as (.line (by cases fr.k <;> simp [loopFree, noteLink, noteCaller, fresh]) <| .seq
    (grows_copyWords (by simpa) (by simpa using small.tab (.mem ν)) ?_) (grows_openWin (Z := Z) ?_))
    (by omega) ?_ ?_ <;> simp only [eval, eval_noteLink, noteCaller, eval_fresh]
  · simp +contextual [writeAt_range, h, dst, mem, areg]
  · simpa [filled, hk, areg, bank] using! small.tab .win
  · simp [filled, Instruction.moved, hk, h, areg]
  · entries [hk, areg, bank, width, win, dst, mem, h, Instruction.taken, Flat.State.noteLink, wordBits]

/-- The command for an instruction does what the flat machine does. -/
public theorem simulates {ι : Instruction} (h : ι.Apart) : Simulates Z x s m ι := by
  cases ι with
  | atom _ a => cases a <;> first | exact simulates_plain rfl | exact simulates_ald _ _ _
  | call => exact simulates_call h _ _ _
  | qcall => exact simulates_qcall _ _ _
  | enter => exact simulates_enter h
  | ret => exact simulates_ret h
  | _ => exact simulates_plain rfl

end Crypto.Complexity.Interpreter
