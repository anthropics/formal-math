/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Crypto.Machine.Forget
import Crypto.Words.WriteAt
public import QL.Tactic.Small

/-! # Stores whose registers are given as lists -/

public section

namespace Crypto.Prog

/-- The store whose first registers hold `regs` and `aregs`, the others zero. -/
@[expose] def busy (regs : List Word) (aregs : List ℕ) (mem input : ℕ → Word) : Store :=
  ⟨(regs.getD · 0), (aregs.getD · 0), mem, input⟩

private theorem writeAt_getD {β : Type} {l : List β} {d : ℕ} (z v : β) (h : d < l.length) :
    writeAt (l.getD · z) d [v] = ((l.set d v).getD · z) := by
  funext i
  rw [writeAt_single_eq_update, Function.update_apply, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_set]
  split <;> simp_all [eq_comm]

namespace busy

variable {regs : List Word} {aregs : List ℕ} {a d : ℕ} {mem input : ℕ → Word}

@[simp] theorem regs_eq : (busy regs aregs mem input).regs d = regs[d]?.getD 0 := List.getD_eq_getElem?_getD

@[simp] theorem aregs_eq : (busy regs aregs mem input).aregs a = aregs[a]?.getD 0 := List.getD_eq_getElem?_getD

@[simp] theorem mem_eq : (busy regs aregs mem input).mem = mem := rfl

@[simp] theorem setReg (h : d < regs.length) (w : Word) :
    (busy regs aregs mem input).setReg d w = busy (regs.set d w) aregs mem input := by
  simp only [Store.setReg, busy, ← writeAt_getD _ _ h, writeAt_single_eq_update]

@[simp] theorem setAddr (h : a < aregs.length) (v : ℕ) :
    (busy regs aregs mem input).setAddr a v = busy regs (aregs.set a v) mem input := by
  simp only [Store.setAddr, busy, ← writeAt_getD _ _ h, writeAt_single_eq_update]

@[simp] theorem write (v : ℕ) (ws : List Word) :
    (busy regs aregs mem input).write v ws = busy regs aregs (writeAt mem v ws) input := rfl

/-- The store of a program that is told `ps`. -/
theorem of_start {C : Store} {ps : List ℕ} (regs : C.regs = fun _ => 0) (aregs : C.aregs = writeAt (fun _ => 0) 1 ps)
    (k k' : ℕ) : C = busy (.replicate k 0) (0 :: ps ++ .replicate k' 0) C.mem C.input := by
  obtain ⟨_, _, _, _⟩ := C
  subst regs aregs
  unfold busy
  congr <;> funext r
  · grind
  · rw [writeAt_apply]
    grind

theorem forget_start (ps : List ℕ) (l : List Word) (k k' : ℕ) : (Store.start ps l).forget =
    busy (.replicate k 0) (0 :: ps ++ .replicate k' 0) (memOf l) fun _ => 0 := of_start rfl rfl k k'

end busy

end Crypto.Prog
