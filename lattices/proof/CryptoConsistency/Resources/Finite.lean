/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import CryptoDefs.Foundations
import Crypto.Words.WriteAt

/-! # The stores of a run differ from their start in finitely many places

`Store.fp` counts with `Set.ncard` and `finsum`, which are `0` on infinite sets. No run meets this case. -/

namespace Crypto.Prog

/-- The sets that `Store.fp` counts are finite. -/
public structure Store.Finite (C : Store) : Prop where
  mem : {a | C.mem a ≠ C.input a}.Finite
  regs : {d | C.regs d ≠ 0}.Finite
  aregs : {j | C.aregs j ≠ 0}.Finite

theorem finite_writeAt {α : Type} {f g : ℕ → α} (h : {a | f a ≠ g a}.Finite) (d : ℕ) (ws : List α) :
    {a | writeAt f d ws a ≠ g a}.Finite :=
  (h.union (Set.finite_lt_nat (d + ws.length))).subset fun a ne => (lt_or_ge a _).symm.imp_left fun le =>
    (writeAt_outside f d ws (.inr le)).symm.trans_ne ne

namespace Store.Finite

variable {C : Store}

theorem empty : Store.Finite {} := ⟨by simp, by simp, by simp⟩

theorem write (h : C.Finite) (v ws) : (C.write v ws).Finite := { h with mem := finite_writeAt h.mem .. }

theorem setReg (h : C.Finite) (d w) : Store.Finite { C with regs := writeAt C.regs d [w] } :=
  { h with regs := finite_writeAt (g := fun _ => 0) h.regs .. }

theorem act (h : C.Finite) (u : Atom) : (u.act C).Finite := by
  cases u
  case st => exact h.write ..
  case const | op | aget | ld => exact h.setReg ..
  all_goals exact { h with aregs := finite_writeAt (g := fun _ => 0) h.aregs .. }

theorem start (ps input) : (Store.start ps input).Finite :=
  ⟨by simp [Store.start], empty.regs, finite_writeAt (g := fun _ => 0) empty.aregs ..⟩

theorem guest (v ℓ lv) : (C.guest v ℓ lv).Finite :=
  { start [lv] [] with mem := finite_writeAt empty.mem 0 (readWords C.mem v ℓ) }

end Store.Finite

variable {Ω Ξ χ : Type}

/-- All live stores are finite. -/
def Control.Finite (c : Control Ω Ξ χ) : Prop := ∀ C ∈ c.stores, C.Finite

namespace Control.Finite

variable {c : Control Ω Ξ χ} (h : c.Finite)
include h

theorem current : c.C.Finite := by
  rw [Control.C, List.getD_eq_getElem?_getD]
  rcases e : c.stores[c.a.store]? with _ | C
  exacts [.empty, h C (List.mem_of_getElem? e)]

theorem advance {C} (hC : C.Finite) (t) : (c.advance C t).Finite :=
  fun _ mem => (List.mem_or_eq_of_mem_set mem).elim (h _) (· ▸ hC)

theorem push (a dst bits) {new} (fresh : ∀ C ∈ new, C.Finite) (k r) : (c.push a dst bits new k r).Finite :=
  fun _ mem => (List.mem_append.1 mem).elim (h _) (fresh _)

theorem pop (p) : (c.pop p).Finite :=
  have rest : Control.Finite ⟨p.caller, c.stack.tail, c.stores.take (c.stores.length - p.stores), c.side⟩ :=
    fun _ mem => h _ (List.mem_of_mem_take mem)
  rest.advance (rest.current.write ..) _

theorem write (i buf ws) : (c.write i buf ws).Finite := fun C mem => by
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem mem
  have old := h _ (List.getElem_mem (n := j) (by simpa [Control.write] using hj))
  simp only [Control.write, List.getElem_modify]
  split
  exacts [old.write .., old]

end Control.Finite

variable [DecidableEq Ω] [DecidableEq Ξ] {ar : Arity Ω Ξ} {O : Oracle ar} {R : QOracle ar}
  {c : Cfg Ω Ξ (Transcript ar)}

theorem finite_step (h : c.toControl.Finite) : ∀ r ∈ step ar O R c, r.1.toControl.Finite := by
  have stay := h.advance h.current
  have called (a dst bits) := h.push a dst bits (new := []) nofun 0 1
  dsimp only [step]
  split <;> simp only [List.forall_mem_singleton, List.forall_mem_map, atomEffect]
  case h_3 | h_9 | h_10 => exact stay _
  · unfold ret
    split
    exacts [h, h.pop _]
  · exact h.advance (h.current.act _) _
  · unfold call
    split
    exacts [h.advance (h.current.write ..) (c.a.pc + 1), (called _ _ _).write _ _ _]
  · exact h.push _ _ _ (List.forall_mem_singleton.2 (.guest ..)) _ _
  · dsimp only [qgateEffect]
    split <;> exact List.forall_mem_singleton.2 (stay _)
  · dsimp only [measureEffect]
    split <;> simp [h.advance (h.current.setReg ..)]
  · unfold qcall
    split <;> dsimp only <;> split
    exacts [stay _, stay _, called _ _ _, stay _]

public theorem finite_of_mem_exec {fuel} (h : ∀ C ∈ c.stores, C.Finite) :
    ∀ r ∈ exec ar O R fuel c, ∀ C ∈ r.1.stores, C.Finite := by
  induction fuel generalizing c with
  | zero => exact List.forall_mem_singleton.2 h
  | succ _ ih => exact List.forall_mem_flatMap.2 fun r hr => List.forall_mem_map.2 (ih (finite_step h r hr))

public theorem Store.finite_start (ps input) : (Store.start ps input).Finite := .start ps input

end Crypto.Prog
