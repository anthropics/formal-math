/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Machine.Table.Machine.Need
import Crypto.Words.Memory
import QL.Comb.List.Basic
import QL.Comb.List.Fold
import QL.Num.Nat.Size

/-! # The greatest number of digits of an address, a length or a number of qubits -/

public section

namespace QL.ProgramTable

open Crypto

/-- In the address registers. -/
@[expose] def Memory.peak (S : Memory) : ℕ := (S.aregs.map (·.2.size)).foldr max 0
/-- In an activation. -/
@[expose] def Active.peak (t : Active) : ℕ := max (max t.w.size t.u.size) (max t.l.size t.p.size)
/-- In a record. -/
@[expose] def Caller.peak (F : Caller) : ℕ :=
  max (max F.buf.size F.host.peak) ((F.ws.map fun x => max x.queryWidth.size x.answerWidth.size).foldr max 0)
/-- In a stack frame. -/
@[expose] def Waiting.peak (d : Waiting) : ℕ := max d.caller.peak d.dst.size
/-- About the number of stores, records and windows. -/
@[expose] def Config.made (s : Config) : ℕ := s.stores.length + s.callers.length + s.panes.length - 3

/-- In a configuration. -/
@[expose] def Config.peak (s : Config) : ℕ :=
  max (max (max s.a.peak s.top.size) s.made.size) (max ((s.stack.map (·.peak)).foldr max 0)
    (max ((s.stores.map (·.peak)).foldr max 0) ((s.callers.map (·.peak)).foldr max 0)))

/-- No part of the configuration has more than `A` digits. -/
structure Low (A : ℕ) (s : Config) : Prop where
  task : s.a.peak ≤ A
  top : s.top.size ≤ A
  made : s.made.size ≤ A
  stack : ∀ d ∈ s.stack, d.peak ≤ A
  stores : ∀ S ∈ s.stores, S.peak ≤ A
  callers : ∀ F ∈ s.callers, F.peak ≤ A

theorem peak_le_iff {A : ℕ} {s : Config} : s.peak ≤ A ↔ Low A s := by
  simp only [Config.peak, max_le_iff, List.foldr_max_zero_le_iff, List.forall_mem_map]
  exact ⟨fun ⟨⟨⟨a, b⟩, c⟩, d, e, f⟩ => ⟨a, b, c, d, e, f⟩, fun ⟨a, b, c, d, e, f⟩ => ⟨⟨⟨a, b⟩, c⟩, d, e, f⟩⟩

private theorem Low.mono {A B : ℕ} {s : Config} (h : Low A s) (le : A ≤ B) : Low B s :=
  peak_le_iff.1 ((peak_le_iff.2 h).trans le)

theorem Memory.areg_le (S : Memory) (d : ℕ) : (S.areg d).size ≤ S.peak := by
  unfold Memory.areg get
  cases h : S.aregs.lookup d with
  | none => exact Nat.zero_le _
  | some x =>
    obtain ⟨u, v, e, -⟩ := List.lookup_eq_some_iff.1 h
    exact le_foldr_max (List.mem_map_of_mem (f := fun p : ℕ × ℕ => p.2.size) (a := (d, x)) (by simp [e]))

variable {T : Table} {M : ℕ} {a : ℕ × List Word} {s : Config}

private theorem peak_stStart (ps : List ℕ) (input : List Word) : (Memory.start ps input).peak ≤ ps.sum := by
  refine List.foldr_max_zero_le_iff.2 fun a ha => ?_
  simp only [Memory.start, put, List.append_nil, List.map_map, List.mem_map] at ha
  obtain ⟨p, hp, rfl⟩ := ha
  exact (Nat.size_le_self _).trans (List.single_le_sum (by simp) _ (List.fst_mem_of_mem_zipIdx hp))

theorem peak_start (k : ℕ) (ps : List ℕ) (input : List Word) : (Config.start k ps input).peak ≤ ps.sum := by
  refine peak_le_iff.2 ⟨zero_le, zero_le, zero_le, nofun, ?_, ?_⟩ <;>
    simp only [Config.start, List.forall_mem_singleton]
  exacts [peak_stStart ps input, zero_le]

private theorem peak_write (S : Memory) (d : ℕ) (ws : List Word) : (S.write d ws).peak = S.peak := rfl

theorem length_read (f : ℕ → Word) (v n : ℕ) : (readWords f v (cap M n)).length ≤ M :=
  (length_readWords ..).trans_le (min_le_right ..)

private theorem size_wordsNum (l : List Word) : (wordsNum l).size ≤ 64 * l.length := Nat.size_le.2 (wordsNum_lt l)

/-- An instruction sets a data register, sets an address register to a number of bounded length, stores a word, or does
nothing. -/
theorem act_cases {P : Memory → Prop} (i : Instruction) (bit : Word) (S : Memory) (setR : ∀ x, P (S.setR i.a x))
    (setA : ∀ x : ℕ, x.size ≤ max S.peak (64 * M) + 65 → P (S.setA i.a x))
    (store : P (S.write (S.areg i.a) [S.reg i.b])) (same : P S) : P (i.act M bit S) := by
  have first : (S.areg i.a).size ≤ S.peak := S.areg_le _
  have second : (S.areg i.b).size ≤ S.peak := S.areg_le _
  have word : (S.reg i.b).toNat.size ≤ 64 := Nat.size_le.2 (S.reg i.b).isLt
  have sum : (S.areg i.a + (S.reg i.b).toNat).size ≤ _ := Nat.size_add_le ..
  have difference := Nat.size_le_size (Nat.sub_le (S.areg i.a) (S.reg i.b).toNat)
  have loaded := (size_wordsNum _).trans (Nat.mul_le_mul_left 64 (length_read (M := M) S.word (S.areg i.b)
    (S.areg i.c)))
  unfold Instruction.act
  repeat' refine iteInduction (motive := P) (fun _ => ?_) fun _ => ?_
  all_goals first | exact setR _ | exact setA _ (by omega) | assumption

private theorem peak_act (i : Instruction) (bit : Word) (S : Memory) :
    (i.act M bit S).peak ≤ max S.peak (64 * M) + 65 :=
  have same : S.peak ≤ max S.peak (64 * M) + 65 := le_add_right (le_max_left ..)
  act_cases (P := fun S' => S'.peak ≤ _) i bit S (fun _ => same) (fun _ hx => max_le hx same) same same

private theorem Caller.widths_le (F : Caller) (o : ℕ) :
    (F.ws.getD o {}).queryWidth.size ≤ F.peak ∧ (F.ws.getD o {}).answerWidth.size ≤ F.peak := by
  rw [← max_le_iff]
  exact List.getD_of_forall (p := fun x : Port => max x.queryWidth.size x.answerWidth.size ≤ F.peak)
    (fun x hx => le_max_of_le_right (le_foldr_max (List.mem_map.2 ⟨x, hx, by simp⟩))) (by simp) o

private theorem forall_set {α : Type} {P : α → Prop} {l : List α} {x : α} (h : ∀ x ∈ l, P x) (hx : P x) (n : ℕ) :
    ∀ y ∈ l.set n x, P y := fun y hy => (List.mem_or_eq_of_mem_set hy).elim (h y) (· ▸ hx)

private theorem size_add_three (n : ℕ) : (n + 3).size ≤ n.size + 3 :=
  (Nat.size_add_le ..).trans (by have : Nat.size 3 = 2 := rfl; omega)

section
variable {A : ℕ}

private theorem peak_writeTo {l : List Memory} (h : ∀ S ∈ l, S.peak ≤ A) (u d ws) :
    ∀ S ∈ writeTo l u d ws, S.peak ≤ A :=
  forall_set h (x := (storeAt l u).write d ws)
    (List.getD_of_forall (p := fun S : Memory => S.peak ≤ A) (d := ⟨[], [], []⟩) h (Nat.zero_le _) u :) u

namespace Low
variable (h : Low A s)
include h

theorem store : s.S.peak ≤ A :=
  List.getD_of_forall (p := fun S : Memory => S.peak ≤ A) h.stores (Nat.zero_le _) _

theorem areg (d : ℕ) : (s.S.areg d).size ≤ A := (s.S.areg_le d).trans h.store

theorem fresh (i : Instruction) : (s.fresh i).size ≤ A := by
  unfold Config.fresh
  split
  exacts [Nat.zero_le _, h.areg _]

/-- The number of a new store, record or window. -/
theorem lengths {n : ℕ} (hn : n ≤ s.made + 3) : n.size ≤ A + 3 :=
  (Nat.size_le_size hn).trans ((size_add_three _).trans (Nat.add_le_add_right h.made 3))

/-- The widths at a port, and the record. -/
theorem port {o x F} (e : s.port o = some (x, F)) :
    x.queryWidth.size ≤ A ∧ x.answerWidth.size ≤ A ∧ F.buf.size ≤ A ∧ F.host.peak ≤ A := by
  obtain ⟨-, ⟨⟩⟩ := Option.ite_none_left_eq_some.1 e
  have record := List.getD_of_forall (p := fun F : Caller => F.peak ≤ A) (d := {}) h.callers (Nat.zero_le _) (s.way o).2
  exact ⟨(Caller.widths_le ..).1.trans record, (Caller.widths_le ..).2.trans record,
    (max_le_iff.1 (max_le_iff.1 record).1).1, (max_le_iff.1 (max_le_iff.1 record).1).2⟩

private theorem advance {S : Memory} (hS : S.peak ≤ A) (t : ℕ) : Low A (s.advance S t) :=
  ⟨h.task, h.top, by simpa [Config.made, Config.advance] using h.made, h.stack, forall_set h.stores hS _, h.callers⟩

private theorem back : Low A (s.back M) := by
  unfold Config.back
  split
  · next d stack e =>
    have pending := List.forall_mem_cons.1 (e ▸ h.stack)
    refine ⟨(max_le_iff.1 pending.1).1, (Nat.size_le_size (Nat.sub_le ..)).trans h.top,
      (Nat.size_le_size ?_).trans h.made, pending.2,
      peak_writeTo (fun S hS => h.stores S (List.mem_of_mem_take hS)) _ _ _, h.callers⟩
    simp only [Config.made, writeTo, List.length_set, List.length_take]
    omega
  · exact h

private theorem call {L o v : ℕ} (hv : v.size ≤ A) : Low (A + 1) (s.call L M a o v) := by
  have up := h.mono A.le_succ
  unfold Config.call
  split
  · next x F e =>
    obtain ⟨inw, -, -, host⟩ := h.port e
    have fewer := Nat.size_le_size (words_le x.queryWidth)
    have place : (v + words x.queryWidth).size ≤ A + 1 := (Nat.size_add_le ..).trans (by omega)
    exact ⟨le_add_right host, up.top, by simpa [Config.made, writeTo] using up.made,
      List.forall_mem_cons.2 ⟨max_le up.task place, up.stack⟩, peak_writeTo up.stores _ _ _, up.callers⟩
  · exact up.advance ((peak_write ..).trans_le up.store) _

private theorem qcall {L o v : ℕ} : Low (A + 3) (s.qcall L o v) := by
  have up := h.mono (A.le_add_right 3)
  unfold Config.qcall
  split
  · next x F e =>
    obtain ⟨inw, outw, -, host⟩ := h.port e
    dsimp only
    split
    · have block : (x.queryWidth + x.answerWidth).size ≤ A + 1 := (Nat.size_add_le ..).trans (by omega)
      have window : s.panes.length.size ≤ A + 3 := h.lengths (by simp only [Config.made]; omega)
      simp only [Active.peak, max_le_iff] at host
      have named : (x.queryWidth + x.answerWidth + F.host.w).size ≤ A + 3 := (Nat.size_add_le ..).trans (by omega)
      refine ⟨by simp only [Active.peak]; omega, up.top, h.lengths ?_,
        List.forall_mem_cons.2 ⟨max_le up.task zero_le, up.stack⟩, up.stores, up.callers⟩
      simp only [Config.made, List.length_append, List.length_singleton]
      omega
    · exact up.advance up.store _
  · exact up.advance up.store _

private theorem enter {i : Instruction} : Low (A + 3) (s.enter M i) := by
  have up := h.mono (A.le_add_right 3)
  have fresh := h.fresh i
  have top := h.top
  have reg := h.areg
  have result : (s.S.areg i.a + s.S.areg i.b).size ≤ A + 1 :=
    (Nat.size_add_le ..).trans (Nat.succ_le_succ (max_le (reg _) (reg _)))
  have buffer : (s.S.areg i.a + s.S.areg i.b + s.S.areg i.c).size ≤ A + 3 :=
    (Nat.size_add_le ..).trans (by have := reg i.c; omega)
  have widths : ((i.ports.map (Port.read s.S)).map fun x => max x.queryWidth.size x.answerWidth.size).foldr max 0 ≤
      A + 3 := by
    refine List.foldr_max_zero_le_iff.2 fun a ha => ?_
    simp only [List.map_map, List.mem_map] at ha
    obtain ⟨x, -, rfl⟩ := ha
    exact max_le (up.areg _) (up.areg _)
  have new {n} (hn : n ≤ s.stores.length + s.callers.length + s.panes.length := by omega) : n.size ≤ A + 3 :=
    h.lengths (by simp only [Config.made]; omega)
  refine ⟨max_le (max_le (up.fresh i) (new (n := s.stores.length)))
      (max_le (new (n := s.callers.length)) (new (n := s.panes.length))), (Nat.size_add_le ..).trans (by omega), new ?_,
    List.forall_mem_cons.2 ⟨max_le up.task (result.trans (by omega)), up.stack⟩,
    List.forall_mem_append.2 ⟨up.stores, List.forall_mem_singleton.2 (max_le (up.areg _) zero_le)⟩,
    List.forall_mem_append.2 ⟨up.callers, List.forall_mem_singleton.2 (max_le (max_le buffer up.task) widths)⟩⟩
  simp only [Config.made, Config.enter, List.length_append, List.length_singleton]
  omega

end Low

end

theorem peak_step : (step T M a s).peak ≤ max s.peak (64 * M) + 65 := by
  have low : Low s.peak s := peak_le_iff.1 le_rfl
  refine peak_le_iff.2 ?_
  unfold step
  split
  · exact low.back.mono (by omega)
  split_ifs
  · exact (low.call (low.areg _)).mono (by omega)
  · exact low.enter.mono (by omega)
  · exact low.qcall.mono (by omega)
  · have store := low.store
    exact (low.mono (by omega)).advance ((peak_act ..).trans (by omega)) _

end QL.ProgramTable
