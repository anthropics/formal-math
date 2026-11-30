/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Machine.Table.Machine.Peak
import Crypto.Words.Memory
import QL.Comb.List.Basic
import QL.Num.Nat.Size

/-! # A transition adds little to the size of a configuration -/

public section

namespace QL.ProgramTable

open Crypto

variable {T : Table} {M : ℕ} {a : ℕ × List Word} {s : Config}

/-- What a transition adds to the size of the configuration. -/
@[expose] def growth (B M : ℕ) : ℕ := 1000 * (B + M + 1) ^ 2

variable {D : ℕ}

/-- What a block of at most `D + 1` words at addresses of about `D` digits adds to the size of a store. -/
private def blockBits (D : ℕ) : ℕ := (D + 1) * (8 * D + 140)

private theorem leafCount_put (l : List (ℕ × Word)) {d : ℕ} {ws : List Word} (hd : d.size ≤ D + 2)
    (hw : ws.length ≤ D + 1) :
    leafCount (put l d ws) ≤ leafCount l + blockBits D := by
  have cell (x) (hx : x ∈ (ws.zipIdx d).map Prod.swap) : leafCount x ≤ 8 * D + 140 := by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
    have last : (d + ws.length).size ≤ D + 3 :=
      (Nat.size_add_le ..).trans (Nat.succ_le_succ (max_le hd ((Nat.size_le_self _).trans (by omega))))
    have place : leafCount p.2 ≤ 2 * (D + 3) + 1 :=
      leafCount_le_of_size_le ((Nat.size_le_size (List.mem_zipIdx hp).2.1.le).trans last)
    have content : leafCount p.1 ≤ 129 := leafCount_bitVec p.1
    exact (add_le_add place content).trans (by omega)
  have cells : leafCount ((ws.zipIdx d).map Prod.swap) ≤ blockBits D + 1 :=
    (leafCount_le_mul cell).trans (by simpa [blockBits] using hw)
  have append : leafCount (put l d ws) + 1 = leafCount ((ws.zipIdx d).map Prod.swap) + leafCount l :=
    leafCount_append ..
  omega

private theorem leafCount_write (S : Memory) {d : ℕ} {ws : List Word} (hd : d.size ≤ D + 2) (hw : ws.length ≤ D + 1) :
    leafCount (S.write d ws) ≤ leafCount S + blockBits D := by
  have mem : leafCount (put S.mem d ws) ≤ leafCount S.mem + blockBits D := leafCount_put S.mem hd hw
  simp only [Memory.leafCount_eq, Memory.write]
  omega

private theorem leafCount_writeTo (l : List Memory) (u : ℕ) {d : ℕ} {ws : List Word} (hd : d.size ≤ D + 2)
    (hw : ws.length ≤ D + 1) : leafCount (writeTo l u d ws) ≤ leafCount l + blockBits D :=
  leafCount_set_le l u (leafCount_write _ hd hw)

private theorem leafCount_advance {S : Memory} {c : ℕ} (h : leafCount S ≤ leafCount s.S + c) (t : ℕ) :
    leafCount (s.advance S t) ≤ leafCount s + leafCount t + c := by
  have stores : leafCount (s.stores.set s.a.u S) ≤ leafCount s.stores + c := leafCount_set_le _ _ h
  simp only [Config.advance, Config.leafCount_eq, Active.leafCount_eq]
  omega

private theorem length_block (S : Memory) (v n : ℕ) : (S.block v (cap M n)).length ≤ M + 1 := by
  rw [Memory.block, length_toWords, words_eq, cap]
  omega

private theorem leafCount_act (i : Instruction) (bit : Word) {S : Memory} (hD : 64 * M ≤ D) (hS : S.peak ≤ D) :
    leafCount (i.act M bit S) ≤ leafCount S + leafCount i.a + blockBits D + 2 * D + 400 := by
  refine act_cases (P := fun S' => leafCount S' ≤ _) i bit S (fun x => ?_) (fun x hx => ?_) ?_ (by omega)
  · have content : leafCount x ≤ 129 := leafCount_bitVec x
    simp only [Memory.leafCount_eq, Memory.setR, leafCount_cons, leafCount_pair]
    omega
  · have content : leafCount x ≤ 2 * (D + 65) + 1 := leafCount_le_of_size_le (by omega)
    simp only [Memory.leafCount_eq, Memory.setA, leafCount_cons, leafCount_pair]
    omega
  · have store : leafCount (S.write (S.areg i.a) [S.reg i.b]) ≤ leafCount S + blockBits D :=
      leafCount_write S (le_add_right ((S.areg_le _).trans hS)) (by simp)
    omega

theorem size_add_le {m n : ℕ} (hm : m.size ≤ D) (hn : n.size ≤ D) : (m + n).size ≤ D + 1 :=
  (Nat.size_add_le ..).trans (Nat.succ_le_succ (max_le hm hn))

private theorem leafCount_back (hD : 64 * M ≤ D) (hs : Low D s) :
    leafCount (s.back M) ≤ leafCount s + (blockBits D + 2 * D + 1) := by
  unfold Config.back
  split
  · next d stack e =>
    have freed : leafCount (s.top - d.qubits) ≤ 2 * D + 1 :=
      leafCount_le_of_size_le ((Nat.size_le_size (Nat.sub_le ..)).trans hs.top)
    have place : d.dst.size ≤ D := (max_le_iff.1 (hs.stack d (e ▸ .head _))).2
    have kept := leafCount_le_of_sublist (List.take_sublist (s.stores.length - d.stores) s.stores)
    have result := leafCount_writeTo (s.stores.take (s.stores.length - d.stores)) d.caller.u (le_add_right place)
      ((length_block (M := 64 * M) s.S (s.S.areg 0) d.bits).trans (Nat.succ_le_succ hD))
    simp only [Config.leafCount_eq, e, Waiting.leafCount_eq, leafCount_cons]
    omega
  · exact Nat.le_add_right ..

/-- The numbers that a handler takes from its host. -/
private theorem leafCount_host {t : Active} (h : t.peak ≤ D) :
    leafCount t.w ≤ 2 * D + 1 ∧ leafCount t.u ≤ 2 * D + 1 ∧ leafCount t.l ≤ 2 * D + 1 ∧ leafCount t.p ≤ 2 * D + 1 := by
  simp only [Active.peak, max_le_iff] at h
  exact ⟨leafCount_le_of_size_le h.1.1, leafCount_le_of_size_le h.1.2, leafCount_le_of_size_le h.2.1,
    leafCount_le_of_size_le h.2.2⟩

private theorem leafCount_call {L o v : ℕ} (hD : 64 * M ≤ D) (hs : Low D s) (hv : v.size ≤ D) (ha : a.1 ≤ M)
    (ha' : a.2.length ≤ M) :
    leafCount (s.call L M a o v) ≤ leafCount s + leafCount (s.pc + 1) + blockBits D + 2 * L + 12 * D + 20 := by
  unfold Config.call
  split
  · next x F e =>
    obtain ⟨inw, outw, buf, host⟩ := hs.port e
    have fewer := Nat.size_le_size (words_le x.queryWidth)
    have place : leafCount (v + words x.queryWidth) ≤ 2 * (D + 1) + 1 :=
      leafCount_le_of_size_le (size_add_le hv (by omega))
    have answer : leafCount x.answerWidth ≤ 2 * D + 1 := leafCount_le_of_size_le outw
    have handler : leafCount (min x.text L) ≤ 2 * L + 1 := leafCount_le_of_le (min_le_right ..)
    have query := leafCount_writeTo s.stores F.host.u (le_add_right buf)
      ((length_block (M := M) s.S v x.queryWidth).trans (show M + 1 ≤ D + 1 by omega))
    have numbers := leafCount_host host
    have zero : leafCount (0 : ℕ) = 1 := rfl
    simp only [Config.leafCount_eq, Waiting.leafCount_eq, Active.leafCount_eq, Active.next, leafCount_cons, Config.pc]
    omega
  · have answer : leafCount (s.S.write (v + a.1) a.2) ≤ leafCount s.S + blockBits D :=
      leafCount_write _ ((size_add_le hv ((Nat.size_le_self _).trans (by omega))).trans D.succ.le_succ) (by omega)
    exact (leafCount_advance answer _).trans (by omega)

private theorem leafCount_qcall {L o v : ℕ} (hs : Low D s) (hv : v.size ≤ D) :
    leafCount (s.qcall L o v) ≤ leafCount s + leafCount (s.pc + 1) + 2 * L + 16 * D + 40 := by
  have stay := leafCount_advance (s := s) (c := 0) le_rfl (s.pc + 1)
  unfold Config.qcall
  split
  · next x F e =>
    obtain ⟨inw, outw, -, host⟩ := hs.port e
    have block : leafCount (x.queryWidth + x.answerWidth) ≤ 2 * (D + 1) + 1 :=
      leafCount_le_of_size_le (size_add_le inw outw)
    have named : leafCount (x.queryWidth + x.answerWidth + F.host.w) ≤ 2 * (D + 2) + 1 :=
      leafCount_le_of_size_le (size_add_le (size_add_le inw outw) (le_add_right (max_le_iff.1 (max_le_iff.1 host).1).1))
    have window : leafCount s.panes.length ≤ 2 * (D + 3) + 1 :=
      leafCount_le_of_size_le (hs.lengths (by simp only [Config.made]; omega))
    have buffer : leafCount v ≤ 2 * D + 1 := leafCount_le_of_size_le hv
    have handler : leafCount (min x.text L) ≤ 2 * L + 1 := leafCount_le_of_le (min_le_right ..)
    have numbers := leafCount_host host
    have own := leafCount_host hs.task
    have zero : leafCount (0 : ℕ) = 1 := rfl
    dsimp only
    split
    · simp only [Config.leafCount_eq, Waiting.leafCount_eq, Active.leafCount_eq, Pane.leafCount_eq, Active.next,
        leafCount_cons,
        leafCount_concat, Config.pc]
      omega
    · omega
  · omega

private theorem leafCount_enter {i : Instruction} {B : ℕ} (hD : 64 * M ≤ D) (hs : Low D s) (hi : leafCount i ≤ B) :
    leafCount (s.enter M i) ≤ leafCount s + leafCount (s.pc + 1) + blockBits D + B * (4 * D + 2 + B) + B + 30 * D +
      100 := by
  have named : leafCount (s.fresh i) ≤ 2 * D + 1 := leafCount_le_of_size_le (hs.fresh i)
  have floor : leafCount s.top ≤ 2 * D + 1 := leafCount_le_of_size_le hs.top
  have top : leafCount (s.top + s.fresh i) ≤ 2 * (D + 1) + 1 :=
    leafCount_le_of_size_le (size_add_le hs.top (hs.fresh i))
  have reg (d) : leafCount (s.S.areg d) ≤ 2 * D + 1 := leafCount_le_of_size_le (hs.areg d)
  have place := size_add_le (hs.areg i.a) (hs.areg i.b)
  have result : leafCount (s.S.areg i.a + s.S.areg i.b) ≤ 2 * (D + 1) + 1 := leafCount_le_of_size_le place
  have buffer : leafCount (s.S.areg i.a + s.S.areg i.b + s.S.areg i.c) ≤ 2 * (D + 2) + 1 :=
    leafCount_le_of_size_le (size_add_le place (le_add_right (hs.areg i.c)))
  have bits : leafCount (wordBits * s.S.areg i.c) ≤ 2 * (D + 6) + 1 :=
    leafCount_le_of_size_le (Nat.size_le.2 (by have := Nat.size_le.1 (hs.areg i.c); rw [pow_add, wordBits]; omega))
  have new {n} (hn : n ≤ s.stores.length + s.callers.length + s.panes.length := by omega) :
      leafCount n ≤ 2 * (D + 3) + 1 := leafCount_le_of_size_le (hs.lengths (by simp only [Config.made]; omega))
  have own := leafCount_host hs.task
  rw [Instruction.leafCount_eq] at hi
  have port (x) (hx : x ∈ i.ports.map (Port.read s.S)) : leafCount x ≤ 4 * D + 2 + B := by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    have member : leafCount y ≤ leafCount i.ports := leafCount_le_of_mem hy
    simp only [Port.leafCount_eq, Port.read] at member ⊢
    linarith [reg y.queryWidth, reg y.answerWidth]
  have few : i.ports.length ≤ B := (length_lt_leafCount _).le.trans (by omega)
  have ports : leafCount (i.ports.map (Port.read s.S)) ≤ B * (4 * D + 2 + B) + 1 :=
    (leafCount_le_mul port).trans (by rw [List.length_map]; gcongr)
  have guest (l) (hl : l.length ≤ M) : leafCount (Memory.start [s.S.areg i.d] l) ≤ blockBits D + 2 * D + 7 := by
    have input : leafCount (put [] 0 l) ≤ 1 + blockBits D := leafCount_put [] zero_le (by omega)
    have one : leafCount (1 : ℕ) ≤ 3 := leafCount_le_of_le le_rfl
    have parts : leafCount (Memory.start [s.S.areg i.d] l) =
      1 + (leafCount (1 : ℕ) + leafCount (s.S.areg i.d) + 1 + leafCount (put [] 0 l)) := rfl
    linarith [reg i.d]
  have small : leafCount (0 : ℕ) = 1 ∧ leafCount (1 : ℕ) ≤ 3 := ⟨rfl, leafCount_le_of_le le_rfl⟩
  simp only [Config.enter, Config.leafCount_eq, Caller.leafCount_eq, Waiting.leafCount_eq, Active.leafCount_eq,
    Pane.leafCount_eq,
    Active.next, leafCount_cons, leafCount_concat, small.1, Config.pc]
  linarith [guest _ (length_read s.S.word (s.S.areg i.a) (s.S.areg i.b)), new (n := s.stores.length),
    new (n := s.callers.length), new (n := s.panes.length), small.2]

private theorem leafCount_step (hD : 64 * M ≤ D) (hs : Low D s) (ha : a.1 ≤ M) (ha' : a.2.length ≤ M) :
    leafCount (step T M a s) ≤ leafCount s + growth (leafCount T) D := by
  have room : blockBits D + leafCount T * (4 * D + 2 + leafCount T) + 20 * leafCount T + 30 * D + 500 ≤
      growth (leafCount T) D := by
    unfold growth blockBits
    nlinarith [Nat.zero_le (leafCount T * D), Nat.zero_le (D * D)]
  unfold step
  split
  · exact (leafCount_back hD hs).trans (by omega)
  rename_i i hi
  have text : leafCount (T.getD s.a.k []) ≤ leafCount T :=
    List.getD_of_forall (p := (leafCount · ≤ leafCount T)) (d := []) (fun _ => leafCount_le_of_mem) (enc T).size_pos _
  have ins : leafCount i ≤ leafCount T := (leafCount_le_of_mem (List.mem_of_getElem? hi)).trans text
  have len : (T.getD s.a.k []).length < leafCount T := (length_lt_leafCount _).trans_le text
  have pc : leafCount (s.pc + 1) ≤ 2 * leafCount T + 1 :=
    leafCount_le_of_le ((List.getElem?_eq_some_iff.1 hi).1.trans len)
  have texts : T.length < leafCount T := length_lt_leafCount T
  split_ifs
  · exact (leafCount_call hD hs (hs.areg _) ha ha').trans (by omega)
  · exact (leafCount_enter hD hs ins).trans (by omega)
  · exact (leafCount_qcall hs (hs.areg _)).trans (by omega)
  · have act : leafCount (i.act M (a.2.headD 0) s.S) ≤ leafCount s.S + leafCount i.a + blockBits D + 2 * D + 400 :=
      leafCount_act i _ hD hs.store
    rw [Instruction.leafCount_eq] at ins
    have next : leafCount (i.next s.S s.pc) ≤ 2 * leafCount T + 1 := by
      unfold Instruction.next
      split_ifs <;> omega
    have advance := leafCount_advance (s := s) (c := leafCount i.a + blockBits D + 2 * D + 400)
      (act.trans_eq (by simp only [Nat.add_assoc])) (i.next s.S s.pc)
    omega

/-- `x` is not larger than `j` transitions from `s` make it. -/
structure Grown (T : Table) (M : ℕ) (s : Config) (j : ℕ) (x : Config) : Prop where
  peak : x.peak ≤ s.peak + 64 * M + j * 65
  size : leafCount x ≤ leafCount s + j * growth (leafCount T) (65 * M)

theorem Grown.refl : Grown T M s 0 s := ⟨by omega, by simp⟩

theorem Grown.step {j n : ℕ} {x : Config} (h : Grown T M s j x) (hj : j < n) (room : s.peak + n * 128 ≤ M)
    (ha : a.1 ≤ M) (ha' : a.2.length ≤ M) : Grown T M s (j + 1) (step T M a x) := by
  obtain ⟨peak, size⟩ := h
  have peak' : (ProgramTable.step T M a x).peak ≤ max x.peak (64 * M) + 65 := peak_step
  have size' : leafCount (ProgramTable.step T M a x) ≤ leafCount x + growth (leafCount T) (65 * M) :=
    leafCount_step (by omega) (peak_le_iff.1 (by omega)) ha ha'
  exact ⟨by omega, by rw [add_one_mul]; omega⟩

end QL.ProgramTable
