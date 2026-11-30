/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Circuits.Lists
public import QL.Close.Long.Basic
import QL.Data.Sizes.Rules
import QL.Quantum.Texts.Gates.Listed
import QL.Quantum.Long.Closings.Prints
import QL.P01.Ball.Written
import QL.Quantum.Listing.Written.Counted
import QL.Run.Long.Rules.Shared
import QL.Run.Long.Rules.Trees

/-! # Lists that are computed in turn are determined and can be written out; a register of entries spells one list -/

public section

namespace QL.Consistency

open Crypto Common

/-- CONSISTENCY of `InTurn`: the program and the first state determine the list. -/
theorem inTurn_unique {P : Prog Empty Empty} {T : ℝ} {s : BinaryTree} {l l' : List BinaryTree} (h : InTurn P T s l)
    (h' : InTurn P T s l') : l = l' := h.unique h'

/-- A circuit with the description of a program that computes its operations in turn. -/
private structure Described (G : Type) [Gates G] [Enc G] where
  C : Common.QuantumCircuit G
  d : ProgramTable.Table × ℕ
  p : BinaryTree
  t : ℕ
  listed : ∃ A, ProgramTable.DescribesAt d.1 nofun A d.2 ∧ C.IsUniform A p t

/-- A circuit whose operations are computed in turn is written as `RegevWhole` asks: one program runs the described
program `d` again and again. -/
theorem exists_writer {G : Type} [Gates G] [Enc G] : ∃ (s : Tape.Source) (c : ℕ), ∀ (C : Common.QuantumCircuit G)
    (d : ProgramTable.Table × ℕ) (p : BinaryTree) (t : ℕ),
      (∃ A, ProgramTable.DescribesAt d.1 nofun A d.2 ∧ C.IsUniform A p t) →
    C.steps.length ≤ 2 ^ t → let b := (t + leafCount (d, p) + 2) ^ c
    DeterministicTime s.det (d, p, UnaryNumber.mk t) ((C.steps.length + 1) * b : ℕ)
      (· = enc ((C.outputQubits, C.otherQubits), C.steps)) ∧
      leafCount (C.outputQubits, C.otherQubits) ≤ b ∧ (∀ g ∈ C.steps, leafCount g ≤ b) ∧ C.steps.length ≤ 2 ^ b := by
  let told (i : Described G) := (i.d, i.p, UnaryNumber.mk i.t)
  let sz (i : Described G) := i.t + leafCount (i.d, i.p)
  have time {V} : PBd ⟨Described G, V, sz⟩ (·.t) := PBd.sz.of_le fun _ => Nat.le_add_right ..
  have short {V} : PBd ⟨Described G, V, sz⟩ fun i => leafCount (told i) :=
    ((PBd.sz.mul (.const 3)).add (.const 1)).of_le fun i => by
      simp only [told, sz, leafCount_pair, leafCount_un_mk]
      omega
  have given : Poly (Tape.shown told sz) told := ⟨.inp, short⟩
  obtain ⟨qubits, steps⟩ :=
    Common.QuantumCircuit.streams_of_described given.fst given.snd.snd given.snd.fst fun i : Described G => i.listed
  have long := (Lng.small qubits).mk
    (steps.lng (V := fun _ => []) (T := fun i : Described G => i.C.steps.length) short .refl .top)
  obtain ⟨s, k, run⟩ := (long.toVal.of_shown short).exists_dtime_fit (.of_bd short)
  obtain ⟨K, hK, members⟩ := steps.small
  obtain ⟨e, bits⟩ := ((qubits.leafCount.add hK).add time).exists_le
  refine ⟨s, max k e, fun C d p t listed few => ?_⟩
  let i : Described G := ⟨C, d, p, t, listed⟩
  have more {j} (le : j ≤ max k e) : (sz i + 2) ^ j ≤ (sz i + 2) ^ max k e := Nat.pow_le_pow_right (Nat.succ_pos _) le
  have total := Nat.cast_le (α := ℝ).2 (Nat.mul_le_mul_left (C.steps.length + 1) (more (le_max_left ..)))
  have room := (bits i).trans (more (le_max_right ..))
  exact ⟨(run i).mono total total fun _ => id, le_of_add_le_left (le_of_add_le_left room),
    fun g mem => (members i g mem).trans (le_of_add_le_right (le_of_add_le_left room)),
    few.trans (Nat.pow_le_pow_right two_pos (le_of_add_le_right room))⟩

open IntLat

variable {α : Type} [Enc α] {n κ : ℕ} {l l' : List α}

theorem fitsIn_of_sortedIn (h : SortedIn n κ l) : FitsIn n κ l :=
  ⟨by simpa using (List.sublist_append_right ..).length_le.trans h.count.le,
    fun _ mem => h.width _ (List.mem_append_right _ (List.mem_map_of_mem mem))⟩

/-- A register in the format of Convention A.9 begins with the entries of one list only. -/
theorem eq_of_slots [Enc.Injective α] (h : FitsIn n κ l) (h' : FitsIn n κ l') {y : List Bool}
    (begins : inCells κ (slots n l) <+: y) (begins' : inCells κ (slots n l') <+: y) : l = l' := by
  let cell (a : α) := (true :: bitsOf a).takeD κ false
  have count {l : List α} (h : FitsIn n κ l) : (slots n l).length = n := by simp [slots, h.1]
  have lengths {l : List α} (h : FitsIn n κ l) :
      ((slots n l).map (·.takeD κ false)).map List.length = .replicate n κ := by
    simp [List.eq_replicate_iff, count h]
  have padded {l : List α} (h : FitsIn n κ l) (a) (mem : a ∈ l) : ∃ zeros, cell a = true :: (bitsOf a ++ zeros) :=
    ⟨_, List.takeD_of_length_le (l := true :: _) (h.2 a mem)⟩
  have members {l : List α} (h : FitsIn n κ l) :
      ((slots n l).map (·.takeD κ false)).filter (·.headD false) = l.map cell := by
    have empty : (List.replicate κ false).headD false = false := by cases κ <;> rfl
    simp only [slots, List.map_append, List.map_replicate, List.takeD_nil, List.filter_append, List.filter_replicate,
      empty, List.map_map]
    refine List.filter_eq_self.2 (List.forall_mem_map.2 fun a mem => ?_)
    obtain ⟨_, e⟩ := padded h a mem
    exact congrArg (·.headD false) e
  have equal_length := (length_inCells_slots (κ := κ) h.1).trans (length_inCells_slots h'.1).symm
  have cells := List.eq_iff_flatten_eq.2 ⟨(List.prefix_of_prefix_length_le begins begins' equal_length.le).eq_of_length
    equal_length, (lengths h).trans (lengths h').symm⟩
  have entries : l.map cell = l'.map cell := (members h).symm.trans ((congrArg _ cells).trans (members h'))
  refine List.ext_getElem (by simpa using congrArg List.length entries) fun i hi hi' => ?_
  have same : cell l[i] = cell l'[i] := by simpa [hi, hi'] using congrArg (·[i]?) entries
  obtain ⟨_, e⟩ := padded h _ (List.getElem_mem hi)
  obtain ⟨_, e'⟩ := padded h' _ (List.getElem_mem hi')
  have tails := List.tail_eq_of_cons_eq (e.symm.trans (same.trans e'))
  exact Enc.Injective.inj (BinaryTree.eq_of_prefixCode_prefix ⟨_, tails⟩ (List.prefix_append ..))

end QL.Consistency
