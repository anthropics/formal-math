/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Machine.Compose.Prefaces
import QL.Machine.Compose.Busy
import Crypto.Asm.Within
import Crypto.Words.Memory

/-! # A number that is told, and ones behind the input

A program that is told two numbers can be given the second one as ones behind its input, and conversely. -/

public section

namespace QL.Machine

open Crypto Crypto.Asm Asm.Code Crypto.Comp
open Prog (Store busy memOf)

/-- The words `l`, a zero and `j` ones. -/
abbrev notched (l : List Word) (j : ℕ) : List Word := l ++ 0 :: .replicate j 1

/-- The second number is erased. -/
@[expose] def erasing : Prog (Adjoin Empty) Empty := .cons (.atom (.acopy 2 3)) .nil

/-- The second number is written behind the input, which the first number counts. -/
@[expose] def notchC : Code Empty Empty :=
  atom (.mov 0 (.lit 1)) ;; atom (.aadd 1 (.reg 0)) ;;
    whileNot (.eq (.reg 2) (.reg 3)) (atom (.st (.reg 1) (.reg 0)) ;; atom (.aadd 1 (.reg 0)) ;;
      atom (.asub 2 (.reg 0))) ;;
    atom (.mov 0 (.lit 0))

/-- The ones at the end of the input are erased and counted. -/
@[expose] def tallyC : Code Empty Empty :=
  atom (.mov 0 (.lit 1)) ;; atom (.asub 1 (.reg 0)) ;; atom (.ld 1 (.reg 1)) ;;
    whileNot (.zero 1) (atom (.st (.reg 1) (.reg 2)) ;; atom (.aadd 2 (.reg 0)) ;; atom (.asub 1 (.reg 0)) ;;
      atom (.ld 1 (.reg 1))) ;; atom (.mov 0 (.lit 0))

@[inherit_doc notchC]
abbrev notching : Prog (Adjoin Empty) Empty := notchC.lift.text

@[inherit_doc tallyC]
abbrev tallying : Prog (Adjoin Empty) Empty := tallyC.lift.text

variable {Ω : Type} {ps ps' : List ℕ} {l input input' : List Word} {κ u n N : ℕ}

theorem before_erasing (A : Prog Ω Empty) : erasing.before A = A.behind [.atom (.acopy 2 3)] := by
  simp only [before_eq, erasing, silence, renameCalls]
  rfl

theorem prefaces_erasing : Prefaces erasing [κ, u] input [] [κ] input (κ + u + 4) ⊤ := by
  refine ⟨⟨one_pos, ?_⟩, rfl, inferInstanceAs (Withheld none (.cons (.atom _) .nil)), fun w => ?_⟩
  · rintro (_ | _) _ _ ⟨⟩ ⟨⟩
  refine .atom_le (u := .acopy 2 3) (n := 1) rfl (Prog.wt_le_succ 0) (.done rfl ⟨?_, ?_, le_top⟩)
  · refine congrArg (Store.mk _ · _ _) (funext fun a => ?_)
    rcases a with _ | _ | _ | a <;> simp [writeAt, Store.start]
  · have := Prog.wt_le_succ κ
    have := Prog.wt_le_succ u
    simp [erasing, Prog.length]
    omega

/-- Code without effects and literals, which keeps to the addresses below `n`. -/
private theorem prefaces_lift {c : Code Empty Empty}
    (run : c.Reaches (inMemory (.Iio n) 0) (Store.start ps input).forget fun D k =>
      D = (Store.start ps' input').forget ∧ k ≤ N) (free : c.hostFree) (plain : c.pool ⊆ ∅) (pos : 0 < c.size)
    (few : ps.length ≤ 4) (few' : ps'.length ≤ 4) (small : ∀ v ∈ ps, v ≤ n) :
    Prefaces c.lift.text ps input [] ps' input' (c.length + 4 * (n + 1) + N) ⊤ := by
  have avoids {q m} : (c.lift : Code (Adjoin Empty) Empty).Avoids q m := avoids_lift.2 (avoids_of_hostFree free)
  refine ⟨ends_text ((size_mapNames ..).symm ▸ pos), Classical.emit avoids 0 rfl, .emit avoids 0, fun w => ?_⟩
  obtain ⟨_, _, run, rfl, steps⟩ := run
  refine (Runs.text_start (next := fun _ => (ps', input')) (run.runs le_rfl ⟨rfl, steps⟩)
    ((pool_mapNames ..).symm ▸ plain) few (fun _ => few') small).mono fun _ _ _ ⟨store, time, _⟩ => ⟨store, ?_, le_top⟩
  have told : (ps.map Prog.wt).sum ≤ ps.length * (n + 1) := by
    simpa using List.sum_le_length_nsmul _ _ (List.forall_mem_map.2 fun v hv =>
      (Prog.wt_le_succ v).trans (Nat.succ_le_succ (small v hv)))
  have text : (c.lift : Code (Adjoin Empty) Empty).text.length = c.length := by
    rw [text, length_emit, length_mapNames]; rfl
  have := Nat.mul_le_mul_right (n + 1) few
  omega

private theorem memOf_notched (l : List Word) (j : ℕ) :
    writeAt (memOf (notched l j)) (l.length + j + 1) [1#wordBits] = memOf (notched l (j + 1)) ∧
      writeAt (memOf (notched l (j + 1))) (l.length + j + 1) [0#wordBits] = memOf (notched l j) ∧
      memOf (notched l j) (l.length + j) = if j = 0 then 0 else 1 := by
  simp only [funext_iff, writeAt_apply, memOf, notched, List.replicate_succ']
  grind

private theorem memOf_notched_zero (l : List Word) : memOf (notched l 0) = memOf l :=
  funext fun v => by simp only [memOf]; grind

theorem prefaces_notching :
    Prefaces notching [l.length, u] l [] [l.length + u + 1] (notched l u) (9 * (l.length + u + 3)) ⊤ := by
  refine (prefaces_lift (n := l.length + u + 1) (N := 5 * u + 4) ?_ rfl
    (by simp [notchC, Code.pool, Atom.pool, AOp.pool, DOp.pool, Test.pool]) (by decide) (by simp) (by simp)
    (by simp; omega)).mono (by simp [notchC, Code.length]; omega) le_rfl
  rw [busy.forget_start _ _ 1 1, busy.forget_start _ _ 1 2]
  refine .atom_seq trivial (.atom_seq trivial (.seq (.whileNot (fun i D k =>
    D = busy [1] [0, l.length + i + 1, u - i, 0] (memOf (notched l i)) (fun _ => 0) ∧ k = 5 * i) u
      ⟨by simp [memOf_notched_zero], rfl⟩ ?_ ?_)))
  · rintro i hi _ _ ⟨rfl, rfl⟩
    exact ⟨by simp; omega, .atom_seq (by simp; omega) (.atom_seq trivial (.atom trivial
      ⟨by simp [← (memOf_notched l i).1, Nat.sub_sub, Nat.add_assoc], rfl⟩))⟩
  · rintro _ _ ⟨rfl, rfl⟩
    exact ⟨by simp, .atom trivial ⟨by simp, by simp; omega⟩⟩

theorem prefaces_tallying :
    Prefaces tallying [l.length + u + 1] (notched l u) [] [l.length, u] l (10 * (l.length + u + 3)) ⊤ := by
  refine (prefaces_lift (n := l.length + u + 1) (N := 6 * u + 5) ?_ rfl
    (by simp [tallyC, Code.pool, Atom.pool, AOp.pool, DOp.pool, Test.pool]) (by decide) (by simp) (by simp)
    (by simp)).mono (by simp [tallyC, Code.length]; omega) le_rfl
  rw [busy.forget_start _ _ 3 1, busy.forget_start _ _ 3 0]
  refine .atom_seq trivial (.atom_seq trivial (.atom_seq trivial (.seq (.whileNot (fun i D k => ∃ j, i + j = u ∧
    D = busy [1, if j = 0 then 0 else 1, 0] [0, l.length + j, i] (memOf (notched l j)) (fun _ => 0) ∧ k = 6 * i) u
      ⟨u, Nat.zero_add u, by simp [(memOf_notched l u).2.2], rfl⟩ ?_ ?_))))
  · rintro i hi _ _ ⟨_ | j, left, rfl, rfl⟩
    · omega
    obtain ⟨-, erased, word⟩ := memOf_notched l j
    exact ⟨by simp, .atom_seq (by simp; omega) (.atom_seq trivial (.atom_seq trivial (.atom trivial
      ⟨j, by omega, by simp [← Nat.add_assoc, erased, word], rfl⟩)))⟩
  · rintro _ _ ⟨j, left, rfl, rfl⟩
    obtain rfl : j = 0 := by omega
    exact ⟨by simp, .atom trivial ⟨by simp [memOf_notched_zero], by simp; omega⟩⟩

end QL.Machine
