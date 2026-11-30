/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.Machine.Text.Tail
import Crypto.Words.WriteAt
public import Crypto.Machine.Computes
public import Crypto.Machine.Forget
public import Crypto.Machine.Runs
public import QLStatement.Base.Machine.Guest.Behind

/-! # A program that is told two numbers, run by a host that tells one

The input is followed by a zero and `u` ones. A loop in front of the program counts and erases the ones. -/

public section

namespace QL.Machine

open Crypto Prog

variable {Ω Ξ α : Type}

/-- Told the length of its input, the program walks back from the end; each one that it meets is erased and counted in
the second address register. At the zero, `P` is run. -/
@[expose] def counting (P : Prog Ω Ξ) : Prog Ω Ξ :=
  P.behind [.atom (.const 0 1), .atom (.asub 1 0), .atom (.ld 1 1), .jz 1 7, .atom (.st 1 2), .atom (.aadd 2 0), .jmp 1,
    .atom (.const 0 0)]

theorem length_counting (P : Prog Ω Ξ) : (counting P).length = P.length + 8 :=
  (length_behind ..).trans (Nat.add_comm ..)

theorem classical_counting {P : Prog Ω Ξ} (h : P.Classical) : (counting P).Classical := h.behind _ rfl

variable {Θ : QSig Ω Ξ} {P : Prog Ω Ξ} {t : Comp Θ α} {R : α → Store → Cost → Prop} {input : List Word} {w κ u z : ℕ}

/-- The result of the given program, with `n` more steps. -/
private def Late (R : α → Store → Cost → Prop) (n : ℕ) (a : α) (D : Store) (c : Cost) : Prop :=
  ∃ D' c', R a D' c' ∧ D.forget = D'.forget ∧ c.steps ≤ n + c'.steps

private theorem late_succ {pc n : ℕ} {C C' : Store} (h : P.Runs Θ w pc C t (Late R n)) :
    P.Runs Θ w pc C t (after ⟨1, C'.fp⟩ (Late R (n + 1))) :=
  h.mono fun _ _ _ ⟨D, c, result, same, steps⟩ => ⟨D, c, result, same, by simp only [Cost.add_steps]; omega⟩

private theorem runs_behind (l : List (Instr Ω Ξ)) {C C' : Store} (h : P.Runs Θ w 0 C t R)
    (same : C'.forget = C.forget) : (P.behind l).Runs Θ w l.length C' t (Late R 0) :=
  Runs.behind (R := fun a E n => ∃ D c, R a D c ∧ E = D.forget ∧ n ≤ 0 + c.steps) _ same
    (h.mono fun _ D c result => ⟨D, c, result, rfl, (Nat.zero_add _).ge⟩)
    fun _ _ _ _ le ⟨D, c, result, store, steps⟩ => ⟨D, c, result, store, le.trans steps⟩

private theorem erase_last (l : List Word) (x : Word) :
    writeAt (writeAt (fun _ => 0) 0 (l ++ [x])) l.length [0] = writeAt (fun _ => 0) 0 l := by
  funext i
  obtain lt | rfl | gt := lt_trichotomy i l.length
  · simp [writeAt, lt, lt.not_ge, List.getElem?_append_left]
  · simp [writeAt]
  · rw [writeAt_outside _ _ _ (.inr gt), writeAt_outside _ _ _ (.inr (by simpa)),
      writeAt_outside _ _ _ (.inr (by omega))]

/-- With `j` ones left and `i` ones counted; the number `z` in the third register is kept. -/
private theorem runs_loop (h : P.Runs Θ w 0 (.start [κ, u, z] input) t R) (len : input.length = κ) {i j : ℕ}
    (sum : i + j = u) {C : Store} (one : C.regs 0 = 1) (zero : ∀ d, 2 ≤ d → C.regs d = 0)
    (told : C.aregs = writeAt (fun _ => 0) 1 [κ + j + 1, i, z])
    (mem : C.mem = writeAt (fun _ => 0) 0 (input ++ 0 :: .replicate j 1)) :
    (counting P).Runs Θ w 1 C t (Late R (6 * j + 4)) := by
  induction j generalizing i C with
  | zero =>
    have last : C.mem (C.aregs 1 - 1) = 0 := by simp [mem, told, writeAt, len]
    refine .atom rfl (late_succ (.atom rfl (late_succ (.jz rfl (late_succ ?_)))))
    rw [ite_eq_left (by simp [Atom.act, one, last])]
    refine .atom rfl (late_succ (runs_behind _ h ?_))
    simp only [Atom.act, Store.start, Store.forget, one, Store.mk.injEq, and_true]
    refine ⟨funext fun d => ?_, funext fun a => ?_, ?_⟩
    · rcases d with _ | _ | d <;> simp [last, zero]
    · rcases a with _ | _ | _ | _ | a <;> simp [told, writeAt, ← sum]
    · rw [← erase_last input 0, ← show C.mem = writeAt _ 0 (input ++ [0]) from mem, len,
        ← writeAt_single_eq_self C.mem κ, writeAt_single_single, show C.mem κ = 0 by simpa [told, writeAt] using last]
  | succ j ih =>
    have last : C.mem (C.aregs 1 - 1) = 1 := by simp [mem, told, writeAt, len]
    refine .atom rfl (late_succ (.atom rfl (late_succ (.jz rfl (late_succ ?_)))))
    rw [ite_eq_right (by simp [Atom.act, one, last])]
    refine .atom rfl (late_succ (.atom rfl (late_succ (.jmp rfl (late_succ (ih (i := i + 1) (by omega) ?_ ?_ ?_ ?_))))))
    · simp [Atom.act, one]
    · exact fun d hd => by simpa [Atom.act, show d ≠ 1 by omega] using zero d hd
    · exact funext fun a => by
        rcases a with _ | _ | _ | _ | a <;> simp [Atom.act, told, one, writeAt, Nat.add_assoc]
    · have place : C.aregs 1 - 1 = (input ++ 0 :: .replicate j 1).length := by simp [told, writeAt, len]
      rw [← erase_last (input ++ 0 :: .replicate j 1) 1]
      simp [Atom.act, one, zero, place, mem, List.replicate_succ']

private theorem runs_counting (h : P.Runs Θ w 0 (.start [κ, u, z] input) t R) (len : input.length = κ) :
    (counting P).Runs Θ w 0 (.start [κ + u + 1, 0, z] (input ++ 0 :: .replicate u 1)) t (Late R (6 * u + 5)) := by
  refine .atom rfl (late_succ (runs_loop (i := 0) h len (Nat.zero_add u) ?_ ?_ ?_ rfl))
  · simp [Atom.act]
  · exact fun d hd => by simp [Atom.act, Store.start, show d ≠ 0 by omega]
  · exact funext fun a => by rcases a with _ | _ | _ | _ | a <;> simp [Atom.act, Store.start, writeAt]

/-- The program computes on the longer input what `P` computes when it is told `κ` and `u`. -/
theorem computes_counting {m : ℕ} {t : List Word → Comp Θ (Fin m → Word)} {T T' : Prices Ω Ξ → ℕ}
    (h : P.Computes Θ [κ, u] w t T (· = input)) (len : input.length = κ) (time : ∀ p, T p + κ + 7 * u + 15 ≤ T' p) :
    (counting P).Computes Θ [κ + u + 1] w (fun _ => t input) T' (· = input ++ 0 :: .replicate u 1) := by
  refine ⟨fun p => (h.width_le p).trans (by have := time p; omega), ?_⟩
  rintro p _ rfl
  rw [← Store.start_append_zero, ← Store.start_append_zero]
  refine (runs_counting (Store.start_append_zero [κ, u] input ▸ h.runs p input rfl) len).mono ?_
  rintro _ D _ ⟨D', _, ⟨result, spent⟩, same, steps⟩
  have told : wt (κ + u + 1) ≤ κ + u + 2 := wt_le_succ _
  have later := time p
  refine ⟨result.trans (congrArg (Store.words · m) same.symm :), ?_⟩
  simp only [length_counting, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  omega

/-! ## Both numbers are counted -/

/-- The number in the address register `b` moves to the register `a`; then `P` is run. -/
@[expose] def moving (a b : ℕ) (P : Prog Ω Ξ) : Prog Ω Ξ := P.behind [.atom (.acopy a b), .atom (.acopy b 4)]

/-- The input is followed by two numbers in unary, each after a zero; `P` is told the last one first. -/
@[expose] def countingBoth (P : Prog Ω Ξ) : Prog Ω Ξ := counting (moving 3 2 (counting (moving 1 3 P)))

theorem length_countingBoth (P : Prog Ω Ξ) : (countingBoth P).length = P.length + 20 := by
  have moves a b (P : Prog Ω Ξ) : (moving a b P).length = P.length + 2 := (length_behind ..).trans (Nat.add_comm ..)
  simp only [countingBoth, length_counting, moves]

/-- The numbers `ps` become the numbers `qs`. -/
private theorem runs_moving {a b : ℕ} {ps qs : List ℕ} (h : P.Runs Θ w 0 (.start qs input) t R)
    (blank : ((Atom.acopy a b).act (.start ps input)).aregs 4 = 0)
    (regs : writeAt ((Atom.acopy a b).act (.start ps input)).aregs b [0] = (Store.start qs input).aregs := by
      funext r; rcases r with _ | _ | _ | _ | r <;> simp [Atom.act, Store.start, writeAt]) :
    (moving a b P).Runs Θ w 0 (.start ps input) t (Late R ((Store.start ps input).aregs b + 2)) := by
  have moved : (Atom.acopy b 4).act ((Atom.acopy a b).act (.start ps input)) = .start qs input :=
    congrArg (Store.mk _ · _ _) ((congrArg (writeAt _ b [·]) blank).trans regs)
  have tail : (moving a b P).Runs Θ w 2 (.start qs input) t (Late R 0) := runs_behind _ h rfl
  refine .atom_le rfl (wt_le_succ _)
    (.atom_le rfl ((congrArg wt blank).trans_le (wt_le_succ 0)) (moved ▸ tail.mono ?_))
  exact fun _ _ _ ⟨D, c, result, same, steps⟩ => ⟨D, c, result, same, by simp only [Cost.add_steps]; omega⟩

/-- Told the length of the longer input, the program makes the run of `P` that is told `κ` and `u`. -/
theorem runs_countingBoth (h : P.Runs Θ w 0 (.start [κ, u] input) t R) :
    (countingBoth P).Runs Θ w 0
      (.start [input.length + u + 1 + κ + 1] ((input ++ 0 :: .replicate u 1) ++ 0 :: .replicate κ 1)) t fun a D c =>
        ∃ D' c', R a D' c' ∧ D.forget = D'.forget ∧ c.steps ≤ 8 * κ + 6 * u + 14 + c'.steps := by
  have inner := runs_moving (a := 1) (b := 3) (ps := [input.length, u, κ]) h rfl
  have outer := runs_moving (a := 3) (b := 2) (ps := [input.length + u + 1, κ, 0]) (runs_counting inner rfl) rfl
  rw [← Store.start_append_zero, ← Store.start_append_zero]
  refine (runs_counting outer (by simp [Nat.add_assoc])).mono ?_
  rintro a D c ⟨_, _, ⟨_, _, ⟨_, _, ⟨D', c', result, same₁, steps₁⟩, same₂, steps₂⟩, same₃, steps₃⟩, same₄, steps₄⟩
  refine ⟨D', c', result, same₄.trans (same₃.trans (same₂.trans same₁)), ?_⟩
  change _ ≤ κ + 2 + _ at steps₁ steps₃
  omega

end QL.Machine
