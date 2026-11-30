/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Given.Turing.Cmd
import Mathlib.Data.List.Basic

/-! # Numbers in unary on stacks -/

public section

namespace QL.Stacks

open Function
open List (replicate)

/-- Numbers in unary, each ended by a zero. -/
@[expose] def unary (l : List ℕ) : List Bool := l.flatMap fun n => replicate n true ++ [false]

@[simp] theorem unary_nil : unary [] = [] := rfl

theorem unary_cons (n : ℕ) (l : List ℕ) : unary (n :: l) = replicate n true ++ false :: unary l := by simp [unary]

theorem unary_append (l l' : List ℕ) : unary (l ++ l') = unary l ++ unary l' := by simp [unary]

theorem length_unary_le {l : List ℕ} {L} (h : ∀ n ∈ l, n ≤ L) : (unary l).length ≤ l.length * (L + 1) := by
  induction l with
  | nil => simp
  | cons n l ih =>
    have := ih fun m hm => h m (by simp [hm])
    have := h n (by simp)
    simp only [unary_cons, List.length_append, List.length_replicate, List.length_cons, Nat.add_mul]
    omega

private theorem iterate_cons (n : ℕ) (w : List Bool) : (true :: ·)^[n] w = replicate n true ++ w := by
  induction n <;> simp_all [iterate_succ_apply', List.replicate_succ]

private theorem iterate_tail (n : ℕ) (w : List Bool) : List.tail^[n] (replicate n true ++ w) = w := by
  induction n <;> simp_all [List.replicate_succ]

variable {ι : Type}

namespace Cmd

/-- The ones on top of `i` are removed. -/
def clear (i : ι) : Cmd ι := .each i .skip

/-- The ones on top of `i` are moved to `j`. -/
def move (i j : ι) : Cmd ι := .each i (.push j true)

/-- The ones on top of `i` are removed, and as many bits from `j`. -/
def subtract (i j : ι) : Cmd ι := .each i (.pop j)

/-- The ones on top of `i` are copied to `j`, by way of the empty stack `x`. -/
def copy (i j x : ι) : Cmd ι := .seq (.each i (.seq (.push j true) (.push x true))) (move x i)

/-- As many numbers as `x` says are moved from `i` to `j`. -/
def lift (i j x : ι) : Cmd ι := .loop x isOne (.seq (.pop x) (.seq (move i j) (.seq (.pop i) (.push j false))))

/-- All bits of `i` are moved to `j`. -/
def pour (i j : ι) : Cmd ι := .loop i Option.isSome (.seq (.ite i isOne (.push j true) (.push j false)) (.pop i))

end Cmd

namespace Exec

variable [DecidableEq ι] [Logged ι] {i j x : ι} {n : ℕ} {r w : List Bool} {s : ι → List Bool}

/-- Two families of stacks agree on every stack. -/
local macro "stackwise" : tactic =>
  `(tactic| (funext k; simp only [update_apply]; split_ifs <;> simp_all [iterate_cons, iterate_tail]))

theorem clear (ones : s i = replicate n true ++ r) (last : r.head? ≠ some true := by simp) (free : i ≠ log := by simp) :
    Exec (.clear i) s (update s i r) (3 * n + 1) :=
  (each (fun _ => id) free (fun _ => .skip) rfl ones last).of_eq (by simp) le_rfl

theorem move (ones : s i = replicate n true ++ r) (last : r.head? ≠ some true := by simp) (ne : i ≠ j := by simp)
    (free : i ≠ log := by simp) :
    Exec (.move i j) s (update (update s i r) j (replicate n true ++ s j)) (4 * n + 1) :=
  (each (update (fun _ => id) j (true :: ·)) free (fun _ => push.of_eq (by stackwise) le_rfl) (update_of_ne ne ..)
    ones last).of_eq (by stackwise) le_rfl

theorem subtract (ones : s i = replicate n true ++ r) (enough : s j = replicate n true ++ w)
    (last : r.head? ≠ some true := by simp) (ne : i ≠ j := by simp) (free : i ≠ log ∧ j ≠ log := by simp) :
    Exec (.subtract i j) s (update (update s i r) j w) (3 * n + 1) :=
  (each (update (fun _ => id) j List.tail) free.1 (fun _ => (pop free.2).of_eq (by stackwise) le_rfl)
    (update_of_ne ne ..) ones last).of_eq (by stackwise) le_rfl

theorem copy (ones : s i = replicate n true ++ r) (empty : s x = []) (last : r.head? ≠ some true := by simp)
    (apart : i ≠ j ∧ i ≠ x ∧ j ≠ x := by simp) (free : i ≠ log ∧ x ≠ log := by simp) :
    Exec (.copy i j x) s (update s j (replicate n true ++ s j)) (10 * n + 2) := by
  obtain ⟨ij, ix, jx⟩ := apart
  have twice := each (update (update (fun _ => id) j (true :: ·)) x (true :: ·)) free.1
    (fun _ => ((push (i := j) (b := true)).seq (push (i := x) (b := true))).of_eq (by stackwise) le_rfl)
    (by simp [ij, ix]) ones last
  exact (twice.seq (move (n := n) (r := []) (by simp [ix.symm, empty, iterate_cons]) nofun ix.symm free.2)).of_eq
    (by stackwise) (by omega)

theorem lift {l : List ℕ} {L : ℕ} (small : ∀ n ∈ l, n ≤ L) (numbers : s i = unary l ++ r)
    (count : s x = replicate l.length true) (apart : i ≠ j ∧ i ≠ x ∧ j ≠ x := by simp)
    (free : i ≠ log ∧ x ≠ log := by simp) :
    Exec (.lift i j x) s (update (update (update s x []) i r) j ((unary l).reverse ++ s j))
      (l.length * (4 * L + 6) + 1) := by
  obtain ⟨ij, ix, jx⟩ := apart
  induction l generalizing s with
  | nil => exact (done (by simp [count, isOne])).of_eq (by stackwise) (by simp)
  | cons n l ih =>
    have := small n (by simp)
    refine (again (by simp [count, isOne, List.replicate_succ])
      (.seq (.pop free.2) (.seq (move (n := n) (r := false :: (unary l ++ r)) (by simp [numbers, ix, unary_cons])
        nofun ij free.1) (.seq (.pop free.1) .push)))
      (ih (fun m hm => small m (by simp [hm])) (by simp [ij])
        (by simp [count, ix.symm, jx.symm, List.replicate_succ]))).of_eq (by rw [unary_cons]; stackwise) ?_
    simp only [List.length_cons, Nat.add_mul]
    omega

theorem pour (all : s i = w) (ne : i ≠ j := by simp) (free : i ≠ log := by simp) :
    Exec (.pour i j) s (update (update s i []) j (w.reverse ++ s j)) (5 * w.length + 1) := by
  induction w generalizing s with
  | nil => exact (done (by simp [all])).of_eq (by stackwise) (by simp)
  | cons b w ih =>
    have bit : Exec (.ite i isOne (.push j true) (.push j false)) s (update s j (b :: s j)) 3 := by
      cases b
      exacts [neg (by simp [all, isOne]) push, pos (by simp [all, isOne]) push]
    exact (again (by simp [all]) (bit.seq .pop) (ih (by simp [all, ne]))).of_eq (by stackwise) (by simp; omega)

end Exec

end QL.Stacks
