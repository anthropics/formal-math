/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Model.Turing
public import QL.Tactic.Small

/-! # Strings on the tapes of a Turing machine -/

public section

namespace QL

open Function

namespace Turing

variable {Γ : Type}

theorem tape_zero (w : List Γ) : tape w 0 = w.head? := by
  cases w <;> simp [tape]

/-- The first symbol is erased and the head moves right. -/
theorem tape_tail (w : List Γ) : tape w.tail = fun z => update (tape w) 0 none (z + 1) := by
  funext z
  obtain ⟨n, rfl | rfl⟩ := z.eq_nat_or_neg <;> grind [tape]

/-- The head has moved left and writes a symbol. -/
theorem tape_cons (g : Γ) (w : List Γ) : tape (g :: w) = update (fun z => tape w (z - 1)) 0 (some g) := by
  funext z
  rcases z with (_ | n) | n <;> simp [tape, show ∀ n : ℕ, ¬1 ≤ Int.negSucc n by omega,
    show ∀ n : ℕ, (0 : ℤ) ≤ n + 1 ∧ (n : ℤ) + 1 ≠ 0 by omega]

theorem string_tape (w : List Γ) : string (tape w) = w := by
  have cell (n : ℕ) : tape w n = w[n]? := by simp [tape]
  have blank : ∃ n : ℕ, tape w n = none := ⟨w.length, by simp [cell]⟩
  have first : Nat.find blank = w.length := by simp [Nat.find_eq_iff, cell]
  rw [string, dite_eq_left blank, first]
  clear first blank
  simp only [cell]
  clear cell
  induction w <;> simp_all [List.range_succ_eq_map, List.filterMap_map]

end Turing

/-- Steps that lead to a state are neither calls nor the end. -/
theorem OracleTuring.play_add {k : ℕ} {Q : Type} {M : OracleTuring k Q} {m : ℕ} {c q T}
    (run : M.step^[m] c = (.inl q, T)) (n : ℕ) : M.play (n + m) c = M.play n (.inl q, T) := by
  induction m generalizing c with
  | zero => exact congrArg _ run
  | succ m ih =>
    obtain ⟨_ | b, _⟩ := c
    · exact ih run
    · rw [iterate_fixed (f := M.step) rfl] at run
      cases run

end QL
