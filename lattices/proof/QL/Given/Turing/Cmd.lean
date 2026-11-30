/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Tactic.Small

/-! # Structured programs on stacks of bits -/

public section

namespace QL.Stacks

open Function

/-- Programs on the stacks `ι`. A test reads the top of a stack (`none` if it is empty). -/
inductive Cmd (ι : Type) : Type
  | skip
  | push (i : ι) (b : Bool)
  | pop (i : ι)
  | seq (c d : Cmd ι)
  | ite (i : ι) (test : Option Bool → Bool) (c d : Cmd ι)
  | loop (i : ι) (test : Option Bool → Bool) (c : Cmd ι)

/-- One of the stacks is a log: nothing is taken from it. -/
class Logged (ι : Type) : Type where
  log : ι

export Logged (log)

variable {ι : Type} [DecidableEq ι] [Logged ι]

/-- The program leads from the stacks `s` to the stacks `s'` in at most `t` steps. -/
inductive Exec : Cmd ι → (ι → List Bool) → (ι → List Bool) → ℕ → Prop
  | skip {s} : Exec .skip s s 1
  | push {i b s} : Exec (.push i b) s (update s i (b :: s i)) 2
  | pop {i s} (free : i ≠ log := by first | assumption | simp) : Exec (.pop i) s (update s i (s i).tail) 1
  | seq {c d s s' s'' m n} : Exec c s s' m → Exec d s' s'' n → Exec (.seq c d) s s'' (m + n)
  | pos {i test c d s s' n} : test (s i).head? = true → Exec c s s' n → Exec (.ite i test c d) s s' (n + 1)
  | neg {i test c d s s' n} : test (s i).head? = false → Exec d s s' n → Exec (.ite i test c d) s s' (n + 1)
  | done {i test c s} : test (s i).head? = false → Exec (.loop i test c) s s 1
  | again {i test c s s' s'' m n} : test (s i).head? = true → Exec c s s' m → Exec (.loop i test c) s' s'' n →
      Exec (.loop i test c) s s'' (m + n + 1)
  | mono {c s s' m n} : Exec c s s' m → m ≤ n → Exec c s s' n

theorem Exec.of_eq {c : Cmd ι} {s s' s'' m n} (h : Exec c s s' m) (e : s' = s'') (le : m ≤ n) : Exec c s s'' n :=
  e ▸ h.mono le

/-- The test whether a stack has a one on top. -/
@[expose] def isOne : Option Bool → Bool := (· == some true)

/-- The ones on top of `i` are removed, and `c` is run once for each. -/
@[expose] def Cmd.each (i : ι) (c : Cmd ι) : Cmd ι := .loop i isOne (.seq (.pop i) c)

/-- If `c` applies `g j` to the stack `j` and leaves `i` alone, the loop does so as often as there are ones. -/
theorem Exec.each {i : ι} {c : Cmd ι} (g : ι → List Bool → List Bool) {t n : ℕ} {r s} (free : i ≠ log)
    (body : ∀ s, Exec c s (fun j => g j (s j)) t) (alone : g i = id) (ones : s i = .replicate n true ++ r)
    (last : r.head? ≠ some true) : Exec (.each i c) s (update (fun j => (g j)^[n] (s j)) i r) ((t + 2) * n + 1) := by
  induction n generalizing s with
  | zero => exact (Exec.done (by simpa [ones, isOne] using last)).of_eq (by simp [← show s i = r from ones]) le_rfl
  | succ n ih =>
    refine (Exec.again (by simp [ones, isOne, List.replicate_succ]) (.seq .pop (body _))
      (ih (by simp [alone, ones, List.replicate_succ]))).of_eq (funext fun j => ?_) (by rw [Nat.mul_succ]; omega)
    obtain rfl | ne := eq_or_ne j i <;> simp [*]

end QL.Stacks
