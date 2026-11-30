/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import CryptoConsistency.Simulation.Interpreter.Lines

/-! # Counted loops

Runs are stated with the growth of the state's size (`Grows numSize`), so that one proof serves time and space. -/

namespace Crypto.Complexity.Interpreter

open Commands Cmd

variable {X : Type} {k n : ℕ} {c : Command X} {a : State X} {r : Reg}

/-- `c` as many times as `r` says, counting it down. -/
@[expose] public def times (r : Reg) (c : Command X) : Command X := isZero r ;; .loop (!·.flag) (c ;; dec r ;; isZero r)

/-- A counted loop whose states `σ i` are at most `k` larger than the first. -/
public theorem grows_times (σ : ℕ → State X) (line : c.loopFree = true) (first : (isZero r).eval nums a = σ 0)
    (flag : ∀ i ≤ n, (σ i).v.flag = decide (i = n))
    (turn : ∀ i < n, (c ;; dec r ;; isZero r).eval nums (σ i) = σ (i + 1))
    (small : ∀ z, SizeLe z a → ∀ i ≤ n, SizeLe (z + k) (σ i)) : Grows numSize k (times r c) a (σ n) n := by
  intro z h
  have body : (c ;; dec r ;; isZero r).loopFree = true := by simp [loopFree, line]
  have test := ((Grows.loopFree (c := isZero r) (by simp)).within (Z := numSize) h
    (z' := z + k + (times r c).len) (by simp [times, len]; omega)).1
  have turns := Exec.along (M := nums) (t := (!·.flag)) σ (by simp [flag]) fun i hi => ⟨by simp [flag, hi.le, hi.ne],
    turn i hi ▸ ((Grows.loopFree body).within (Z := numSize) (small z h i hi.le) (z' := z + k + (times r c).len)
      (by simp [times, len]; omega)).1⟩
  exact ⟨(test.seq (first ▸ turns)).mono (by omega), (small z h n le_rfl).mono (Nat.le_add_right ..)⟩

end Crypto.Complexity.Interpreter
