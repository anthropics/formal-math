/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Crypto.Asm.Near
public import Crypto.Asm.Runs
public import Crypto.Words.PolyBd
public import Crypto.Machine.Certificates
import Crypto.Asm.Sound

/-! # Code that may run for exponentially many steps in little memory

In `2 ^ B` steps an address register grows to at most `B` bits and a constant: the registers take polynomial space. -/

namespace Crypto.Asm.Code

open Prog (wt)
open scoped PolyBd

variable {Ω Ξ α : Type}

/-- The space of the assembled code, and the logarithm of its time, at a level up to `n` with `B` cells. -/
@[expose] public def longBound (c : Code Ω Ξ) (n B : ℕ) : ℕ :=
  c.overhead + (n + 1) + c.written.toLeft.card + c.written.toRight.card * (n + c.pool.length + B + 67) + 2 * B + 1

public theorem polyBd_longBound (c : Code Ω Ξ) {n B : ℕ → ℕ} (hn : PolyBd n) (hB : PolyBd B) :
    PolyBd fun k => c.longBound (n k) (B k) := by
  unfold longBound; poly_bd

/-- Code that writes below `B`, hosts programs in space `B` and ends within `2 ^ B` steps. -/
public theorem within_of_long [DecidableEq Ω] [DecidableEq Ξ] {ar : Arity Ω Ξ} {c : Code Ω Ξ} {n N B : ℕ}
    {Inp : List Word → Prop} {t : List Word → Comp ar.qsig α} (hn : n ≤ N)
    (run : ∀ l, Inp l → c.Runs ar.qsig ar.prices (inMemory (.Iio B) B) 0 (.start [n] l) (t l) fun _ _ k => k ≤ 2 ^ B) :
    c.assemble.Within ar [n] 0 (2 ^ c.longBound N B) Inp ∧ c.assemble.SpaceWithin ar [n] 0 (c.longBound N B) Inp := by
  have level : wt n ≤ N + 1 := (Prog.wt_le_succ n).trans (Nat.succ_le_succ hn)
  refine ⟨(within_assemble (by simp) run).mono ((add_le_two_pow le_rfl).trans (Nat.pow_le_pow_right two_pos ?_)),
    fun T O R l hl r hr halted => (spaceWithin_assemble (T := n) (A := .range B) (by simp) (by simp)
      (fun _ => by simp) le_rfl run T O R l hl r hr halted).trans ?_⟩
  · simp only [longBound, List.map_singleton, List.sum_singleton]; omega
  · have steps := Nat.mul_le_mul_left (2 ^ 64) (add_le_two_pow (a := c.pool.length) (le_refl (2 ^ B)))
    have address := Prog.wt_le_succ_of_le (add_le_two_pow (a := n) (steps.trans_eq (pow_add ..).symm))
    have := Nat.mul_le_mul_left c.written.toRight.card (address.trans (show _ ≤ N + c.pool.length + B + 67 by omega))
    have := c.overhead_eq
    simp only [longBound, spaceBound, List.length_singleton, Finset.card_range]; omega

end Crypto.Asm.Code
