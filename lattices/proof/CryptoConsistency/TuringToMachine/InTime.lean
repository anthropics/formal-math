/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import CryptoConsistency.TuringToMachine.Run

/-! # A Turing machine on the word RAM for a polynomial number of steps -/

namespace Crypto.Complexity.TuringToMachine

open Turing Lang TM2
open scoped PolyBd

variable (A : TM2ComputableAux Bool Bool)

/-- A machine that is given at least `poly c n` steps computes a polynomial-time function. -/
public theorem exists_stopped (c : ℕ) : ∃ f, Machine.PolyTimeStr f ∧
    ∀ x z : List Bool, run A x (poly c x.length) = haltWith A z → f x = z := by
  let H : LenExpr := .add .var (.mul (.nextPow2 (.poly c)) (.const (growth A)))
  let B : LenExpr := .add (.log2 (.poly c)) (.const 1)
  let P := simulate A H B fun n => by simp only [H, LenExpr.eval]; omega
  choose f returns unique using P.existsUnique_returns
  refine ⟨f, P.polyTimeStr ((LenExpr.nextPow2 (.poly c)).polyBd.add (.const 1)) returns, fun x z halt => ?_⟩
  have steps : H.eval x.length = x.length + 2 ^ B.eval x.length * growth A := rfl
  have late : poly c x.length ≤ 2 ^ B.eval x.length := Nat.lt_log2_self.le
  have := Nat.mul_le_mul_right (growth A) late
  have := Nat.le_mul_of_pos_left (growth A) (Nat.two_pow_pos (B.eval x.length))
  refine (unique x z (returns_simulate (b := H.eval x.length - growth A) (fun j hj => (inColumns_run x j).mono ?_)
    (by omega) (run_of_halt halt late) ((halt ▸ inColumns_run x _).length_le.trans (by omega)))).symm
  have := Nat.succ_mul .. ▸ Nat.mul_le_mul_right (growth A) hj
  omega

/-- Polynomial time on Turing machines is polynomial time on the word RAM. -/
public theorem polyTimeStr {f : List Bool → List Bool} (h : TM2.PolyTimeStr f) : Machine.PolyTimeStr f := by
  obtain ⟨h⟩ := h
  obtain ⟨c, hc⟩ := exists_exponent h
  obtain ⟨g, time, same⟩ := exists_stopped h.toTM2ComputableAux c
  exact funext (fun x => same x _ (hc x)) ▸ time

end Crypto.Complexity.TuringToMachine
