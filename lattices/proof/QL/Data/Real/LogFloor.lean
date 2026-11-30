/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.Data.Real.Fun
public import QL.Poly.Tactic.Derive
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import QL.Num.App.FloorLog
import QL.Num.Round.Log
public import PaperDetails.Common.Code

/-! # Polynomial time: the integer part of the natural logarithm of an integer -/

open Real

namespace QL

variable {Γ : Ctx} {n c : Γ.ι → ℕ}

private theorem poly_exp_le (hc : PolyU Γ c) (hn : Poly Γ n) : Poly Γ fun i => exp (c i) ≤ n i := by
  let places (c : ℕ) : ℕ := (37 * c ^ 2).size * (8 * c ^ 2 + 1) + 1
  have enough (c : ℕ) : 2 * (37 * c ^ 2) ^ (8 * c ^ 2 + 1) < 2 ^ places c := by
    rw [pow_succ' 2, pow_mul 2]
    gcongr
    exact Nat.lt_size_self _
  have precision : PolyU Γ fun i => places (c i) := by poly [places]
  have approx := ((PolyA.natCast hc.toPoly).exp (hc.bd.of_le fun i => by simp)).at precision
  have test : Poly Γ fun i => if c i = 0 then 1 ≤ n i else app (exp (c i)) (places (c i)) < n i := by poly
  refine test.congr_iff fun i => ?_
  by_cases zero : c i = 0
  · simp [zero]
  · simp only [ite_eq_right zero, exp_le_iff (Nat.pos_of_ne_zero zero) (enough _)]

@[poly] public theorem Poly.un_floor_log (hn : Poly Γ n) : PolyU Γ fun i => ⌊log (n i)⌋₊ := by
  let next (n : ℕ) : ℕ := ⌊appUp (log n) 1⌋₊
  have next_le (n : ℕ) : next n ≤ n.size + 1 := by
    have := Real.floor_log_le_size n
    rw [floor_log_eq (c := next n) rfl] at this
    split at this <;> omega
  have approx := poly_appUp (PolyA.logNat hn) (.un_const 1)
  have candidate : PolyU Γ fun i => next (n i) :=
    .of_bd approx.rat_natFloor ((hn.un_size.bd.add (.const 1)).of_le fun i => next_le _)
  have test := poly_exp_le candidate hn
  have value : Poly Γ fun i => if exp (next (n i)) ≤ n i then next (n i) else next (n i) - 1 := by poly
  exact .of_bd (value.congr fun i => (floor_log_eq rfl).symm) (hn.un_size.bd.of_le fun i => Real.floor_log_le_size _)

end QL
