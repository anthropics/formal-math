/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.NumberTheory.PrimeCounting
import Mathlib.NumberTheory.Chebyshev
import QL.Num.Logs.Basic

/-! # How many primes there are -/

public section

namespace QL

/-- A bound `O(i log(i + 1))` for the `i`-th prime, by Chebyshev's estimate (`nth_prime_le_chebBd`). -/
@[expose] def chebBd (i : ℕ) : ℕ := 4 * (i + 1) * (i + 2).size

open Finset

/-! ## The `i`-th prime, by Chebyshev's estimate -/

/-- Chebyshev's estimate for the `i`-th prime (counted from `0`), with an explicit constant. -/
theorem nth_prime_le_chebBd (i : ℕ) : Nat.nth Nat.Prime i ≤ chebBd i := by
  set t := (i + 2).size with ht
  set n := chebBd i with hn
  have e : n = 4 * (i + 1) * t := rfl
  have size : i + 2 < 2 ^ t := Nat.lt_size_self _
  have two_le : 2 ≤ t := Nat.lt_size.2 (by omega)
  have le_pow : n + 1 ≤ 2 ^ (3 * t) := by logs [e, n + 1 ≤ 4 * (i + 2) * t]
  have one_lt : (1 : ℝ) < n := by logs [e]
  have log_le : Real.log (n + 1) ≤ 3 * t * Real.log 2 := by logs
  have chebyshev := (div_le_iff₀ (Real.log_pos one_lt)).1 (Chebyshev.pi_ge n)
  have key : i < Nat.primeCounting n := lt_of_not_ge fun h => by
    have few : (Nat.primeCounting n : ℝ) * Real.log n ≤ i * (3 * t * Real.log 2) := by
      logs [Real.log n ≤ 3 * t * Real.log 2]
    have e' : (n : ℝ) = 4 * (i + 1) * t := mod_cast e
    have : (0 : ℝ) < (i + 1) * t * Real.log 2 := by positivity
    linarith [congrArg (· * Real.log 2) e']
  exact Nat.le_of_lt_succ (Nat.nth_lt_of_lt_count key)

/-- There are at least `N` primes below `4 (N + 2)²`. -/
theorem _root_.Nat.le_card_primes {N n : ℕ} (h : 4 * (N + 2) ^ 2 ≤ n) : N ≤ #{p ∈ range n | p.Prime} := by
  have := (N + 2).size_le_self
  have lt : Nat.nth Nat.Prime N < n := (nth_prime_le_chebBd N).trans_lt (by unfold chebBd; nlinarith)
  rw [← Nat.count_eq_card_filter_range]
  exact ((Nat.lt_nth_iff_count_lt Nat.infinite_setOfPred_prime).2 lt).le

end QL
