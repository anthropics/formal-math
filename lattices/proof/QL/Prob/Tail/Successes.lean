/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Prob.Laws.Conv
import QL.Prob.Tail.Hoeffding
import QL.Num.Special.Exp

/-! # The number of successes in independent trials -/

public section

namespace PMF

open Real
variable (ν : PMF Bool) (N : ℕ)

/-- The number of successes in `N` independent trials with the law `ν`. -/
@[expose] noncomputable def successes : PMF ℕ := (ν.map Bool.toNat).sumOf N

theorem successes_eq : ν.successes N = (pi fun _ : Fin N => ν).map fun b => ∑ i, (b i).toNat := by
  rw [successes, sumOf, ← map_pi _ fun _ => Bool.toNat, map_comp]
  rfl

@[simp] theorem successes_zero : ν.successes 0 = pure 0 := sumOf_zero _

theorem successes_succ : ν.successes (N + 1) = (ν.successes N).bind fun k => ν.map (k + ·.toNat) := by
  simp only [successes, sumOf_succ, conv_comm (ν.map _)]
  simp only [conv, map_comp]
  rfl

theorem pr_successes_succ (A : Set ℕ) : (ν.successes (N + 1)).prob A =
    ν.real true * (ν.successes N).prob {k | k + 1 ∈ A} + (1 - ν.real true) * (ν.successes N).prob A := by
  rw [successes, sumOf_succ, conv, pr_bind, ex_map_eq, ex_bool, real_false, pr_map, pr_map]
  simp [successes, Set.preimage, add_comm 1]

variable (m : ℕ)

private theorem pr_successes_succ_lt : (ν.successes (N + 1)).prob {k | k < m} =
    ν.real true * (ν.successes N).prob {k | k < m - 1} + (1 - ν.real true) * (ν.successes N).prob {k | k < m} := by
  simp only [pr_successes_succ, Set.mem_ofPred_eq, Nat.lt_sub_iff_add_lt]

/-- The Chernoff bound for the number of successes, as a power; by induction on the number of trials. -/
theorem pr_successes_lt_pow : (ν.successes N).prob {k | k < m} ≤ 2 ^ m * (1 - ν.real true / 2) ^ N := by
  have fails := sub_nonneg.2 (ν.real_le_one true)
  have base : 0 ≤ 1 - ν.real true / 2 := by linarith [ν.real_nonneg true]
  induction N generalizing m with
  | zero => simpa using (pr_le_one ..).trans (one_le_pow₀ one_le_two)
  | succ N ih =>
    obtain _ | m := m
    · simpa using pow_nonneg base _
    grw [pr_successes_succ_lt, ih, ih, Nat.add_sub_cancel]
    exact le_of_eq (by ring)

/-- The Chernoff bound for the number of successes. -/
theorem pr_successes_lt : (ν.successes N).prob {k | k < m} ≤ exp (m - N * ν.real true / 2) :=
  calc _ ≤ 2 ^ m * (1 - ν.real true / 2) ^ N := pr_successes_lt_pow ..
    _ ≤ exp m * exp (-(N * (ν.real true / 2))) := by
        have fails := sub_nonneg.2 (ν.real_le_one true)
        gcongr
        · exact pow_nonneg (by linarith [ν.real_nonneg true]) N
        · exact pow_le_exp_natCast zero_le_two (by norm_num) m
        · exact one_sub_pow_le_exp (by linarith [ν.real_nonneg true]) N
    _ = _ := by rw [← exp_add, mul_div_assoc, sub_eq_add_neg]

theorem pr_successes_lt_one : (ν.successes N).prob {k | k < 1} = (1 - ν.real true) ^ N := by
  induction N with
  | zero => simp [prob]
  | succ N ih => rw [pr_successes_succ_lt, ih, pow_succ', pr_eq_zero (by simp), mul_zero, zero_add]

/-- Hoeffding's inequality for the number of successes, lower tail. -/
theorem pr_successes_le {t : ℝ} (ht : 0 ≤ t) :
    (ν.successes N).prob {k | k ≤ N * ν.real true - t} ≤ exp (-2 * t ^ 2 / N) := by
  have count (x : Fin N → Bool) : ∑ i, (x i).toNat = (Finset.univ.filter fun i => x i = true).card := by
    simp only [Finset.card_filter, Bool.toNat, Bool.cond_eq_ite]
  simpa [successes_eq, pr_map, Set.preimage, count] using pr_pi_card_le (fun _ : Fin N => ν) (fun _ => {true}) ht

end PMF
