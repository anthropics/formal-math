/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Tie.Circuit.Clocked
import QL.P01.Zero.Runner
import QL.Machine.Runs.Markov
import QL.Machine.Runs.Halting
import QL.Quantum.Built.OneCircuit.Program

/-! # The number of steps of an execution that is stopped -/

public section

namespace QL.RunQuery.IsLaw

open Crypto
open scoped ENNReal

variable {q : RunQuery} {A : Prog Empty Empty} {μ : PMF (Option (BitVec q.m × ℕ))} (h : q.IsLaw A μ)
include h

open Classical in
/-- The probability of ending within `j` steps. -/
private theorem sum_early (j : ℕ) : ∑' o, μ o * (if ∃ z ∈ o, z.2 ≤ j then 1 else 0) =
    .ofReal (outputWeight A q.ps (min j q.T) q.input fun _ : BitVec q.m => True) := by
  have each (y) : ∑' o, μ o * (if ∃ i ≤ j, o = some (y, i) then 1 else 0) =
      .ofReal (outputWeight A q.ps (min j q.T) q.input (· = y)) := by
    rw [← h y j, PMF.toOuterMeasure_apply]
    simp [Set.indicator_apply]
  simp only [outputWeight_eq_sum fun _ => True, ite_true, ENNReal.ofReal_sum_of_nonneg fun _ _ => outputWeight_nonneg _,
    ← each, ← Summable.tsum_finsetSum fun _ _ => ENNReal.summable, ← Finset.mul_sum]
  refine tsum_congr ?_
  rintro (_ | ⟨y, i⟩)
  · simp
  · rw [Finset.sum_eq_single y (by simp +contextual [eq_comm]) (by simp)]
    simp

/-- The expected number of steps, `T + 1` if the execution is stopped, is `∑_{j ≤ T} (1 - p_j)`. -/
private theorem steps_add_le : ∑' o, μ o * o.elim (q.T + 1) (·.2) +
    ∑ j ∈ .range (q.T + 1), ENNReal.ofReal (outputWeight A q.ps j q.input fun _ : BitVec q.m => True) ≤
      (q.T + 1 : ℕ) := by
  classical
  have early (j) (lt : j ∈ Finset.range (q.T + 1)) := (h.sum_early j).symm
  rw [Finset.sum_congr rfl fun j lt => min_eq_left (Nat.le_of_lt_succ (Finset.mem_range.1 lt)) ▸ early j lt,
    ← Summable.tsum_finsetSum fun _ _ => ENNReal.summable, ← ENNReal.tsum_add]
  refine (ENNReal.tsum_le_tsum (g := fun o => μ o * (q.T + 1 : ℕ)) ?_).trans_eq
    (by rw [ENNReal.tsum_mul_right, μ.tsum_coe, one_mul])
  rintro (_ | ⟨y, i⟩)
  · simp
  obtain late | timely := lt_or_ge q.T i
  · simp [show μ (some (y, i)) = 0 from by_contra fun occurs => (h.le_T occurs).not_gt late]
  rw [← Finset.mul_sum, ← mul_add]
  refine mul_le_mul_right (le_of_eq ?_) _
  have count : (Finset.range (q.T + 1)).filter (i ≤ ·) = .Ico i (q.T + 1) := by ext; simp [and_comm]
  simp only [Option.elim, Option.mem_def, Option.some.injEq, exists_eq_left', Finset.sum_boole, count, Nat.card_Ico]
  norm_cast
  omega

/-- A Las Vegas algorithm that is stopped takes no more steps on average. -/
theorem steps_le {N : ℝ} {good : BitVec q.m → Prop} (vegas : LasVegasIn A q.ps q.input N good) :
    ∑' o, μ o * o.elim (q.T + 1) (·.2) ≤ .ofReal N := by
  refine (ENNReal.add_le_add_iff_right (ENNReal.sum_ne_top.2 fun _ _ => ENNReal.ofReal_ne_top)).1
    (h.steps_add_le.trans ((vegas.le_sum_add _).trans_eq (add_comm ..)))

/-- The same for an algorithm that ends within `T₀` steps. -/
theorem steps_le_of_ends {T₀ : ℕ} (ends : EndsWithin A q.ps q.input T₀) :
    ∑' o, μ o * o.elim (q.T + 1) (·.2) ≤ T₀ := by
  refine (ENNReal.add_le_add_iff_right (ENNReal.sum_ne_top.2 fun _ _ => ENNReal.ofReal_ne_top)).1
    (h.steps_add_le.trans ?_)
  have ended (j) (late : T₀ ≤ j) : 1 ≤ ENNReal.ofReal (outputWeight A q.ps j q.input fun _ : BitVec q.m => True) :=
    ENNReal.one_le_ofReal.2 (((outputWeight_setWidth q.m.zero_le fun _ => True).symm.trans ends).ge.trans
      (outputWeight_mono_time late _))
  calc ((q.T + 1 : ℕ) : ℝ≥0∞) ≤ T₀ + ∑ _j ∈ .Ico T₀ (q.T + 1), 1 := by
        rw [Finset.sum_const, Nat.card_Ico, nsmul_one]
        norm_cast
        omega
    _ ≤ _ := add_le_add_right ((Finset.sum_le_sum fun j mem => ended j (Finset.mem_Ico.1 mem).1).trans
      (Finset.sum_le_sum_of_subset fun j mem => Finset.mem_range.2 (Finset.mem_Ico.1 mem).2)) _

/-- The mean of a function of the output. -/
private theorem mean_eq (g : BitVec q.m → ℝ≥0∞) :
    ∑' o, μ o * o.elim 0 (g ·.1) = ∑ y, .ofReal (outputWeight A q.ps q.T q.input (· = y)) * g y := by
  classical
  have each (y) : ∑' o, μ o * (if ∃ i ≤ q.T, o = some (y, i) then g y else 0) =
      .ofReal (outputWeight A q.ps q.T q.input (· = y)) * g y := by
    rw [← min_self q.T, ← h y q.T, min_self, PMF.toOuterMeasure_apply, ← ENNReal.tsum_mul_right]
    simp [Set.indicator_apply]
  simp only [← each, ← Summable.tsum_finsetSum fun _ _ => ENNReal.summable, ← Finset.mul_sum]
  refine tsum_congr ?_
  rintro (_ | ⟨y, i⟩)
  · simp
  obtain late | timely := lt_or_ge q.T i
  · simp [show μ (some (y, i)) = 0 from by_contra fun occurs => (h.le_T occurs).not_gt late]
  rw [Finset.sum_eq_single y (by simp +contextual [eq_comm]) (by simp)]
  simp [timely]

/-- With more steps every output is at least as likely. -/
theorem mean_mono {T' : ℕ} (le : q.T ≤ T') {μ'} (h' : IsLaw { q with T := T' } A μ') (g : BitVec q.m → ℝ≥0∞) :
    ∑' o, μ o * o.elim 0 (g ·.1) ≤ ∑' o, μ' o * o.elim 0 (g ·.1) := by
  rw [h.mean_eq, h'.mean_eq g]
  exact Finset.sum_le_sum fun y _ => mul_le_mul_left (ENNReal.ofReal_le_ofReal (outputWeight_mono_time le _)) _

end QL.RunQuery.IsLaw
