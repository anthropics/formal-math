/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDetails.P01.Letters
import QL.Machine.Runs.Average
import Crypto.World.Weights
public import QLStatement.Base.Machine.Bits
public import QL.Machine.Runs.Weight

/-! # Markov's inequality for the steps of a program -/

public section

namespace QL

open Crypto Tape
open scoped ENNReal

variable {Ω : Type} [DecidableEq Ω] {ar : Arity Ω Empty} {K : OracleLaw ar} {P : Prog Ω Empty} {ps : List ℕ}
  {input : List Word} {m : ℕ}

/-- An execution of at most `T` steps has ended at the time `T`. -/
private theorem OracleLaw.avg_early_le (f : BitVec m → ℝ≥0∞) (T T' : ℕ) :
    (K.avg P ps T' input fun r => if r.cost ≤ T then f r.out else 0) ≤ K.avg P ps T input fun r => f r.out := by
  rw [avg_eq_timely fun r k _ _ => if k ≤ T then f r else 0, avg_eq_timely fun r _ _ _ => f r]
  refine le_trans (val_mono good_drawn (fun _ l _ μ => ?_) _)
    (val_tree_le_of_fuel (.inr fun l μ late => ite_eq_right (by omega)) _)
  dsimp only
  split
  exacts [le_rfl, zero_le]

/-- An execution has ended at the time `T`, or it takes more than `T` steps. -/
theorem OracleLaw.avg_le_add_div {f : BitVec m → ℝ≥0∞} (one : ∀ y, f y ≤ 1) (T T' : ℕ) :
    (K.avg P ps T' input fun r => f r.out) ≤
      (K.avg P ps T input fun r => f r.out) + (K.avg (m := m) P ps T' input fun r => r.cost) / (T + 1) := by
  have late : (K.avg (m := m) P ps T' input fun r => (T + 1 : ℝ≥0∞)⁻¹ * r.cost) =
      (K.avg (m := m) P ps T' input fun r => r.cost) / (T + 1) := by
    rw [avg_eq_timely fun _ k _ _ => (T + 1 : ℝ≥0∞)⁻¹ * k, avg_eq_timely fun _ k _ _ => k, ENNReal.div_eq_inv_mul,
      ← worth_mul]
    simp only [mul_ite, mul_zero]
  refine le_trans (avg_mono fun r => ?_) (avg_add_le.trans (add_le_add (avg_early_le f T T') late.le))
  split
  · exact le_self_add
  · rw [zero_add, ← ENNReal.div_eq_inv_mul]
    refine (one _).trans ((ENNReal.le_div_iff_mul_le (by simp) (by simp)).2 ?_)
    exact_mod_cast (one_mul _).trans_le (Nat.succ_le_of_lt (not_le.1 ‹¬r.cost ≤ T›))

theorem OracleLaw.Terminates.classical (halts : K.Terminates P ps input) : P.classical := by
  by_contra quantum
  simpa [mean_eq_zero quantum] using (terminates_iff (m := 0)).1 halts

open Classical in
/-- The output is `good` and in time, or it is bad, or it is late. -/
theorem OracleLaw.Terminates.one_le_mean_add (halts : K.Terminates P ps input) {good : BitVec m → Prop} {δ c : ℝ≥0∞}
    (bad : ∀ T, (K.mean P ps T input fun r => if good r.out then 0 else 1) ≤ δ)
    (steps : ∀ T, (K.mean (m := m) P ps T input fun r => r.cost) ≤ c) (T : ℕ) :
    1 ≤ (K.mean P ps T input fun r => if good r.out then 1 else 0) + δ + c / (T + 1) := by
  have hP := halts.classical
  refine le_of_tendsto' ((terminates_iff (m := m)).1 halts) fun T' => ?_
  have timely := K.avg_le_add_div (P := P) (ps := ps) (input := input) (f := fun y => if good y then 1 else 0)
    (fun _ => by split <;> simp) T T'
  simp only [← mean_eq_avg hP] at timely
  refine le_trans (mean_mono fun r => ?_) (mean_add_le.trans ((add_le_add timely (bad T')).trans ?_))
  · split <;> simp
  · rw [add_right_comm]
    gcongr
    exact steps T'

/-- A program with at most `N` steps on average is classical, and it runs longer than `T` steps with probability at
most `N / (T + 1)`. -/
theorem OracleLaw.LasVegas.one_le {N : ℝ≥0∞} (h : K.LasVegas P ps input N) (T m : ℕ) :
    P.Classical ∧ 1 ≤ (K.mean (m := m) P ps T input fun _ => 1) + N / (T + 1) := by
  refine ⟨h.terminates.classical, ?_⟩
  simpa using h.terminates.one_le_mean_add (m := m) (good := ⊤) (δ := 0) (fun _ => by simp [mean])
    (fun T => (mean_side fun _ k => k).trans_le (h.steps T)) T

/-! ## Without oracles, for quantum programs too -/

variable {P : Prog Empty Empty} {N : ℝ} {good : BitVec m → Prop}

private theorem ended (T) : (emptyLaw.avg (m := m) P ps T input fun _ => 1) =
    .ofReal (outputWeight P ps T input fun _ : BitVec m => True) := by simpa using emptyLaw_avg_ite fun _ => True

private theorem LasVegasIn.avg_cost_le (h : LasVegasIn P ps input N good) (T) :
    (emptyLaw.avg (m := m) P ps T input fun r => r.cost) ≤ .ofReal N := by
  simpa using (emptyLaw_avg fun _ => Nat.cast_nonneg _).trans_le (ENNReal.ofReal_le_ofReal (h.steps T))

theorem LasVegasIn.one_sub_le (h : LasVegasIn P ps input N good) (T : ℕ) :
    1 - N / (T + 1) ≤ outputWeight P ps T input fun _ : BitVec m => True := by
  have nonneg : 0 ≤ N :=
    (haltedPayoff_nonneg (fun _ => Nat.cast_nonneg _) (Prog.run_weight_nonneg _ _ _ _ _ _ _ _)).trans (h.steps 0)
  refine sub_le_iff_le_add.2 (le_of_tendsto' h.terminates fun T' => ?_)
  rw [← ENNReal.ofReal_le_ofReal_iff (add_nonneg (outputWeight_nonneg _) (by positivity)),
    ENNReal.ofReal_add (outputWeight_nonneg _) (by positivity), ← ended, ← ended,
    ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_add (by positivity) zero_le_one,
    ENNReal.ofReal_natCast, ENNReal.ofReal_one]
  exact (OracleLaw.avg_le_add_div (f := fun _ => 1) (fun _ => le_rfl) T T').trans (by grw [h.avg_cost_le])

/-- The expected number of steps is the sum of the probabilities `1 - p_j` of taking more than `j` steps. -/
theorem LasVegasIn.le_sum_add (h : LasVegasIn P ps input N good) (T : ℕ) :
    T ≤ ∑ j ∈ .range T, ENNReal.ofReal (outputWeight P ps j input fun _ : BitVec m => True) + .ofReal N := by
  have layers (T' T : ℕ) : (emptyLaw.avg (m := m) P ps T' input fun r => (T - r.cost : ℕ)) ≤
      ∑ j ∈ .range T, ENNReal.ofReal (outputWeight P ps j input fun _ : BitVec m => True) := by
    induction T with
    | zero => simp [OracleLaw.avg]
    | succ T ih =>
      rw [Finset.sum_range_succ, ← ended]
      refine le_trans (OracleLaw.avg_mono fun r => ?_)
        (OracleLaw.avg_add_le.trans (add_le_add ih (OracleLaw.avg_early_le (fun _ => 1) T T')))
      split <;> norm_cast <;> omega
  have limit := ENNReal.Tendsto.const_mul (a := T) (ENNReal.tendsto_ofReal h.terminates) (.inr (by simp))
  rw [ENNReal.ofReal_one, mul_one] at limit
  refine le_of_tendsto' limit fun T' => ?_
  have constant : T * .ofReal (outputWeight P ps T' input fun _ : BitVec m => True) =
      emptyLaw.avg (m := m) P ps T' input fun _ => T := by
    rw [← ENNReal.ofReal_natCast, emptyLaw_avg fun _ => T.cast_nonneg, ← ENNReal.ofReal_mul T.cast_nonneg]
    simp [outputWeight, Prog.haltedPayoff, List.sum_map_mul_right, mul_comm]
  refine constant.trans_le (le_trans (OracleLaw.avg_mono fun r => ?_)
    (OracleLaw.avg_add_le.trans (add_le_add (layers T' T) (h.avg_cost_le T'))))
  norm_cast
  omega

end QL
