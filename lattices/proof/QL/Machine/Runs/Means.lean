/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDefs.Common.Programs
public import Crypto.Machine.Tree
import Crypto.Machine.ClassicalRun
public import QLStatement.Base.Machine.Program
public import QL.Tactic.Small

/-! # Means over the answers of oracles: first facts -/

public section

namespace QL

open Crypto Filter Topology
open scoped ENNReal

/-- Whatever the answers are, the machine never holds more than `s` qubits. -/
@[expose] def QubitsWith {Ω : Type} [DecidableEq Ω] (ar : Arity Ω Empty) (P : Prog Ω Empty) (ps : List ℕ)
    (input : List Word) (s : ℝ) : Prop := ∀ (O : Oracle ar) fuel, ∀ r ∈ Prog.exec ar O nofun fuel
  (.start P ps input []), r.1.bank.W ≤ s

/-- `HaltsWith` for programs that need not be classical. -/
@[expose] def Ceases {Ω : Type} [DecidableEq Ω] (ar : Arity Ω Empty) (P : Prog Ω Empty) (ps : List ℕ) (T : ℕ)
    (input : List Word) : Prop := ∀ O : Oracle ar, ∀ r ∈ runsWith P ps T input O 0, r.halted ∧ r.cost ≤ T

variable {Ω : Type} [DecidableEq Ω] {ar : Arity Ω Empty} {K : OracleLaw ar} {P : Prog Ω Empty} {ps : List ℕ}
  {T m m' : ℕ} {input : List Word} {f g : RunOutcome ar m → ℝ≥0∞} {A B : RunOutcome ar m → Prop}

theorem LasVegasOn.toLasVegasIn {A ps input N s m} {good : BitVec m → Prop} (h : LasVegasOn A ps input N s good) :
    LasVegasIn A ps input N good := ⟨h.terminates, h.correct, h.steps⟩

/-- A classical program has one branch. -/
theorem runsWith_classical (hP : P.classical) (ps T input) (O : Oracle ar) (m : ℕ) :
    ∃ r, runsWith P ps T input O m = [r] ∧ r.weight = if r.halted then 1 else 0 := by
  refine ⟨_, congrArg (List.map _) (Prog.Classical.exec_start hP), ?_⟩
  dsimp only
  rw [Prog.Classical.bank_branch hP]
  simp [QState.basis, Matrix.trace]

/-- The branch of a classical program that halts occurs. -/
theorem weight_ne_zero (hP : P.classical) {O : Oracle ar} {r} (run : r ∈ runsWith P ps T input O m)
    (halted : r.halted) : r.weight ≠ 0 := by
  obtain ⟨_, only, weight⟩ := runsWith_classical hP ps T input O m
  obtain rfl := List.mem_singleton.1 (only ▸ run)
  simp [weight, halted]

theorem HaltsWith.halted (halts : HaltsWith ar P ps T input) {O : Oracle ar} {r}
    (run : r ∈ runsWith P ps T input O m) : r.halted := by
  obtain ⟨c, mem, rfl⟩ := List.mem_map.1 run
  exact (halts.2 O _ (List.mem_map_of_mem mem)).1

namespace OracleLaw

open Classical in
/-- The sum in `mean`, also for programs that are not classical. -/
@[expose] noncomputable def avg {Ω : Type} {ar : Arity Ω Empty} {m : ℕ} [DecidableEq Ω] (K : OracleLaw ar)
    (P : Prog Ω Empty) (ps : List ℕ) (T : ℕ) (input : List Word) (f : RunOutcome ar m → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' t, K.chance t * ⨆ O, ((runsWith P ps T input O m).map fun r =>
    if r.side = t then .ofReal r.weight * f r else 0).sum

theorem mean_eq_avg (hP : P.classical) : K.mean P ps T input f = K.avg P ps T input f := ite_eq_left hP

theorem mean_eq_zero (hP : ¬P.classical) : K.mean P ps T input f = 0 := ite_eq_right hP

theorem classical_of_mean_ne_zero (h : K.mean P ps T input f ≠ 0) : P.classical := by_contra (h <| mean_eq_zero ·)

theorem mean_le_avg : K.mean P ps T input f ≤ K.avg P ps T input f :=
  (em P.classical).elim (mean_eq_avg · |>.le) fun h => (mean_eq_zero h).trans_le zero_le

theorem mean_classical (hP : P.classical) : K.mean P ps T input f =
    ∑' t, K.chance t * ⨆ (O) (r ∈ runsWith P ps T input O m) (_ : r.halted ∧ r.side = t), f r := by
  refine (mean_eq_avg hP).trans (tsum_congr fun t => congrArg _ (iSup_congr fun O => ?_))
  obtain ⟨r, e, hr⟩ := runsWith_classical hP ps T input O m
  by_cases r.halted <;> by_cases r.side = t <;> simp [*]

/-- An event has probability zero if and only if it fails on every run that halts and can occur. -/
theorem prob_eq_zero_iff (hP : P.classical) : K.prob P ps T input A = 0 ↔
    ∀ O, ∀ r ∈ runsWith P ps T input O m, r.halted → K.chance r.side ≠ 0 → ¬A r := by
  simp only [prob, mean_classical hP, ENNReal.tsum_eq_zero, mul_eq_zero, ENNReal.iSup_eq_zero, ite_eq_right_iff,
    one_ne_zero, or_iff_not_imp_left]
  exact ⟨fun h O r run halted occurs => h _ occurs O r run ⟨halted, rfl⟩,
    fun h _ occurs O r run ⟨halted, e⟩ => h O r run halted (e ▸ occurs)⟩

@[gcongr] theorem avg_mono (h : ∀ r, f r ≤ g r) : K.avg P ps T input f ≤ K.avg P ps T input g :=
  ENNReal.tsum_le_tsum fun _ => mul_le_mul_right (iSup_mono fun _ => List.sum_le_sum fun r _ => by
    split; exacts [mul_le_mul_right (h r) _, le_rfl]) _

@[gcongr] theorem mean_mono (h : ∀ r, f r ≤ g r) : K.mean P ps T input f ≤ K.mean P ps T input g := by
  by_cases hP : P.classical
  · simpa only [mean_eq_avg hP] using avg_mono h
  · simp only [mean_eq_zero hP, le_refl]

theorem prob_mono (h : ∀ r, A r → B r) : K.prob P ps T input A ≤ K.prob P ps T input B :=
  mean_mono fun r => by by_cases A r <;> simp_all

theorem mean_mul (c : ℝ≥0∞) : (K.mean P ps T input fun r => c * f r) = c * K.mean P ps T input f := by
  simp only [mean, ← ENNReal.tsum_mul_left, mul_left_comm c, ENNReal.mul_iSup, ← List.sum_map_mul_left, mul_ite,
    mul_zero]

theorem avg_add_le : (K.avg P ps T input fun r => f r + g r) ≤ K.avg P ps T input f + K.avg P ps T input g := by
  simp only [avg, ← ENNReal.tsum_add, ← mul_add]
  refine ENNReal.tsum_le_tsum fun t => mul_le_mul_right (iSup_le fun O =>
    le_trans ?_ (add_le_add (le_iSup _ O) (le_iSup _ O))) _
  simp [← List.sum_map_add, ite_add_ite, mul_add]

theorem mean_add_le :
    (K.mean P ps T input fun r => f r + g r) ≤ K.mean P ps T input f + K.mean P ps T input g := by
  by_cases hP : P.classical
  · simpa only [mean_eq_avg hP] using avg_add_le
  · simp only [mean_eq_zero hP, zero_le]

theorem avg_side (g : Transcript ar → ℕ → ℝ≥0∞) : (K.avg (m := m) P ps T input fun r => g r.side r.cost) =
    K.avg (m := m') P ps T input fun r => g r.side r.cost := by
  simp only [avg, runsWith, Prog.run, List.map_map, Function.comp_def]

/-- The number of bits that are read of the output does not matter for the exchanges and the steps. -/
theorem mean_side (g : Transcript ar → ℕ → ℝ≥0∞) : (K.mean (m := m) P ps T input fun r => g r.side r.cost) =
    K.mean (m := m') P ps T input fun r => g r.side r.cost :=
  congrArg (ite _ · 0) (avg_side g)

theorem terminates_iff : K.Terminates P ps input ↔
    Tendsto (fun T => K.mean (m := m) P ps T input fun _ => 1) atTop (𝓝 1) := by
  simp only [Terminates, prob, Pi.top_apply, Prop.top_eq_true, ite_true, mean_side (m := 0) (m' := m) fun _ _ => 1]

end OracleLaw

end QL
