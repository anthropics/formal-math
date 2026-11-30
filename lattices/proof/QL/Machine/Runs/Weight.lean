/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Machine.Runs.Means
public import QL.Machine.Value.World
import Crypto.World.Weights

/-! # Programs without oracles: the weights of the outputs -/

public section

namespace QL

open Crypto
open scoped ENNReal

variable {P : Prog Empty Empty} {ps : List ℕ} {input : List Word} {T m : ℕ}

/-- The law where there is no oracle to answer. -/
@[expose] def emptyLaw : OracleLaw Arity.empty := fun _ => nofun

theorem Machine.runsWith_empty (O : Oracle Arity.empty) :
    runsWith P ps T input O m = runs P ps T input m := by
  unfold runsWith runs; congr 1 <;> exact funext nofun

theorem transcript_empty (x : Transcript Arity.empty) : x = [] := List.eq_nil_iff_forall_not_mem.2 fun e _ => e.1.elim

/-- Without oracles the mean is the sum over the branches. -/
theorem emptyLaw_avg {f : RunOutcome .empty m → ℝ} (hf : ∀ r, 0 ≤ f r) :
    (emptyLaw.avg P ps T input fun r => .ofReal (f r)) = .ofReal (Prog.haltedPayoff f (runs P ps T input m)) := by
  rw [OracleLaw.avg, tsum_eq_single [] fun t h => (h (transcript_empty t)).elim]
  simp only [Machine.runsWith_empty, OracleLaw.chance, one_mul, transcript_empty (Prog.Outcome.side _), ite_true,
    iSup_const]
  exact sum_map_ofReal_mul (Prog.run_weight_nonneg _ _ _ _ _ _ _ _) hf

open Classical in
theorem emptyLaw_avg_ite (good : BitVec m → Prop) :
    (emptyLaw.avg P ps T input fun r => if good r.out then 1 else 0) = .ofReal (outputWeight P ps T input good) := by
  rw [outputWeight, ← emptyLaw_avg fun r => by positivity]
  simp only [apply_ite ENNReal.ofReal, ENNReal.ofReal_one, ENNReal.ofReal_zero]

/-! ## Probabilities of outputs -/

variable {good bad : BitVec m → Prop}

private theorem weight_nonneg : ∀ r ∈ runs P ps T input m, 0 ≤ r.weight := Prog.run_weight_nonneg _ _ _ _ _ _ _ _

theorem outputWeight_nonneg (good : BitVec m → Prop) : 0 ≤ outputWeight P ps T input good :=
  Crypto.haltedPayoff_nonneg (fun _ => by split <;> simp) weight_nonneg

theorem outputWeight_le_one (good : BitVec m → Prop) : outputWeight P ps T input good ≤ 1 :=
  Crypto.haltedPayoff_run_le_one _ _ _ _ _ _ fun _ => by split <;> simp

theorem outputWeight_mono {good' : BitVec m → Prop} (h : ∀ r, good r → good' r) :
    outputWeight P ps T input good ≤ outputWeight P ps T input good' :=
  List.sum_le_sum fun r hr => mul_le_mul_of_nonneg_left (by have := h r.out; dsimp only; split_ifs <;> simp_all)
    (weight_nonneg r hr)

theorem Finds.mono {good' : BitVec m → Prop} (h : Finds P ps T input good) (hg : ∀ y, good y → good' y) :
    Finds P ps T input good' :=
  ⟨fun r hr occurs => (h.never_wrong r hr occurs).imp_right (hg _), h.succeeds.trans (outputWeight_mono hg)⟩

/-- What has probability zero does not occur. -/
theorem outputWeight_le_zero_iff :
    outputWeight P ps T input bad ≤ 0 ↔ ∀ r ∈ runs P ps T input m, r.weight ≠ 0 → ¬bad r.out := by
  refine ⟨fun h r hr h₀ hn => h₀ (le_antisymm (le_trans ?_ h) (weight_nonneg r hr)), fun h => (List.sum_eq_zero ?_).le⟩
  · refine le_trans (by simp [hn]) (List.single_le_sum
      (List.forall_mem_map.2 fun r hr => mul_nonneg (weight_nonneg r hr) ?_) _ (List.mem_map_of_mem hr))
    split <;> simp
  · exact List.forall_mem_map.2 fun r hr => by by_cases h₀ : r.weight = 0 <;> simp [h₀, h r hr]

theorem outputWeight_add_not_le (good : BitVec m → Prop) :
    outputWeight P ps T input good + outputWeight P ps T input (¬good ·) ≤ 1 := by
  refine le_trans (le_of_eq ?_) (Prog.run_weight_le_one .empty nofun nofun P ps T input m)
  simp only [outputWeight, Prog.haltedPayoff, ← List.sum_map_add]
  exact congrArg _ (List.map_congr_left fun r _ => by by_cases good r.out <;> simp [*])

/-- What has probability one holds of every branch that occurs. -/
theorem of_one_le_outputWeight (h : 1 ≤ outputWeight P ps T input good) :
    ∀ r ∈ runs P ps T input m, r.weight ≠ 0 → good r.out := fun r hr h₀ => by
  have bad : outputWeight P ps T input (¬good ·) ≤ 0 := by
    linarith [show outputWeight P ps T input good + _ ≤ 1 from outputWeight_add_not_le good]
  exact not_not.1 (outputWeight_le_zero_iff.1 bad r hr h₀)

end QL
