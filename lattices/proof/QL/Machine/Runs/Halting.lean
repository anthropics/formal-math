/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Machine.Bits
public import QL.Machine.Runs.Weight
public import QL.Machine.Runs.Average
import QL.Data.Index.Pack
import Crypto.Machine.Width

/-! # Programs without oracles: halting and qubits in terms of the computation; larger bounds; later times -/

public section

namespace QL

open Crypto Crypto.Comp Tape

variable {P : Prog Empty Empty} {ps : List ℕ} {input : List Word} {m : ℕ}

theorem Tape.weight_empty (es : Trace noOracle) : Trace.weight (Eff.charge Arity.empty.prices) es = 0 := by
  induction es with
  | nil => rfl
  | cons e _ ih => obtain ⟨e, _, _⟩ := e; cases e <;> first | exact (‹Empty›).elim | simp [ih, Eff.charge]

theorem haltsOn_iff_ceases {T : ℕ} : HaltsOn P ps input T ↔ Ceases .empty P ps T input := by
  simp only [HaltsOn, Ceases, Machine.runsWith_empty]
  exact ⟨fun h _ => h, fun h => h nofun⟩

theorem haltsOn_iff {T : ℕ} : HaltsOn P ps input T ↔
    (P.tree noOracle 0 0 (.start ps input) T).All fun _ l => startCost(P, ps) + l.2.steps ≤ T := by
  simp only [haltsOn_iff_ceases, Tape.ceases_iff, Timely, Tape.weight_empty, Nat.add_zero]

theorem qubitsOn_iff {s : ℕ} :
    QubitsOn P ps input s ↔ ∀ T, QubitsWithin s 0 (P.tree noOracle 0 0 (.start ps input) T) := by
  refine ⟨fun h => (Prog.width_le_iff (F := nofun)).1 fun O f r hr => ?_, fun h T r hr => ?_⟩
  · obtain rfl : O = nofun := funext nofun
    exact_mod_cast h f r hr
  · exact_mod_cast Prog.width_le_iff.2 h _ T r hr

theorem QubitsOn.mono {s s' : ℝ} (h : QubitsOn P ps input s) (e : s ≤ s') : QubitsOn P ps input s' :=
  fun T r hr => (h T r hr).trans e

/-- Qubits are counted by whole numbers. -/
theorem QubitsOn.floor {s : ℝ} (h : QubitsOn P ps input s) : QubitsOn P ps input ⌊s⌋₊ ∧ (⌊s⌋₊ : ℝ) ≤ s :=
  ⟨fun T r hr => Nat.cast_le.2 (Nat.le_floor (h T r hr)),
    Nat.floor_le ((Nat.cast_nonneg _).trans (h 0 _ (List.mem_singleton_self _)))⟩

theorem QubitsOn.used {s : ℝ} (h : QubitsOn P ps input s) : QubitsUsed P ps input s :=
  fun T r hr _ => h T r hr

theorem LasVegasIn.mono {N N' : ℝ} {good good' : BitVec m → Prop} (h : LasVegasIn P ps input N good) (hN : N ≤ N')
    (e : ∀ y, good y → good' y) : LasVegasIn P ps input N' good' :=
  ⟨h.terminates, fun T r hr w => e _ (h.correct T r hr w), fun T => (h.steps T).trans hN⟩

theorem LasVegasOn.mono {N s N' s' : ℝ} {good good' : BitVec m → Prop} (h : LasVegasOn P ps input N s good)
    (hN : N ≤ N') (hs : s ≤ s') (e : ∀ y, good y → good' y) : LasVegasOn P ps input N' s' good' :=
  have weaker := h.toLasVegasIn.mono hN e
  ⟨weaker.terminates, weaker.correct, weaker.steps, h.qubits.mono hs⟩

theorem Within.mono {N s N' s' : ℝ} {Φ Φ' : ((BitVec m → Prop) → ℝ) → Prop} (h : Within P ps input N s Φ) (hN : N ≤ N')
    (hs : s ≤ s') (e : ∀ p, Φ p → Φ' p) : Within P ps input N' s' Φ' :=
  have ⟨q, T, hT, halts, h⟩ := h; ⟨q.mono hs, T, hT.trans hN, halts, e _ h⟩

theorem HaltsOn.steps_le {T : ℕ} (h : HaltsOn P ps input T) :
    (P.tree noOracle 0 0 (.start ps input) T).All fun _ l => P.length + l.2.steps ≤ T :=
  (haltsOn_iff.1 h).mono fun _ _ _ => by omega

open Classical in
theorem HaltsOn.outputWeight_eq_worth {T : ℕ} (h : HaltsOn P ps input T)
    (good : BitVec m → Prop) :
    outputWeight P ps T input good = (worth emptyLaw (P.output noOracle ps 0 T input m)
      (fun y _ => if good y then 1 else 0) [] (Quantum.Ket.zero 0)).toReal := by
  rw [← avg_output fun es _ p => by simpa [weight_empty] using (haltsOn_iff.1 h).path p,
    emptyLaw_avg_ite, ENNReal.toReal_ofReal (outputWeight_nonneg ..)]

/-! ## A run that is looked at later -/

variable {T N : ℕ}

private theorem runs_eq (h : HaltsOn P ps input T) (le : T ≤ N) (m : ℕ) :
    runs P ps N input m = runs P ps T input m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le le
  rw [runs, runs, Prog.run, Prog.run,
    Prog.exec_add_of_final _ _ _ fun r hr => (of_decide_eq_true (h _ (List.mem_map.2 ⟨r, hr, rfl⟩)).1).1]
  refine List.map_congr_left fun r hr => ?_
  have time : startCost(P, ps) + r.2.own ≤ T := (h _ (List.mem_map.2 ⟨r, hr, rfl⟩)).2
  simp only [time, time.trans le]

theorem HaltsOn.mono (h : HaltsOn P ps input T) (le : T ≤ N) : HaltsOn P ps input N :=
  fun r hr => (h r (runs_eq h le 0 ▸ hr)).imp_right (·.trans le)

/-- The probabilities of the outputs do not change after the program has halted. -/
theorem HaltsOn.outputWeight_eq (h : HaltsOn P ps input T) (le : T ≤ N) (good : BitVec m → Prop) :
    outputWeight P ps N input good = outputWeight P ps T input good :=
  congrArg _ (runs_eq h le m)

theorem outputWeight_mono_time (le : T ≤ N) (good : BitVec m → Prop) :
    outputWeight P ps T input good ≤ outputWeight P ps N input good := by
  classical
  rw [← ENNReal.ofReal_le_ofReal_iff (outputWeight_nonneg _), ← emptyLaw_avg_ite, ← emptyLaw_avg_ite]
  exact Tape.avg_mono_time le fun r _ _ => if good r then 1 else 0

theorem outputWeight_setWidth (le : m ≤ N) (good : BitVec m → Prop) :
    outputWeight P ps T input good = outputWeight P ps T input fun r : BitVec N => good (r.setWidth m) := by
  simp only [outputWeight, runs, Prog.run, Prog.haltedPayoff, List.map_map, Function.comp_def]
  refine congrArg _ (List.map_congr_left fun r _ => ?_)
  by_cases h : r.1.Final ∧ startCost(P, ps) + r.2.own ≤ T
  · simp only [ite_eq_left (decide_eq_true h)]
    congr 2
    rw [ite_eq_left (decide_eq_true h), ite_eq_left (decide_eq_true h), setWidth_readBits le]
  · simp [h]

end QL
