/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Algebra.Circle.Cells
public import QL.Prob.Pmf.ToMeasure
public import QL.Prob.Measure.Unfold
import QL.Prob.Uniform.Group
import Mathlib.MeasureTheory.Function.Floor
import QL.Num.Round.Floor

/-! # The uniform law on the circle `ℝ/ℤ`: cells and their edges -/

public section

namespace QL.Common

open MeasureTheory Set
open scoped ENNReal

variable {N : ℕ} {η : ℝ}

@[fun_prop] theorem measurable_rep : Measurable UnitAddCircle.rep :=
  (AddCircle.measurableEquivIco 1 0).measurable.subtype_val

instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) := ⟨UnitAddCircle.measure_univ⟩

@[fun_prop] theorem measurable_cell (N : ℕ) (c : ℝ) : Measurable (cell N c) :=
  (Measurable.of_discrete (f := (Int.cast : ℤ → ZMod N))).comp ((measurable_rep.const_mul _).add_const c).floor

@[fun_prop] theorem measurable_trunc (p : ℕ) : Measurable (trunc p) := measurable_cell ..

theorem volume_map_cell (N : ℕ) [NeZero N] (c : ℝ) : volume.map (cell N c) = (uniformLaw (ZMod N)).toMeasure := by
  rw [← PMF.eq_uniform_of_map_add (μ := (volume.map (cell N c)).toPMF) fun u => ?_, Measure.toPMF_toMeasure]
  rw [← PMF.toMeasure_inj, ← PMF.toMeasure_map _ _ .of_discrete, Measure.toPMF_toMeasure,
    Measure.map_map .of_discrete (by fun_prop)]
  conv_rhs => rw [← map_add_right_eq_self volume (ZMod.toAddCircle u), Measure.map_map (by fun_prop) (by fun_prop)]
  simp only [Function.comp_def, cell_add_toAddCircle, add_comm]

theorem volume_map_trunc (p : ℕ) : volume.map (trunc p) = (uniformLaw (ZMod (2 ^ p))).toMeasure := volume_map_cell ..

/-- Lebesgue measure is the integral over the circle of the counting measures of the cosets of `ℤ`. -/
theorem unfolds_coe : Unfolds volume ((↑) : ℝ → UnitAddCircle) volume fun t =>
    .sum fun n : AddSubgroup.zmultiples (1 : ℝ) => .dirac (n + t.out) := by
  rw [← (UnitAddCircle.measurePreserving_mk 0).map_eq]
  exact (isAddFundamentalDomain_Ioc one_pos 0).unfolds AddCircle.measurable_mk'
    QuotientAddGroup.measurable_from_quotient.2
    (fun n x => (congrArg _ (add_comm ..)).trans (QuotientAddGroup.mk_add_of_mem x n.2)) fun x =>
      (QuotientAddGroup.mk_out_eq_add _ x).imp fun _ e => e.trans (add_comm ..)

theorem measurableSet_cellEdge {a : ℝ} : MeasurableSet (cellEdge N a η) :=
  (isClosed_le (by fun_prop) continuous_const).measurableSet

theorem volume_cellEdge_le [NeZero N] (a η : ℝ) : volume (cellEdge N a η) ≤ .ofReal (2 * N * η) := by
  have preserving : MeasurePreserving fun b : UnitAddCircle => (N : ℤ) • b + a :=
    (measurePreserving_add_right volume _).comp (Measure.measurePreserving_zsmul volume (mod_cast NeZero.ne N))
  calc _ = volume (Metric.closedBall (0 : UnitAddCircle) (N * η)) := by
        rw [← preserving.measure_preimage Metric.isClosed_closedBall.nullMeasurableSet]
        simp [cellEdge, preimage]
    _ ≤ _ := by grw [AddCircle.volume_closedBall, min_le_right, mul_assoc]

end QL.Common
