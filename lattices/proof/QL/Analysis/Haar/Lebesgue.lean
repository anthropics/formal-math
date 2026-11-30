/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import PaperDefs.Common.Lattices
public import QL.Analysis.Matrix.Measurable
import QL.LinAlg.Det.Map

/-! # Lebesgue measure on the square matrices -/

public section

namespace QL.Haar

open MeasureTheory Matrix

variable {n : ℕ}

instance : SecondCountableTopology (Matrix (Fin n) (Fin n) ℝ) :=
  inferInstanceAs (SecondCountableTopology (Fin n → Fin n → ℝ))

instance : SigmaFinite (lebesgue n) := inferInstanceAs (SigmaFinite (volume : Measure (Fin n → Fin n → ℝ)))

instance : (lebesgue n).IsAddHaarMeasure := Measure.pi.isAddHaarMeasure fun _ : Fin n => (volume : Measure (Fin n → ℝ))

instance : NullSingletonClass (lebesgue (n + 1)) :=
  inferInstanceAs (NullSingletonClass (volume : Measure (Fin (n + 1) → Fin (n + 1) → ℝ)))

theorem measurableSet_det_mem_Ioc : MeasurableSet {A : Matrix (Fin n) (Fin n) ℝ | A.det ∈ Set.Ioc 0 1} :=
  measurable_det measurable_id measurableSet_Ioc

theorem measurableSet_det_pos : MeasurableSet {A : Matrix (Fin n) (Fin n) ℝ | 0 < A.det} :=
  measurable_det measurable_id measurableSet_Ioi

theorem lebesgue_map {T : Module.End ℝ (Matrix (Fin n) (Fin n) ℝ)} (hT : T.det ≠ 0) :
    (lebesgue n).map T = ENNReal.ofReal |T.det|⁻¹ • lebesgue n :=
  abs_inv T.det ▸ Measure.map_linearMap_addHaar_eq_smul_addHaar (E := Fin n → Fin n → ℝ) volume hT

theorem lebesgue_map_mul_right {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.det ≠ 0) :
    (lebesgue n).map (· * B) = ENNReal.ofReal (|B.det|⁻¹ ^ n) • lebesgue n := by
  have det : (LinearMap.mulRight ℝ B).det = B.det ^ n :=
    (LinearMap.det_pi fun _ : Fin n => B.vecMulLinear).trans (by simp [← mulVecLin_transpose, ← toLin'_apply'])
  simpa [det] using! lebesgue_map (det.trans_ne (pow_ne_zero _ hB))

theorem preserving_transpose : MeasurePreserving transpose (lebesgue n) (lebesgue n) := by
  have det : |(transposeLinearEquiv (Fin n) (Fin n) ℝ ℝ).toLinearMap.det| = 1 :=
    LinearMap.abs_det_of_invol fun _ => rfl
  exact ⟨by fun_prop, by simpa [det] using! lebesgue_map (abs_ne_zero.1 (det.trans_ne one_ne_zero))⟩

end QL.Haar
