/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Gauss.Continuous.Density
public import QL.Gauss.Sum.Basic
public import QL.Prob.Laws.Tilted

/-! # The Gaussian distributions as tilted measures: the counting measure and the volume -/

public section

namespace QL

open Real MeasureTheory

theorem toMeasure_gaussianLaw {α : Type} [Nonempty α] [Countable α] [MeasurableSpace α] [DiscreteMeasurableSpace α]
    {q : α → ℝ} (h : GaussSummable q) : (gaussianLaw q).toMeasure = Measure.count.tilted fun x => -π * q x := by
  refine eq_tilted .of_discrete (c := (ENNReal.ofReal (gaussianSum q))⁻¹) (Measure.ext_of_singleton fun x => ?_)
  rw [PMF.toMeasure_apply_singleton _ _ (.singleton x), ← PMF.ofReal_real _ x,
    gaussianLaw_real h, ENNReal.ofReal_div_of_pos (gaussianSum_pos h), ENNReal.div_eq_inv_mul]
  simp

theorem gaussianMeasure_eq_tilted {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F] {s : ℝ} (hs : 0 < s) :
    gaussianMeasure F s = volume.tilted fun x => -π * (‖x‖ ^ 2 / s ^ 2) :=
  eq_tilted (by fun_prop) ((gaussianMeasure_eq_withDensity_inv hs).trans
    (congrArg _ (funext fun _ => ENNReal.ofReal_mul (by positivity))))

end QL
