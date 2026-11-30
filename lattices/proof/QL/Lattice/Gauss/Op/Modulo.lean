/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Lattice.Gauss.Op.Basic
import QL.Analysis.Operator.DetTrace
import QL.Lattice.Torus.Density

/-! # Continuous Gaussians modulo a lattice -/

public section

namespace QL

open MeasureTheory Module Real Euclid Operator
open scoped InnerProductSpace

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {L : Submodule ℤ F}
  {T : Op F} {s : ℝ}

variable [MeasurableSpace F] [BorelSpace F] [DiscreteTopology L] [IsZLattice ℝ L]

theorem normal_map_pr (hT : IsPositiveDefinite T) :
    (normal T).map (pr L) = (haar L).withDensity fun t => .ofReal (covolume L / √T.det * rhoOpCoset T L t.out) := by
  rw [normal_eq_withDensity hT, map_pr_withDensity_ofReal (p := fun y => rhoOp T y / √T.det) (by fun_prop)
    (fun y => (div_pos (rhoOp_pos ..) hT.sqrt_det_pos).le) fun y => (summable_rhoOp ‹_› hT y).div_const _]
  congr with t
  rw [tsum_div_const, rhoOpCoset, div_mul_eq_mul_div, mul_div_assoc]

theorem gaussianMeasure_map_pr (hs : 0 < s) :
    (gaussianMeasure F s).map (pr L) =
      (haar L).withDensity fun t => .ofReal (covolume L / s ^ finrank ℝ F * rhoCoset s L t.out) := by
  simp only [← normal_smul_one, normal_map_pr (Operator.pos_sq_smul_one hs.ne'), Operator.det_smul, det_one, mul_one,
    pow_right_comm s 2, sqrt_sq (pow_pos hs _).le, rhoOpCoset_smul_one hs.ne']

/-- A wide Gaussian is close to uniform modulo `L` (PRS17 Lemma 2.5). -/
theorem tv_normal_map_pr_le (hT : IsPositiveDefinite T) (c : F) :
    (((normal T).map (c + ·)).map (pr L)).totalVariation (haar L) ≤ flatOp L T / 2 := by
  have shift : ((normal T).map (c + ·)).map (pr L) = ((normal T).map (pr L)).map (pr L c + ·) := by
    rw [Measure.map_map (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  rw [shift]
  nth_rw 1 [← map_add_left_eq_self (haar L) (pr L c)]
  refine (Measure.tv_map_le _ _ (by fun_prop)).trans (Measure.tv_le_half _ _ fun B hB => ?_)
  have h : IsDiscreteLattice L := inferInstance
  have density (x) := rhoOpCoset_mem h (linearSpan_full _) hT le_rfl x
  have pos := div_pos hT.sqrt_det_pos h.covol_pos
  simp only [normal_map_pr hT, withDensity_apply _ hB, ← setLIntegral_const, ← inv_div (√T.det), inv_mul_eq_div]
  exact ⟨lintegral_mono fun t => ENNReal.ofReal_le_ofReal ((le_div_iff₀ pos).2 (density _).1),
    lintegral_mono fun t => ENNReal.ofReal_le_ofReal ((div_le_iff₀ pos).2 (density _).2)⟩

theorem tv_gaussianMeasure_map_pr_le (hs : 0 < s) (c : F) :
    (((gaussianMeasure F s).map (c + ·)).map (pr L)).totalVariation (haar L) ≤
      gaussianMass s⁻¹ ((dual L : Set F) \ {0}) / 2 := by
  rw [← normal_smul_one, ← flatOp_smul_one]
  exact tv_normal_map_pr_le (Operator.pos_sq_smul_one hs.ne') c

end QL
