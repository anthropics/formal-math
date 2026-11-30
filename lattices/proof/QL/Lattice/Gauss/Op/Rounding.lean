/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.Lattice.Gauss.Op.Conv
public import QL.Prob.Laws.Avg
import QL.Num.Special.Exp
public import QL.Lattice.Gauss.Op.Basic
import QL.Lattice.Gauss.Law.Integer
public import QL.Num.Special.Numbers
import QL.Lattice.Gauss.Law.Image

/-! # Discrete Gaussians on the integers with a random center -/

public section

namespace QL

open Common Real

variable {s : ℝ}

/-- The same on `ℤ^ι`, for a width at which the mass of the cosets is nearly constant. -/
theorem tv_avg_pi_integerGaussianAt_le {ι : Type} [Fintype ι] {ε : ℝ} (hs : 0 < s) (hε : ε < 1)
    (flat : NearConst ε (rhoCoset s (Euclid.integerLattice ι))) (r : ℝ) :
    (PMF.avg (gaussianMeasure (EuclideanSpace ℝ ι) r) fun x => PMF.pi fun i => integerGaussianAt s (x i)).totalVariation
      (PMF.pi fun _ => integerGaussianAt √(r ^ 2 + s ^ 2) 0) ≤ 2 * ε := by
  have wide : 0 < √(r ^ 2 + s ^ 2) := by positivity
  refine (((proportional_lintegral_latticeGaussian Euclid.isLat_integerLattice hs r flat hε 0).comp _).congr
    (fun z => ?_) fun z => (latticeGaussian_intCoords wide 0 z).symm).tv_le_two_mul flat.nonneg
  rw [PMF.avg_apply _ (.pi fun i => (meas_integerGaussianAt s).comp (by fun_prop))]
  simp only [latticeGaussian_intCoords hs, zero_add]

end QL
