/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Lattice.Codes
import QL.Analysis.Measure.BallVolume
import QL.Lattice.Euclid.Short.Minima
import QL.Lattice.Euclid.Volume.Determinant

/-! # The Gaussian heuristic (P01 Definition 42.5) -/

public section

namespace QL.Codes

open Euclid MeasureTheory
open scoped Pointwise

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

theorem gh_pos {L : Submodule ℤ F} (h : IsDiscreteLattice L) : 0 < gh L :=
  Real.rpow_pos_of_pos (div_pos h.covol_pos (ballVol_pos _)) _

theorem gh_pow {L : Submodule ℤ F} (h : IsDiscreteLattice L) (h0 : L ≠ ⊥) :
    gh L ^ latticeRank L * ballVol (latticeRank L) = covolume L := by
  rw [gh, one_div, Real.rpow_inv_natCast_pow (div_pos h.covol_pos (ballVol_pos _)).le (h.rk_eq_zero_iff.not.2 h0),
    div_mul_cancel₀ _ (ballVol_pos _).ne']

/-- Scaling does not change `gh / λ₁`. -/
theorem gh_div_lam_smul {L : Submodule ℤ F} (h : IsDiscreteLattice L) {c : ℝ} (hc : 0 < c) :
    gh (c • L) / successiveMinimum (c • L) 1 = gh L / successiveMinimum L 1 := by
  rcases eq_or_ne L ⊥ with rfl | h0
  · rw [Submodule.smul_bot']
  have gh_smul : gh (c • L) = c * gh L := by
    rw [gh, gh, h.covol_smul hc, h.rk_smul hc.ne', mul_div_assoc,
      Real.mul_rpow (by positivity) (div_pos h.covol_pos (ballVol_pos _)).le, one_div,
      Real.pow_rpow_inv_natCast hc.le (h.rk_eq_zero_iff.not.2 h0)]
  rw [gh_smul, lam_smul h, abs_of_pos hc, mul_div_mul_left _ _ hc.ne']

/-- PAPER. P01 Definition 42.5: `gh L` is the radius of a ball of volume `det L`. -/
theorem volume_ball_gh [MeasurableSpace F] [BorelSpace F] {L : Submodule ℤ F} (h : IsDiscreteLattice L) (h0 : L ≠ ⊥) :
    0 < gh L ∧ volume.real (Metric.ball (0 : linearSpan L) (gh L)) = covolume L :=
  ⟨gh_pos h, by rw [volume_real_ball _ (gh_pos h), ← h.rk_eq_finrank_linearSpan, gh_pow h h0]⟩

end QL.Codes
