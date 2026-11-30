/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.LinAlg.Positive.Factor
public import QLStatement.Base.Lattice.Basic
public import QLStatement.Base.Math.Tensor
public import QLStatement.Base.Tasks.Gram
import QL.Lattice.Euclid.Volume.Covolume
import QL.LinAlg.Positive.Tensor
import QL.LinAlg.Form.Integer

/-! # Determinants of sublattices are norms of vectors of the exterior powers

In the coordinates of a basis `b` of `L` with the Gram matrix `G`,
  the lattice `∧^i L` is `ℤ^(IndexSubset r i)` with the Gram
matrix `compound i G`. -/

public section

namespace QL.Euclid

open Matrix Real

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {L : Submodule ℤ F}

/-- The determinant of a sublattice of rank `i` is the norm of a nonzero vector of the lattice `∧^i L`. -/
theorem covol_eq_norm_wedge {r : ℕ} {b : Fin r → F} (hb : IsBasis b L) {U : Submodule ℤ F} (hU : U ≤ L) :
    ∃ w : IndexSubset r (latticeRank U) → ℤ,
      w ≠ 0 ∧ covolume U = √(quad (compound (latticeRank U) (gram ℝ b)) fun S => w S) := by
  have h := hb.isLat
  obtain ⟨u, hu⟩ := exists_isBasis (h.mono hU)
  choose x hx using fun s => hb.mem_iff.1 (hU (hu.mem s))
  have key : covolume U ^ 2 = quad (compound (latticeRank U) (gram ℝ b)) fun S => ((wedge x S : ℤ) : ℝ) := by
    rw [hu.covol_sq, ← funext hx, show (fun S => ((wedge x S : ℤ) : ℝ)) = _ from
      (wedge_castVec (Int.castRingHom ℝ) x).symm]
    refine .trans (congrArg det (Matrix.ext fun s t => ?_)) (bilin_compound_wedge ..).symm
    simpa only [latticePoint_eq_sum_cast ℝ] using! (sesq_gramOn (innerₗ F) b _ _).symm
  refine ⟨wedge x, fun h0 => (h.mono hU).covol_pos.ne' ?_, by rw [← key, sqrt_sq (h.mono hU).covol_pos.le]⟩
  simpa [h0, quad_apply, dotProduct] using key

/-- The determinants of the sublattices of rank `k` take only finitely many values below a given bound. -/
theorem finite_covol_values (h : IsDiscreteLattice L) (k : ℕ) (t : ℝ) :
    {x | x ≤ t ∧ ∃ U ≤ L, latticeRank U = k ∧ covolume U = x}.Finite := by
  obtain ⟨b, hb⟩ := exists_isBasis h
  refine ((finite_quad_le (posDef_compound hb.posDef_gram k) 0 (t ^ 2)).image
    fun w => √(quad (compound k (gram ℝ b)) fun S => w S)).subset ?_
  rintro _ ⟨ht, U, hU, rfl, rfl⟩
  obtain ⟨w, -, e⟩ := covol_eq_norm_wedge hb hU
  refine ⟨w, ?_, e.symm⟩
  have hp := (h.mono hU).covol_pos
  rw [e] at ht hp
  simpa using! (sqrt_le_left (hp.le.trans ht)).1 ht

end QL.Euclid
