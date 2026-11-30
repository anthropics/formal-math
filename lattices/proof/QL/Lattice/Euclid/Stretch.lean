/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.LinAlg.Euclid.Stretch
public import QL.Lattice.Euclid.Flag.Basic
public import QL.LinAlg.Positive.RankOne

/-! # The determinant of a lattice that is stretched in one direction -/

public section

namespace QL.Euclid

open Matrix Module Submodule
open scoped InnerProductSpace

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {x : F} {a μ : ℝ}
  {S : Submodule ℤ F}

variable (hx : x ≠ 0)
include hx

/-- The determinant of the image, by the matrix determinant lemma (P02, proof of Lemma 4.2). -/
theorem covol_stretch (hS : IsDiscreteLattice S) (ha : a ≠ 0) (h : a ^ 2 = 1 + μ) :
    covolume (linearImage (stretch x a) S) = √(1 + μ * (‖(linearSpan S).starProjection x‖ ^ 2 / ‖x‖ ^ 2)) *
      covolume S := by
  obtain ⟨b, hb⟩ := exists_isBasis hS
  have hb' := hb.map (disjoint_ker_stretch hx ha _)
  have determinant_lemma : (gram ℝ fun i => stretch x a (b i)).det =
      (gram ℝ b).det * (1 + μ / ‖x‖ ^ 2 * quad (gram ℝ b)⁻¹ (dualCoords (innerₗ F) b x)) := by
    rw [gram_stretch hx h, det_add_smul_vecMulVec (posDef_gram_of_linearIndependent hb.indep).isUnit_det]
  have squares : covolume (linearImage (stretch x a) S) ^ 2 =
      (1 + μ * (‖(linearSpan S).starProjection x‖ ^ 2 / ‖x‖ ^ 2)) * covolume S ^ 2 := by
    rw [hb'.covol_sq, determinant_lemma, quad_gram_inv hb.indep, ← hb.linearSpan_eq, ← hb.covol_sq]
    ring
  rw [← Real.sqrt_sq hb'.isLat.covol_pos.le, squares, Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq hS.covol_pos.le]

/-- The determinant is multiplied by `a` if `x` lies in the span. -/
theorem covol_stretch_of_mem (hS : IsDiscreteLattice S) (ha : 0 < a) (mem : x ∈ linearSpan S) :
    covolume (linearImage (stretch x a) S) = a * covolume S := by
  rw [covol_stretch hx hS ha.ne' (add_sub_cancel 1 (a ^ 2)).symm, starProjection_eq_self_iff.2 mem,
    div_self (by positivity), mul_one, add_sub_cancel, Real.sqrt_sq ha.le]

end QL.Euclid
