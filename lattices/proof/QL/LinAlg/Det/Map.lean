/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.LinearAlgebra.Determinant

/-! # Determinants of involutions -/

public section

namespace LinearMap

variable {R : Type*} [CommRing R]

theorem abs_det_of_invol [LinearOrder R] [IsStrictOrderedRing R] {E : Type*} [AddCommGroup E] [Module R E]
    {L : E →ₗ[R] E} (h : ∀ x, L (L x) = x) : |L.det| = 1 := by
  have square : L.det * L.det = 1 := by
    rw [← det_comp, show L ∘ₗ L = .id from ext h, det_id]
  exact (abs_eq_abs.2 (mul_self_eq_one_iff.1 square)).trans abs_one

end LinearMap
