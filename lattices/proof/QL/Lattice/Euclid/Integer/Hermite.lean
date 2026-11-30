/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.LinAlg.Hermite.Columns
public import QL.Lattice.Euclid.Integer.Columns

/-! # Bases in Hermite normal form: existence and uniqueness -/

public section

namespace QL

open Matrix Euclid

variable {n : ℕ} {H H' N : Matrix (Fin n) (Fin n) ℤ} {B : Matrix (Fin n) (Fin n) ℝ}

theorem hnfCols_spec (h : N.det ≠ 0) :
    IsHermiteForm (hnfCols N) ∧ latI (hnfCols N) = latI N ∧ (hnfCols N).det = |N.det| := by
  obtain ⟨hermite, R, hR, e⟩ := exists_eq_hnfCols_mul h
  refine ⟨hermite, ?_, ?_⟩
  · conv_rhs => rw [e, latI, realM, Matrix.map_mul, latM_mul_unit _ hR]
  · conv_rhs => rw [e, det_mul, abs_mul, abs_of_pos hermite.det_pos, Int.isUnit_iff_abs_eq.1 hR, mul_one]

/-- P02 Section 13.2: a sublattice of `B ℤⁿ` has at most one basis `B H` with `H` in Hermite normal form. -/
theorem IsHermiteForm.eq_of_latM (h : IsHermiteForm H) (h' : IsHermiteForm H') (hB : B.det ≠ 0)
    (e : latM (B * realM H) = latM (B * realM H')) : H = H' := by
  have factor {H H' : Matrix (Fin n) (Fin n) ℤ} (le : latM (B * realM H) ≤ latM (B * realM H')) : ∃ R, H = H' * R :=
    (latM_le_iff.1 le).imp fun R hR => map_injective Int.cast_injective <|
    ((isUnit_iff_isUnit_det B).2 hB.isUnit).mul_left_cancel <| by
      simpa only [Matrix.mul_assoc, ← Matrix.map_mul] using! hR
  obtain ⟨R, hR⟩ := factor e.le
  obtain ⟨R', hR'⟩ := factor e.ge
  exact h.eq_of_mul h' hR hR'

theorem IsHermiteForm.unique (h : IsHermiteForm H) (h' : IsHermiteForm H') (e : latI H = latI H') : H = H' :=
  h.eq_of_latM (B := 1) h' (by simp) (by simpa using e)

end QL
