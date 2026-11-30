/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Lattice.Euclid.Dual.Basic
import QL.LinAlg.Matrix.Denominator
import QL.Lattice.Euclid.Short.Minima
import QL.Lattice.Euclid.Integer.Points
import QL.Num.Rat.Denominator

/-! # Integral lattices: norms, minima and determinants are at least one -/

public section

namespace QL.Euclid

open Module InnerProductSpace
open LinearMap.BilinForm (IsIntegralOn)

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L : Submodule ℤ F} {x : F} {k : ℕ}

theorem isIntegralOn_of_le_dual (le : L ≤ dual L) : IsIntegralOn (innerₗ F) L := fun _ hx => (mem_dual.1 (le hx)).2

theorem integral_integerLattice {ι : Type} [Fintype ι] : IsIntegralOn (innerₗ _) (integerLattice ι) :=
  isIntegralOn_of_le_dual dual_integerLattice.ge

theorem _root_.LinearMap.BilinForm.IsIntegralOn.one_le_norm (hi : IsIntegralOn (innerₗ F) L) (hx : x ∈ L)
    (h0 : x ≠ 0) : 1 ≤ ‖x‖ := by
  rw [← one_le_sq_iff₀ (norm_nonneg x), ← real_inner_self_eq_norm_sq]
  simpa using inv_le_of_mul_int one_pos (real_inner_self_pos.2 h0) (by simpa using hi x hx x hx)

variable [FiniteDimensional ℝ F]

/-- `det(L)² ≥ D^(-rk L)` if `D` is a denominator of the inner products. -/
theorem IsDiscreteLattice.inv_pow_le_covol_sq (h : IsDiscreteLattice L) {D : ℝ} (hD : 0 < D)
    (int : ∀ x ∈ L, ∀ y ∈ L, ∃ m : ℤ, D * ⟪x, y⟫_ℝ = m) : (D ^ latticeRank L)⁻¹ ≤ covolume L ^ 2 := by
  let b := finBasis ℤ L
  simpa [(h.isBasis b).covol_sq, latticeRank] using
    Matrix.inv_pow_le_det hD (h.isBasis b).posDef_gram.det_pos fun i j => int _ (b i).2 _ (b j).2

/-- `det(L)²` is a positive integer. -/
theorem _root_.LinearMap.BilinForm.IsIntegralOn.one_le_covol (hi : IsIntegralOn (innerₗ F) L)
    (h : IsDiscreteLattice L) : 1 ≤ covolume L := by
  simpa [one_le_sq_iff₀ h.covol_pos.le] using h.inv_pow_le_covol_sq one_pos (by simpa [IsIntegralOn] using hi)

theorem _root_.LinearMap.BilinForm.IsIntegralOn.one_le_lam (hi : IsIntegralOn (innerₗ F) L) (h : IsDiscreteLattice L)
    (h1 : 1 ≤ k) (hk : k ≤ latticeRank L) :
    1 ≤ successiveMinimum L k := by
  obtain ⟨v, hv, mem⟩ := (lam_le_iff_exists h h1 hk).1 le_rfl
  exact (hi.one_le_norm (mem ⟨0, h1⟩).1 (hv.ne_zero _)).trans (mem _).2

end QL.Euclid
