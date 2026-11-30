/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Lattice.Euclid.Sub.Quot
public import QL.Lattice.Euclid.Sub.Primitive
import QL.LinAlg.Saturated.Integer

/-! # The flag of a basis; Gram-Schmidt norms and minima -/

public section

namespace QL.Euclid

open Module InnerProductSpace Submodule

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {k l : ℕ} {b : Fin k → F} {X : Submodule ℤ F}
  {r : ℝ}

/-- The first members of a basis generate a primitive sublattice. -/
theorem _root_.QL.IsBasis.isSat_take (hb : IsBasis b X) (h : l ≤ k) :
    IsBasis (b ∘ Fin.castLE h) (spannedLattice (b ∘ Fin.castLE h)) ∧ IsSaturated (spannedLattice (b ∘ Fin.castLE h)) X ∧
      ∀ i, gramSchmidt ℝ (b ∘ Fin.castLE h) i = gramSchmidt ℝ b (.castLE h i) :=
  ⟨isBasis_spannedLattice (hb.take h).indep, flag_eq_spannedLattice b h ▸ hb.isSaturated_flag l,
    gramSchmidtVector_castLE b h⟩

/-- The first member of a basis is a primitive vector. -/
theorem _root_.QL.IsBasis.isPrim_first {b : Fin (k + 1) → F} (hb : IsBasis b X) : IsPrim X (b 0) :=
  ⟨hb.indep.ne_zero 0, by
    simpa only [spannedLattice, Set.range_unique] using! (hb.isSat_take (Nat.le_add_left 1 k)).2.1⟩

theorem exists_gramSchmidtVector_le_norm {x : F} {i} (hx : x ∈ spannedLattice b) (h : x ∉ span ℝ (b '' Set.Iio i)) :
    ∃ j, i ≤ j ∧ ‖gramSchmidt ℝ b j‖ ≤ ‖x‖ := by
  obtain ⟨j, -, le, mem⟩ := exists_gramSchmidtVector_le_norm_of_ne_zero
    ((spannedLattice_eq_span_univ b).le hx) fun e => h (e ▸ zero_mem _)
  exact ⟨j, not_lt.1 fun lt => h (span_mono (Set.image_mono fun _ h => lt_of_le_of_lt h lt) mem), le⟩

variable [FiniteDimensional ℝ F]

theorem gramSchmidtVector_eq_along_flag (b : Fin k → F) (i : Fin k) :
    gramSchmidt ℝ b i = (linearSpan (flag b i))ᗮ.starProjection (b i) := by
  rw [linearSpan_flag]
  exact gramSchmidtVector_eq_projAlong b i

theorem along_flag_succ (b : Fin k → F) (i : Fin k) :
    quotientLattice (flag b i) (flag b (i + 1)) = ℤ ∙ gramSchmidt ℝ b i := by
  rw [flag_succ, along_sup_line, gramSchmidtVector_eq_along_flag]
  rfl

/-- P02 Fact 2.1 (f); P03 Fact 1.1 (e): `λ_i ≥ min_(j ≥ i) ‖b̃_j‖`, for the index `i + 1`. -/
theorem _root_.QL.IsBasis.exists_gramSchmidtVector_le_lam (hb : IsBasis b X) (i : Fin k) :
    ∃ j, i ≤ j ∧ ‖gramSchmidt ℝ b j‖ ≤ successiveMinimum X (i + 1) := by
  obtain ⟨x, hx, h, le⟩ := exists_notMem_norm_le_lam hb.isLat (j := i + 1) (hb.latticeRank_eq ▸ i.2)
    (Nat.lt_succ_of_le (Submodule.finrank_span_image_Iio_le b i))
  exact (exists_gramSchmidtVector_le_norm (hb.spannedLattice_eq.ge hx) h).imp fun j h => ⟨h.1, h.2.trans le⟩

theorem _root_.QL.IsBasis.le_lam (hb : IsBasis b X) (i : Fin k) (le : ∀ j, i ≤ j → r ≤ ‖gramSchmidt ℝ b j‖) :
    r ≤ successiveMinimum X (i + 1) :=
  have ⟨j, hj, gs_le⟩ := hb.exists_gramSchmidtVector_le_lam i
  (le j hj).trans gs_le

theorem _root_.QL.IsBasis.le_lam_one (hb : IsBasis b X) (hk : 1 ≤ k) (le : ∀ i, r ≤ ‖gramSchmidt ℝ b i‖) :
    r ≤ successiveMinimum X 1 :=
  hb.le_lam ⟨0, hk⟩ fun j _ => le j

end QL.Euclid
