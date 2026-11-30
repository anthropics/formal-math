/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Lattice.Euclid.Volume.Covolume
public import Mathlib.Algebra.Module.ZLattice.Covolume

/-! # Fundamental domains: the determinant is a volume; packings and coverings -/

public section

namespace QL.Euclid

open Module MeasureTheory Set
open scoped Pointwise

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] {L : Submodule ℤ V} [DiscreteTopology L] [IsZLattice ℝ L]

instance : MeasurableVAdd L V := inferInstanceAs (MeasurableVAdd L.toAddSubgroup V)
instance : VAddInvariantMeasure L V volume := inferInstanceAs (VAddInvariantMeasure L.toAddSubgroup V volume)

theorem covol_eq_covolume : covolume L = ZLattice.covolume L := by
  have h : IsDiscreteLattice L := inferInstance
  let u := (finBasis ℤ L).reindex (finCongr (ZLattice.rank ℝ L))
  let o := stdOrthonormalBasis ℝ V
  have coords : (fun j => (u j : V)) = (o.toBasis.toMatrix (Subtype.val ∘ u)).transpose.comb o :=
    funext fun j => (o.toBasis.sum_toMatrix_smul_self (Subtype.val ∘ u) j).symm
  rw [ZLattice.covolume_eq_det_mul_measureReal L _ u o.toBasis,
    measureReal_congr (ZSpan.fundamentalDomain_ae_parallelepiped _ _), Measure.real,
    OrthonormalBasis.coe_toBasis, o.volume_parallelepiped, ENNReal.toReal_one, mul_one,
    ← sq_eq_sq₀ h.covol_pos.le (abs_nonneg _), (h.isBasis u).covol_sq, sq_abs, coords, ← gramOn_innerₗ,
    det_gramOn_comb, gramOn_innerₗ, Matrix.gram_eq_one_iff_orthonormal.2 o.orthonormal, Matrix.det_one, mul_one,
    Matrix.det_transpose, Basis.det_apply]

variable (L) in
theorem exists_isAddFundamentalDomain :
    ∃ F : Set V, MeasurableSet F ∧ Bornology.IsBounded F ∧ IsAddFundamentalDomain L F volume :=
  ⟨_, ZSpan.fundamentalDomain_measurableSet _, ZSpan.fundamentalDomain_isBounded _,
    ZLattice.isAddFundamentalDomain (Free.chooseBasis ℤ L) volume⟩

variable {F : Set V}

theorem volume_eq_covol (hF : IsAddFundamentalDomain L F volume) : volume F = .ofReal (covolume L) := by
  have pos := IsDiscreteLattice.covol_pos L
  rw [covol_eq_covolume, ZLattice.covolume_eq_measure_fundamentalDomain L volume hF] at pos ⊢
  rw [ofReal_measureReal (ENNReal.toReal_pos_iff.1 pos).2.ne]

/-- A set whose translates by `L` are disjoint has volume at most the determinant. -/
theorem volume_le_covol {A : Set V} (hA : MeasurableSet A) (h : ∀ x ∈ A, ∀ v ∈ L, v + x ∈ A → v = 0) :
    volume A ≤ .ofReal (covolume L) := by
  obtain ⟨F, -, -, hF⟩ := exists_isAddFundamentalDomain L
  rw [← volume_eq_covol hF]
  refine hF.measure_le_of_pairwise_disjoint hA.nullMeasurableSet fun v w ne => Disjoint.aedisjoint ?_
  refine disjoint_left.2 fun x ⟨⟨a, ha, ea⟩, _⟩ ⟨⟨b, hb, eb⟩, _⟩ => ne (Subtype.ext (sub_eq_zero.1 ?_))
  have shift : (v : V) - w + a = b := by rw [sub_add_eq_add_sub, sub_eq_iff_eq_add']; exact ea.trans eb.symm
  exact h a ha _ (sub_mem v.2 w.2) (shift ▸ hb)

/-- A set whose translates by `L` cover the space has volume at least the determinant. -/
theorem covol_le_volume {A : Set V} (h : ∀ y, ∃ x ∈ A, y - x ∈ L) : .ofReal (covolume L) ≤ volume A := by
  obtain ⟨F, -, -, hF⟩ := exists_isAddFundamentalDomain L
  rw [← volume_eq_covol hF, hF.measure_eq_tsum A]
  refine (measure_mono fun y hy => ?_).trans (measure_iUnion_le _)
  obtain ⟨x, hx, hv⟩ := h y
  exact mem_iUnion.2 ⟨⟨_, hv⟩, ⟨x, hx, sub_add_cancel y x⟩, hy⟩

end QL.Euclid
