/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.LinAlg.Euclid.Points
public import QL.Lattice.Euclid.Dual.Basic
public import QL.Lattice.Euclid.Volume.Map

/-! # The lattice of an orthonormal basis; `ℤ^ι` and its subgroups -/

public section

namespace QL.Euclid

open Submodule Set

section Orthonormal

variable {V ι : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [Fintype ι]
  (b : OrthonormalBasis ι ℝ V)

instance discrete_orthonormal : DiscreteTopology (span ℤ (range b)) :=
  isLat_span b.orthonormal.linearIndependent

instance : IsZLattice ℝ (span ℤ (range b)) :=
  ⟨by rw [span_span_of_tower, ← b.coe_toBasis, b.toBasis.span_eq]⟩

theorem covol_orthonormal : covolume (span ℤ (range b)) = 1 :=
  IsDiscreteLattice.covol_eq_one (discrete_orthonormal b) (dual_span_of_orthonormal b.orthonormal)

end Orthonormal

variable {ι : Type}

theorem mem_integerLattice_iff_coords {x : EuclideanSpace ℝ ι} : x ∈ integerLattice ι ↔ ∀ i, ∃ z : ℤ, x i = z := Iff.rfl

theorem mem_integerLattice {x : EuclideanSpace ℝ ι} : x ∈ integerLattice ι ↔ ∃ z, x = integerPoint z := by
  refine ⟨fun h => ?_, fun ⟨z, e⟩ i => ⟨z i, e ▸ rfl⟩⟩
  choose z hz using h
  exact ⟨z, PiLp.ext hz⟩

theorem map_integerPoint_top : map integerPoint ⊤ = integerLattice ι := by
  ext
  simp [mem_integerLattice, eq_comm]

/-- The coordinates of the vectors of `ℤ^ι`. -/
@[expose] noncomputable def intCoords (ι : Type) : (ι → ℤ) ≃ₗ[ℤ] integerLattice ι :=
  .ofBijective (integerPoint.codRestrict _ fun z => mem_integerLattice.2 ⟨z, rfl⟩)
    ⟨fun _ _ h => castPoint_injective Int.cast_injective (congrArg Subtype.val h),
      fun y => (mem_integerLattice.1 y.2).imp fun _ e => Subtype.ext e.symm⟩

@[simp] theorem coe_intCoords (z : ι → ℤ) : (intCoords ι z : EuclideanSpace ℝ ι) = integerPoint z := rfl

variable [Fintype ι] {N : Submodule ℤ (ι → ℤ)}

private theorem integerPoint_basisFun : (fun k => integerPoint (Pi.basisFun ℤ ι k)) = EuclideanSpace.basisFun ι ℝ := by
  classical
  ext
  simp [Pi.single_apply]

private theorem indep_basisFun : LinearIndependent ℝ fun k => integerPoint (Pi.basisFun ℤ ι k) := by
  rw [integerPoint_basisFun]
  exact (EuclideanSpace.basisFun ι ℝ).orthonormal.linearIndependent

theorem integerLattice_eq_span : integerLattice ι = span ℤ (range (EuclideanSpace.basisFun ι ℝ)) := by
  rw [← map_integerPoint_top, ← (isBasis_map_top (Pi.basisFun ℤ ι) indep_basisFun).spannedLattice_eq,
    integerPoint_basisFun,
    spannedLattice]

theorem isFullRankLattice_integerLattice :
    IsFullRankLattice (integerLattice ι) := integerLattice_eq_span (ι := ι) ▸ isFullRankLattice _

theorem isLat_integerLattice : IsDiscreteLattice (integerLattice ι) := isFullRankLattice_integerLattice.isLattice

theorem linearSpan_integerLattice : linearSpan (integerLattice ι) = ⊤ := isFullRankLattice_integerLattice.top

theorem rk_integerLattice : latticeRank (integerLattice ι) = Fintype.card ι :=
  isFullRankLattice_integerLattice.rk_eq_card

theorem dual_integerLattice : dual (integerLattice ι) = integerLattice ι := by
  rw [integerLattice_eq_span]
  exact dual_span_of_orthonormal (EuclideanSpace.basisFun ι ℝ).orthonormal

theorem covol_integerLattice : covolume (integerLattice ι) = 1 := isLat_integerLattice.covol_eq_one dual_integerLattice

theorem isLat_map_integerPoint (N : Submodule ℤ (ι → ℤ)) : IsDiscreteLattice (N.map integerPoint) :=
  isLat_map (Pi.basisFun ℤ ι) indep_basisFun N

theorem relIndex_map_integerPoint (N : Submodule ℤ (ι → ℤ)) :
    (N.map integerPoint).toAddSubgroup.relIndex (integerLattice ι).toAddSubgroup = N.toAddSubgroup.index :=
  map_integerPoint_top (ι := ι) ▸ relIndex_map (Pi.basisFun ℤ ι) indep_basisFun N

/-- A subgroup of finite index of `ℤ^ι` is a lattice of full rank, and its determinant is the index. -/
theorem isFullRankLattice_map_integerPoint (hN : N.toAddSubgroup.index ≠ 0) :
    IsFullRankLattice (N.map integerPoint) ∧ covolume (N.map integerPoint) = N.toAddSubgroup.index := by
  refine ⟨(isLat_map_integerPoint N).isFullRankLattice
    ((rk_map (Pi.basisFun ℤ ι) indep_basisFun hN).trans finrank_euclideanSpace.symm), ?_⟩
  rw [covol_map (Pi.basisFun ℤ ι) indep_basisFun hN, integerPoint_basisFun, spannedLattice, covol_orthonormal, mul_one]

end QL.Euclid
