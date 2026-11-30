/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.Algo.Lattice.Rat.Frame
import QL.Algo.Lattice.Basis.Babai
public import QL.Algo.Lattice.Rat.Space
public import QLStatement.Base.Routines.Bases
import QL.Lattice.Euclid.Flag.Basic
public import QL.LinAlg.Canonical.Solve
public import QL.LinAlg.Saturated.Integer
import QL.LinAlg.Span.Basic

/-! # Projections, sections and lifts of the lattice of a rational basis, in `ℚ^d` and in `ℝ^d` -/

public section

namespace QL.Common

open Matrix Module Submodule InnerProductSpace
open RatLat (rspan rspan_span)
open scoped ENNReal

variable {d n m k j : ℕ} {B : RatMatrix d n} {C : RatMatrix d k} {v w y t : RatVector d}
  {W : Submodule ℚ (RatVector d)} {X : Submodule ℤ (RatVector d)}

/-! ## Groups and spans of columns -/

theorem mem_qlat : v ∈ qlat B ↔ ∃ z, B *ᵥ ratV z = v := mem_spannedLattice_col

theorem mem_qsub : v ∈ qsub B ↔ ∃ x, B *ᵥ x = v := by rw [qsub, ← range_mulVecLin]; rfl

theorem mulVec_mem_qlat (B : RatMatrix d n) (z : Fin n → ℤ) : B *ᵥ ratV z ∈ qlat B := mem_qlat.2 ⟨z, rfl⟩
theorem mulVec_mem_qsub (B : RatMatrix d n) (x : RatVector n) : B *ᵥ x ∈ qsub B := mem_qsub.2 ⟨x, rfl⟩
theorem col_mem_qlat (B : RatMatrix d n) (j) : B.col j ∈ qlat B := subset_span ⟨j, rfl⟩
theorem qlat_le_iff : qlat B ≤ X ↔ ∀ j, B.col j ∈ X := spannedLattice_le
theorem fg_qlat (B : RatMatrix d n) : (qlat B).FG := fg_span (Set.finite_range _)
theorem span_qlat (B : RatMatrix d n) : linearSpan (qlat B) ℚ = qsub B := span_span_of_tower ..
theorem mem_qsub_of_mem_qlat (h : v ∈ qlat B) : v ∈ qsub B := span_qlat B ▸ subset_span h

theorem qlat_mul (A : RatMatrix m d) (B : RatMatrix d n) :
    qlat (A * B) = (qlat B).map (A.mulVecLin.restrictScalars ℤ) := spannedLattice_col_mul A B

theorem HasIndependentColumns.finrank_qsub (h : HasIndependentColumns B) : finrank ℚ (qsub B) = n :=
  (finrank_span_eq_card h).trans (Fintype.card_fin n)

theorem HasIndependentColumns.finrank_qlat (h : HasIndependentColumns B) : finrank ℤ (qlat B) = n := by
  rw [← finrank_linearSpan_rat (fg_qlat B), span_qlat, h.finrank_qsub]

/-! ## Bases from generators -/

theorem col_basisMat (h : k = finrank ℤ X) (j : Fin k) : (basisMat k X).col j = zBasis X (j.cast h) := by
  ext i; simp [basisMat, h]

theorem isBasis_basisMat (hX : X.FG) (h : k = finrank ℤ X) : HasIndependentColumns (basisMat k X) := by
  subst h
  rw [HasIndependentColumns, funext (col_basisMat rfl)]
  exact (isBasis_zBasis hX).indep

theorem qlat_basisMat (hX : X.FG) (h : k = finrank ℤ X) : qlat (basisMat k X) = X := by
  subst h
  rw [qlat, spannedLattice, funext (col_basisMat rfl)]
  exact (isBasis_zBasis hX).spannedLattice_eq

/-! ## Projections -/

theorem projAlong_mulVec (W : Submodule ℚ (RatVector d)) (v : RatVector d) : projAlong W *ᵥ v = v - projOf W *ᵥ v := by
  rw [projAlong, sub_mulVec, one_mulVec]

theorem projAlong_eq_zero : projAlong W *ᵥ v = 0 ↔ v ∈ W := SetLike.ext_iff.1 (ker_one_sub_projOf W) v

theorem ker_projAlong (W : Submodule ℚ (RatVector d)) : LinearMap.ker (projAlong W).mulVecLin = W :=
  ker_one_sub_projOf W

theorem projAlong_eq_projAlong : projAlong W *ᵥ v = projAlong W *ᵥ w ↔ v - w ∈ W := by
  rw [← sub_eq_zero, ← mulVec_sub, projAlong_eq_zero]

@[simp] theorem projAlong_bot : projAlong (⊥ : Submodule ℚ (RatVector d)) = 1 := by rw [projAlong, projOf_bot, sub_zero]

/-! ## Sections and lifts -/

theorem finrank_qlat_inf (B : RatMatrix d n) (W : Submodule ℚ (RatVector d)) :
    finrank ℤ (qlat B ⊓ W.restrictScalars ℤ :) = finrank ℚ (qsub B ⊓ W :) := by
  rw [← finrank_linearSpan_rat ((fg_qlat B).of_le inf_le_left), linearSpan_inf_restrictScalars, span_qlat]

/-- A lattice vector whose projection along `W` is `y`, if there is one. -/
@[expose] noncomputable def liftAlong (B : RatMatrix d n) (W : Submodule ℚ (RatVector d)) (y : RatVector d) :
    RatVector d :=
  B *ᵥ ratV (intSolve (projAlong W * B).col y)

theorem liftAlong_mem (B : RatMatrix d n) (W : Submodule ℚ (RatVector d)) (y : RatVector d) :
    liftAlong B W y ∈ qlat B :=
  mulVec_mem_qlat _ _

theorem projAlong_liftAlong (h : y ∈ qlat (projAlong W * B)) : projAlong W *ᵥ liftAlong B W y = y := by
  rw [liftAlong, mulVec_mulVec, ← latticePoint_col, latticePoint_intSolve h]

/-! ## The first columns -/

theorem range_col_headOf (h : j ≤ n) : Set.range (headOf B j h).col = B.col '' {i | i.1 < j} :=
  (Set.range_comp B.col (Fin.castLE h)).trans (by rw [Fin.range_castLE])

theorem qsub_headOf (h : j ≤ n) : qsub (headOf B j h) = headSub B j :=
  congrArg (Submodule.span ℚ) (range_col_headOf h)

theorem qlat_headOf_le (h : j ≤ n) : qlat (headOf B j h) ≤ qlat B := qlat_le_iff.2 fun _ => col_mem_qlat B _

theorem HasIndependentColumns.headOf (hB : HasIndependentColumns B) (h : j ≤ n) :
    HasIndependentColumns (headOf B j h) := hB.comp _ (Fin.castLE_injective h)

theorem col_mem_headSub {l : Fin n} (h : l.1 < j) : B.col l ∈ headSub B j := subset_span ⟨l, h, rfl⟩

/-! ## Lists -/

variable {l : List (RatVector d)}

theorem mem_of_closest (h : closest t l = some v) : v ∈ l := List.argmin_mem h
theorem mem_of_shortest (h : shortest l = some v) : v ∈ l := List.argmin_mem h
@[simp] theorem closest_eq_none : closest t l = none ↔ l = [] := List.argmin_eq_none
@[simp] theorem shortest_eq_none : shortest l = none ↔ l = [] := List.argmin_eq_none
theorem isSome_closest : (closest t l).isSome ↔ l ≠ [] := by simp [Option.isSome_iff_ne_none]
theorem isSome_shortest : (shortest l).isSome ↔ l ≠ [] := by simp [Option.isSome_iff_ne_none]

/-! ## From rational to real vectors -/

theorem latP_eq_iff_qlat : latticeOf C = latticeOf B ↔ qlat C = qlat B := by
  simp only [le_antisymm_iff, latP_le_iff_qlat]

private theorem emb : RatLat.Emb 1 (toSpace (ι := Fin d)) toSpace := (RatLat.emb_vecL (M := RatVector d)).rat

theorem pt_mem_rspan : toSpace v ∈ rspan toSpace W ↔ v ∈ W := emb.mem_rspan

theorem rspan_qsub (B : RatMatrix d n) :
    rspan toSpace (qsub B) = span ℝ (latticeOf B : Set (EuclideanSpace ℝ (Fin d))) := by
  rw [qsub, rspan_span, span_latP, ← Set.range_comp]; rfl

theorem rspan_line (v : RatVector d) : rspan toSpace (span ℚ {v}) = linearSpan (ℤ ∙ toSpace v) := by
  rw [rspan_span, Set.image_singleton, linearSpan_span_singleton]

/-! ## Orthogonal projections -/

theorem pt_projOf (W : Submodule ℚ (RatVector d)) (v : RatVector d) :
    toSpace (projOf W *ᵥ v) = (rspan toSpace W).starProjection (toSpace v) := emb.map_projOf W v

theorem pt_projAlong (W : Submodule ℚ (RatVector d)) (v : RatVector d) :
    toSpace (projAlong W *ᵥ v) = (rspan toSpace W)ᗮ.starProjection (toSpace v) := by
  rw [projAlong_mulVec, map_sub toSpace, pt_projOf, starProjection_orthogonal_val]

/-! ## Projected lattices and sections -/

private theorem map_qlat (B : RatMatrix d n) : (qlat B).map toSpace = latticeOf B := map_span_range ..

/-- A basis of the lattice that the columns of any matrix generate. -/
theorem basisMat_qlat (h : k = latticeRank (latticeOf B)) :
    HasIndependentColumns (basisMat k (qlat B)) ∧ latticeOf (basisMat k (qlat B)) = latticeOf B :=
  have h : k = finrank ℤ (qlat B) := h.trans (map_qlat B ▸ emb.rk_map _)
  ⟨isBasis_basisMat (fg_qlat B) h, latP_eq_iff_qlat.2 (qlat_basisMat (fg_qlat B) h)⟩

theorem lat_eq_inf (h : qlat C = qlat B ⊓ W.restrictScalars ℤ) :
    latticeOf C = latticeOf B ⊓ (rspan toSpace W).restrictScalars ℤ := by
  rw [← map_qlat, h, RatLat.map_inf (X := (rspan toSpace W).restrictScalars ℤ) fun _ => pt_mem_rspan.symm, map_qlat]

variable {M : Submodule ℤ (EuclideanSpace ℝ (Fin d))}

theorem pt_projAlong_eq (h : rspan toSpace W = linearSpan M) (v : RatVector d) :
    toSpace (projAlong W *ᵥ v) = Euclid.projAlong M (toSpace v) := by rw [pt_projAlong, h]; rfl

theorem lat_projAlong_mul (h : rspan toSpace W = linearSpan M) (B : RatMatrix d n) :
    latticeOf (projAlong W * B) = Euclid.quotientLattice M (latticeOf B) :=
  (congrArg spannedLattice (funext fun j => pt_projAlong_eq h (B.col j))).trans
  (linearImage_spannedLattice ..).symm

/-- What the nearest plane algorithm leaves lies in the box of the Gram-Schmidt vectors. -/
theorem HasIndependentColumns.abs_inner_sub_babai_le (h : HasIndependentColumns B) (t : RatVector d) (l : Fin n) :
    |⟪toSpace (t - babai B t), gramSchmidt ℝ (fun j => toSpace (B.col j)) l⟫_ℝ| ≤
      1 / 2 * ‖gramSchmidt ℝ (fun j => toSpace (B.col j)) l‖ ^ 2 := by
  have box := h.isGram.abs_inner_sub_plane_le (h.sub_coords_mem_orthogonal t) l
  rwa [latPoint_col_eq, ← map_sub toSpace] at box

/-! ## Closest and shortest members of lists -/

theorem norm_pt_le_iff_dot : ‖toSpace v‖ ≤ ‖toSpace w‖ ↔ v ⬝ᵥ v ≤ w ⬝ᵥ w := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_pt_two_sq, norm_pt_two_sq, Rat.cast_le]

theorem norm_closest_le (h : closest t l = some v) (hw : w ∈ l) :
    ‖toSpace v - toSpace t‖ ≤ ‖toSpace w - toSpace t‖ := by
  rw [← map_sub toSpace, ← map_sub toSpace, norm_pt_le_iff_dot]; exact List.le_of_mem_argmin hw h

theorem norm_shortest_le (h : shortest l = some v) (hw : w ∈ l) : ‖toSpace v‖ ≤ ‖toSpace w‖ :=
  norm_pt_le_iff_dot.2 (List.le_of_mem_argmin hw h)

theorem exists_closest_list (t : RatVector d) (hw : w ∈ l) :
    ∃ v ∈ closest t l, v ∈ l ∧ ‖toSpace v - toSpace t‖ ≤ ‖toSpace w - toSpace t‖ :=
  have ⟨v, h⟩ := Option.isSome_iff_exists.1 (isSome_closest.2 (List.ne_nil_of_mem hw))
  ⟨v, h, mem_of_closest h, norm_closest_le h hw⟩

theorem exists_shortest_list (hw : w ∈ l) : ∃ v ∈ shortest l, v ∈ l ∧ ‖toSpace v‖ ≤ ‖toSpace w‖ :=
  have ⟨v, h⟩ := Option.isSome_iff_exists.1 (isSome_shortest.2 (List.ne_nil_of_mem hw))
  ⟨v, h, mem_of_shortest h, norm_shortest_le h hw⟩

end QL.Common
