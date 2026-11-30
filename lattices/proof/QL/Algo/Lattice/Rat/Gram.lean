/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDetails.P01.Coordinates
import QL.Lattice.Euclid.Dual.Basic
import QL.LinAlg.Hermite.Algorithm
public import QL.Algo.Lattice.Rat.Basic
import QL.LinAlg.Span.Basic

/-! # Lattices that are given by the Gram matrix of a basis

Points are given by their coordinates, sublattices are subgroups of `ℤ^r`. -/

public section

namespace QL

open Matrix Module Euclid

variable {r : ℕ} {F : Type} [NormedAddCommGroup F]

variable {b : Fin r → F} {G : Matrix (Fin r) (Fin r) ℚ} {W W' : Submodule ℤ (Fin r → ℤ)}

theorem latOf_top : latOf b ⊤ = Submodule.span ℤ (Set.range b) := by
  rw [latOf, Submodule.map_top, Fintype.range_linearCombination]

theorem latOf_mono (h : W ≤ W') : latOf b W ≤ latOf b W' := Submodule.map_mono h

theorem latOf_rowSpan {ι : Type} (B : Matrix ι (Fin r) ℤ) :
    latOf b (rowSpan B) = Submodule.span ℤ (Set.range fun i => latticePoint b (B i)) := by
  rw [latOf, rowSpan, Submodule.map_span, ← Set.range_comp]
  rfl

theorem rowSpan_basisOf (W : Submodule ℤ (Fin r → ℤ)) : rowSpan (hnfOf W) = W := (hnfBasis_spec rfl).2

theorem latPoint_vecMul {g : ℕ} (B : Matrix (Fin g) (Fin r) ℤ) (y : Fin g → ℤ) :
    latticePoint (fun i => latticePoint b (B i)) y = latticePoint b (y ᵥ* B) := by
  rw [vecMul_eq_sum, map_sum]
  simp only [map_smul]
  rfl

/-- A sublattice of the lattice spanned by the rows of `B`, in the old coordinates. -/
theorem latOf_map_vecMul {g : ℕ} (B : Matrix (Fin g) (Fin r) ℤ) (V : Submodule ℤ (Fin g → ℤ)) :
    latOf b (V.map B.vecMulLinear) = latOf (fun i => latticePoint b (B i)) V := by
  rw [latOf, latOf, ← Submodule.map_comp]
  exact congrArg (V.map ·) (LinearMap.ext fun y => (latPoint_vecMul B y).symm)

theorem latOf_basisOf_top : latOf (fun i => latticePoint b (hnfOf W i)) ⊤ = latOf b W := by
  rw [latOf_top, ← latOf_rowSpan, rowSpan_basisOf]

variable [InnerProductSpace ℝ F]

theorem pt_intCast (x : Fin r → ℤ) : rationalPoint b (ratV x) = latticePoint b x := by
  simp [pt_apply, latticePoint_apply, Int.cast_smul_eq_zsmul]

theorem pt_smul (c : ℚ) (x : Fin r → ℚ) : rationalPoint b (c • x) = (c : ℝ) • rationalPoint b x := by
  simp [pt_apply, Finset.smul_sum, mul_smul]

theorem pt_mem_sp (x : Fin r → ℚ) : rationalPoint b x ∈ linearSpan (latOf b ⊤) := by
  rw [latOf_top, linearSpan, Submodule.span_span_of_tower]
  exact (Submodule.mem_span_range_iff_exists_fun ℝ).2 ⟨_, rfl⟩

theorem pt_vecMul {g : ℕ} (B : Matrix (Fin g) (Fin r) ℤ) (y : Fin g → ℚ) :
    rationalPoint (fun i => latticePoint b (B i)) y = rationalPoint b (y ᵥ* ratM B) := by
  rw [vecMul_eq_sum, map_sum, pt_apply]
  exact Finset.sum_congr rfl fun i _ => by rw [pt_smul, ← pt_intCast]; rfl

/-- Two bases with the same Gram matrix give isometric lattices. -/
theorem exists_isometry {F' : Type} [NormedAddCommGroup F'] [InnerProductSpace ℝ F'] {b' : Fin r → F'}
    (h : LinearIndependent ℝ b) (e : gram ℝ b = gram ℝ b') : ∃ f : F →ₗ[ℝ] F',
    (∀ W, linearImage f (latOf b W) = latOf b' W) ∧ ∀ x ∈ linearSpan (latOf b ⊤), ‖f x‖ = ‖x‖ := by
  obtain ⟨f, rfl⟩ := h.exists_comp_eq b'
  refine ⟨f, fun W => ?_, fun x hx => ?_⟩
  · rw [linearImage, latOf, ← Submodule.map_comp]
    exact congrArg (W.map ·) (LinearMap.ext fun x => by simp [latticePoint_apply])
  · rw [latOf_top, linearSpan, Submodule.span_span_of_tower, Submodule.mem_span_range_iff_exists_fun] at hx
    obtain ⟨c, rfl⟩ := hx
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← quad_gram, e, quad_gram]
    simp

namespace IsGram

variable (h : IsGram G b)
include h

/-- Coordinates in the basis `b` embed `(ℚ^r, G)`. -/
theorem emb : RatLat.Emb G (rationalPoint b).toIntLinearMap (latticePoint b) :=
    ⟨h.posDef, h.inner_pt, fun x => (pt_intCast x).symm⟩

theorem norm_pt_sq (x : Fin r → ℚ) : ‖rationalPoint b x‖ ^ 2 = (quad G x : ℚ) := h.emb.norm_sq x

theorem pt_injective : Function.Injective (rationalPoint b) := h.emb.rat.injective

theorem latticePoint_injective : Function.Injective (latticePoint b) := h.emb.injective

theorem mem_latOf {x : Fin r → ℤ} : latticePoint b x ∈ latOf b W ↔ x ∈ W := h.emb.mem_map

theorem latOf_injective : Function.Injective (latOf b) := Submodule.map_injective_of_injective h.latticePoint_injective

theorem latOf_eq_bot_iff : latOf b W = ⊥ ↔ W = ⊥ := by
  rw [← h.latOf_injective.eq_iff, latOf, latOf, Submodule.map_bot]

theorem rk_latOf (W : Submodule ℤ (Fin r → ℤ)) : latticeRank (latOf b W) = finrank ℤ W := h.emb.rk_map W

/-- The rows of `B`, if independent, have the Gram matrix `rowsGram G B`. -/
theorem rows {g : ℕ} {B : Matrix (Fin g) (Fin r) ℤ} (hB : LinearIndependent ℤ B.row) :
    IsGram (rowsGram G B) fun i => latticePoint b (B i) := by
  simp only [h.emb.eq]
  exact ⟨h.emb.gram_rows (B.map (↑)),
    (h.emb.linearIndependent_iff (V := B.map (↑))).2 (RatLat.linearIndependent_toQ.2 hB :)⟩

theorem basisOf (W : Submodule ℤ (Fin r → ℤ)) : IsGram (gramOf G W) fun i => latticePoint b (hnfOf W i) :=
  h.rows (hnfBasis_spec rfl).1.linearIndependent

/-- The dual basis has the Gram matrix `G⁻¹`. -/
theorem dual : IsGram G⁻¹ (dualFamily b) :=
  ⟨(gram_dualFamily h.linearIndependent).trans (h.gram_eq ▸ inv_map_ringHom (Rat.castHom ℝ) G),
    LinearMap.BilinForm.linearIndependent_dualFamily (isAnisotropic_innerₗ.isUnit_gramOn h.linearIndependent)⟩

theorem latOf_dual : latOf (dualFamily b) ⊤ = Euclid.dual (latOf b ⊤) := by
  rw [latOf_top, latOf_top, ← spannedLattice, ← spannedLattice, ←
    (isBasis_spannedLattice h.linearIndependent).dual.spannedLattice_eq]

variable [FiniteDimensional ℝ F]

theorem isLat (W : Submodule ℤ (Fin r → ℤ)) : IsDiscreteLattice (latOf b W) := h.emb.isLat (Submodule.FG.of_finite)

theorem covol_top_sq : covolume (latOf b ⊤) ^ 2 = (G.det : ℚ) := latOf_top (b := b) ▸ h.covol_sq_span

/-- The square of the covolume of a sublattice is the determinant of its Gram matrix. -/
theorem covol_sq (W : Submodule ℤ (Fin r → ℤ)) : covolume (latOf b W) ^ 2 = ((gramOf G W).det : ℚ) :=
  h.emb.covol_sq (Submodule.FG.of_finite)

/-- The orthogonal projection onto the span of `W`, in coordinates. -/
theorem starProjection_pt (W : Submodule ℤ (Fin r → ℤ)) (x : Fin r → ℚ) :
    (linearSpan (latOf b W)).starProjection (rationalPoint b x) = rationalPoint b
    (RatLat.onto G (RatLat.rows W) *ᵥ x) := by
  simp only [latOf, h.emb.sp_map (Submodule.FG.of_finite)]
  exact (h.emb.map_onto (RatLat.linearIndependent_rows (Submodule.FG.of_finite)) x).symm

end IsGram

end QL
