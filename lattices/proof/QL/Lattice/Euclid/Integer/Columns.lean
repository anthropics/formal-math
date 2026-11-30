/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Lattice.Euclid.Integer.Points
public import QLStatement.Base.Lattice.Notions
import QL.LinAlg.Integer.Columns
import QL.Analysis.Matrix.OpNorm
import QL.Lattice.Euclid.Minkowski
import QL.LinAlg.Euclid.Norm

/-! # The lattice `A ℤ^n` of the columns of a real matrix -/

public section

namespace QL.Euclid

open Module Submodule Matrix
open scoped Pointwise

variable {m k ι : Type} [Fintype m] {A : Matrix m k ℝ}

/-- `latM A` is the group of the columns, in the Euclidean space. -/
theorem latM_eq_linearImage (A : Matrix m k ℝ) :
    latM A = linearImage (WithLp.linearEquiv 2 ℝ (m → ℝ)).symm.toLinearMap (spannedLattice A.col) := by
  rw [linearImage_spannedLattice]
  rfl

private theorem latM_le_latM {A' : Matrix m ι ℝ} : latM A' ≤ latM A ↔ spannedLattice A'.col ≤ spannedLattice A.col := by
  rw [latM_eq_linearImage, latM_eq_linearImage]
  exact map_le_map_iff_of_injective (WithLp.toLp_injective 2) ..

theorem col_mem_latM (A : Matrix m k ℝ) (j) : WithLp.toLp 2 (A.col j) ∈ latM A := mem_spannedLattice_self _ j

theorem latM_le {L} : latM A ≤ L ↔ ∀ j, WithLp.toLp 2 (A.col j) ∈ L := span_le.trans Set.range_subset_iff

theorem latM_smul (c : ℝ) (A : Matrix m k ℝ) : latM (c • A) = c • latM A := by
  rw [smul_eq_linearImage, latM, latM, linearImage_spannedLattice]
  rfl

variable [Fintype k]

/-- Membership, read in coordinates. -/
theorem mem_latM_iff_mulVec {y} : y ∈ latM A ↔ ∃ z : k → ℤ, y.ofLp = A *ᵥ fun i => (z i : ℝ) := by
  rw [latM_eq_linearImage]
  exact (mem_map_equiv (e := (WithLp.linearEquiv 2 ℝ _).symm.restrictScalars ℤ) _).trans
    (mem_spannedLattice_col.trans (exists_congr fun _ => eq_comm))

theorem mem_latM [DecidableEq k] {y} : y ∈ latM A ↔ ∃ z : k → ℤ, y = lin A (WithLp.toLp 2 fun i => (z i : ℝ)) :=
  mem_latM_iff_mulVec.trans (exists_congr fun _ => (WithLp.toLp_injective 2).eq_iff.symm)

theorem latM_le_iff {A' : Matrix m ι ℝ} : latM A' ≤ latM A ↔ ∃ N : Matrix k ι ℤ, A' = A * realM N :=
  latM_le_latM.trans spannedLattice_col_le_iff

theorem latM_mul_realM_le (A : Matrix m k ℝ) (N : Matrix k ι ℤ) : latM (A * realM N) ≤ latM A := latM_le_iff.2 ⟨N, rfl⟩

variable [DecidableEq k] [Fintype ι] [DecidableEq ι] {B : Matrix ι ι ℝ}

omit [Fintype k] [DecidableEq k] in
theorem latM_mul (A : Matrix m ι ℝ) (C : Matrix ι k ℝ) : latM (A * C) = linearImage (lin A) (latM C) := by
  rw [latM, latM, linearImage_spannedLattice]
  rfl

theorem latM_one : latM (1 : Matrix ι ι ℝ) = integerLattice ι := by
  ext y
  simpa only [mem_latM, lin_one] using! mem_integerLattice.symm

theorem latM_eq_linearImage_integerLattice (A : Matrix m ι ℝ) : latM A = linearImage (lin A) (integerLattice ι) := by
  rw [← latM_one, ← latM_mul, Matrix.mul_one]

/-- A unimodular change of the generators keeps the lattice. -/
theorem latM_mul_unit (A : Matrix m k ℝ) {R : Matrix k k ℤ} (hR : IsUnit R.det) : latM (A * realM R) = latM A := by
  rw [latM_eq_linearImage, latM_eq_linearImage, spannedLattice_col_mul_unit A hR]

theorem indep_col_iff : LinearIndependent ℝ (fun j => (WithLp.toLp 2 (B.col j) : EuclideanSpace ℝ ι)) ↔ B.det ≠ 0 := by
  rw [← isUnit_iff_ne_zero, ← isUnit_iff_isUnit_det, ← linearIndependent_cols_iff_isUnit]
  exact (WithLp.linearEquiv 2 ℝ (ι → ℝ)).symm.toLinearMap.linearIndependent_iff (v := B.col) (LinearEquiv.ker _)

theorem isBasis_col (h : B.det ≠ 0) : IsBasis (fun j => (WithLp.toLp 2 (B.col j) : EuclideanSpace ℝ ι)) (latM B) :=
  isBasis_spannedLattice (indep_col_iff.2 h)

theorem isFullRankLattice_latM (h : B.det ≠ 0) : IsFullRankLattice (latM B) :=
  (isBasis_col h).isLat.isFullRankLattice ((isBasis_col h).latticeRank_eq_card.trans finrank_euclideanSpace.symm)

theorem IsFullRankLattice.linearImage_lin {L : Submodule ℤ (EuclideanSpace ℝ ι)} (h : IsFullRankLattice L)
    (hB : B.det ≠ 0) :
    IsFullRankLattice (linearImage (lin B) L) ∧ covolume (linearImage (lin B) L) = |B.det| * covolume L := by
  have det : (lin B).det = B.det := by rw [lin, toEuclideanLin_eq_toLin_orthonormal, LinearMap.det_toLin]
  let e := (lin B).equivOfDetNeZero (det ▸ hB)
  exact ⟨h.linearImage e.bijective, det ▸ h.isLattice.covol_linearImage_equiv h.top e⟩

theorem covol_latM (h : B.det ≠ 0) : covolume (latM B) = |B.det| := by
  rw [latM_eq_linearImage_integerLattice, (isFullRankLattice_integerLattice.linearImage_lin h).2, covol_integerLattice,
    mul_one]

/-- Two bases of a lattice differ by a unimodular matrix. -/
theorem latM_eq_iff {A : Matrix ι ι ℝ} (hB : B.det ≠ 0) (hA : A.det ≠ 0) :
    latM A = latM B ↔ ∃ R : Matrix ι ι ℤ, IsUnit R.det ∧ A = B * realM R := by
  refine ⟨fun same => ?_, fun ⟨R, unit, e⟩ => e ▸ latM_mul_unit B unit⟩
  obtain ⟨R, hR⟩ := latM_le_iff.1 same.le
  have volumes : |B.det| * |(R.det : ℝ)| = |B.det| * 1 := by
    rw [← abs_mul, ← eq_intCast (Int.castRingHom ℝ), ← det_map_ringHom, ← det_mul, ← hR, mul_one, ← covol_latM hA,
      same, covol_latM hB]
  have unit : |(R.det : ℝ)| = 1 := mul_left_cancel₀ (abs_ne_zero.2 hB) volumes
  exact ⟨R, Int.isUnit_iff_abs_eq.2 (mod_cast unit), hR⟩

theorem dual_latM (h : B.det ≠ 0) : dual (latM B) = latM B⁻¹ᵀ := by
  have onto {C : Matrix ι ι ℝ} (hC : C.det ≠ 0) : (linearSpan (integerLattice ι)).map (lin C) = ⊤ := by
    rw [← linearSpan_linearImage, ← latM_eq_linearImage_integerLattice, (isFullRankLattice_latM hC).top]
  rw [latM_eq_linearImage_integerLattice B, dual_linearImage_of_inner (Ψ := lin B⁻¹ᵀ)
    ((onto h).trans (onto (by simp [h])).symm), dual_integerLattice, latM_eq_linearImage_integerLattice]
  exact fun x _ y _ => by rw [inner_lin, transpose_transpose, lin_inv_lin _ h.isUnit]

theorem IsFullRankLattice.exists_latM {L : Submodule ℤ (EuclideanSpace ℝ ι)} (h : IsFullRankLattice L) :
    ∃ B : Matrix ι ι ℝ, B.det ≠ 0 ∧ latM B = L := by
  obtain ⟨b, hb⟩ := exists_isBasis h.isLattice
  have basis := hb.comp_equiv (Fintype.equivFinOfCardEq h.rk_eq_card.symm)
  exact ⟨of fun i j => _, indep_col_iff.1 basis.indep, basis.spannedLattice_eq⟩

open MatrixOrder in
/-- Minkowski's first theorem for forms: for positive definite `G` in `n ≥ 1` variables some integer `z ≠ 0` has
`(G(z)/n)^n ≤ det G`. -/
theorem exists_int_quad_le {n : ℕ} (hn : 1 ≤ n) {G : Matrix (Fin n) (Fin n) ℝ} (hG : G.PosDef) :
    ∃ z : Fin n → ℤ, z ≠ 0 ∧ ((fun i => (z i : ℝ)) ⬝ᵥ G *ᵥ (fun i => (z i : ℝ)) / n) ^ n ≤ G.det := by
  obtain ⟨B, rfl⟩ : ∃ B : Matrix (Fin n) (Fin n) ℝ, G = Bᵀ * B :=
    CStarAlgebra.nonneg_iff_eq_star_mul_self.1 hG.posSemidef.nonneg
  have det : (Bᵀ * B).det = |B.det| ^ 2 := by rw [det_mul, det_transpose, sq_abs, sq]
  have ne : B.det ≠ 0 := fun zero => hG.det_pos.ne' (by simp [zero])
  have full := isFullRankLattice_latM ne
  obtain ⟨x, hx, x_ne, shortest⟩ := exists_shortest full.isLattice (full.ne_bot_fin hn)
  obtain ⟨z, hz⟩ := mem_latM_iff_mulVec.1 hx
  have short := pow_le_pow_left₀ (norm_nonneg x) (shortest.trans_le (lam_one_le_sqrt_mul_nd full.isLattice)) 2
  rw [mul_pow, Real.sq_sqrt (by positivity), full.rk_eq_fin, ← div_le_iff₀' (by positivity)] at short
  refine ⟨z, fun zero => x_ne (WithLp.ofLp_injective 2 (by simp [hz, zero, ← Pi.zero_def])), ?_⟩
  rw [det, ← covol_latM ne, ← full.nd_pow_fin, pow_right_comm, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose,
    ← hz, ← EuclideanSpace.inner_eq_dot, real_inner_self_eq_norm_sq]
  exact pow_le_pow_left₀ (by positivity) short n

end QL.Euclid
