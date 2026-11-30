/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.Num.Real.Root
import QL.Algo.Lattice.LLL
import QL.Lattice.Reduce.Gram.FullRank
import QL.Lattice.Reduce.Gram.Size
public import QL.Algo.Lattice.Rat.Gram
public import QL.Lattice.Reduce.Basis
public import QL.LinAlg.Euclid.Numbers
import QL.Lattice.Reduce.Reduced
import QL.LinAlg.Span.Triangular

/-! # The routines on Gram matrices, seen on the vectors

For independent vectors `b` with the rational Gram matrix `G`: what the LLL algorithm, size reduction, the basis from a
full-rank set and the nearest plane algorithm do to `b`. -/

public section

namespace QL

open Matrix Submodule Euclid InnerProductSpace

variable {k : ℕ} {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {b : Fin k → F}
  {G : Matrix (Fin k) (Fin k) ℚ} {U : Matrix (Fin k) (Fin k) ℤ}

theorem pt_mem_span_range (x : Fin k → ℚ) : rationalPoint b x ∈ span ℝ (Set.range b) :=
  (mem_span_range_iff_exists_fun ℝ).2 ⟨_, rfl⟩

namespace IsGram

variable (h : IsGram G b)
include h

theorem isBasis : IsBasis b (spannedLattice b) := isBasis_spannedLattice h.linearIndependent

theorem maxGramSchmidtNorm_le_iff {r : ℝ} (hr : 0 ≤ r) : maxGramSchmidtNorm b ≤ r ↔ ∀ i, (gsSq G i : ℚ) ≤ r ^ 2 := by
  simp only [Euclid.maxGramSchmidtNorm_le_iff hr, h.gsSq_eq, pow_le_pow_iff_left₀ (norm_nonneg _) hr two_ne_zero]

/-- The largest `‖b̃ᵢ‖²` as a rational number. -/
theorem fold_max_gsSq : ((Finset.univ.fold max 0 (gsSq G) : ℚ) : ℝ) = maxGramSchmidtNorm b ^ 2 := by
  have nonneg : (0 : ℝ) ≤ (Finset.univ.fold max 0 (gsSq G) : ℚ) := mod_cast (Finset.le_fold_max _).2 (.inl le_rfl)
  rw [← Real.sq_sqrt nonneg]
  refine congrArg (· ^ 2) (le_antisymm ?_ ((h.maxGramSchmidtNorm_le_iff (Real.sqrt_nonneg _)).2 fun i => ?_))
  · rw [Real.sqrt_le_left (maxGramSchmidtNorm_nonneg b), ← Finset.fold_hom (op' := max) (m := Rat.cast) Rat.cast_max,
      Finset.fold_max_le]
    simpa [sq_nonneg] using (h.maxGramSchmidtNorm_le_iff (maxGramSchmidtNorm_nonneg b)).1 le_rfl
  · rw [Real.sq_sqrt nonneg, Rat.cast_le]
    exact (Finset.le_fold_max _).2 (.inr ⟨i, Finset.mem_univ i, le_rfl⟩)

theorem sizeReduced_iff : SizeReduced b ↔ IsSizeReduced G := by
  rw [sizeReduced_iff_gram h.linearIndependent, h.gram_eq]
  refine forall₂_congr fun i j => ?_
  rw [← Rat.coe_castHom, gsMu_map, ← Rat.cast_le (K := ℝ)]
  simp

theorem isRed (red : IsLLL G) : IsSiegelReduced b :=
  Euclid.IsSiegelReduced.of_gram h.linearIndependent (h.gram_eq ▸ isLLL_map_ratCast.2 red)

/-! ## New bases -/

protected theorem comb (hU : U.det ≠ 0) : IsGram (rowsGram G U) (comb U b) :=
  h.rows (linearIndependent_rows_of_det_ne_zero hU)

theorem isGram_lll : IsGram (rowsGram G (lllRat G)) (comb (lllRat G) b) := h.comb (lllRat_spec h.posDef).1.ne_zero

/-- The LLL algorithm. -/
theorem lll :
    IsBasis (comb (lllRat G) b) (spannedLattice b) ∧ IsSiegelReduced (comb (lllRat G) b) ∧
      maxGramSchmidtNorm (comb (lllRat G) b) ≤ maxGramSchmidtNorm b := by
  obtain ⟨unit, red⟩ := lllRat_spec h.posDef
  refine ⟨h.isBasis.comb unit, h.isGram_lll.isRed red,
    (h.isGram_lll.maxGramSchmidtNorm_le_iff (maxGramSchmidtNorm_nonneg b)).2 fun i => ?_⟩
  rw [← h.fold_max_gsSq, Rat.cast_le]
  exact gsSq_lllRat_le h.posDef (fun j => (Finset.le_fold_max _).2 (.inr ⟨j, Finset.mem_univ j, le_rfl⟩)) i

/-- Size reduction. -/
protected theorem sizeRed : IsBasis (comb (sizeRed G) b) (spannedLattice b) ∧ SizeReduced (comb (sizeRed G) b) ∧
    ∀ i, ‖gramSchmidt ℝ (comb (sizeRed G) b) i‖ = ‖gramSchmidt ℝ b i‖ := by
  have unit : IsUnit (sizeRed G).det := det_sizeRed G ▸ isUnit_one
  have new := h.comb unit.ne_zero
  refine ⟨h.isBasis.comb unit, new.sizeReduced_iff.2 (isSizeReduced_sizeRed (gsSq_ne_zero h.posDef)), fun i => ?_⟩
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← new.gsSq_eq, ← h.gsSq_eq]
  exact congrArg _ (gsSq_sizeRed (gsSq_ne_zero h.posDef) i)

/-- The basis from the full-rank set with the coordinates `U`; its first members span what the first members of the set
span. -/
protected theorem basisOfFullRank (hU : U.det ≠ 0) :
    IsBasis (comb (basisOfFullRank G U) b) (spannedLattice b) ∧ SizeReduced (comb (basisOfFullRank G U) b) ∧
      (∀ i, ‖gramSchmidt ℝ (comb (basisOfFullRank G U) b) i‖ ≤ ‖gramSchmidt ℝ (comb U b) i‖) ∧
      ∀ i, span ℝ (comb (basisOfFullRank G U) b '' {j | j.1 < i}) = span ℝ (comb U b '' {j | j.1 < i}) := by
  have unit := isUnit_det_basisOfFullRank G hU
  have new := h.comb unit.ne_zero
  have given := h.comb hU
  refine ⟨h.isBasis.comb unit, new.sizeReduced_iff.2 (isSizeReduced_basisOfFullRank h.posDef hU), fun i => ?_,
    fun i => ?_⟩
  · rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ← new.gsSq_eq, ← given.gsSq_eq, Rat.cast_le]
    exact gsSq_basisOfFullRank_le h.posDef hU i
  · have indep : LinearIndependent ℤ Uᵀ.row := linearIndependent_cols_of_det_ne_zero hU
    have triangular := isHNF_iff_id.1 (isHNF_hnf indep)
    have keeps {T : Matrix (Fin k) (Fin k) ℤ} (lower : T.IsLowerTriangular) (diag : ∀ j, T j j ≠ 0) (c : Fin k → F) :
        span ℝ (comb T c '' {j | j.1 < i}) = span ℝ (c '' {j | j.1 < i}) := by
      rw [← map_intCast_comb (R := ℝ)]
      exact IsLowerTriangular.span_comb (fun a l lt => by simp [lower lt]) (by simpa using diag) c
        fun _ _ le lt => (Fin.le_def.1 le).trans_lt lt
    have lower : comb U b = comb (hnf Uᵀ)ᵀ (comb (flagBasis U) b) := by
      rw [← Matrix.mul_comb, flagBasis, ← transpose_mul, hnfTransform_mul indep, transpose_transpose]
    have reduced : comb (basisOfFullRank G U) b = comb (sizeRed _) (comb (flagBasis U) b) := Matrix.mul_comb ..
    rw [reduced, keeps (isLowerUnitriangular_sizeRed _).lower (by simp [sizeRed_diag]), lower,
      keeps (T := (hnf Uᵀ)ᵀ) (fun a l lt => triangular.zero l a lt) fun j => (triangular.pos j).ne']

/-! ## The nearest plane algorithm; `c` holds the coordinates of the projection of `t` to the span -/

variable {t : F} {c : Fin k → ℚ}

/-- The coordinates of the projection, from the inner products `r` with the basis. -/
theorem sub_pt_mem_orthogonal {r : Fin k → ℚ} (hr : ∀ j, ⟪b j, t⟫_ℝ = r j) :
    t - rationalPoint b (G⁻¹ *ᵥ r) ∈ (span ℝ (Set.range b))ᗮ := by
  refine mem_orthogonal_span.2 ?_
  rintro _ ⟨j, rfl⟩
  have unit : b j = rationalPoint b (Pi.single j 1) := by simp [pt_apply, Pi.single_apply, apply_ite, ite_smul]
  rw [inner_sub_right, hr, unit, h.inner_pt, Matrix.bilin_apply, mulVec_mulVec, mul_nonsing_inv _ h.posDef.isUnit_det]
  simp

variable (hc : t - rationalPoint b c ∈ (span ℝ (Set.range b))ᗮ)
include hc

/-- The distance from a point of the span splits into the part in the span and the distance of `t` from the span. -/
theorem norm_sub_pt_sq (x : Fin k → ℚ) : ‖t - rationalPoint b x‖ ^ 2 =
    (quad G (c - x) : ℚ) + ‖t - rationalPoint b c‖ ^ 2 := by
  have orth : ⟪rationalPoint b (c - x), t - rationalPoint b c⟫_ℝ = 0 := inner_right_of_mem_orthogonal
    (pt_mem_span_range _) hc
  rw [← h.norm_pt_sq, show t - rationalPoint b x = rationalPoint b (c - x) + (t - rationalPoint b c) by
    rw [map_sub]; abel, norm_add_sq_real, orth]
  ring

theorem norm_sub_latPoint_sq (z : Fin k → ℤ) :
    ‖t - latticePoint b z‖ ^ 2 = (quad G fun j => c j - z j : ℚ) + ‖t - rationalPoint b c‖ ^ 2 :=
  pt_intCast (b := b) z ▸ h.norm_sub_pt_sq hc _

/-- The error lies in the box of the Gram-Schmidt vectors. -/
theorem abs_inner_sub_plane_le (j) :
    |⟪t - latticePoint b (nearestPlane G c), gramSchmidt ℝ b j⟫_ℝ| ≤ 1 / 2 * ‖gramSchmidt ℝ b j‖ ^ 2 := by
  set d : Fin k → ℚ := fun l => c l - nearestPlane G c l with hd
  have split : t - latticePoint b (nearestPlane G c) = t - rationalPoint b c + ∑ l, (d l : ℝ) • b l := by
    simp [← pt_intCast, pt_apply, hd, sub_smul]
  have center_eq : gsCenter (gram ℝ b) (fun l => (d l : ℝ)) j = (gsCenter G d j : ℚ) :=
    h.gram_eq ▸ gsCenter_map (Rat.castHom ℝ) G d j
  obtain ⟨lower, upper⟩ := nearestPlane_mem G c j
  rw [split, inner_add_left, inner_left_of_mem_orthogonal (gramSchmidtVector_mem_span b j) hc, zero_add,
    sum_inner_gramSchmidtVector h.linearIndependent, abs_mul, abs_sq, mul_comm, center_eq]
  gcongr
  simpa [hd] using (Rat.cast_le (K := ℝ)).2 (abs_le.2 ⟨lower.le, upper⟩)

/-- Decoding within `min ‖b̃ᵢ‖ / 2`. -/
theorem nearestPlane_eq {z : Fin k → ℤ} (lt : ∀ i, 4 * ‖t - latticePoint b z‖ ^ 2 < ‖gramSchmidt ℝ b i‖ ^ 2) :
    nearestPlane G c = z := by
  refine nearestPlane_eq_of_lt h.posDef fun i => ?_
  have := lt i
  rw [h.norm_sub_latPoint_sq hc, ← h.gsSq_eq] at this
  exact_mod_cast (by nlinarith [sq_nonneg ‖t - rationalPoint b c‖] : 4 * ((quad G fun j => c j - z j : ℚ) : ℝ) <
    (gsSq G i : ℚ))

/-- Decoding within `2^(-(k+1)/2) λ₁`, for a reduced basis. -/
theorem nearestPlane_eq_of_isRed [FiniteDimensional ℝ F] (red : IsSiegelReduced b) {z : Fin k → ℤ}
    (lt : 2 ^ (k + 1) * ‖t - latticePoint b z‖ ^ 2 < successiveMinimum (spannedLattice b) 1 ^ 2) :
    nearestPlane G c = z := by
  refine h.nearestPlane_eq hc fun i => ?_
  have far := lt.trans_le (red.lam_sq_le_gramSchmidtVector h.isBasis (i := i) (by omega))
  have pow : (2 : ℝ) ^ (i : ℕ) * 4 ≤ 2 ^ (k + 1) := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_add]; exact pow_le_pow_right₀ one_le_two (by omega)
  refine lt_of_mul_lt_mul_left (a := 2 ^ (i : ℕ)) (lt_of_le_of_lt ?_ far) (by positivity)
  rw [← mul_assoc]; gcongr

/-- [Bab86, Theorem 3.1] -/
theorem norm_sub_plane_sq_le_of_isLLL (red : IsLLL G) {x : F} (hx : x ∈ spannedLattice b) :
    ‖t - latticePoint b (nearestPlane G c)‖ ^ 2 ≤ 2 ^ k * ‖t - x‖ ^ 2 := by
  obtain ⟨z, rfl⟩ := mem_span_iff_latticePoint.1 hx
  rw [h.norm_sub_latPoint_sq hc, h.norm_sub_latPoint_sq hc, mul_add]
  refine add_le_add ?_ (le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ one_le_two))
  exact_mod_cast red.nearestPlane_le h.posDef c z

end IsGram

/-! ## Rows of a rational matrix, with a form -/

namespace RatLat.Emb

variable {ι M : Type} [Fintype ι] [AddCommGroup M] [QVecs M ι] {G : Matrix ι ι ℚ} {V : Matrix (Fin k) ι ℚ}
  {e : (ι → ℚ) →ₗ[ℤ] F} {f : M →ₗ[ℤ] F}

variable (h : Emb G e f) (hV : LinearIndependent ℚ V.row)
include h hV

theorem sub_coordsQ_mem_orthogonal (t : ι → ℚ) :
    e t - rationalPoint (fun i => e (V i)) (coordsQ G V t) ∈ (span ℝ (Set.range fun i => e (V i)))ᗮ := by
  rw [coordsQ, dualRows, Matrix.mul_assoc, ← mulVec_mulVec]
  exact (h.isGram hV).sub_pt_mem_orthogonal fun j => by rw [h.inner, ← mulVec_mulVec]; rfl

end RatLat.Emb

/-- A lattice in a rational space with an inner product lies in a Euclidean space. -/
theorem IsInner.exists_emb {V : Type} [AddCommGroup V] [Module ℚ V] {B : V →ₗ[ℚ] V →ₗ[ℚ] ℚ} (hB : IsInner B)
    (L : Submodule ℤ V) [L.IsLattice ℚ] : ∃ (k : ℕ) (φ : V →+ EuclideanSpace ℝ (Fin k)),
      (∀ x y, ⟪φ x, φ y⟫_ℝ = B x y) ∧ ∀ r, {y ∈ L | ‖φ y‖ ≤ r}.Finite := by
  obtain ⟨k, ⟨b⟩⟩ : ∃ k, Nonempty (Module.Basis (Fin k) ℤ L) := ⟨_, ⟨Module.finBasis ℤ L⟩⟩
  let c := b.extendOfIsLattice ℚ
  obtain ⟨v, gram⟩ : ∃ v : Fin k → EuclideanSpace ℝ (Fin k), IsGram (gramOn B c) v :=
    ⟨_, isGram_vecsOf (hB.posDef c.linearIndependent)⟩
  have coords (y : L) : c.equivFun y = fun i => (b.repr y i : ℚ) := by
    rw [← LinearEquiv.eq_symm_apply, ← b.sum_repr y]
    simp [c, Int.cast_smul_eq_zsmul, -Module.Basis.sum_repr]
  refine ⟨k, (rationalPoint v).comp c.equivFun.toAddEquiv, fun x y => ?_, fun r => ?_⟩
  · simp [gram.inner_pt, sesq_gramOn]
  · refine (((gram.isLat ⊤).finite_norm_le r).preimage (gram.pt_injective.comp c.equivFun.injective).injOn).subset ?_
    exact fun y hy =>
      ⟨⟨b.repr ⟨y, hy.1⟩, trivial, (pt_intCast _).symm.trans (congrArg _ (coords ⟨y, hy.1⟩).symm)⟩, hy.2⟩

end QL
