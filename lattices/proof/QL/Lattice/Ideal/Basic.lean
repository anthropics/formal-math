/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.Lattice.Filtration.Profile
import QL.Num.Logs.Basic
public import QL.NumberField.Ideal.Dual
import QL.NumberField.Real.Span
public import QL.NumberField.Ideal.Minima
public import PaperDefs.Common.Lattices

/-! # Fractional ideals as lattices in `K_ℝ`, their determinants and minima -/

public section

namespace QL.NumberFields

open NumberField Module FractionalIdeal Euclid
open scoped nonZeroDivisors

variable {K : Type} [Field K] [NumberField K] {I : FractionalIdealOf K} {n : ℕ}

local notation "d" => finrank ℚ K

omit [NumberField K] in
theorem mem_lat {x : RealAlgebra K} : x ∈ lat I ↔ ∃ a ∈ I, ι₀ a = x := Submodule.mem_map

theorem emb_mem_lat {a : K} : ι₀ a ∈ lat I ↔ a ∈ I :=
  ⟨fun h => have ⟨_, hb, e⟩ := mem_lat.1 h; emb_injective e ▸ hb, fun h => mem_lat.2 ⟨a, h, rfl⟩⟩

theorem IsIdealBasis.spannedLattice_eq {b : Fin n → K} (h : IsIdealBasis I b) :
    lat I = Submodule.span ℤ (Set.range fun i => (ι₀ (b i) : RealAlgebra K)) := by
  rw [lat, ← h.span_eq, Submodule.map_span, ← Set.range_comp]
  rfl

/-- The ideal and its image. -/
@[expose] noncomputable def latEquiv (I : FractionalIdealOf K) : (I : Submodule (𝓞 K) K) ≃ lat I :=
  .ofBijective (fun a => ⟨ι₀ a.1, mem_lat.2 ⟨a, a.2, rfl⟩⟩)
    ⟨fun _ _ h => Subtype.ext (emb_injective (congrArg Subtype.val h)),
    fun x => have ⟨a, ha, e⟩ := mem_lat.1 x.2; ⟨⟨a, ha⟩, Subtype.ext e⟩⟩

@[simp] theorem coe_latEquiv (x : (I : Submodule (𝓞 K) K)) : (latEquiv I x : RealAlgebra K) = ι₀ (x : K) := rfl

theorem isLat_lat (I : FractionalIdealOf K) : IsDiscreteLattice (lat I) := by
  obtain rfl | hI := eq_or_ne I 0
  · rw [show lat (0 : FractionalIdealOf K) = ⊥ by simp [lat, grp]]; infer_instance
  · obtain ⟨b, hb⟩ := exists_idealBasis hI
    exact hb.spannedLattice_eq ▸ isLat_span (linearIndependent_emb.2 hb.indep)

theorem linearSpan_lat (hI : I ≠ 0) : linearSpan (lat I) = ⊤ := by
  obtain ⟨b, hb⟩ := exists_idealBasis hI
  rw [hb.spannedLattice_eq, linearSpan, Submodule.span_span_of_tower, span_emb_basis]

theorem rk_lat (hI : I ≠ 0) : latticeRank (lat I) = d := by
  rw [(isLat_lat I).rk_eq_finrank (linearSpan_lat hI), finrank_realAlgebra]

theorem lat_ne_bot (hI : I ≠ 0) : lat I ≠ ⊥ :=
  (isLat_lat I).rk_eq_zero_iff.not.1 (by rw [rk_lat hI]; exact finrank_pos.ne')

theorem IsIdealBasis.isBasis_lat {b : Fin d → K} (h : IsIdealBasis I b) :
    IsBasis (fun i => (ι₀ (b i) : RealAlgebra K)) (lat I) :=
  ⟨linearIndependent_emb.2 h.indep, h.spannedLattice_eq.symm⟩

theorem lam_lat_one (hI : I ≠ 0) : successiveMinimum (lat I) 1 = firstMinimum I := by
  rw [← (isLeast_lam_one (isLat_lat I) (lat_ne_bot hI)).csInf_eq, firstMinimum]
  congr 1
  ext t
  constructor
  · rintro ⟨x, ⟨hx, hx0⟩, rfl⟩
    obtain ⟨a, ha, rfl⟩ := mem_lat.1 hx
    exact ⟨a, ⟨ha, by rintro rfl; simp at hx0⟩, (norm_emb a).symm⟩
  · rintro ⟨a, ⟨ha, ha0⟩, rfl⟩
    exact ⟨ι₀ a, ⟨emb_mem_lat.2 ha, fun h => ha0 (emb_injective (h.trans (map_zero _).symm))⟩, norm_emb a⟩

theorem lam_lat_last (I : FractionalIdealOf K) : successiveMinimum (lat I) (finrank ℚ K) = lastMinimum I := by
  rw [successiveMinimum, lastMinimum]
  congr 1
  ext t
  refine ⟨fun h => ?_, fun ⟨y, hy, h⟩ => ?_⟩
  · obtain ⟨f, mem, -, li⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ {x | x ∈ lat I ∧ ‖x‖ ≤ t}
    choose a ha e using fun i => mem_lat.1 (mem i).1
    refine ⟨fun i => a (Fin.castLE h i), linearIndependent_emb.1 ?_, fun i => ⟨ha _, ?_⟩⟩
    · simpa only [e, Function.comp_def] using! li.comp _ (Fin.castLE_injective h)
    · rw [← norm_emb, e]; exact (mem _).2
  · have li := linearIndependent_emb.2 hy
    have := finrank_span_eq_card li
    rw [Fintype.card_fin] at this
    exact this.ge.trans (Submodule.finrank_mono (Submodule.span_mono (Set.range_subset_iff.2 fun i =>
      ⟨emb_mem_lat.2 (h i).1, (norm_emb (y i)).trans_le (h i).2⟩)))

theorem firstMinimum_le_lam (hI : I ≠ 0) {j : ℕ} (h1 : 1 ≤ j) (hj : j ≤ d) :
    firstMinimum I ≤ successiveMinimum (lat I) j :=
  lam_lat_one hI ▸ lam_mono (isLat_lat I) h1 (hj.trans (rk_lat hI).ge)

theorem mem_lat_vee (hI : I ≠ 0) {x : RealAlgebra K} :
    x ∈ lat (vee I) ↔ ∀ a ∈ I, ∃ z : ℤ, realTrace (x * ι₀ a) = z := by
  have cast (a : K) (z : ℤ) : realTrace (ι₀ a : RealAlgebra K) = z ↔ Algebra.trace ℚ K a = z := by
    rw [realTrace_emb]; norm_cast
  refine ⟨fun ⟨a, ha, e⟩ => ?_, fun h => ?_⟩
  · simpa only [← show ι₀ a = x from e, ← map_mul, cast] using (mem_vee hI).1 ha
  · obtain ⟨b, hb⟩ := exists_idealBasis hI
    obtain ⟨a, rfl⟩ := exists_emb_eq b fun i => (h _ (hb.mem i)).elim fun z hz => ⟨z, by rw [hz, Rat.cast_intCast]⟩
    simpa only [emb_mem_lat, mem_vee hI, ← map_mul, cast] using h

/-- As `Tr(x y) = ⟨x, conj y⟩`, the dual lattice of `I` is the complex conjugate of `I^∨`. -/
theorem mem_dual_lat (hI : I ≠ 0) {x : RealAlgebra K} : x ∈ Euclid.dual (lat I) ↔ star x ∈ lat (vee I) := by
  simp only [Euclid.mem_dual, linearSpan_lat hI, mem_lat_vee hI, Submodule.mem_top, true_and, mem_lat,
    forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, real_inner_comm _ x, inner_eq_realTrace, mul_comm]

/-- P01, proof of Lemma 29.2: the isometry `x ↦ conj x` maps `I^∨` onto the dual lattice of `I`. -/
theorem dual_lat (hI : I ≠ 0) :
    Euclid.dual (lat I) = linearImage RealAlgebra.starIsometry.toLinearEquiv.toLinearMap (lat (vee I)) :=
  Submodule.ext fun x => (mem_dual_lat hI).trans
    ⟨fun h => ⟨_, h, star_star x⟩, fun ⟨y, hy, e⟩ => by rwa [← show star y = x from e, star_star]⟩

/-- The Gram determinant of a basis of `I`. -/
theorem IsIdealBasis.det_gram {b : Fin d → K} (h : IsIdealBasis I b) :
    (Matrix.gram ℝ fun i => (ι₀ (b i) : RealAlgebra K)).det = rootDiscr K ^ d * (absNorm I : ℝ) ^ 2 := by
  have li := linearIndependent_emb.2 h.indep
  let β := basisOfLinearIndependentOfCardEqFinrank' _ li (by simp [finrank_realAlgebra])
  have hβ (i) : β i = ι₀ (b i) := by simp [β]
  let A := LinearMap.toMatrix β β (RealAlgebra.starIsometry (K := K)).toLinearEquiv.toLinearMap
  have det_sq : A.det ^ 2 = 1 := by
    rw [sq, ← Matrix.det_mul, ← LinearMap.toMatrix_comp, LinearMap.det_toMatrix]
    exact (congrArg _ (LinearMap.ext star_star)).trans LinearMap.det_id
  have trace_eq :
      (Algebra.traceMatrix ℚ b).map ((↑) : ℚ → ℝ) = Matrix.gram ℝ (fun i => (ι₀ (b i) : RealAlgebra K)) * A := by
    ext i j
    rw [Matrix.map_apply, Algebra.traceMatrix_apply, Algebra.traceForm_apply, ← inner_emb_star,
      ← β.sum_repr (star (ι₀ (b j)))]
    simp [Matrix.mul_apply, Matrix.gram_apply, A, LinearMap.toMatrix_apply, hβ, inner_sum, inner_smul_right, mul_comm]
  have abs_eq := congrArg (fun q : ℚ => |(q : ℝ)|) h.discr_eq
  rw [Algebra.discr_def, Rat.cast_det, trace_eq, Matrix.det_mul, abs_mul,
    (pow_eq_one_iff_of_nonneg (abs_nonneg A.det) two_ne_zero).1 (by rwa [sq_abs]), ← covol_sq_span li, abs_sq,
    covol_sq_span li, mul_one] at abs_eq
  simpa [rootDiscr_pow, abs_mul, mul_comm] using abs_eq

theorem covol_lat (hI : I ≠ 0) : covolume (lat I) = absNorm I * √|(discr K : ℝ)| := by
  obtain ⟨b, hb⟩ := exists_idealBasis hI
  have := (covol_sq_span (linearIndependent_emb (y := b).2 hb.indep)).trans hb.det_gram
  rw [← sq_eq_sq₀ (isLat_lat I).covol_pos.le (by have := absNorm_pos hI; positivity), hb.spannedLattice_eq, this,
    rootDiscr_pow,
    mul_pow, Real.sq_sqrt (abs_nonneg _), mul_comm]

/-- PAPER. P01 Section 26.3, on the Hermite factor: `det(I)^(1/n) = rd_K^(1/2) Nm(I)^(1/n)`. -/
theorem nd_lat {K : Type} [Field K] [NumberField K] {I : FractionalIdealOf K} (hI : I ≠ 0) :
    normalizedDet (lat I) = √(rootDiscr K) * (absNorm I : ℝ) ^ (1 / finrank ℚ K : ℝ) := by
  rw [normalizedDet, rk_lat hI, covol_lat hI, ← rootDiscr_pow]
  logs [absNorm_pos hI, finrank_pos (R := ℚ) (M := K), rootDiscr_pos K]

/-! ## Norms -/

/-- P01, proof of Lemma 29.2: `det(𝓞_K)² = rd_K^n`. -/
private theorem covol_one_sq : covolume (lat (1 : FractionalIdealOf K)) ^ 2 = rootDiscr K ^ d := by
  simp [covol_lat, rootDiscr_pow]

/-- P01, proof of Lemma 29.2: `Nm(I) = det(I)/det(𝓞_K)`. -/
private theorem absNorm_eq_covol_div (hI : I ≠ 0) :
    (absNorm I : ℝ) = covolume (lat I) / covolume (lat (1 : FractionalIdealOf K)) := by
  rw [eq_div_iff (isLat_lat _).covol_pos.ne', covol_lat hI, covol_lat one_ne_zero]
  simp

/-- P01, proof of Lemma 29.2: the determinants of `I^∨` and `I` are inverse to each other. -/
private theorem covol_vee (hI : I ≠ 0) : covolume (lat (vee I)) * covolume (lat I) = 1 := by
  rw [← (isLat_lat I).covol_dual, dual_lat hI,
    ((isLat_lat _).isometric_linearImage fun x _ => RealAlgebra.starIsometry.norm_map x).covol_eq]

private theorem abs_norm_eq_prod (x : K) : |(Algebra.norm ℚ x : ℝ)| = ∏ v : InfinitePlace K, v x ^ v.mult := by
  rw [InfinitePlace.prod_eq_abs_norm, Rat.cast_abs]

/-- P01, proof of Lemma 29.2: the arithmetic-geometric mean inequality for the numbers `|x_σ|²`. -/
private theorem norm_rpow_le (x : K) : d * |(Algebra.norm ℚ x : ℝ)| ^ (2 / d : ℝ) ≤ canonicalNorm x ^ 2 := by
  have amgm := mul_prod_rpow_le (y := fun v : InfinitePlace K => v x ^ 2) fun v => sq_nonneg _
  simp only [pow_right_comm _ 2, Finset.prod_pow, ← abs_norm_eq_prod] at amgm
  rw [← Real.rpow_natCast_mul (abs_nonneg _), mul_one_div, Nat.cast_ofNat] at amgm
  simpa [← norm_emb, RealAlgebra.norm_sq, InfinitePlace.norm_embedding_eq] using amgm

/-- PAPER. P01 Lemma 29.2, (29.1). -/
theorem idealNorm {K : Type} [Field K] [NumberField K] {I : FractionalIdealOf K} (hI : I ≠ 0) :
    (absNorm (vee I) : ℝ) = (rootDiscr K ^ finrank ℚ K)⁻¹ * (absNorm I : ℝ)⁻¹ ∧ ∀ x ∈ I, x ≠ 0 →
      finrank ℚ K * |(Algebra.norm ℚ x : ℝ)| ^ (2 / finrank ℚ K : ℝ) ≤ canonicalNorm x ^ 2 ∧
      finrank ℚ K * (absNorm I : ℝ) ^ (2 / finrank ℚ K : ℝ) ≤
        finrank ℚ K * |(Algebra.norm ℚ x : ℝ)| ^ (2 / finrank ℚ K : ℝ) := by
  refine ⟨?_, fun x hx h0 => ⟨norm_rpow_le x, ?_⟩⟩
  · have := (isLat_lat (1 : FractionalIdealOf K)).covol_pos
    rw [absNorm_eq_covol_div (vee_ne_zero hI), absNorm_eq_covol_div hI, ← covol_one_sq,
      eq_inv_of_mul_eq_one_left (covol_vee hI)]
    field_simp
  · have := absNorm_pos hI
    gcongr
    exact absNorm_le_abs_norm hx h0

theorem le_firstMinimum (hI : I ≠ 0) : √d * (absNorm I : ℝ) ^ (1 / d : ℝ) ≤ firstMinimum I := by
  obtain ⟨x, h0, hx⟩ := exists_ne_zero_mem_isInteger hI
  refine le_csInf ⟨_, _, ⟨hx, by simpa using h0⟩, rfl⟩ ?_
  rintro _ ⟨x, ⟨hx, h0⟩, rfl⟩
  obtain ⟨h, h'⟩ := (idealNorm hI).2 x hx h0
  refine le_of_sq_le_sq (le_of_eq_of_le ?_ (h'.trans h)) (Real.sqrt_nonneg _)
  rw [mul_pow, Real.sq_sqrt (by positivity), ← Real.rpow_mul_natCast (absNorm_pos hI).le, one_div, Nat.cast_ofNat,
    ← div_eq_inv_mul]

end QL.NumberFields
