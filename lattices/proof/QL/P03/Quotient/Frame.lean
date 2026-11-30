/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P03.Quotient.Gradient
public import QL.P02.Background.Subfield
public import QL.Gauss.Continuous.Coord
import QL.LinAlg.Matrix.Inverse
import QL.Lattice.Euclid.Flag.Blocks
public import QL.LinAlg.Gram.Definite
import QL.LinAlg.Euclid.Numbers
import QL.LinAlg.Euclid.Norm

/-! # Paper 3, Definition 8.2 and Section 8.1: representations of quotient Gaussians

The data `B`, `τ²`, `W` lie in an ordered field `K` of real numbers, `ℝ` in Section 8 and `ℚ` in Section 11. -/

public section

namespace QL.P03

open InnerProductSpace (gramSchmidt)
open P02 Euclid MeasureTheory ProbabilityTheory Matrix Module Real
open scoped InnerProductSpace

/-! ## The space `ℝ^k` with the inner product `xᵀ Γ⁻¹ y` -/

variable {k n m : ℕ}

namespace Sp

variable {Γ : Matrix (Fin k) (Fin k) ℝ}

@[simp] theorem co_of (x : Fin k → ℝ) : co (of Γ x) = x := rfl
@[simp] theorem of_co (x : Sp Γ) : of Γ (co x) = x := rfl

theorem inner_eq (hΓ : Γ.PosDef) (x y : Sp Γ) : ⟪x, y⟫_ℝ = Γ⁻¹.bilin (co x) (co y) :=
  congrArg (bilin · (co x) (co y)) (ite_eq_left hΓ)

end Sp

/-! ## The data `B`, `τ²` -/

theorem latK_eq {K : Type} [Field K] [LinearOrder K] [Emb K] (B : Matrix (Fin n) (Fin n) K) :
    latK B = latM (B.map re) := rfl

namespace Data

variable {K : Type} [Field K] [LinearOrder K] [Emb K] {B : Matrix (Fin n) (Fin n) K} {τ2 : K} (h : Data B τ2)
include h

theorem re_pos : 0 < re τ2 := P02.re_pos.2 h.pos

theorem sqrt_pos : 0 < √(re τ2) := Real.sqrt_pos.2 h.re_pos

theorem spans : IsFullRankLattice (latK B) := isFullRankLattice_latM (isUnit_det_re h.unit).ne_zero

end Data

/-! ## The vectors `(x, z')` -/

/-- The indices `≤ k` and `> k`. -/
@[expose] def split (h : k ≤ n) : Fin k ⊕ Fin (n - k) ≃ Fin n := finSumFinEquiv.trans (finCongr (by omega))

theorem split_inl (h : k ≤ n) (i : Fin k) : split h (.inl i) = Fin.castLE h i := rfl

@[simp] theorem glue_castLE {α : Type} (h : k ≤ n) (x : Fin k → α) (z : Fin (n - k) → α) (i : Fin k) :
    glue k x z (Fin.castLE h i) = x i := by
  simp [glue]

theorem glue_inr {α : Type} (h : k ≤ n) (x : Fin k → α) (z : Fin (n - k) → α) (i : Fin (n - k)) :
    glue k x z (split h (.inr i)) = z i := by
  simp [glue, split]

theorem continuous_glue : Continuous fun p : (Fin k → ℝ) × (Fin (n - k) → ℝ) => glue k p.1 p.2 :=
  continuous_pi fun i => by unfold glue; split <;> fun_prop

theorem measurable_glue : Measurable fun p : (Fin k → ℝ) × (Fin (n - k) → ℝ) => glue k p.1 p.2 :=
  continuous_glue.measurable

/-- If `x` and `z'` are independent and uniform, then `(x, z')` is uniform. -/
theorem map_glue (h : k ≤ n) : ((cube k).prod (cube (n - k))).map (fun p => glue k p.1 p.2) = cube n := by
  rw [cube_eq_pi n]
  refine (Measure.pi_eq fun s hs => ?_).symm
  have e : (fun p : (Fin k → ℝ) × (Fin (n - k) → ℝ) => glue k p.1 p.2) ⁻¹' Set.univ.pi s =
      (Set.univ.pi fun i => s (split h (.inl i))) ×ˢ Set.univ.pi fun i => s (split h (.inr i)) := by
    ext p
    simp [← (split h).forall_congr_right, glue_inr, split_inl]
  rw [Measure.map_apply measurable_glue (.univ_pi hs), e, Measure.prod_prod, cube_eq_pi, cube_eq_pi, Measure.pi_pi,
    Measure.pi_pi, ← (split h).prod_comp, Fintype.prod_sum_type]

private theorem extend_eq (h : k ≤ n) (U : Matrix (Fin k) (Fin k) ℤ) :
    extend n U = (fromBlocks U 0 0 1).submatrix (split h).symm (split h).symm := by
  ext i j
  obtain ⟨i, rfl⟩ := (split h).surjective i
  obtain ⟨j, rfl⟩ := (split h).surjective j
  rw [submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  rcases i with i | i <;> rcases j with j | j <;> simp [split, extend, one_apply, Fin.ext_iff] <;> omega

theorem transpose_extend_mulVec (h : k ≤ n) (U : Matrix (Fin k) (Fin k) ℤ) (x : Fin k → ℝ) (z : Fin (n - k) → ℝ) :
    ((extend n U).map (↑))ᵀ *ᵥ glue k x z = glue k ((U.map (↑))ᵀ *ᵥ x) z := by
  ext i
  obtain ⟨i, rfl⟩ := (split h).surjective i
  rw [mulVec, dotProduct, ← (split h).sum_comp, Fintype.sum_sum_type, extend_eq h]
  cases i <;> simp [glue_inr, one_apply]
  simp [split_inl, mulVec, dotProduct]

/-! ## The bases of `L` and `L*` that belong to a representation -/

namespace Rep

variable {K : Type} [Field K] [LinearOrder K] [Emb K] {B : Matrix (Fin n) (Fin n) K} {τ2 : K} {ψ : Rep K n}

/-- The matrix `B U^(-T)`. -/
@[expose] noncomputable def prim (B : Matrix (Fin n) (Fin n) K) (ψ : Rep K n) : Matrix (Fin n) (Fin n) ℝ :=
  B.map re * (ψ.U.map (↑))⁻¹ᵀ

theorem point_eq (x : Fin ψ.k → ℝ) (z : Fin (n - ψ.k) → ℝ) :
    ψ.point B x z = WithLp.toLp 2 (ψ.prim B *ᵥ glue ψ.k x z) := by
  rw [point, prim, mulVec_mulVec]

theorem latM_prim (h : ψ.Valid) : latM (ψ.prim B) = latK B := by
  rw [← latM_mul_unit _ (R := ψ.Uᵀ) (by rwa [det_transpose]), prim, Matrix.mul_assoc, realM, transpose_map,
    ← transpose_mul, latK_eq]
  exact congrArg (fun X => latM (B.map re * Xᵀ)) (mul_nonsing_inv _ (isUnit_det_map _ h)) |>.trans (by simp)

/-- The columns of `B U^(-T)` are dual to `(d_j)`. -/
theorem dAll_mul_prim (hd : Data B τ2) (h : ψ.Valid) : ((ψ.dAll B).map re)ᵀ * ψ.prim B = 1 := by
  rw [dAll, prim, Matrix.map_mul, re_intCast, transpose_mul, transpose_map, transpose_transpose,
    Matrix.mul_assoc, ← Matrix.mul_assoc (B⁻¹.map _), ← Matrix.map_mul, nonsing_inv_mul _ hd.unit,
    Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mul, ← transpose_mul,
    nonsing_inv_mul (ψ.U.map (↑) : Matrix _ _ ℝ) (isUnit_det_map (Int.castRingHom ℝ) h), transpose_one]

theorem inner_dAll (hd : Data B τ2) (h : ψ.Valid) (j : Fin n) (y : Fin n → ℝ) :
    ⟪WithLp.toLp 2 (((ψ.dAll B).map re).col j), WithLp.toLp 2 (ψ.prim B *ᵥ y)⟫_ℝ = y j := by
  conv_rhs => rw [← one_mulVec y, ← dAll_mul_prim hd h, ← mulVec_mulVec]
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  rfl

theorem inner_d (hd : Data B τ2) (h : ψ.Valid) (j : Fin ψ.k) (y : Fin n → ℝ) :
    ⟪ψ.d B j, WithLp.toLp 2 (ψ.prim B *ᵥ y)⟫_ℝ = y (Fin.castLE ψ.le j) := inner_dAll hd h _ y

theorem inner_d_point (hd : Data B τ2) (h : ψ.Valid) (j x z) : ⟪ψ.d B j, ψ.point B x z⟫_ℝ = x j := by
  rw [point_eq, inner_d hd h, glue_castLE]

theorem continuous_point : Continuous (ψ.point B).uncurry :=
  (PiLp.continuous_toLp 2 _).comp (continuous_const.matrix_mulVec (continuous_const.matrix_mulVec continuous_glue))

/-- PAPER. P03 Definition 8.2: the columns `d_1, …, d_n` of `B^(-T) U` are a basis of `L*`. -/
theorem isBasis_dAll (hd : Data B τ2) (h : ψ.Valid) :
    IsBasis (fun j => (WithLp.toLp 2 (((ψ.dAll B).map re).col j) : Vec (Fin n))) (dual (latK B)) := by
  have inverse := dAll_mul_prim hd h
  have unit : IsUnit ((ψ.dAll B).map re) := (isUnit_transpose _).1 (.of_mul_eq_one _ inverse)
  refine ⟨(linearIndependent_cols_iff_isUnit.2 unit).map' (WithLp.linearEquiv 2 ℝ _).symm.toLinearMap
    (LinearEquiv.ker _), ?_⟩
  rw [← latM_prim h, dual_latM (isUnit_det_of_left_inverse inverse).ne_zero, inv_eq_left_inv inverse,
    transpose_transpose, latM]

theorem d_mem (hd : Data B τ2) (h : ψ.Valid) (j : Fin ψ.k) : ψ.d B j ∈ dual (latK B) := (isBasis_dAll hd h).mem _

/-- The basis of `L` that is dual to `(d_j)`. -/
theorem exists_basis (hd : Data B τ2) (h : ψ.Valid) : ∃ b : Basis (Fin n) ℝ (Vec (Fin n)), spannedLattice b = latK B ∧
    ∀ y, b.equivFun.symm y = WithLp.toLp 2 (ψ.prim B *ᵥ y) :=
  latM_prim (B := B) h ▸ exists_basis_latM (isUnit_det_of_left_inverse (dAll_mul_prim hd h))

end Rep

/-! ## Section 8.1: properties of representations -/

namespace Sp

variable {Γ : Matrix (Fin k) (Fin k) ℝ}

@[fun_prop] theorem continuous_co : Continuous (co : Sp Γ → Fin k → ℝ) :=
  co.toLinearMap.continuous_of_finiteDimensional

@[fun_prop] theorem continuous_of : Continuous (of Γ) :=
  (of Γ).toLinearMap.continuous_of_finiteDimensional

theorem finrank_eq : finrank ℝ (Sp Γ) = k := by
  rw [co.finrank_eq, finrank_fin_fun]

/-- PAPER. P03 (Coordinates, after Definition 8.2): `⟪g, x⟫ = ǧᵀ x`. -/
theorem inner_row (hΓ : Γ.PosDef) (g : Fin k → ℝ) (x : Sp Γ) : ⟪row Γ g, x⟫_ℝ = g ⬝ᵥ co x := by
  rw [real_inner_comm, inner_eq hΓ, row, co_of, bilin_apply, inv_mulVec_cancel _ hΓ.isUnit_det, dotProduct_comm]

/-- PAPER. P03 (Coordinates, after Definition 8.2): `⟪c_j, x⟫ = x_j`; so `(c_j)` is dual to `(𝐞_j)`. -/
theorem inner_c (hΓ : Γ.PosDef) (j : Fin k) (x : Sp Γ) : ⟪c Γ j, x⟫_ℝ = co x j := by
  rw [← single_one_dotProduct j (co x), ← inner_row hΓ, row, mulVec_single_one, c]

/-- PAPER. P03 (Coordinates, after Definition 8.2): `⟪c_i, c_j⟫ = Γ_ij`. -/
theorem gram_c (hΓ : Γ.PosDef) : gram ℝ (c Γ) = Γ := by
  ext i j
  rw [gram_apply, inner_c hΓ, c, co_of, col_apply]

theorem linearIndependent_c (hΓ : Γ.PosDef) : LinearIndependent ℝ (c Γ) :=
  posDef_gram_iff_linearIndependent.1 ((gram_c hΓ).symm ▸ hΓ)

/-- The standard basis. -/
noncomputable def basisE (Γ : Matrix (Fin k) (Fin k) ℝ) : Basis (Fin k) ℝ (Sp Γ) := (Pi.basisFun ℝ _).map (of Γ)

theorem coe_basisE : ⇑(basisE Γ) = e Γ := by
  ext j : 1
  simp [basisE, e]

theorem basisE_symm (y : Fin k → ℝ) : (basisE Γ).equivFun.symm y = of Γ y := by
  rw [basisE, Basis.map_equivFun, Pi.basisFun_equivFun]
  rfl

theorem spans_e : IsFullRankLattice (spannedLattice (e Γ)) :=
  coe_basisE (Γ := Γ) ▸ spans_lat (basisE Γ)

theorem mem_lat_e {x : Sp Γ} : x ∈ spannedLattice (e Γ) ↔ ∀ j, ∃ z : ℤ, co x j = z := by
  rw [← coe_basisE, spannedLattice, (basisE Γ).mem_span_iff_repr_mem ℤ]
  simp [basisE, eq_comm, co]

theorem spans_c (hΓ : Γ.PosDef) : IsFullRankLattice (spannedLattice (c Γ)) :=
  ⟨isLat_span (linearIndependent_c hΓ), (Submodule.span_span_of_tower ..).trans
    ((linearIndependent_c hΓ).span_eq_top_of_card_eq_finrank' (by simp [finrank_eq]))⟩

theorem dual_c (hΓ : Γ.PosDef) : dual (spannedLattice (c Γ)) = spannedLattice (e Γ) := by
  ext x
  rw [mem_dual, mem_lat_e, (spans_c hΓ).top]
  refine ⟨fun h j => ?_, fun h => ⟨trivial, fun y hy => ?_⟩⟩
  · rw [← inner_c hΓ, real_inner_comm]
    exact h.2 _ (Submodule.subset_span ⟨j, rfl⟩)
  · choose z hz using h
    obtain ⟨u, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).1 hy
    refine ⟨∑ j, u j * z j, ?_⟩
    simp only [real_inner_comm _ x, sum_inner, ← Int.cast_smul_eq_zsmul ℝ, real_inner_smul_left, inner_c hΓ, hz]
    simp

/-- PAPER. P03 (Coordinates, after Definition 8.2): `M_ψ` is the dual of `ℤ^k`. -/
theorem dual_e (hΓ : Γ.PosDef) : dual (spannedLattice (e Γ)) = spannedLattice (c Γ) := by
  rw [← dual_c hΓ, (spans_c hΓ).isLattice.dual_dual]

/-- `det M_ψ = (det Γ)^(1/2)` -/
theorem covol_c (hΓ : Γ.PosDef) : covolume (spannedLattice (c Γ)) = √Γ.det := by
  rw [← (congrArg det (gram_c hΓ)), ← covol_sq_span (linearIndependent_c hΓ)]
  exact (sqrt_sq (spans_c hΓ).isLattice.covol_pos.le).symm

/-- PAPER. P03 (Coordinates, after Definition 8.2): `ǧ` is the coefficient vector of `g` in the basis `(c_j)`. -/
theorem row_eq_sum (g : Fin k → ℝ) : row Γ g = ∑ j, g j • c Γ j := by
  simp only [row, c, ← map_smul, ← map_sum]
  congr 1
  ext i
  simp [mulVec, dotProduct, mul_comm]

/-- PAPER. P03 (Coordinates, after Definition 8.2): `‖g‖² = ǧᵀ Γ ǧ`. -/
theorem normSq_row (hΓ : Γ.PosDef) (g : Fin k → ℝ) : ‖row Γ g‖ ^ 2 = quad Γ g := by
  rw [← real_inner_self_eq_norm_sq, inner_row hΓ, row, co_of, quad_apply]

theorem normSq_eq (hΓ : Γ.PosDef) (x : Sp Γ) : ‖x‖ ^ 2 = quad Γ⁻¹ (co x) := by
  rw [← real_inner_self_eq_norm_sq, inner_eq hΓ, bilin_self]

theorem normSq_gs (hΓ : Γ.PosDef) (j : Fin k) : ‖gramSchmidt ℝ (c Γ) j‖ ^ 2 = gsSq Γ j := by
  rw [← gsSq_gram, gram_c hΓ]

/-- PAPER. P03 (Coordinates, after Definition 8.2): `‖G x‖² = xᵀ Š x`. -/
theorem normSq_rowMap (hΓ : Γ.PosDef) (g : Fin m → Fin k → ℝ) (x : Sp Γ) :
    ‖rowMap (fun i => row Γ (g i)) x‖ ^ 2 = quad (checkS (List.ofFn g)) (co x) := by
  simp only [EuclideanSpace.real_norm_sq_eq, rowMap_apply, inner_row hΓ, checkS, List.map_ofFn, List.sum_ofFn,
    Function.comp_apply, quad_sum_vecMulVec]

/-- PAPER. P03 Equation 8.1. -/
theorem isLeast_gs (hΓ : Γ.PosDef) (j : Fin k) :
    IsLeast (quad Γ '' {y | y j = 1 ∧ ∀ i, j < i → y i = 0}) (‖gramSchmidt ℝ (c Γ) j‖ ^ 2) := by
  rw [normSq_gs hΓ]
  refine ⟨(exists_quad_eq_gsSq hΓ.isSymm j).imp fun y ⟨one, zero, value⟩ => ⟨⟨one, zero⟩, value⟩, ?_⟩
  rintro _ ⟨y, ⟨one, zero⟩, rfl⟩
  simpa [one] using gsSq_mul_sq_le_quad hΓ zero

/-- PAPER. P03 (Covariance, after Definition 8.2), first half: `ν_(√t)` on `V_ψ` is the centered normal distribution
with the covariance matrix `t Γ / 2π`. -/
theorem map_co_cgauss (hΓ : Γ.PosDef) {t : ℝ} (ht : 0 < t) :
    (gaussianMeasure (Sp Γ) √t).map (fun x => WithLp.toLp 2 (co x)) = multivariateGaussian 0 ((t / (2 * π)) • Γ) := by
  let A : Sp Γ →L[ℝ] Vec (Fin k) :=
    ((WithLp.linearEquiv 2 ℝ _).symm.toLinearMap ∘ₗ co.toLinearMap).toContinuousLinearMap
  have adjoint (y : Vec (Fin k)) : A.adjoint y = row Γ y.ofLp :=
    ext_inner_right ℝ fun x => by
      rw [ContinuousLinearMap.adjoint_inner_left, inner_row hΓ, EuclideanSpace.inner_eq_dot]; rfl
  have square : A ∘L A.adjoint = op Γ := ContinuousLinearMap.ext fun y => congrArg A (adjoint y)
  rw [div_eq_inv_mul, mul_smul, ← normal_op (hΓ.posSemidef.smul ht.le), map_smul, ← square, ← sq_sqrt ht.le,
    ← gaussianMeasure_map_linear, sqrt_sq (sqrt_nonneg t)]
  rfl

theorem map_of_normalVec (hΓ : Γ.PosDef) {t : ℝ} (ht : 0 < t) :
    (normalVec (t • Γ)).map (of Γ) = gaussianMeasure (Sp Γ) √t := by
  rw [normalVec, normal_op (hΓ.posSemidef.smul ht.le), ← mul_smul, ← div_eq_inv_mul, ← map_co_cgauss hΓ ht,
    Measure.map_map (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop)]
  exact Measure.map_id

/-- The vector `(t / 2π)^(1/2) R g` with `R Rᵀ = Γ` and a standard normal vector `g` has the distribution `ν_(√t)`. -/
theorem map_mulVec_pi (hΓ : Γ.PosDef) {ι : Type} [Fintype ι] {R : Matrix (Fin k) ι ℝ} (hR : R * Rᵀ = Γ) {t : ℝ}
    (ht : 0 < t) : (Measure.pi fun _ : ι => gaussianReal 0 1).map (fun g => of Γ (√(t / (2 * π)) • R *ᵥ g)) =
      gaussianMeasure (Sp Γ) √t := by
  classical
  have standard : (Measure.pi fun _ : ι => gaussianReal 0 1) = normalVec (√(2 * π) ^ 2 • 1) := by
    rw [normalVec_smul_one, Common.realGaussian, sq_sqrt two_pi_pos.le, div_self two_pi_pos.ne', toNNReal_one]
  have scale : √(t / (2 * π)) • R * (√(2 * π) ^ 2 • (1 : Matrix ι ι ℝ)) * (√(t / (2 * π)) • R)ᵀ = t • Γ := by
    rw [transpose_smul, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.smul_mul, hR,
      smul_smul, smul_smul, mul_right_comm, mul_self_sqrt (by positivity), sq_sqrt two_pi_pos.le,
      div_mul_cancel₀ _ two_pi_pos.ne']
  rw [← map_of_normalVec hΓ ht, ← scale, ← normalVec_map (PosSemidef.one.smul (sq_nonneg _)), standard,
    Measure.map_map (by fun_prop) (by fun_prop)]
  simp only [Function.comp_def, smul_mulVec]

/-- PAPER. P03 (Coordinates, after Definition 8.2): `x ↦ ∑ x_j c_j` is an isometry from `ℤ^k` with the norm
`(xᵀ Γ x)^(1/2)` onto `M_ψ`. -/
theorem exists_isometry_int (hΓ : Γ.PosDef) : ∃ e : (Fin k → ℤ) ≃ₗ[ℤ] spannedLattice (c Γ),
    ∀ x, (e x : Sp Γ) = ∑ j, x j • c Γ j ∧ ‖e x‖ = √(quad Γ fun j => x j) := by
  let e := (isBasis_spannedLattice (linearIndependent_c hΓ)).toBasis.equivFun.symm
  have value (x : Fin k → ℤ) : (e x : Sp Γ) = ∑ j, x j • c Γ j := by simp [e]
  refine ⟨e, fun x => ⟨value x, ?_⟩⟩
  rw [← normSq_row hΓ, sqrt_sq (norm_nonneg _), row_eq_sum, ← Submodule.norm_coe, value]
  simp only [Int.cast_smul_eq_zsmul]

end Sp

namespace Rep

variable {K : Type} [Field K] {B : Matrix (Fin n) (Fin n) K} {τ2 : K} {ψ : Rep K n} {a : Vec (Fin n) → ℝ}

omit [Field K] in
theorem valid_start (hn : 0 < n) : (start K hn).Valid := by
  simp [Valid, start]

theorem Valid.change (h : ψ.Valid) {U' : Matrix (Fin ψ.k) (Fin ψ.k) ℤ} (hU : IsUnit U'.det) : (ψ.change U').Valid := by
  rw [Valid, Rep.change, det_mul, extend_eq ψ.le]
  exact IsUnit.mul h (by simpa)

private theorem submatrix_mul_extend {R : Type} [CommRing R] (h : k ≤ n) (A : Matrix (Fin m) (Fin n) R)
    (U' : Matrix (Fin k) (Fin k) ℤ) : (A * (extend n U').map (Int.cast : ℤ → R)).submatrix id (Fin.castLE h) =
      A.submatrix id (Fin.castLE h) * U'.map (Int.cast : ℤ → R) := by
  ext i j
  simp [mul_apply, ← (split h).sum_comp, extend_eq h, ← split_inl]

private theorem D_change (U' : Matrix (Fin ψ.k) (Fin ψ.k) ℤ) : (ψ.change U').D B = ψ.D B * U'.map (↑) := by
  refine Eq.trans ?_ (submatrix_mul_extend ψ.le (ψ.dAll B) U')
  have cast : ((ψ.U * extend n U').map (↑) : Matrix _ _ K) = ψ.U.map (↑) * (extend n U').map (↑) :=
    Matrix.map_mul (f := Int.castRingHom K)
  rw [dAll, Matrix.mul_assoc, ← cast]
  rfl

private theorem checkS_cons (w : Fin k → K) (W : List (Fin k → K)) : checkS (w :: W) = vecMulVec w w + checkS W := by
  simp [checkS]

private theorem gram_eq : ψ.gram B τ2 = τ2 • ((ψ.D B)ᵀ * ψ.D B + checkS ψ.W) := by
  rw [gram, checkS, ← Fin.sum_univ_fun_getElem]
  congr 2
  ext i j
  simp [Wm, mul_apply, Matrix.sum_apply, vecMulVec_apply]

/-- PAPER. P03 (Change of basis, before Lemma 8.4): `Γ` is replaced by `U'ᵀ Γ U'`. -/
theorem gram_change (U' : Matrix (Fin ψ.k) (Fin ψ.k) ℤ) :
    (ψ.change U').gram B τ2 = (U'.map (↑))ᵀ * ψ.gram B τ2 * U'.map (↑) := by
  have hW (W : List (Fin ψ.k → K)) : checkS (W.map (· ᵥ* U'.map (↑))) = (U'.map (↑))ᵀ * checkS W * U'.map (↑) := by
    induction W with
    | nil => simp [checkS]
    | cons w W ih =>
      rw [List.map_cons, checkS_cons, checkS_cons, ih, Matrix.mul_add, Matrix.add_mul, mul_vecMulVec, vecMulVec_mul,
        mulVec_transpose]
  have conj : τ2 • ((ψ.D B * U'.map ((↑) : ℤ → K))ᵀ * (ψ.D B * U'.map ((↑) : ℤ → K)) +
      checkS (ψ.W.map (· ᵥ* U'.map (↑)))) = (U'.map (↑))ᵀ * ψ.gram B τ2 * U'.map (↑) := by
    simp [gram_eq, hW, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
  rw [gram_eq, D_change]
  exact conj

/-- PAPER. P03 Section 11.1: the row `𝐰ᵀ` adds `τ² 𝐰 𝐰ᵀ` to `Γ`. The entries of `W` and `Γ` lie in the field of `B`,
`τ²` and `𝐰`. -/
theorem gram_widen (w : Fin ψ.k → K) : (ψ.widen w).gram B τ2 = ψ.gram B τ2 + τ2 • vecMulVec w w := by
  have append : checkS (ψ.W ++ [w]) = checkS ψ.W + vecMulVec w w := by simp [checkS]
  rw [gram_eq, gram_eq, ← smul_add, add_assoc, ← append]
  rfl

/-- PAPER. P03 (Removal, before Lemma 8.4): the last row and column of `Γ` are removed. -/
theorem gram_drop : ψ.drop.gram B τ2 = lead (ψ.gram B τ2) ψ.drop_le := by
  ext i j
  simp only [gram, lead, Matrix.smul_apply, Matrix.add_apply, mul_apply, transpose_apply]
  congr 2
  refine Fintype.sum_equiv (finCongr (List.length_map _)) _ _ fun x => ?_
  exact congrArg₂ _ (congrFun (List.getElem_map _) i) (congrFun (List.getElem_map _) j)

variable [LinearOrder K] [Emb K]

private theorem gram_d : Matrix.gram ℝ (ψ.d B) = ((ψ.D B).map re)ᵀ * (ψ.D B).map re := by
  ext i j
  simp [gram_apply, d, mul_apply, PiLp.inner_apply, mul_comm]

theorem G_eq : ψ.G B τ2 = re τ2 • (Matrix.gram ℝ (ψ.d B) + (ψ.Wm.map re)ᵀ * ψ.Wm.map re) := by
  rw [gram_d]
  ext i j
  simp [G, gram, mul_apply, mul_add]

private theorem posSemidef_Wm : ((ψ.Wm.map re)ᵀ * ψ.Wm.map re).PosSemidef := posSemidef_conjTranspose_mul_self _

theorem linearIndependent_d (hd : Data B τ2) (h : ψ.Valid) : LinearIndependent ℝ (ψ.d B) :=
  ((isBasis_dAll hd h).isSat_take ψ.le).1.indep

/-- `L'` is a primitive sublattice of `L*`. -/
theorem isSat_sub (hd : Data B τ2) (h : ψ.Valid) : IsSaturated (ψ.sub B) (dual (latK B)) :=
  ((isBasis_dAll hd h).isSat_take ψ.le).2.1

theorem posDef_G (hd : Data B τ2) (h : ψ.Valid) : (ψ.G B τ2).PosDef := by
  have gram : (Matrix.gram ℝ (ψ.d B)).PosDef := posDef_gram_iff_linearIndependent.2 (linearIndependent_d hd h)
  rw [G_eq]
  exact (gram.add_posSemidef posSemidef_Wm).smul hd.re_pos

/-- PAPER. P03 (Domination, after Definition 8.2). -/
theorem domination (hd : Data B τ2) (h : ψ.Valid) :
    (∀ x : Fin ψ.k → ℝ, √(re τ2) * ‖∑ j, x j • ψ.d B j‖ ≤ ‖∑ j, x j • Sp.c (ψ.G B τ2) j‖) ∧
      √(re τ2) ^ ψ.k * covolume (ψ.sub B) ≤ covolume (ψ.M B τ2) := by
  have hτ : 0 ≤ re τ2 := hd.re_pos.le
  have hG : (ψ.G B τ2).PosDef := posDef_G hd h
  have le : (ψ.G B τ2 - re τ2 • Matrix.gram ℝ (ψ.d B)).PosSemidef := by
    rw [G_eq, smul_add, add_sub_cancel_left]
    exact posSemidef_Wm.smul hτ
  refine ⟨fun x => le_of_sq_le_sq ?_ (norm_nonneg _), le_of_sq_le_sq ?_ (Sp.spans_c hG).isLattice.covol_pos.le⟩
  · rw [mul_pow, sq_sqrt hτ, ← quad_gram, ← quad_gram, Sp.gram_c hG]
    simpa using le.quad_nonneg x
  · rw [mul_pow, ← pow_mul, mul_comm ψ.k, pow_mul, sq_sqrt hτ, M, Sp.covol_c hG, sq_sqrt hG.det_pos.le,
      sub, spannedLattice, covol_sq_span (linearIndependent_d hd h)]
    simpa using ((posSemidef_gram ℝ (ψ.d B)).smul hτ).det_mono le

/-- PAPER. P03 (Covariance, after Definition 8.2), second half. -/
theorem covariance (hd : Data B τ2) (h : ψ.Valid) {t : ℝ} (ht : 0 < t) :
    ((Measure.pi fun _ : Fin n => gaussianReal 0 1).prod (Measure.pi fun _ : Fin ψ.W.length => gaussianReal 0 1)).map
      (fun g => Sp.of (ψ.G B τ2) (√(t * re τ2 / (2 * π)) • (((ψ.D B).map re)ᵀ *ᵥ g.1 + (ψ.Wm.map re)ᵀ *ᵥ g.2))) =
      gaussianMeasure (ψ.V B τ2) √t := by
  have hτ : 0 < re τ2 := hd.re_pos
  have hR : (√(re τ2) • fromCols ((ψ.D B).map re)ᵀ (ψ.Wm.map re)ᵀ) *
      (√(re τ2) • fromCols ((ψ.D B).map re)ᵀ (ψ.Wm.map re)ᵀ)ᵀ = ψ.G B τ2 := by
    rw [G_eq, gram_d, transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_self_sqrt hτ.le,
      transpose_fromCols, fromCols_mul_fromRows, transpose_transpose, transpose_transpose]
  rw [← Sp.map_mulVec_pi (posDef_G hd h) hR ht,
    ← (measurePreserving_sumPiEquivProdPi_symm fun _ : Fin n ⊕ Fin ψ.W.length => gaussianReal 0 1).map_eq,
    Measure.map_map (by fun_prop) (MeasurableEquiv.measurable _)]
  congr 1
  ext g : 1
  rw [Function.comp_apply, smul_mulVec, smul_smul, ← sqrt_mul (by positivity), div_mul_eq_mul_div, fromCols_mulVec]
  rfl

/-- PAPER. P03 Section 11.1: `‖ζ‖²` is computed exactly, from `τ²`. -/
theorem normSq_zeta (hd : Data B τ2) (h : ψ.Valid) (w : Fin ψ.k → K) :
    ‖ψ.zeta B τ2 w‖ ^ 2 = re (τ2 * quad (ψ.gram B τ2)⁻¹ w) := by
  rw [Sp.normSq_eq (posDef_G hd h), zeta, Sp.co_of, quad_smul_vec, sq_sqrt hd.re_pos.le, map_mul, ← quad_map, G,
    Matrix.inv_map_ringHom]
  rfl

/-- PAPER. P03 Section 11.1: `‖ĝ‖²` is computed exactly. -/
theorem normSq_row (hd : Data B τ2) (h : ψ.Valid) (g : Fin ψ.k → K) :
    ‖ψ.row B τ2 g‖ ^ 2 = re (quad (ψ.gram B τ2) g) := by
  rw [row, Sp.normSq_row (posDef_G hd h), ← quad_map]
  rfl

/-- PAPER. P03 Section 11.1: `⟪ĝ, ζ⟫²` is computed exactly, from `τ²`. -/
theorem sq_inner_row_zeta (hd : Data B τ2) (h : ψ.Valid) (g w : Fin ψ.k → K) :
    ⟪ψ.row B τ2 g, ψ.zeta B τ2 w⟫_ℝ ^ 2 = re (τ2 * (g ⬝ᵥ w) ^ 2) := by
  have inner : ⟪ψ.row B τ2 g, ψ.zeta B τ2 w⟫_ℝ = √(re τ2) * re (g ⬝ᵥ w) := by
    rw [row, Sp.inner_row (posDef_G hd h), zeta, Sp.co_of, dotProduct_smul, smul_eq_mul, RingHom.map_dotProduct]
    rfl
  rw [inner, mul_pow, sq_sqrt hd.re_pos.le, map_mul, map_pow]

/-- PAPER. P03 Section 11.1: `‖c̃_j‖²` is computed exactly. -/
theorem normSq_gs (hd : Data B τ2) (h : ψ.Valid) (j : Fin ψ.k) :
    ‖gramSchmidt ℝ (Sp.c (ψ.G B τ2)) j‖ ^ 2 = re (gsSq (ψ.gram B τ2) j) := by
  rw [Sp.normSq_gs (posDef_G hd h), G, gsSq_map]

theorem measurable_point : Measurable fun p : ψ.V B τ2 × (Fin (n - ψ.k) → ℝ) => ψ.point B (Sp.co p.1) p.2 :=
  (continuous_point.comp (Sp.continuous_co.prodMap continuous_id)).measurable

theorem isAccept_point (ha : IsAcceptanceFunction a) (x : ψ.V B τ2) : IsAcceptanceFunction fun z =>
    a (ψ.point B (Sp.co x) z) :=
  ha.comp (g := ψ.point B (Sp.co x)) (continuous_point.comp (.prodMk_right _)).measurable

/-- `a_ψ` is an acceptance function on `V_ψ / ℤ^k`: a translation of `x` by a vector of `ℤ^k` adds a vector of `L`. -/
theorem isAcceptOn_acc (h : ψ.Valid) (ha : IsAcceptOn (latK B) a) : IsAcceptOn (ψ.Z B τ2) (ψ.acc B τ2 a) where
  toIsAcceptanceFunction := (ha.comp measurable_point).integral_right _
  per y hy x := by
    choose w hw using Sp.mem_lat_e.1 hy
    refine integral_congr_ae (.of_forall fun z => ?_)
    have e : glue ψ.k (Sp.co (x + y)) z = glue ψ.k (Sp.co x) z + fun i => ((glue ψ.k w 0 i : ℤ) : ℝ) := by
      ext i
      simp only [glue, Pi.add_apply, map_add]
      split <;> simp [hw]
    simp only [point_eq, e, mulVec_add, WithLp.toLp_add]
    exact ha.per _ (latM_prim (B := B) h ▸ mem_latM_iff_mulVec.2 ⟨_, rfl⟩) _

/-- The Fourier coefficient of `a_ψ` at `∑ m_j c_j` is that of `a` at `∑ m_j d_j`. -/
private theorem coef_acc (hd : Data B τ2) (h : ψ.Valid) (ha : IsAcceptOn (latK B) a) (x : Fin ψ.k → ℤ) :
    coef (ψ.Z B τ2) (ψ.acc B τ2 a) (∑ j, x j • Sp.c _ j) = coef (latK B) a (∑ j, x j • ψ.d B j) := by
  have hG : (ψ.G B τ2).PosDef := posDef_G hd h
  obtain ⟨b, hb, hb'⟩ := exists_basis hd h
  have he : ψ.Z B τ2 = spannedLattice (Sp.basisE _) := congrArg spannedLattice Sp.coe_basisE.symm
  have hc : ∑ j, x j • Sp.c _ j ∈ dual (ψ.Z B τ2) := Sp.dual_e hG ▸
    Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  have hm : ∑ j, x j • ψ.d B j ∈ dual (latK B) := Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (d_mem hd h j)
  have hacc : IsAcceptOn (ψ.Z B τ2) (ψ.acc B τ2 a) := isAcceptOn_acc h ha
  rw [he] at hc hacc ⊢
  rw [← hb] at hm ha ⊢
  have hF : Measurable fun y => a (b.equivFun.symm y) * chr (∑ j, x j • ψ.d B j) (b.equivFun.symm y) := by
    have ma : Measurable a := ha.measurable
    have mb : Measurable b.equivFun.symm := b.equivFunL.symm.continuous.measurable
    fun_prop
  rw [coef_eq_cube _ hacc.measurable hacc.per hc, coef_eq_cube b ha.measurable ha.per hm, ← map_glue ψ.le,
    integral_map continuous_glue.aemeasurable hF.aestronglyMeasurable, integral_prod]
  · refine integral_congr_ae (.of_forall fun y => ?_)
    simp only [chr, hb', Sp.basisE_symm, acc, Sp.co_of, point_eq, sum_inner, ← Int.cast_smul_eq_zsmul ℝ,
      real_inner_smul_left, inner_d hd h, Sp.inner_c hG, glue_castLE, integral_mul_const, integral_complex_ofReal]
  · refine .of_bound (hF.comp measurable_glue).aestronglyMeasurable 1 (.of_forall fun p => ?_)
    simpa using ha.abs_le _

/-- Equation 6.1 for `a_ψ` on `V_ψ / ℤ^k`. -/
private theorem hasSum_A (hd : Data B τ2) (h : ψ.Valid) (ha : IsAcceptOn (latK B) a) :
    HasSum (fun x : Fin ψ.k → ℤ => coef (latK B) a (∑ j, x j • ψ.d B j) * exp (-π * quad (ψ.G B τ2) fun j => x j))
      (ψ.A B τ2 a) := by
  have hG : (ψ.G B τ2).PosDef := posDef_G hd h
  have hacc : IsAcceptOn (ψ.Z B τ2) (ψ.acc B τ2 a) := isAcceptOn_acc h ha
  have fourier := hasSum_coef (Λ := ψ.Z B τ2) Sp.spans_e hacc.measurable hacc.abs_le hacc.per one_pos
  rw [sqrt_one, Z, Sp.dual_e hG] at fourier
  obtain ⟨e, he⟩ := Sp.exists_isometry_int hG
  convert e.toEquiv.hasSum_iff.2 fourier using 2 with x
  change _ = coef (ψ.Z B τ2) _ (e x : ψ.V B τ2) * (exp (-π * 1 * ‖e x‖ ^ 2) : ℝ)
  rw [(he x).1, (he x).2, sq_sqrt (Sp.normSq_row hG _ ▸ sq_nonneg _), mul_one, coef_acc hd h ha]
  rfl

/-- For `k = n` and the empty matrix `W`, (Covariance) gives a point with the distribution `ν_τ`. -/
private theorem A_eq_of_nil (hd : Data B τ2) (h : ψ.Valid) (ha : IsAcceptOn (latK B) a) (hk : ψ.k = n) (hW : ψ.W = []) :
    ψ.A B τ2 a = ∫ z, a z ∂gaussianMeasure _ √(re τ2) := by
  have : IsEmpty (Fin ψ.W.length) := by simp [hW]
  have all (c : ℝ) (g z) : glue ψ.k (c • ((ψ.D B).map re)ᵀ *ᵥ g) z = c • ((ψ.dAll B).map re)ᵀ *ᵥ g :=
    funext fun i => dite_eq_left (i.2.trans_eq hk.symm)
  have point (c : ℝ) (g g' z) :
      ψ.point B (c • (((ψ.D B).map re)ᵀ *ᵥ g + (ψ.Wm.map re)ᵀ *ᵥ g')) z = c • WithLp.toLp 2 g := by
    rw [Subsingleton.elim g' 0, mulVec_zero, add_zero, point_eq, all, mulVec_smul, mulVec_mulVec,
      mul_eq_one_comm.1 (dAll_mul_prim hd h), one_mulVec, WithLp.toLp_smul]
  rw [A, ← sqrt_one, ← covariance hd h one_pos,
    integral_map (by fun_prop) (isAcceptOn_acc h ha).measurable.aestronglyMeasurable, gaussianMeasure,
    ← map_pi_eq_stdGaussian, Measure.map_map (by fun_prop) (by fun_prop),
    integral_map (by fun_prop) ha.measurable.aestronglyMeasurable]
  simp only [acc, Sp.co_of, point, integral_const, probReal_univ, one_smul, one_mul, sqrt_div hd.re_pos.le]
  exact (integral_fun_fst fun g => a ((√(re τ2) / √(2 * π)) • WithLp.toLp 2 g)).trans (by simp)

/-- PAPER. P03 Lemma 8.3, with `τ2 = τ²`. -/
theorem frame (hd : Data B τ2) (h : ψ.Valid) (ha : IsAcceptOn (latK B) a) :
    IsAcceptOn (ψ.Z B τ2) (ψ.acc B τ2 a) ∧ mean (ψ.Z B τ2) (ψ.acc B τ2 a) = mean (latK B) a ∧
      HasSum (fun x : Fin ψ.k → ℤ => coef (latK B) a (∑ j, x j • ψ.d B j) * exp (-π * quad (ψ.G B τ2) fun j => x j))
        (ψ.A B τ2 a) ∧
      (ψ.k = n → ψ.W = [] → ψ.A B τ2 a = ∫ z, a z ∂gaussianMeasure _ √(re τ2)) :=
  ⟨isAcceptOn_acc h ha, by simpa [coef_zero] using coef_acc hd h ha 0, hasSum_A hd h ha, A_eq_of_nil hd h ha⟩

private theorem exists_isometry {Γ Γ' : Matrix (Fin k) (Fin k) ℝ} (hΓ : Γ.PosDef) (hΓ' : Γ'.PosDef)
    {U : Matrix (Fin k) (Fin k) ℤ} (hU : IsUnit U.det) (eΓ : Γ' = (U.map (↑))ᵀ * Γ * U.map (↑)) :
    ∃ e : Sp Γ ≃ₗᵢ[ℝ] Sp Γ', (∀ x, Sp.co (e x) = (U.map (↑))ᵀ *ᵥ Sp.co x) ∧
      linearImage e.toLinearEquiv.toLinearMap (spannedLattice (Sp.e Γ)) = spannedLattice (Sp.e Γ') ∧
      linearImage e.toLinearEquiv.toLinearMap (spannedLattice (Sp.c Γ)) = spannedLattice (Sp.c Γ') := by
  have hR : IsUnit (U.map (↑) : Matrix _ _ ℝ).det := isUnit_det_map (Int.castRingHom ℝ) hU
  have hL : latM (U.map (↑))ᵀ = latM (1 : Matrix (Fin k) (Fin k) ℝ) := by
    rw [← latM_mul_unit 1 (R := Uᵀ) (by rwa [det_transpose]), Matrix.one_mul]
    rfl
  generalize (U.map (↑) : Matrix _ _ ℝ) = R at *
  have hT : IsUnit Rᵀ.det := by rwa [det_transpose]
  let e : Sp Γ ≃ₗᵢ[ℝ] Sp Γ' :=
    { toLinearEquiv := Sp.co ≪≫ₗ Rᵀ.toLinearEquiv' (invertibleOfIsUnitDet _ hT) ≪≫ₗ Sp.of _
      norm_map' x := by
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), Sp.normSq_eq hΓ, Sp.normSq_eq hΓ']
        change quad _ (Rᵀ *ᵥ Sp.co x) = _
        rw [eΓ, Matrix.mul_inv_rev, Matrix.mul_inv_rev, quad_apply, quad_apply, mulVec_mulVec, Matrix.mul_assoc,
          nonsing_inv_mul_cancel_right _ _ hT, mulVec_transpose, ← dotProduct_mulVec, mulVec_mulVec,
          mul_nonsing_inv_cancel_left _ _ hR] }
  have hZ (x) : e x ∈ spannedLattice (Sp.e Γ') ↔ x ∈ spannedLattice (Sp.e Γ) := by
    have inj : Function.Injective Rᵀ.mulVec := mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det _).2 hT)
    have mem := SetLike.ext_iff.1 hL (WithLp.toLp 2 (Rᵀ *ᵥ Sp.co x))
    simp only [mem_latM_iff_mulVec, one_mulVec, inj.eq_iff] at mem
    simp only [Sp.mem_lat_e, Classical.skolem, ← funext_iff]
    exact mem.symm
  have key {X X' : Submodule ℤ _} (H : ∀ x, e x ∈ X' ↔ x ∈ X) : linearImage e.toLinearEquiv.toLinearMap X = X' := by
    refine le_antisymm ?_ fun y hy => ⟨e.symm y, (H _).1 (by simpa using hy), e.apply_symm_apply y⟩
    rintro _ ⟨x, hx, rfl⟩
    exact (H x).2 hx
  refine ⟨e, fun _ => rfl, key hZ, key fun x => ?_⟩
  rw [← Sp.dual_e hΓ, ← Sp.dual_e hΓ', mem_dual, mem_dual, Sp.spans_e.top, Sp.spans_e.top, e.surjective.forall]
  simp only [Submodule.mem_top, e.inner_map_map, hZ]

/-- PAPER. P03 (Change of basis, before Lemma 8.4): `x ↦ U'ᵀ x` is an isometry that maps `ℤ^k`, `M_ψ`, `a_ψ` to `ℤ^k`,
`M_ψ'`, `a_ψ'`. -/
theorem exists_change (hd : Data B τ2) (h : ψ.Valid) {U' : Matrix (Fin ψ.k) (Fin ψ.k) ℤ} (hU : IsUnit U'.det) :
    ∃ e : ψ.V B τ2 ≃ₗᵢ[ℝ] (ψ.change U').V B τ2, (∀ x, Sp.co (e x) = (U'.map (↑))ᵀ *ᵥ Sp.co x) ∧
      linearImage e.toLinearEquiv.toLinearMap (ψ.Z B τ2) = (ψ.change U').Z B τ2 ∧
      linearImage e.toLinearEquiv.toLinearMap (ψ.M B τ2) = (ψ.change U').M B τ2 ∧
      ∀ a x, (ψ.change U').acc B τ2 a (e x) = ψ.acc B τ2 a x := by
  have cast : ((U'.map (↑) : Matrix _ _ K)ᵀ * ψ.gram B τ2 * (U'.map (↑) : Matrix _ _ K)).map re =
      (U'.map (↑) : Matrix _ _ ℝ)ᵀ * ψ.G B τ2 * (U'.map (↑) : Matrix _ _ ℝ) := by
    rw [Matrix.map_mul, Matrix.map_mul, transpose_map, re_intCast, G]
  have eG := (congrArg (Matrix.map · re) (gram_change U')).trans cast
  obtain ⟨e, he, hZ, hM⟩ := exists_isometry (k := ψ.k) (Γ' := (ψ.change U').G B τ2) (posDef_G hd h)
    (posDef_G (ψ := ψ.change U') hd (h.change hU)) hU eG
  refine ⟨e, he, hZ, hM, fun a x => integral_congr_ae (.of_forall fun (z : Fin (n - ψ.k) → ℝ) => ?_)⟩
  refine congrArg (fun y => a (WithLp.toLp 2 (B.map re *ᵥ y))) ?_
  have hE : IsUnit (extend n U').det := isUnit_of_mul_isUnit_right (by simpa [Valid, change] using h.change hU)
  have eU : ((ψ.U * extend n U').map (↑) : Matrix _ _ ℝ) = ψ.U.map (↑) * (extend n U').map (↑) :=
    Matrix.map_mul (f := Int.castRingHom ℝ)
  change ((ψ.U * extend n U').map (↑) : Matrix _ _ ℝ)⁻¹ᵀ *ᵥ glue ψ.k (Sp.co (e x)) z = _
  rw [he, ← transpose_extend_mulVec ψ.le, mulVec_mulVec, ← transpose_mul, eU, Matrix.mul_inv_rev,
    mul_nonsing_inv_cancel_left ((extend n U').map (↑) : Matrix _ _ ℝ) _ (isUnit_det_map (Int.castRingHom ℝ) hE)]

/-- PAPER. P03 (Change of basis, before Lemma 8.4): `A(ψ') = A(ψ)`. -/
theorem A_change (hd : Data B τ2) (h : ψ.Valid) (ha : IsAcceptOn (latK B) a) {U' : Matrix (Fin ψ.k) (Fin ψ.k) ℤ}
    (hU : IsUnit U'.det) : (ψ.change U').A B τ2 a = ψ.A B τ2 a := by
  obtain ⟨e, -, -, -, he⟩ := exists_change hd h hU
  rw [A, A, ← gaussianMeasure_map_isometry e, integral_map e.continuous.aemeasurable
    (isAcceptOn_acc (h.change hU) ha).measurable.aestronglyMeasurable]
  simp only [he a]

end Rep

end QL.P03
