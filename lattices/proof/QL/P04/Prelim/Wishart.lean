/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P04.Prelim.Basic
import QL.Gauss.RandomMatrix.Singular
import QL.LinAlg.Tensor.Two
import QL.LinAlg.Matrix.Select
public import QL.Comb.Fun

/-! # Paper 4, Sections 2.1 and 2.3: Gaussian vectors and Wishart matrices -/

public section

namespace QL.P04

open MeasureTheory ProbabilityTheory Matrix Real
open scoped MatrixOrder Kronecker

variable {ι κ ρ ρ' : Type} [Fintype ι] [Fintype κ] [Fintype ρ] [Fintype ρ'] [DecidableEq ι] [DecidableEq κ]

instance (H : Matrix ι ι ℝ) : IsProbabilityMeasure (rows ρ H) := by unfold rows; infer_instance
instance : IsProbabilityMeasure (gaussMat ρ ι) := by unfold gaussMat; infer_instance
instance (R : ℕ) (H : Matrix ι ι ℝ) : IsProbabilityMeasure (wishartLaw R H) := by unfold wishartLaw; infer_instance

/-! ## Gaussian vectors -/

/-- `D_√Σ` has the density `det(Σ)^(-1/2) ρ_√Σ`. -/
theorem normal_density {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    normalVec S = volume.withDensity fun y => .ofReal ((√S.det)⁻¹ * rhoM S y) := by
  simp only [normalVec_eq_withDensity hS, rhoM, inv_mul_eq_div]

/-! ## Matrices with independent Gaussian rows -/

private theorem rows_vec [DecidableEq ρ] {H : Matrix ι ι ℝ} (hH : H.PosSemidef) :
    (rows ρ H).map vec = normalVec ((1 : Matrix ρ ρ ℝ) ⊗ₖ H) := by
  refine eq_normalVec (PosSemidef.one.kronecker hH) fun t => ?_
  have split (Z : ρ → ι → ℝ) : Complex.exp ((t ⬝ᵥ vec (of Z) : ℝ) * Complex.I) =
      ∏ r, Complex.exp (((fun i => t (r, i)) ⬝ᵥ Z r : ℝ) * Complex.I) := by
    simp [dotProduct, vec, Fintype.sum_prod_type, Finset.sum_mul, Complex.exp_sum]
  rw [integral_map (by fun_prop) (Measurable.aestronglyMeasurable (by fun_prop)), rows,
    integral_map (by fun_prop) (Measurable.aestronglyMeasurable (by fun_prop))]
  simp only [split]
  rw [integral_fintype_prod_eq_prod (f := fun r x => Complex.exp (((fun i => t (r, i)) ⬝ᵥ x : ℝ) * Complex.I))]
  simp only [integral_cexp_normalVec hH, ← Complex.ofReal_prod, ← Real.exp_sum, Finset.sum_neg_distrib,
      ← Finset.sum_div]
  simp [quad_apply, dotProduct, mulVec, Fintype.sum_prod_type, one_apply, Finset.sum_ite_eq]

/-- The entries of a matrix with independent rows have the squared width `I ⊗ H`. -/
theorem rows_eq_map_tmat [DecidableEq ρ] {H : Matrix ι ι ℝ} (hH : H.PosSemidef) :
    rows ρ H = (normalVec ((1 : Matrix ρ ρ ℝ) ⊗ₖ H)).map Matrix.ofPairs := by
  rw [← rows_vec hH, Measure.map_map (by fun_prop) (by fun_prop)]
  exact Measure.map_id.symm

theorem gaussMat_eq_rows : gaussMat ρ ι = rows ρ 1 := by
  classical
  rw [rows_eq_map_tmat PosSemidef.one, one_kronecker_one, normalVec_one, gaussMat]

theorem rows_map {H : Matrix ι ι ℝ} (hH : H.PosSemidef) (E : Matrix κ ι ℝ) :
    (rows ρ H).map (· * Eᵀ) = rows ρ (E * H * Eᵀ) := by
  rw [rows, rows, ← normalVec_map hH, ← Measure.pi_map_pi fun _ => by fun_prop,
    Measure.map_map (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  ext Z r j
  simp [mul_apply, mulVec, dotProduct, mul_comm]

/-- `D_√(s² E Eᵀ)` in the coordinates of the columns of `E`. -/
theorem measurePreserving_rows (s : ℝ) (E : Matrix ι κ ℝ) :
    MeasurePreserving (fun g => Matrix.ofPairs g * Eᵀ) (.pi fun _ : ρ × κ => Common.realGaussian s)
    (rows ρ (s ^ 2 • (E * Eᵀ))) := by
  classical
  have scalar := (PosSemidef.one (n := κ) (R := ℝ)).smul (sq_nonneg s)
  have law := rows_map (ρ := ρ) scalar E
  rw [rows_eq_map_tmat scalar, kronecker_smul, one_kronecker_one, normalVec_smul_one,
    Measure.map_map (by fun_prop) (by fun_prop), Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one] at law
  exact ⟨by fun_prop, law⟩

theorem rows_submatrix {H : Matrix ι ι ℝ} (hH : H.PosSemidef) (e : κ → ι) :
    (rows ρ H).map (·.submatrix id e) = rows ρ (H.submatrix e e) := by
  rw [← submatrix_one_conj, ← rows_map hH]
  congr 1
  ext Z i j
  simp [mul_apply, one_apply]

/-- Invariance under left multiplication by a matrix with orthonormal rows. -/
theorem rows_left [DecidableEq ρ'] {H : Matrix ι ι ℝ} (hH : H.PosSemidef) {U : Matrix ρ' ρ ℝ} (hU : U * Uᵀ = 1) :
    (rows ρ H).map (U * ·) = rows ρ' H := by
  classical
  have h := normalVec_map ((PosSemidef.one (n := ρ)).kronecker hH) (U ⊗ₖ (1 : Matrix ι ι ℝ))
  rw [← kroneckerMap_transpose, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one, hU, transpose_one,
    Matrix.mul_one, Matrix.one_mul] at h
  rw [rows_eq_map_tmat hH, rows_eq_map_tmat hH, ← h, Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop)]
  simp [Function.comp_def, ofPairs_kronecker_mulVec]

theorem gaussMat_transpose : (gaussMat ρ ι).map transpose = gaussMat ι ρ := by
  classical
  have h := normalVec_comp (PosSemidef.one (n := ρ × ι) (R := ℝ)) (Equiv.prodComm ι ρ)
  rw [submatrix_one_equiv, normalVec_one, normalVec_one] at h
  rw [gaussMat, gaussMat, ← h, Measure.map_map (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

/-- The upper and the lower rows are independent. -/
theorem rows_fromRows (H : Matrix ι ι ℝ) :
    ((rows ρ H).prod (rows ρ' H)).map (fun p => fromRows p.1 p.2) = rows (ρ ⊕ ρ') H := by
  rw [rows, rows, rows, ← (measurePreserving_sumPiEquivProdPi_symm fun _ : ρ ⊕ ρ' => normalVec H).map_eq,
    Measure.map_prod_map _ _ (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

private theorem rows_join {ι' : Type} [Fintype ι'] [DecidableEq ι'] {A : Matrix ι ι ℝ} {D : Matrix κ κ ℝ}
    {S : Matrix ι' ι' ℝ} {f : (ι → ℝ) × (κ → ℝ) → ι' → ℝ} (hf : Measurable f)
    (h : ((normalVec A).prod (normalVec D)).map f = normalVec S) :
    ((rows ρ A).prod (rows ρ D)).map (fun p => of fun r => f (p.1 r, p.2 r)) = rows ρ S := by
  have hm : Measurable fun p : Matrix ρ ι ℝ × Matrix ρ κ ℝ => of fun r => f (p.1 r, p.2 r) :=
    .of_eval fun r => hf.comp (measurable_fst.eval.prodMk measurable_snd.eval)
  rw [rows, rows, rows, ← h, ← Measure.pi_map_pi fun _ => hf.aemeasurable,
    Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
    ← (measurePreserving_arrowProdEquivProdArrow _ _ ρ (fun _ => normalVec A) fun _ => normalVec D).map_eq,
    Measure.map_map hm (by fun_prop), Measure.map_map (hm.comp (by fun_prop)) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

theorem rows_add {S₁ S₂ : Matrix ι ι ℝ} (h₁ : S₁.PosSemidef) (h₂ : S₂.PosSemidef) :
    ((rows ρ S₁).prod (rows ρ S₂)).map (fun p => p.1 + p.2) = rows ρ (S₁ + S₂) :=
  rows_join (by fun_prop) (normalVec_add h₁ h₂)

theorem posDef_blocks {H : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ} (hH : H.PosDef) :
    H.toBlocks₁₁.PosDef ∧ H.toBlocks₂₂.PosDef ∧ (schurComplement H).PosDef :=
  ⟨hH.submatrix Sum.inl_injective, hH.submatrix Sum.inr_injective, posDef_schurComplement hH⟩

/-- PAPER. P04 Section 2.3: for `y ∼ D_√Ω`, `X` is the matrix of regression coefficients of `y₂` on `y₁`, and `Ω♭` is
the squared width of the conditional distribution of `y₂`, given `y₁`. -/
theorem normal_regress {Ω : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ} (hΩ : Ω.PosDef) :
    (((normal (op Ω.toBlocks₁₁)).map WithLp.ofLp).prod ((normal (op (schurComplement Ω))).map WithLp.ofLp)).map
      (fun y => Sum.elim y.1 ((regr Ω)ᵀ *ᵥ y.1 + y.2)) = (normal (op Ω)).map WithLp.ofLp := by
  obtain ⟨h₁, -, h₂⟩ := posDef_blocks hΩ
  have image := normalVec_map (h₁.posSemidef.fromBlocks h₂.posSemidef) (shear (regr Ω))
  rw [← (ldl hΩ).1, ← normalVec_blocks h₁.posSemidef h₂.posSemidef,
    Measure.map_map (by fun_prop) (.of_eval fun i => by rcases i with i | i <;> simp <;> fun_prop)] at image
  refine Eq.trans (congrArg (Measure.map · _) (funext fun y => ?_)) image
  simp [shear, fromBlocks_mulVec]

/-- Regression: `Z = (Z₁, Z₂)` with `Z₂ = Z₁ β + Y`, where `Y` is independent of `Z₁` (proof of Lemma 2.8 (b)). -/
theorem rows_regress {H : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ} (hH : H.PosDef) :
    ((rows ρ H.toBlocks₁₁).prod (rows ρ (schurComplement H))).map (fun p =>
      fromCols p.1 (p.1 * regr H + p.2)) = rows ρ H := by
  refine Eq.trans (congrArg (Measure.map · _) (funext fun p => ?_))
    (rows_join (.of_eval fun i => by rcases i with i | i <;> simp <;> fun_prop) (normal_regress hH))
  ext r (i | i)
  · rfl
  · simp [mulVec_transpose, mul_apply, vecMul, dotProduct]

/-- The regression of the first columns on the last ones; the conditional parameter is the Schur complement. -/
theorem rows_regress_sch {H : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ} (hH : H.PosDef) :
    ((rows ρ H.toBlocks₂₂).prod (rows ρ (sch Sum.inl H))).map
      (fun p => fromCols (p.1 * (H.toBlocks₂₂⁻¹ * H.toBlocks₂₁) + p.2) p.1) = rows ρ H := by
  have hs := hH.submatrix (Equiv.sumComm κ ι).injective
  have h := rows_regress (ρ := ρ) hs
  rw [← sch_inr hs, sch_submatrix] at h
  have h' := rows_submatrix (ρ := ρ) hs.posSemidef (Equiv.sumComm ι κ)
  rw [← h, Measure.map_map (by fun_prop) (by fun_prop)] at h'
  refine Eq.trans ?_ (h'.trans (by simp))
  congr 1
  ext p r (j | j) <;> rfl

/-! ## Wishart matrices -/

private theorem ae_linearIndependent {μ : Measure (ρ → ℝ)} [IsProbabilityMeasure μ] (hμ : μ ≪ volume) :
    ∀ n ≤ Fintype.card ρ, ∀ᵐ v ∂Measure.pi fun _ : Fin n => μ, LinearIndependent ℝ v
  | 0, _ => .of_forall fun _ => linearIndependent_empty_type
  | n + 1, hn => by
    have hm : MeasurableSet {v : Fin (n + 1) → ρ → ℝ | LinearIndependent ℝ v} :=
      isOpen_setOfPred_linearIndependent.measurableSet
    have hp := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) 0).symm.comp Measure.measurePreserving_swap
    rw [← hp.map_eq, ae_map_iff hp.aemeasurable hm]
    refine (Measure.ae_prod_iff_ae_ae (hp.measurable hm)).2 ?_
    filter_upwards [ae_linearIndependent hμ n (by omega)] with v hv
    have h0 : volume (Submodule.span ℝ (Set.range v) : Set (ρ → ℝ)) = 0 := Measure.addHaar_submodule _ _ fun e => by
      have := finrank_span_eq_card hv
      rw [e, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at this
      omega
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 (hμ h0)] with x hx
    simpa [MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv] using hv.finCons hx

/-- The columns of a Gaussian matrix with at least as many rows are almost surely linearly independent. -/
private theorem ae_posDef_one (h : Fintype.card ι ≤ Fintype.card ρ) :
    ∀ᵐ Z ∂rows ρ (1 : Matrix ι ι ℝ), (Zᵀ * Z).PosDef := by
  classical
  have hv : normalVec (1 : Matrix ρ ρ ℝ) ≪ volume := normalVec_eq_withDensity (ι := ρ) .one ▸
      withDensity_absolutelyContinuous _ _
  have hp := measurePreserving_piCongrLeft (fun _ : ι => normalVec (1 : Matrix ρ ρ ℝ)) (Fintype.equivFin ι).symm
  rw [← gaussMat_eq_rows, ← gaussMat_transpose, gaussMat_eq_rows, rows, Measure.map_map (by fun_prop) (by fun_prop),
    ← hp.map_eq, Measure.map_map (by fun_prop) (by fun_prop),
    ae_map_iff (by fun_prop) (measurableSet_posDef (by fun_prop))]
  filter_upwards [ae_linearIndependent hv _ h] with v hv
  refine PosDef.conjTranspose_mul_self _ (mulVec_injective_iff.2 ?_)
  convert hv.comp _ (Fintype.equivFin ι).injective using 1
  ext i j
  simp [col, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
  rfl

/-- `Z = G H^(1/2)` with a Gaussian matrix `G` of width 1. -/
theorem rows_eq_map_sqrt {H : Matrix ι ι ℝ} (hH : H.PosSemidef) : rows ρ H = (gaussMat ρ ι).map (· * CFC.sqrt H) := by
  have := rows_map (ρ := ρ) PosSemidef.one (CFC.sqrt H)
  rwa [Matrix.mul_one, hH.sqrt_mul_transpose, transpose_sqrt, ← gaussMat_eq_rows, eq_comm] at this

/-- Definition 2.7 in the words of this file. -/
theorem wishart_eq {R : ℕ} {H : Matrix ι ι ℝ} (hH : H.PosSemidef) :
    wishartLaw R H = (rows (Fin R) H).map fun Z => Zᵀ * Z := by
  rw [rows_eq_map_sqrt hH, Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

/-- PAPER. P04 Definition 2.7 as printed: the rows of `Z` are independent with distribution `D_√H`. -/
theorem wishartLaw_eq {R : ℕ} {H : Matrix ι ι ℝ} (hH : H.PosDef) : wishartLaw R H =
    (Measure.pi fun _ : Fin R => normal (op H)).map fun z => (of fun r => (z r).ofLp)ᵀ * of fun r => (z r).ofLp := by
  rw [wishart_eq hH.posSemidef, rows, normalVec, ← Measure.pi_map_pi fun _ => by fun_prop,
    Measure.map_map (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

private theorem ae_posDef_rows (h : Fintype.card ι ≤ Fintype.card ρ) {H : Matrix ι ι ℝ} (hH : H.PosDef) :
    ∀ᵐ Z ∂rows ρ H, (Zᵀ * Z).PosDef := by
  rw [rows_eq_map_sqrt hH.posSemidef, gaussMat_eq_rows, ae_map_iff (by fun_prop) (measurableSet_posDef (by fun_prop))]
  filter_upwards [ae_posDef_one h] with Z hZ
  simpa [Matrix.mul_assoc] using hZ.conjTranspose_mul_mul_same
    (mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det _).2 hH.isUnit_det_sqrt))

/-- PAPER. P04 Lemma 2.8, implicit in the proof of part (b): `Ω` is singular with probability 0. -/
theorem ae_posDef_wishart {R : ℕ} (hR : Fintype.card ι ≤ R) {H : Matrix ι ι ℝ} (hH : H.PosDef) :
    ∀ᵐ Ω ∂wishartLaw R H, Ω.PosDef := by
  rw [wishart_eq hH.posSemidef, ae_map_iff (by fun_prop) (measurableSet_posDef (f := fun Ω => Ω) (by fun_prop))]
  exact ae_posDef_rows (by simpa) hH

/-- PAPER. P04 Lemma 2.8, part (a), for all `E` and `H ⪰ 0`. -/
theorem wi_image (R : ℕ) {H : Matrix ι ι ℝ} (hH : H.PosSemidef) (E : Matrix κ ι ℝ) :
    (wishartLaw R H).map (fun Ω => E * Ω * Eᵀ) = wishartLaw R (E * H * Eᵀ) := by
  rw [wishart_eq hH, wishart_eq (hH.conj E), ← rows_map hH, Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext Z
  simp [Matrix.mul_assoc]

/-- PAPER. P04 Lemma 2.8, part (a), as printed: for surjective `E` the distribution `𝒲_R(E H Eᵀ)` is one of Definition
2.7. -/
theorem wi_image_of_surjective {R : ℕ} (hR : Fintype.card ι ≤ R) {H : Matrix ι ι ℝ} (hH : H.PosDef) {E : Matrix κ ι ℝ}
    (hE : E.mulVec.Surjective) : Fintype.card κ ≤ R ∧ (E * H * Eᵀ).PosDef ∧
      (wishartLaw R H).map (fun Ω => E * Ω * Eᵀ) = wishartLaw R (E * H * Eᵀ) := by
  have rows : Function.Injective fun v => v ᵥ* E := fun v w same => funext fun i => by
    obtain ⟨x, hx⟩ := hE (Pi.single i 1)
    simpa only [← dotProduct_mulVec, hx, dotProduct_single_one] using congrArg (· ⬝ᵥ x) same
  have card := LinearMap.finrank_le_finrank_of_surjective (f := E.mulVecLin) hE
  rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card] at card
  exact ⟨card.trans hR, hH.conj rows, wi_image R hH.posSemidef E⟩

/-- Lemma 2.8 (a) for a compression. -/
theorem wishart_submatrix (R : ℕ) {H : Matrix ι ι ℝ} (hH : H.PosSemidef) (e : κ → ι) :
    (wishartLaw R H).map (·.submatrix e e) = wishartLaw R (H.submatrix e e) := by
  simpa only [submatrix_one_conj] using wi_image R hH ((1 : Matrix ι ι ℝ).submatrix e id)

/-- Orthonormal columns are completed to an orthogonal matrix. -/
private theorem exists_complement [DecidableEq ρ] (h : Fintype.card ρ = Fintype.card (ι ⊕ κ)) {Q : Matrix ρ ι ℝ}
    (hQ : Qᵀ * Q = 1) : ∃ Q' : Matrix ρ κ ℝ, fromRows Qᵀ Q'ᵀ * (fromRows Qᵀ Q'ᵀ)ᵀ = 1 ∧ Q' * Q'ᵀ = 1 - Q * Qᵀ := by
  obtain ⟨b, hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq (𝕜 := ℝ) (finrank_euclideanSpace.trans h)
    (v := Sum.elim (fun i => WithLp.toLp 2 (Qᵀ i)) 0) (s := Set.range Sum.inl) (by
      rw [orthonormal_iff_ite]
      rintro ⟨_, i, rfl⟩ ⟨_, j, rfl⟩
      simpa [mul_apply, one_apply, PiLp.inner_apply, mul_comm, Subtype.ext_iff] using congrFun₂ hQ i j)
  have e : fromRows Qᵀ (of fun r j => b (.inr j) r)ᵀ = of fun a r => b a r := by
    ext (a | a) r
    · simp [hb _ ⟨a, rfl⟩]
    · rfl
  have orthogonal : fromRows Qᵀ (of fun r j => b (.inr j) r)ᵀ * (fromRows Qᵀ (of fun r j => b (.inr j) r)ᵀ)ᵀ = 1 := by
    rw [e]
    ext a a'
    simpa [mul_apply, one_apply, PiLp.inner_apply, mul_comm] using orthonormal_iff_ite.1 b.orthonormal a a'
  refine ⟨_, orthogonal, eq_sub_of_add_eq' ?_⟩
  simpa [transpose_fromRows, fromCols_mul_fromRows] using (mul_eq_one_comm_of_card_eq _ _ _ h.symm).1 orthogonal

/-- Given `Q`, the matrices `Qᵀ Y` and `Yᵀ (I - Q Qᵀ) Y` are independent (proof of Lemma 2.8 (b)). -/
private theorem rows_split {R : ℕ} (hR : Fintype.card ι ≤ R) {Q : Matrix (Fin R) ι ℝ} (hQ : Qᵀ * Q = 1)
    {D : Matrix κ κ ℝ} (hD : D.PosSemidef) : (rows (Fin R) D).map (fun Y => (Qᵀ * Y, Yᵀ * (1 - Q * Qᵀ) * Y)) =
      (rows ι D).prod (wishartLaw (R - Fintype.card ι) D) := by
  obtain ⟨Q', orthogonal, projection⟩ := exists_complement (κ := Fin (R - Fintype.card ι)) (by simp [hR]) hQ
  have hm : Measurable fun Z : Matrix (ι ⊕ Fin (R - Fintype.card ι)) κ ℝ => (Z.toRows₁, Z.toRows₂ᵀ * Z.toRows₂) := by
    unfold toRows₁ toRows₂; fun_prop
  have h := congrArg (Measure.map fun Z => (Z.toRows₁, Z.toRows₂ᵀ * Z.toRows₂))
    ((rows_left hD orthogonal).trans (rows_fromRows D).symm)
  rw [Measure.map_map hm (by fun_prop), Measure.map_map hm (by fun_prop)] at h
  rw [wishart_eq hD, ← Measure.map_id (μ := rows ι D), Measure.map_prod_map _ _ (by fun_prop) (by fun_prop)]
  convert h using 2
  · funext Y
    simp [← projection, fromRows_mul, Matrix.mul_assoc]
  · funext p
    simp [Prod.map]

omit [Fintype κ] [DecidableEq κ] in
/-- For `Z = (Z₁, Z₁ β + Y)`, `A = Z₁ᵀ Z₁` and `Z₁ = Q A^(1/2)`: `X = β + A^(-1/2) Qᵀ Y` and `Ω♭ = Yᵀ (I - Q Qᵀ) Y`
(proof of Lemma 2.8 (b)). -/
private theorem regr_gram [DecidableEq ρ] {Z₁ : Matrix ρ ι ℝ} (hA : (Z₁ᵀ * Z₁).PosDef) (β : Matrix ι κ ℝ)
    (Y : Matrix ρ κ ℝ) :
    let Ω := (fromCols Z₁ (Z₁ * β + Y))ᵀ * fromCols Z₁ (Z₁ * β + Y)
    let Q := Z₁ * (CFC.sqrt (Z₁ᵀ * Z₁))⁻¹
    Ω.toBlocks₁₁ = Z₁ᵀ * Z₁ ∧ regr Ω = β + (CFC.sqrt (Z₁ᵀ * Z₁))⁻¹ * (Qᵀ * Y) ∧
      schurComplement Ω = Yᵀ * (1 - Q * Qᵀ) * Y := by
  intro Ω Q
  have unit := hA.isUnit_det
  have inverse : (Z₁ᵀ * Z₁)⁻¹ = (CFC.sqrt (Z₁ᵀ * Z₁))⁻¹ * (CFC.sqrt (Z₁ᵀ * Z₁))⁻¹ := by
    rw [← inv_sqrt_mul_transpose hA.posSemidef, transpose_nonsing_inv, transpose_sqrt]
  have transposed : Qᵀ = (CFC.sqrt (Z₁ᵀ * Z₁))⁻¹ * Z₁ᵀ := by rw [transpose_mul, transpose_nonsing_inv, transpose_sqrt]
  have coefficients : (Z₁ᵀ * Z₁)⁻¹ * (Z₁ᵀ * (Z₁ * β + Y)) = β + (Z₁ᵀ * Z₁)⁻¹ * (Z₁ᵀ * Y) := by
    rw [Matrix.mul_add, Matrix.mul_add, ← Matrix.mul_assoc Z₁ᵀ, nonsing_inv_mul_cancel_left _ _ unit]
  have projection : Q * Qᵀ = Z₁ * ((Z₁ᵀ * Z₁)⁻¹ * Z₁ᵀ) := by
    rw [transposed, inverse, Matrix.mul_assoc, Matrix.mul_assoc]
  have cancel : Z₁ᵀ * (Z₁ * ((Z₁ᵀ * Z₁)⁻¹ * (Z₁ᵀ * Y))) = Z₁ᵀ * Y := by
    rw [← Matrix.mul_assoc, mul_nonsing_inv_cancel_left _ _ unit]
  simp only [Ω, regr, schurComplement, transpose_fromCols, fromRows_mul_fromCols, toBlocks_fromBlocks₁₁,
    toBlocks_fromBlocks₁₂,
    toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂, true_and]
  rw [Matrix.mul_assoc _ _ (Z₁ᵀ * _), coefficients, projection]
  refine ⟨by rw [transposed, inverse, Matrix.mul_assoc, Matrix.mul_assoc], ?_⟩
  simp only [transpose_add, transpose_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_one, Matrix.mul_assoc, cancel]
  abel

/-- PAPER. P04 Lemma 2.8, part (b): the joint distribution of `A`, `Ξ = A^(1/2) (X - β)` and `Ω♭` is the product; the
rows of `G (H♭)^(1/2)` are independent with distribution `D_√(H♭)` (`rows_eq_map_sqrt`). In the proof, `Z₁ = Q
A^(1/2)`. -/
theorem wi_regression {R : ℕ} (hR : Fintype.card ι + Fintype.card κ ≤ R) {H : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ}
    (hH : H.PosDef) :
    (wishartLaw R H).map (fun Ω => (Ω.toBlocks₁₁, CFC.sqrt Ω.toBlocks₁₁ * (regr Ω - regr H), schurComplement Ω)) =
      (wishartLaw R H.toBlocks₁₁).prod
        (((gaussMat ι κ).map (· * CFC.sqrt (schurComplement H))).prod
          (wishartLaw (R - Fintype.card ι) (schurComplement H))) := by
  obtain ⟨h₁, -, h₂⟩ := posDef_blocks hH
  let Q (Z₁ : Matrix (Fin R) ι ℝ) := Z₁ * (CFC.sqrt (Z₁ᵀ * Z₁))⁻¹
  have invertible := ae_posDef_rows (ρ := Fin R) (by simpa using le_of_add_le_left hR) h₁
  have orthonormal {Z₁} (hA : (Z₁ᵀ * Z₁).PosDef) : (Q Z₁)ᵀ * Q Z₁ = 1 := by
    simpa only [Q, transpose_mul, transpose_nonsing_inv, transpose_sqrt, Matrix.mul_assoc] using inv_sqrt_conj hA
  have given := MeasurePreserving.skew_product (μa := rows (Fin R) H.toBlocks₁₁) (μc :=
    rows (Fin R) (schurComplement H))
    (f := fun Z₁ => Z₁ᵀ * Z₁) ⟨by fun_prop, rfl⟩ (g := fun Z₁ Y => ((Q Z₁)ᵀ * Y, Yᵀ * (1 - Q Z₁ * (Q Z₁)ᵀ) * Y))
    (by unfold Function.uncurry Q; fun_prop)
    (invertible.mono fun Z₁ hA => rows_split (le_of_add_le_left hR) (orthonormal hA) h₂.posSemidef)
  rw [wishart_eq hH.posSemidef, wishart_eq h₁.posSemidef, ← rows_eq_map_sqrt h₂.posSemidef, ← rows_regress hH,
    Measure.map_map (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop)]
  refine Eq.trans (Measure.map_congr ?_) given.map_eq
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae invertible] with ⟨Z₁, Y⟩ hA
  obtain ⟨block, coefficients, flat⟩ := regr_gram hA (regr H) Y
  simp only [Function.comp, block, coefficients, flat, add_sub_cancel_left, Q,
    mul_nonsing_inv_cancel_left _ _ hA.isUnit_det_sqrt]

omit [DecidableEq ι] in
private theorem posSemidef_of_unit {A : Matrix ι ι ℝ} (hs : A.IsHermitian) (h : ∀ x, x ⬝ᵥ x = 1 → 0 ≤ quad A x) :
    A.PosSemidef := by
  refine .of_dotProduct_mulVec_nonneg hs fun x => ?_
  obtain rfl | hx := eq_or_ne x 0
  · simp
  have h0 := norm₂_pos hx
  have := h _ (dot_self_inv_norm₂_smul h0)
  rw [quad_smul_vec] at this
  exact nonneg_of_mul_nonneg_right this (by positivity)

/-- PAPER. P04 Lemma 2.8, part (c), from `2π Ω = H^(1/2) gᵀ g H^(1/2)` for a standard normal matrix `g`. -/
theorem wi_norm {R : ℕ} (hR : Fintype.card ι ≤ R) {H : Matrix ι ι ℝ} (hH : H.PosDef) {t : ℝ} (ht : 0 ≤ t) :
    (wishartLaw R H).real {Ω | ¬(2 * π) • Ω ≤ (√R + √(Fintype.card ι) + t) ^ 2 • H} ≤ exp (-t ^ 2 / 2) ∧
    (√(Fintype.card ι) + t ≤ √R →
      (wishartLaw R H).real {Ω | ¬(√R - √(Fintype.card ι) - t) ^ 2 • H ≤ (2 * π) • Ω} ≤ exp (-t ^ 2 / 2)) := by
  obtain rfl | ht := ht.eq_or_lt
  · simp [measureReal_le_one]
  cases isEmpty_or_nonempty ι with
  | inl _ => simp [Subsingleton.elim _ (0 : Matrix ι ι ℝ), Real.exp_nonneg]
  | inr _ =>
  obtain ⟨largest, smallest⟩ := gaussianSingular R (Fintype.card ι) Fintype.card_pos hR t ht
  let E := (CFC.sqrt ((2 * π)⁻¹ • H)).submatrix id (Fintype.equivFin ι).symm
  have factor : H = (2 * π) • (E * Eᵀ) := by
    rw [transpose_submatrix, submatrix_mul_equiv, (hH.posSemidef.smul (by positivity)).sqrt_mul_transpose,
      submatrix_id_id, smul_inv_smul₀ two_pi_pos.ne']
  clear_value E
  let F (g : Fin R × Fin (Fintype.card ι) → ℝ) := E * ((Matrix.ofPairs g)ᵀ * Matrix.ofPairs g) * Eᵀ
  have hF : Measurable F := by fun_prop
  have hw : wishartLaw R H = (Measure.pi fun _ => gaussianReal 0 1).map F := by
    rw [wishart_eq hH.posSemidef, factor, ← sq_sqrt two_pi_pos.le, ← (measurePreserving_rows _ E).map_eq,
      realGaussian_sqrt_two_pi, Measure.map_map (by fun_prop) (by fun_prop)]
    simp only [F, Function.comp_def, transpose_mul, transpose_transpose, Matrix.mul_assoc]
  have conj (g) (c s : ℝ) (h : ∀ x, x ⬝ᵥ x = 1 → 0 ≤ s * (c - ∑ i, (∑ j, g (i, j) * x j) ^ 2)) :
      (s • (c • H - (2 * π) • F g)).PosSemidef := by
    have := (posSemidef_of_unit (A :=
      s • (c • 1 - (Matrix.ofPairs g)ᵀ * Matrix.ofPairs g)) (by simp [IsHermitian]) fun x hx => by
      convert h x hx using 1
      rw [map_smul, Pi.smul_apply, quad_apply, sub_mulVec, dotProduct_sub, smul_mulVec, one_mulVec, dotProduct_smul, hx,
        ← mulVec_mulVec,
        dotProduct_mulVec, vecMul_transpose]
      simp [mulVec, dotProduct, Matrix.ofPairs, sq]).conj E |>.smul two_pi_pos.le
    convert this using 1
    simp only [F, factor, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, smul_sub,
      smul_comm (2 * π)]
  have hm {f g : Matrix ι ι ℝ → Matrix ι ι ℝ} (hf : Measurable f) (hg : Measurable g) :
      MeasurableSet {Ω | ¬f Ω ≤ g Ω} :=
    (measurableSet_loewner hf hg).compl
  rw [hw, map_measureReal_apply hF (hm (by fun_prop) (by fun_prop)),
    map_measureReal_apply hF (hm (by fun_prop) (by fun_prop))]
  refine ⟨(measureReal_mono fun g hg => ?_).trans largest.le,
    fun h => (measureReal_mono fun g hg => ?_).trans smallest.le⟩
  · by_contra hn
    refine hg (le_iff.2 ((one_smul ℝ _).subst (conj g _ 1 fun x hx => ?_)))
    have := not_le.1 (not_and.1 (not_exists.1 hn x) (by simpa [dotProduct, sq] using hx))
    rw [one_mul, sub_nonneg]
    exact (Real.sqrt_le_iff.1 this.le).2
  · by_contra hn
    refine hg (le_iff.2 (((neg_one_smul ℝ _).trans (neg_sub _ _)).subst (conj g _ (-1) fun x hx => ?_)))
    have := not_le.1 (not_and.1 (not_exists.1 hn x) (by simpa [dotProduct, sq] using hx))
    rw [neg_one_mul, neg_sub, sub_nonneg]
    exact (Real.le_sqrt (by linarith) (by positivity)).1 this.le

/-- PAPER. P04 Section 3.4: by Lemma 2.8 (b), the Schur complement onto a block is a Wishart matrix. -/
theorem wishart_sch {R : ℕ} (hR : Fintype.card ι ≤ R) {H : Matrix ι ι ℝ} (hH : H.PosDef) {e : κ → ι}
    (he : e.Injective) :
    (wishartLaw R H).map (sch e) = wishartLaw (R - (Fintype.card ι - Fintype.card κ)) (sch e H) := by
  let σ := othersFirst he
  have hσ {Ω : Matrix ι ι ℝ} (h : Ω.PosDef) : schurComplement (Ω.submatrix σ σ) = sch e Ω :=
    (sch_eq_schurComplement h σ).symm
  have hc := Fintype.card_congr σ
  rw [Fintype.card_sum] at hc
  have h := congrArg (Measure.map (Prod.snd ∘ Prod.snd)) (wi_regression (hc.trans_le hR) (hH.submatrix σ.injective))
  rw [← wishart_submatrix R hH.posSemidef, Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop), ← Measure.map_map measurable_snd measurable_snd, Measure.map_snd_prod,
    measure_univ, one_smul, Measure.map_snd_prod, measure_univ, one_smul, hσ hH] at h
  rw [← hc, Nat.add_sub_cancel, ← h]
  exact Measure.map_congr ((ae_posDef_wishart hR hH).mono fun Ω h => (hσ h).symm)

end QL.P04
