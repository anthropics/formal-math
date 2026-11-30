/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P04.Prelim.Basic
import QL.LinAlg.Hermite.Basic
import Mathlib.LinearAlgebra.LinearIndependent.BaseChange
import Mathlib.MeasureTheory.Function.Floor
import QL.LinAlg.Hermite.Algorithm
import QL.Lattice.Euclid.Sub.Submodular
import QL.Lattice.Reduce.Gram.FullRank
public import QL.Lattice.Euclid.Tensor
import QL.Lattice.Filtration.Polygon
import QL.Lattice.Smoothing.Smooth
import QL.Lattice.Reduce.Gram.Profile
import QL.LinAlg.Span.Basic
import QL.LinAlg.Saturated.Integer
import QL.Lattice.Gauss.Op.Modulo
import QL.Lattice.Euclid.Integer.Columns
import QL.Lattice.Euclid.Flag.Complete
import QL.Lattice.Euclid.Flag.Triangular
import QL.Lattice.Reduce.Reduced
import QL.Lattice.Reduce.LLL.Run
import QL.Prob.Measure.Interval
public import QL.LinAlg.Gram.Definite
import QL.LinAlg.Euclid.Numbers
public import QL.Lattice.Gauss.Op.Matrix

/-! # Paper 4, Sections 2.1 and 2.2: lattices, smoothing, normalized determinants -/

public section

namespace QL.P04

open InnerProductSpace (gramSchmidt)
open Euclid MeasureTheory ProbabilityTheory Matrix Real
open scoped MatrixOrder

variable {ι κ : Type} [Fintype ι] [Fintype κ]
  {F F' : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [NormedAddCommGroup F']
  [InnerProductSpace ℝ F'] [FiniteDimensional ℝ F'] {L : Submodule ℤ F}

/-- The normalized determinant of the lattice with the basis `v`. -/
theorem nd_span [DecidableEq ι] {v : ι → F} (hv : LinearIndependent ℝ v) :
    normalizedDet (.span ℤ (Set.range v)) = ndG (gram ℝ v) := by
  rw [normalizedDet, ndG, (isBasis_spannedLattice hv).latticeRank_eq_card, ← IsBasis.covol_sq ⟨hv, rfl⟩,
    spannedLattice, ← rpow_natCast,
    ← rpow_mul (isLat_span hv).covol_pos.le]
  congr 1
  push_cast
  rw [one_div, mul_inv, mul_inv_cancel_left₀ two_ne_zero]

/-- PAPER. P04 Fact 2.1, first assertion. -/
theorem fact_sums_mass (h : IsDiscreteLattice L) (full : linearSpan L = ⊤) {S : F →L[ℝ] F}
    (hS : Operator.IsPositiveDefinite S) {ε : ℝ}
    (smooth : Smooths S ε L) (c : F) :
    ∃ ϑ : ℝ, |ϑ| ≤ ε ∧ ∑' w : L, rhoOp S (w + c) = (1 + ϑ) * √S.det / covolume L := by
  simpa only [mul_div_assoc] using! (poissonSum_op h full hS).exists_eq ((flatOp_eq_sub_one h hS).ge.trans smooth) c

/-- PAPER. P04 Fact 2.1, second assertion. -/
theorem fact_sums_class [MeasurableSpace F] [BorelSpace F] (h : IsDiscreteLattice L) (full : linearSpan L = ⊤)
    {S : F →L[ℝ] F} (hS : Operator.IsPositiveDefinite S) {ε : ℝ} (smooth : Smooths S ε L) (c : F) :
    (((normal S).map (c + ·)).map (pr L)).totalVariation (Euclid.haar L) ≤ ε / 2 :=
  have : DiscreteTopology L := h
  have : IsZLattice ℝ L := ⟨full⟩
  (tv_normal_map_pr_le hS c).trans (div_le_div_of_nonneg_right smooth zero_le_two)

/-- PAPER. P04 Section 2.1: for `Σ = s² I`, `√Σ ≥ η_ε(L)` means that `s` is at least the smoothing parameter. -/
theorem smooths_iff (h : IsDiscreteLattice L) {s ε : ℝ} (hs : 0 < s) (hε : 0 < ε) :
    Smooths (s ^ 2 • 1) ε L ↔ smoothingParameter ε L ≤ s := by
  rw [← flatness_le_iff h hs hε, flatness, one_div, ← flatOp_smul_one]
  rfl

/-- PAPER. P04 Lemma 2.4, part (a), first assertion. -/
theorem nd_mink (h : IsDiscreteLattice L) (h0 : L ≠ ⊥) :
    successiveMinimum L 1 / √(latticeRank L) ≤ minNormalizedDet L ∧ minNormalizedDet L ≤ successiveMinimum L 1 :=
  h.minNormalizedDet_mem_Icc h0

/-- A map that decreases no norm on the span of `L` does not decrease the minimum normalized determinant. -/
theorem dmin_le_img (h : IsDiscreteLattice L) (P : F →ₗ[ℝ] F') (hP : ∀ x ∈ linearSpan L, ‖x‖ ≤ ‖P x‖) :
    minNormalizedDet L ≤ minNormalizedDet (linearImage P L) := by
  obtain ⟨_, expands⟩ := Distorts.exists_of_lower one_pos (by simpa using hP)
  simpa using (expands.biLipschitz h).le_minNormalizedDet

/-- PAPER. P04 Lemma 2.4, part (a), second assertion. -/
theorem nd_expand (h : IsDiscreteLattice L) {P : F →L[ℝ] F'} (hP : 1 ≤ P.adjoint ∘L P) :
    minNormalizedDet L ≤ minNormalizedDet (linearImage P.toLinearMap L) := by
  refine dmin_le_img h _ fun x _ => le_of_sq_le_sq ?_ (norm_nonneg _)
  have forms := Operator.qf_mono hP x
  rwa [Operator.qf_one, Operator.qf_eq, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
    real_inner_self_eq_norm_sq] at forms

omit [Fintype ι] [Fintype κ] in
theorem tens_eq (L : Submodule ℤ (EuclideanSpace ℝ ι)) (L' : Submodule ℤ (EuclideanSpace ℝ κ)) :
    tensorProduct L L' = tensorBy (vecTensor ι κ) L L' := rfl

theorem isLat_tens {L : Submodule ℤ (EuclideanSpace ℝ ι)} {L' : Submodule ℤ (EuclideanSpace ℝ κ)}
    (h : IsDiscreteLattice L) (h' : IsDiscreteLattice L') :
    IsDiscreteLattice (tensorProduct L L') ∧ latticeRank (tensorProduct L L') = latticeRank L * latticeRank L' :=
  ⟨isTensor_vecTensor.isLat_tensorBy h h', isTensor_vecTensor.rk_tensorBy h h'⟩

omit [Fintype ι] [Fintype κ] in
theorem tens_mono {L₁ L₂ : Submodule ℤ (EuclideanSpace ℝ ι)} {L₁' L₂' : Submodule ℤ (EuclideanSpace ℝ κ)} (h : L₁ ≤ L₂)
    (h' : L₁' ≤ L₂') : tensorProduct L₁ L₁' ≤ tensorProduct L₂ L₂' := tensorBy_mono (t := vecTensor ι κ) h h'

/-- PAPER. P04 Lemma 2.4, part (b). -/
theorem nd_tensor {L : Submodule ℤ (EuclideanSpace ℝ ι)} {L' : Submodule ℤ (EuclideanSpace ℝ κ)}
    (h : IsDiscreteLattice L) (h0 : L ≠ ⊥) (h' : IsDiscreteLattice L') (h0' : L' ≠ ⊥) :
    normalizedDet (tensorProduct L L') = normalizedDet L * normalizedDet L' :=
  isTensor_vecTensor.nd_tensorBy h h' h0 h0'

theorem IsReduced.gsSq_le {n : ℕ} {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {Γ : Matrix (Fin n) (Fin n) K} (h : IsReduced Γ) {j i : Fin n} (hji : j ≤ i) :
    gsSq Γ j ≤ 2 ^ ((i : ℕ) - j) * gsSq Γ i :=
  le_two_pow_mul_of_succ (fun i j e => by linarith [h.siegel i j e]) hji

/-- PAPER. P04 Lemma 2.4, part (d). -/
theorem nd_gs {r : ℕ} (hr : 1 ≤ r) {b : Fin r → F} (basis : IsBasis b L) :
    ⨅ i, ‖gramSchmidt ℝ b i‖ ≤ minNormalizedDet L ∧
      (IsReduced (gram ℝ b) → ∀ i, 2 ^ (-((r : ℝ) - 1) / 4) * minNormalizedDet L ≤ ‖gramSchmidt ℝ b i‖) := by
  have h := basis.isLat
  have h0 : L ≠ ⊥ := h.one_le_rk_iff.1 (hr.trans basis.latticeRank_eq.ge)
  have least_nonneg : 0 ≤ ⨅ i, ‖gramSchmidt ℝ b i‖ := Real.iInf_nonneg fun _ => norm_nonneg _
  refine ⟨h.le_minNormalizedDet_of_isSat h0 least_nonneg fun U hU =>
    basis.pow_le_covol hU.le least_nonneg (ciInf_le (Finite.bddBelow_range _)), fun reduced i => ?_⟩
  have first := h.mono (basis.isSaturated_flag (i + 1)).le
  have rank : latticeRank (flag b (i + 1)) = i + 1 := basis.latticeRank_flag i.2
  have ne : flag b (i + 1) ≠ ⊥ := first.one_le_rk_iff.1 (by omega)
  have det_le : covolume (flag b (i + 1)) ≤ (2 ^ (((i + 1 : ℕ) - 1 : ℝ) / 4) * ‖gramSchmidt ℝ b i‖) ^ (i + 1 : ℕ) :=
    basis.covol_flag_le (norm_nonneg _) i.2 fun l hl => by
      simpa only [gsSq_gram] using! reduced.gsSq_le (Nat.le_of_lt_succ hl)
  rw [neg_div, rpow_neg zero_le_two, inv_mul_le_iff₀ (by positivity)]
  calc minNormalizedDet L ≤ normalizedDet (flag b (i + 1)) :=
      h.minNormalizedDet_le (basis.isSaturated_flag (i + 1)).le ne
    _ ≤ 2 ^ (((i + 1 : ℕ) - 1 : ℝ) / 4) * ‖gramSchmidt ℝ b i‖ :=
      le_of_pow_le_pow_left₀ i.1.succ_ne_zero (by positivity) ((rank ▸ first.nd_pow).trans_le det_le)
    _ ≤ 2 ^ ((r - 1 : ℝ) / 4) * ‖gramSchmidt ℝ b i‖ := by
      gcongr
      exacts [one_le_two, i.2]

/-- Comparison of two lattices by their Gram matrices. -/
theorem dmin_span_le {v : ι → F} {w : ι → F'} (hv : LinearIndependent ℝ v) (h : gram ℝ v ≤ gram ℝ w) :
    minNormalizedDet (.span ℤ (Set.range v)) ≤ minNormalizedDet (.span ℤ (Set.range w)) := by
  obtain ⟨P, rfl⟩ := hv.exists_comp_eq w
  refine (dmin_le_img (isLat_span hv) P fun x hx => ?_).trans_eq
    (congrArg minNormalizedDet (linearImage_spannedLattice P v))
  rw [linearSpan, Submodule.span_span_of_tower] at hx
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hx
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  simpa only [map_sum, map_smul, quad_gram] using! quad_mono h c

/-! ### The same for lattices that are given by matrices -/

omit [Fintype ι] in
theorem gram_rows (B : Matrix ι κ ℝ) : (gram ℝ fun i => (WithLp.toLp 2 (B i) : EuclideanSpace ℝ κ)) = B * Bᵀ := by
  ext i j
  simp [gram_apply, PiLp.inner_apply, mul_apply, mul_comm]

theorem linearIndependent_rows {B : Matrix ι κ ℝ} (hB : (B * Bᵀ).PosDef) :
    LinearIndependent ℝ fun i => (WithLp.toLp 2 (B i) : EuclideanSpace ℝ κ) :=
  posDef_gram_iff_linearIndependent.1 (by rwa [gram_rows])

omit [Fintype ι] [Fintype κ] in
theorem rowLat_smul (c : ℝ) (B : Matrix ι κ ℝ) :
    rowLat (c • B) = linearImage (K := ℝ) (c • LinearMap.id) (rowLat B) := by
  rw [linearImage, rowLat, rowLat, Submodule.map_span, ← Set.range_comp]
  rfl

omit [Fintype κ] in
theorem rowLat_mul_le {κ' : Type} [Fintype κ'] (C : Matrix κ ι ℤ) (B : Matrix ι κ' ℝ) :
    rowLat (C.map (↑) * B) ≤ rowLat B := by
  classical
  exact (congrArg latM (transpose_mul ..)).trans_le (latM_mul_realM_le Bᵀ Cᵀ)

theorem mem_rowLat_iff {B : Matrix ι κ ℝ} {u} :
    u ∈ rowLat B ↔ ∃ z : ι → ℤ, (fun i => (z i : ℝ)) ᵥ* B = WithLp.ofLp u := by
  simpa only [mulVec_transpose, eq_comm] using! mem_latM_iff_mulVec (A := Bᵀ) (y := u)

variable [DecidableEq ι]

theorem isLat_rowLat {B : Matrix ι κ ℝ} (hB : (B * Bᵀ).PosDef) :
    IsDiscreteLattice (rowLat B) ∧ latticeRank (rowLat B) = Fintype.card ι ∧ normalizedDet (rowLat B) = ndG (B * Bᵀ) :=
  have indep := linearIndependent_rows hB
  ⟨isLat_span indep, (isBasis_spannedLattice indep).latticeRank_eq_card, gram_rows B ▸ nd_span indep⟩

theorem rowLat_ne_bot [Nonempty ι] {B : Matrix ι κ ℝ} (hB : (B * Bᵀ).PosDef) : rowLat B ≠ ⊥ :=
  (isLat_rowLat hB).1.rk_eq_zero_iff.not.1 ((isLat_rowLat hB).2.1 ▸ Fintype.card_ne_zero)

theorem dmin_span {v : ι → F} (hv : LinearIndependent ℝ v) :
    minNormalizedDet (.span ℤ (Set.range v)) = dminG (gram ℝ v) :=
  have hG := posDef_gram_of_linearIndependent hv
  have e := (gram_rows _).trans hG.posSemidef.sqrt_mul_transpose
  le_antisymm (dmin_span_le hv e.ge) (dmin_span_le (posDef_gram_iff_linearIndependent.1 (e.symm ▸ hG)) e.le)

theorem dmin_rowLat {B : Matrix ι κ ℝ} (hB : (B * Bᵀ).PosDef) : minNormalizedDet (rowLat B) = dminG (B * Bᵀ) :=
  gram_rows B ▸ dmin_span (linearIndependent_rows hB)

theorem dminG_mono {G G' : Matrix ι ι ℝ} (hG : G.PosDef) (h : G ≤ G') : dminG G ≤ dminG G' := by
  have e := hG.posSemidef.sqrt_mul_transpose
  exact dmin_span_le (linearIndependent_rows (e.symm ▸ hG))
    (by rwa [gram_rows, gram_rows, e, (hG.posSemidef.of_le h).sqrt_mul_transpose])

theorem dminG_smul {G : Matrix ι ι ℝ} (hG : G.PosDef) {c : ℝ} (hc : 0 < c) : dminG (c ^ 2 • G) = c * dminG G := by
  have e := hG.posSemidef.sqrt_mul_transpose
  have e' : (c • CFC.sqrt G) * (c • CFC.sqrt G)ᵀ = c ^ 2 • G := by
    rw [transpose_smul, smul_mul_assoc, mul_smul_comm, smul_smul, e, sq]
  rw [← e', ← dmin_rowLat (e'.symm ▸ hG.smul (by positivity)), rowLat_smul]
  exact ((isLat_rowLat (e.symm ▸ hG)).1.similar_linearImage hc fun x _ => by
    simp [norm_smul, abs_of_pos hc]).minNormalizedDet_eq

theorem ndG_pos {G : Matrix ι ι ℝ} (hG : G.PosDef) : 0 < ndG G := rpow_pos_of_pos hG.det_pos _

theorem ndG_pow [Nonempty ι] {G : Matrix ι ι ℝ} (hG : G.PosDef) : ndG G ^ (2 * Fintype.card ι) = G.det := by
  rw [ndG, ← rpow_natCast, ← rpow_mul hG.det_pos.le]
  push_cast
  rw [one_div_mul_cancel (by simp), rpow_one]

theorem ndG_mono {G G' : Matrix ι ι ℝ} (hG : G.PosSemidef) (h : G ≤ G') : ndG G ≤ ndG G' :=
  rpow_le_rpow hG.det_nonneg (hG.det_mono h) (by positivity)

theorem ndG_smul [Nonempty ι] {G : Matrix ι ι ℝ} (hG : G.PosDef) {c : ℝ} (hc : 0 < c) :
    ndG (c ^ 2 • G) = c * ndG G := by
  rw [ndG, ndG, det_smul, mul_rpow (by positivity) hG.det_pos.le, ← pow_mul, ← rpow_natCast, ← rpow_mul hc.le]
  push_cast
  rw [mul_one_div_cancel (by positivity), rpow_one]

theorem ndG_inv {G : Matrix ι ι ℝ} (hG : G.PosDef) : ndG G⁻¹ = (ndG G)⁻¹ := by
  rw [ndG, ndG, det_nonsing_inv, Ring.inverse_eq_inv', inv_rpow hG.det_pos.le]

/-- The dual of a lattice that is isometric to `a L`. -/
theorem dmin_dual_img (h : IsDiscreteLattice L) (f : F →ₗ[ℝ] F') {a : ℝ} (ha : 0 < a)
    (hf : ∀ x y, inner ℝ (f x) (f y) = a ^ 2 * inner ℝ x y) :
    latticeRank (linearImage f L) = latticeRank L ∧ minNormalizedDet (dual (linearImage f L)) =
      a⁻¹ * minNormalizedDet (dual L) := by
  have norm_sq (x) : ‖f x‖ ^ 2 = a ^ 2 * ‖x‖ ^ 2 := by simpa only [real_inner_self_eq_norm_sq] using hf x x
  have similar := Distorts.biLipschitz ((NormRatio.iff_sq ha ha).2 fun x _ => ⟨(norm_sq x).ge, (norm_sq x).le⟩) h
  exact ⟨similar.rk_eq, similar.dual.minNormalizedDet_le.antisymm similar.dual.le_minNormalizedDet⟩

theorem rowLat_unimodular {T : Matrix ι ι ℤ} (hT : IsUnit T.det) (B : Matrix ι κ ℝ) :
    rowLat (T.map (↑) * B) = rowLat B :=
  (congrArg latM (transpose_mul ..)).trans (latM_mul_unit Bᵀ (R := Tᵀ) (by rwa [det_transpose]))

omit [Fintype ι] [DecidableEq ι] in
theorem rowLat_mul_transpose {κ' : Type} [Fintype κ'] [DecidableEq κ] (B : Matrix ι κ ℝ) (A : Matrix κ' κ ℝ) :
    rowLat (B * Aᵀ) = linearImage (toEuclideanLin A) (rowLat B) :=
  (congrArg latM (transpose_mul ..)).trans (latM_mul A Bᵀ)

theorem dmin_rowLat_smul {B : Matrix ι ι ℝ} (hB : IsUnit B.det) {c : ℝ} (hc : 0 < c) :
    IsUnit (c • B).det ∧ minNormalizedDet (rowLat (c • B)) = c * minNormalizedDet (rowLat B) := by
  have unit : IsUnit (c • B).det := det_smul B c ▸ (hc.ne'.isUnit.pow _).mul hB
  rw [dmin_rowLat (posDef_mul_transpose unit), dmin_rowLat (posDef_mul_transpose hB),
    ← dminG_smul (posDef_mul_transpose hB) hc]
  exact ⟨unit, by simp [smul_smul, sq]⟩

/-- A sublattice, generated by the rows of `C`. -/
theorem dminG_le_sub [DecidableEq κ] [Nonempty κ] {G : Matrix ι ι ℝ} (hG : G.PosDef) (C : Matrix κ ι ℤ)
    (hC : LinearIndependent ℤ C.row) : dminG G ≤ dminG (C.map (↑) * G * (C.map (↑))ᵀ) := by
  have e := hG.posSemidef.sqrt_mul_transpose
  have e' : (C.map (↑) * CFC.sqrt G) * (C.map (↑) * CFC.sqrt G : Matrix κ ι ℝ)ᵀ = C.map (↑) * G * (C.map (↑))ᵀ := by
    rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (CFC.sqrt G), e, Matrix.mul_assoc]
  have h : (C.map (↑) * G * (C.map (↑))ᵀ : Matrix κ κ ℝ).PosDef := rowsGram_eq G C ▸ posDef_rowsGram_of_indep hG hC
  rw [← e'] at h
  rw [← e', ← dmin_rowLat h]
  exact IsDiscreteLattice.minNormalizedDet_anti (isLat_rowLat (e.symm ▸ hG)).1 (rowLat_mul_le C _) (rowLat_ne_bot h)

theorem dminG_le_ndG [Nonempty ι] {G : Matrix ι ι ℝ} (hG : G.PosDef) : dminG G ≤ ndG G := by
  have e := hG.posSemidef.sqrt_mul_transpose
  have h := e.symm ▸ hG
  obtain ⟨lat, -, nd_eq⟩ := isLat_rowLat h
  exact (lat.minNormalizedDet_le le_rfl (rowLat_ne_bot h)).trans_eq (nd_eq.trans (congrArg ndG e))

theorem dminG_pos [Nonempty ι] {G : Matrix ι ι ℝ} (hG : G.PosDef) : 0 < dminG G :=
  have h := hG.posSemidef.sqrt_mul_transpose.symm ▸ hG
  IsDiscreteLattice.minNormalizedDet_pos (isLat_rowLat h).1 (rowLat_ne_bot h)

/-- Lemma 2.4 (d) for the lattice with the Gram matrix `G`. -/
theorem dminG_gs {r : ℕ} (hr : 1 ≤ r) {G : Matrix (Fin r) (Fin r) ℝ} (hG : G.PosDef) :
    (∀ x, (∀ i, x ≤ √(gsSq G i)) → x ≤ dminG G) ∧
    (IsReduced G → ∀ i, 2 ^ (-((r : ℝ) - 1) / 4) * dminG G ≤ √(gsSq G i)) := by
  have e := hG.posSemidef.sqrt_mul_transpose
  have indep := linearIndependent_rows (B := CFC.sqrt G) (by rwa [e])
  have norms (i) : √(gsSq G i) = ‖gramSchmidt ℝ (fun i => WithLp.toLp 2 (CFC.sqrt G i)) i‖ := by
    rw [← sqrt_sq (norm_nonneg _), ← gsSq_gram, gram_rows, e]
  have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  obtain ⟨least, reduced⟩ := nd_gs hr (isBasis_spannedLattice indep)
  rw [gram_rows, e] at reduced
  simp only [norms]
  exact ⟨fun x hx => (le_ciInf hx).trans least, reduced⟩

/-- PAPER. P04 Section 2.1: an LLL-reduced basis is reduced. -/
theorem IsReduced.of_isLLL {n : ℕ} {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {Γ : Matrix (Fin n) (Fin n) K} (h0 : ∀ i, 0 < gsSq Γ i) (h : IsLLL Γ) : IsReduced Γ := by
  refine ⟨h.size, fun i j e => ?_⟩
  have size := abs_le.1 (h.size j i)
  linarith [h.lovasz i j e, mul_le_mul_of_nonneg_right (sq_le_sq' size.1 size.2) (h0 i).le]

/-- Every lattice has a reduced basis; the rows of `T` are its coordinates. -/
theorem exists_reduced {n : ℕ} {G : Matrix (Fin n) (Fin n) ℝ} (hG : G.PosDef) :
    ∃ T : Matrix (Fin n) (Fin n) ℤ, IsUnit T.det ∧ IsReduced (T.map (↑) * G * (T.map (↑))ᵀ) := by
  obtain ⟨C, hC⟩ := Finite.exists_le (gsSq G)
  obtain ⟨T, unit, reduced, -⟩ := exists_isLLL hG hC
  exact ⟨T, unit, rowsGram_eq G T ▸ IsReduced.of_isLLL (gsSq_pos (posDef_rowsGram hG unit.ne_zero)) reduced⟩

/-- A Gram-Schmidt norm is the distance from the span of the preceding vectors; both sides are squared. -/
theorem gsSq_eq_distSq {n : ℕ} {G : Matrix (Fin n) (Fin n) ℝ} (hG : G.PosDef) (i : Fin n) :
    gsSq G i = distSq G (Set.Iio i) i := by
  obtain ⟨x, h1, h2, h3⟩ := exists_quad_eq_gsSq hG.isSymm i
  refine le_antisymm (le_distSq fun u hu => ?_)
    ((distSq_le hG.posSemidef i (u := x - Pi.single i 1) fun b hb => ?_).trans_eq (by simp [h3]))
  · refine le_trans (by simp [hu i]) (gsSq_mul_sq_le_quad hG (i := i) fun j h => ?_)
    simp [h.ne', hu j (by simpa using h.le)]
  rcases (Set.notMem_Iio.1 hb).eq_or_lt with rfl | h
  · simp [h1]
  · simp [h2 b h, h.ne']

/-- A bound as in Fact 2.3, for the dual lattice `ℤ^ι` with the Gram matrix `G` and `s = 1`. -/
theorem formMass_le [Nonempty ι] {G : Matrix ι ι ℝ} (hG : G.PosDef) {r : ℕ} (hr : Fintype.card ι ≤ r) {ε x : ℝ}
    (hε : 0 < ε) (H : ∀ L : Submodule ℤ (EuclideanSpace ℝ ι), IsDiscreteLattice L → L ≠ ⊥ → latticeRank L ≤ r →
      x ≤ minNormalizedDet (dual L) → smoothingParameter ε L ≤ 1) (hs : x ≤ dminG G) : formMass G 0 - 1 ≤ ε := by
  have e := hG.posSemidef.sqrt_mul_transpose
  have hp := e.symm ▸ hG
  obtain ⟨h, h1, -⟩ := isLat_rowLat hp
  have := (flatness_le_iff h.isLat_dual one_pos hε).2 (H _ h.isLat_dual (h.dual_ne_bot (rowLat_ne_bot hp))
    (by rwa [h.rk_dual, h1]) (by rwa [h.dual_dual]))
  rw [flatness, h.dual_dual, gaussianMass_diff_zero h (by norm_num), rowLat, ← spannedLattice,
    (isBasis_spannedLattice (linearIndependent_rows hp)).gaussianMass_eq_formMass] at this
  simpa [gramWidth, gram_rows, e] using this

/-! ### Fact 2.1 for the lattice `ℤ^ι` -/

variable {S : Matrix ι ι ℝ} {ε : ℝ}

omit [Fintype ι] [DecidableEq ι] in
private theorem tsum_intLat (f : (ι → ℝ) → ℝ) : ∑' w : integerLattice ι, f w.1.ofLp = ∑' z : ι → ℤ, f fun i => z i :=
  ((intCoords ι).toEquiv.tsum_eq _).symm

private theorem smooths_int (hS : S.PosDef) (h : formMass S 0 - 1 ≤ ε) : Smooths (op S) ε (integerLattice ι) := by
  have punctured := rhoMatSet_diff_zero isLat_integerLattice hS.inv
  simp only [rhoMatSet, rhoOp_op, nonsing_inv_nonsing_inv _ hS.isUnit_det] at punctured
  simp only [Smooths, ← Operator.qf_eq, qf_op]
  rw [dual_integerLattice, punctured]
  rwa [formMass_zero, gaussianSum, ← tsum_intLat fun y => exp (-π * quad S y)] at h

/-- Fact 2.1, first assertion, for `ℤ^ι`. -/
theorem nearConst_formMass (hS : S.PosDef) (h : formMass S 0 - 1 ≤ ε) : NearConst ε (formMass S⁻¹) := by
  refine ⟨_, sqrt_pos.2 hS.det_pos, fun c => ?_⟩
  obtain ⟨ϑ, small, mass⟩ := fact_sums_mass isLat_integerLattice linearSpan_integerLattice hS.pos_op
    (smooths_int hS h) (.toLp 2 (-c))
  simp only [rhoOp_op] at mass
  rw [covol_integerLattice, div_one, det_op] at mass
  replace mass := (tsum_intLat fun y => rhoM S (y + -c)).symm.trans mass
  obtain ⟨lower, upper⟩ := abs_le.1 small
  rw [show formMass S⁻¹ c = _ from (by simpa only [← sub_eq_add_neg] using! mass)]
  constructor <;> gcongr
  linarith

/-- Fact 2.1, second assertion, for `ℤ^ι`: the fractional parts are nearly uniform in `[0, 1)^ι`. -/
theorem close_fract (hS : S.PosDef) (h : formMass S 0 - 1 ≤ ε) (c : ι → ℝ) :
    ((normalVec S).map fun y i => Int.fract ((c + y) i)).totalVariation (.pi fun _ => volume.restrict (.Ico 0 1)) ≤
      ε / 2 := by
  let b := (EuclideanSpace.basisFun ι ℝ).toBasis
  have coords : Measurable b.equivFun := b.equivFunL.continuous.measurable
  have fract := measurable_fract_zspan b
  have represent := (periodic_fract b).measurable_out fract
  have classes := fact_sums_class isLat_integerLattice linearSpan_integerLattice hS.pos_op (smooths_int hS h)
    (.toLp 2 c)
  rw [show integerLattice ι = .span ℤ (Set.range b) from integerLattice_eq_span] at classes
  have close := (Measure.tv_map_le _ _ (coords.comp represent)).trans classes
  rw [← Measure.map_map coords represent (μ := Euclid.haar _), haar_map_fract, map_equivFun_cond, volume_pi,
    Measure.restrict_pi_pi, Measure.map_map (coords.comp represent) measurable_pr,
    Measure.map_map ((coords.comp represent).comp measurable_pr) (by fun_prop)] at close
  have parts : Measurable fun (y : ι → ℝ) i => Int.fract ((c + y) i) :=
    .of_eval fun i => measurable_fract.comp (by fun_prop)
  rw [normalVec, Measure.map_map parts (by fun_prop)]
  convert close using 3
  ext y i
  simp only [Function.comp, (periodic_fract b).out]
  simpa [b, -ZSpan.repr_fract_apply] using (ZSpan.repr_fract_apply b (WithLp.toLp 2 c + y) i).symm

end QL.P04
