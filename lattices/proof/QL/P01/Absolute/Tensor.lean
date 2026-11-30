/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.Absolute.Extension
import QL.P01.Absolute.Zhang
import QL.LinAlg.Field.Rank
import QL.Num.Special.Exp
import QL.Lattice.Hermitian.Degree.Extend
import QL.NumberField.Ideal.Basic
import QL.LinAlg.Tensor.Family
import QL.LinAlg.Tensor.Two
import QL.Lattice.Hermitian.Module.Adapted

/-! # Lines of tensor products (Remark 25.18, second item) -/

public section

namespace QL.HermitianLattice

open Matrix NumberField
open scoped Kronecker ComplexOrder

variable {E : Type} [Field E] [NumberField E] {ι κ σ : Type} [Fintype κ]

/-! ## The degree of a line of `M ⊗ M'` -/

/-- If `𝔠 x ⊆ X ⊗ Y` and `u` maps `Y` into `𝔟`, then `𝔠 / 𝔟` times the contraction of `x` with `u` lies in `X`. -/
private theorem idealLine_contract_le {X : Submodule (𝓞 E) (ι → E)} {Y : Submodule (𝓞 E) (κ → E)} {u : κ → E}
    {𝔟 𝔠 : FractionalIdealOf E} (h𝔟 : 𝔟 ≠ 0) (hu : ∀ y ∈ Y, u ⬝ᵥ y ∈ 𝔟) {x : ι × κ → E}
    (hx : idealLine 𝔠 x ≤ tensorSpan X Y) : idealLine (𝔠 / 𝔟) (Matrix.ofPairs x *ᵥ u) ≤ X := by
  let L : (ι × κ → E) →ₗ[E] ι → E := (mulVecBilin E E).flip u ∘ₗ Matrix.ofPairs.toLinearMap
  have contract {a} (ha : a ∈ 𝔟⁻¹) : tensorSpan X Y ≤ X.comap ((a • L).restrictScalars (𝓞 E)) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨x, hx, y, hy, rfl⟩
    have integral : a * u ⬝ᵥ y ∈ (1 : FractionalIdealOf E) :=
      inv_mul_cancel₀ h𝔟 ▸ FractionalIdeal.mul_mem_mul ha (hu y hy)
    have pure : (a • L) (tensorOfTwo x y) = (a * u ⬝ᵥ y) • x := by
      ext
      simp [L, tensorOfTwo_apply, mulVec, dotProduct, Finset.mul_sum, mul_comm, mul_left_comm]
    exact Submodule.mem_comap.2 (Set.mem_of_eq_of_mem pure (X.smul_mem ⟨_, isIntegral_iff_mem_one.2 integral⟩ hx))
  rintro _ ⟨c, hc, rfl⟩
  refine FractionalIdeal.mul_induction_on (C := fun c => c • L x ∈ X) (div_eq_mul_inv 𝔠 𝔟 ▸ hc)
    (fun t ht a ha => ?_) fun c c' mem mem' => add_smul c c' (L x) ▸ add_mem mem mem'
  simpa [smul_smul, mul_comm t] using contract ha (hx (smul_mem_idealLine ht x))

variable [Fintype ι] [Fintype σ] [DecidableEq σ]

/-- The coordinates in a pseudo-basis of a saturated submodule extend to the lattice, with values in the ideals. -/
private theorem Saturated.exists_coords {M : HermitianLattice E κ ℂ} (W : M.Saturated) {𝔟 : σ → FractionalIdealOf E}
    {f : σ → κ → E} (b : IsPseudoBasis W.1 𝔟 f) :
    ∃ φ : Matrix σ κ E, (∀ y ∈ M.carrierModule, φ *ᵥ y ∈ directSumOfIdeals 𝔟) ∧
      ∀ y ∈ W.span, (of f)ᵀ *ᵥ φ *ᵥ y = y := by
  obtain ⟨P, maps, fixes⟩ := W.exists_proj
  obtain ⟨L, hL⟩ := exists_mul_eq_one_of_col (A := (of f)ᵀ) b.indep
  have inverse (y) (hy : y ∈ W.span) : (of f)ᵀ *ᵥ L *ᵥ y = y := by
    obtain ⟨c, rfl⟩ : y ∈ LinearMap.range (of f)ᵀ.mulVecLin := (range_mulVecLin _).ge (b.span_eq.le hy)
    rw [mulVecLin_apply, mulVec_mulVec c, hL, one_mulVec]
  refine ⟨L * P, fun y hy => ?_, fun y hy => by rw [← mulVec_mulVec, fixes y hy, inverse y hy]⟩
  rw [← b.preimageUnder_eq, mem_preimageUnder, ← mulVec_mulVec, inverse _ (Submodule.subset_span (maps y hy))]
  exact maps y hy

/-- `det P det Q ≤ (tr (P Q) / l)^l`: the means of the eigenvalues of `R P Rᴴ`, where `Q = Rᴴ R`. -/
private theorem log_det_add_log_det_le [Nonempty σ] {P Q : Matrix σ σ ℂ} (hP : P.PosDef) (hQ : Q.PosDef) :
    Real.log P.det.re + Real.log Q.det.re ≤ Fintype.card σ * Real.log ((P * Q).trace.re / Fintype.card σ) := by
  obtain ⟨R, rfl⟩ : ∃ R : Matrix σ σ ℂ, Q = Rᴴ * R := by
    open scoped MatrixOrder in exact CStarAlgebra.nonneg_iff_eq_star_mul_self.1 hQ.posSemidef.nonneg
  have unit : IsUnit R := isUnit_of_mul_isUnit_right hQ.isUnit
  have hS : (R * P * Rᴴ).PosDef := hP.mul_mul_conjTranspose_same (vecMul_injective_iff_isUnit.2 unit)
  let d := hS.1.eigenvalues
  have trace_eq : (P * (Rᴴ * R)).trace.re = ∑ i, d i := by
    rw [← Matrix.mul_assoc, trace_mul_cycle, hS.1.trace_eq_sum_eigenvalues]
    simp [d]
  have det_eq : P.det.re * (Rᴴ * R).det.re = ∏ i, d i := by
    have complex : P.det * (Rᴴ * R).det = (∏ i, d i : ℝ) := by
      rw [Complex.ofReal_prod, ← det_mul, ← Matrix.mul_assoc, det_mul_comm, ← Matrix.mul_assoc]
      exact hS.1.det_eq_prod_eigenvalues
    rw [← Complex.ofReal_re (∏ i, d i), ← complex, Complex.mul_re, ← (Complex.pos_iff.1 hP.det_pos).2, zero_mul,
      sub_zero]
  rw [← Real.log_mul (Complex.pos_iff.1 hP.det_pos).1.ne' (Complex.pos_iff.1 hQ.det_pos).1.ne', det_eq, trace_eq,
    ← Real.log_pow]
  exact Real.log_le_log (Finset.prod_pos fun i _ => hS.eigenvalues_pos i)
    (Real.prod_le_mean_pow Fintype.card_ne_zero fun i => (hS.eigenvalues_pos i).le)

variable [DecidableEq ι] [DecidableEq κ]

omit [DecidableEq ι] [DecidableEq κ] in
/-- The line `𝔠 ∑ e_i ⊗ f_i` against the modules `⨁ (𝔠 / 𝔟_i) e_i` and `⨁ 𝔟_i f_i`. -/
private theorem deg_idealLine_le [Nonempty σ] (h : Metric E ι ℂ) (h' : Metric E κ ℂ) {N : Submodule (𝓞 E) (ι → E)}
    {N' : Submodule (𝓞 E) (κ → E)} {𝔠 : FractionalIdealOf E} {𝔟 : σ → FractionalIdealOf E} {e : σ → ι → E}
    {f : σ → κ → E} (h𝔠 : 𝔠 ≠ 0) (b : IsPseudoBasis N (fun i => 𝔠 / 𝔟 i) e) (b' : IsPseudoBasis N' 𝔟 f) {x : ι × κ → E}
    (hx : x = ∑ i, tensorOfTwo (e i) (f i)) (ne : x ≠ 0) :
    (h.kron h').degree (idealLine 𝔠 x) ≤ h.submoduleSlope N + h'.submoduleSlope N' - Real.log (Fintype.card σ) / 2 := by
  have card_pos : (0 : ℝ) < Fintype.card σ := Nat.cast_pos.2 Fintype.card_pos
  have norm_sq (v) : (h.gramOf v e * (h'.gramOf v f)ᵀ).trace.re = (h.kron h').normAt v x ^ 2 := by
    have bilinearAt_eq :
        (h.kron h').bilinearAt v x x = ∑ i,
          ∑ j, (h.kron h').bilinearAt v (tensorOfTwo (e i) (f i)) (tensorOfTwo (e j) (f j)) := by
      simp only [hx, Metric.bilinearAt, Metric.form_eq, map_sum, star_sum, mulVec_sum, dotProduct_sum, sum_dotProduct]
    rw [Metric.normAt_sq]
    exact congrArg Complex.re
      (bilinearAt_eq.trans (by simp [Metric.bilinearAt_kron, trace, mul_apply, Metric.gramOf])).symm
  have at_place (v) : Real.log (h.gramDeterminant v e) + Real.log (h'.gramDeterminant v f) ≤
      Fintype.card σ * (2 * Real.log ((h.kron h').normAt v x) - Real.log (Fintype.card σ)) := by
    have means := log_det_add_log_det_le (h.posDef_gramOf v b.indep) (h'.posDef_gramOf v b'.indep).transpose
    rwa [det_transpose, norm_sq, Real.log_div (pow_pos ((h.kron h').normAt_pos v ne) _).ne' card_pos.ne',
      Real.log_pow, Nat.cast_ofNat] at means
  have ideals (i) : Real.log (FractionalIdeal.absNorm (𝔠 / 𝔟 i)) =
      Real.log (FractionalIdeal.absNorm 𝔠) - Real.log (FractionalIdeal.absNorm (𝔟 i)) := by
    rw [map_div₀, Rat.cast_div, Real.log_div (absNorm_pos h𝔠).ne' (absNorm_pos (b'.ne i)).ne']
  have archimedean := mean_le_mean at_place
  simp only [mean_add, mean_mul_left, mean_sub, mean_const] at archimedean
  rw [Metric.deg_idealLine _ h𝔠 ne, Metric.submoduleSlope, Metric.submoduleSlope, b.rk_eq, b'.rk_eq, b.deg_eq,
    b'.deg_eq, ← add_div, le_sub_iff_add_le, le_div_iff₀ card_pos]
  simp only [ideals, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  linear_combination archimedean / 2

omit [DecidableEq ι] [DecidableEq κ] in
/-- For a line `𝔠 x` of `M ⊗ M'`, write `x = ∑ e_i ⊗ f_i` in a pseudo-basis of the lattice `W'` that the rows of `x`
span; the line has degree at most `μ(W) + μ(W') - (log rk W) / 2`, for a lattice `W` of the same rank. -/
theorem exists_deg_line_tensor_le (M : HermitianLattice E ι ℂ) (M' : HermitianLattice E κ ℂ)
    {Y : (M.tensor M').Saturated} (hY : QL.moduleRank Y.1 = 1) :
    ∃ (W : M.Saturated) (W' : M'.Saturated), W ≠ ⊥ ∧ W' ≠ ⊥ ∧ QL.moduleRank W.1 = QL.moduleRank W'.1 ∧
      (M.tensor M').metric.degree Y.1 ≤ M.metric.submoduleSlope W.1 + M'.metric.submoduleSlope W'.1 -
        Real.log (QL.moduleRank W.1) / 2 := by
  obtain ⟨x, hx, ne⟩ := (Submodule.ne_bot_iff Y.1).1 (moduleRank_eq_zero_iff.not.1 (hY.trans_ne one_ne_zero))
  obtain ⟨𝔠, h𝔠, line_eq⟩ := exists_eq_idealLine ((M.tensor M').fg_of_le Y.2.le) hY (Submodule.subset_span hx) ne
  let rows := Submodule.span E (Set.range (Matrix.ofPairs x).row)
  have rows_le : rows ≤ M'.span := Submodule.span_le.2 <| Set.range_subset_iff.2 <|
    row_mem_of_mem_tensorSpan
      ((span_tensorSpan M.carrierModule M'.carrierModule).le (Submodule.subset_span (Y.2.le hx)))
  let W' := M'.saturatedCut rows
  have rk_eq : QL.moduleRank W'.1 = (Matrix.ofPairs x).rank := (M'.rk_intersection rows_le).trans
    (rank_eq_finrank_span_row _).symm
  obtain ⟨𝔟, f, b'⟩ := exists_isPseudoBasis (M'.fg_of_le W'.2.le)
  obtain ⟨φ, integral, coords⟩ := W'.exists_coords b'
  let e i := Matrix.ofPairs x *ᵥ φ i
  have factor : Matrix.ofPairs x = (of e)ᵀ * of f := Matrix.ext fun a k => by
    have row_mem : (Matrix.ofPairs x).row a ∈ W'.span :=
      (M'.span_intersection rows).ge (le_inf rows_le le_rfl (Submodule.subset_span ⟨a, rfl⟩))
    simpa [e, mul_apply, mulVec, dotProduct, mul_comm] using (congrFun (coords _ row_mem) k).symm
  have x_eq : x = ∑ i, tensorOfTwo (e i) (f i) := funext fun p => by
    simpa [tensorOfTwo_apply, mul_apply] using congrFun₂ factor p.1 p.2
  have indep : LinearIndependent E e := by
    refine (rank_eq_card_iff_col (A := (of e)ᵀ)).1 ((rank_le_card_width _).antisymm ?_)
    calc Fintype.card (Fin (QL.moduleRank W'.1)) = ((of e)ᵀ * of f).rank := by rw [Fintype.card_fin, ← factor, rk_eq]
      _ ≤ (of e)ᵀ.rank := rank_mul_le_left ..
  let N := ⨆ i, idealLine (𝔠 / 𝔟 i) (e i)
  have basis : IsPseudoBasis N (fun i => 𝔠 / 𝔟 i) e := ⟨fun i => div_ne_zero h𝔠 (b'.ne i), indep, rfl⟩
  have le : N ≤ M.carrierModule := iSup_le fun i =>
    idealLine_contract_le (b'.ne i) (fun y hy => mem_directSumOfIdeals.1 (integral y hy) i) (line_eq.ge.trans Y.2.le)
  have rk_ne : QL.moduleRank W'.1 ≠ 0 := fun zero => by
    have : IsEmpty (Fin (QL.moduleRank W'.1)) := zero ▸ inferInstance
    simp [x_eq] at ne
  have : NeZero (QL.moduleRank W'.1) := ⟨rk_ne⟩
  have rk_sat : QL.moduleRank (M.saturationOf N).1 = QL.moduleRank W'.1 :=
    (M.rk_satOf le).trans (basis.rk_eq.trans (Fintype.card_fin _))
  refine ⟨M.saturationOf N, W', fun zero => rk_ne ?_, fun zero => rk_ne (by simp [zero]), rk_sat, ?_⟩
  · simp [← rk_sat, zero]
  calc (M.tensor M').metric.degree Y.1 = (M.metric.kron M'.metric).degree (idealLine 𝔠 x) := by rw [line_eq]; rfl
    _ ≤ M.metric.submoduleSlope N + M'.metric.submoduleSlope W'.1 -
      Real.log (Fintype.card (Fin (QL.moduleRank W'.1))) / 2 :=
      deg_idealLine_le M.metric M'.metric h𝔠 basis b' x_eq ne
    _ ≤ M.metric.submoduleSlope (M.saturationOf N).1 + M'.metric.submoduleSlope W'.1 -
      Real.log (QL.moduleRank (M.saturationOf N).1) / 2 := by
      simp only [Fintype.card_fin, rk_sat, Metric.submoduleSlope, basis.rk_eq]
      gcongr
      exact M.deg_le_satOf le

/-- PAPER. Théorème 1.3 of Gaudron and Rémond, which Remark 25.18 cites for its second item. -/
theorem absDeg_tensor_le (M : HermitianLattice E ι ℂ) (M' : HermitianLattice E κ ℂ) :
    (M.tensor M').absDeg 1 ≤ M.absDeg 1 + M'.muMax := by
  refine absDeg_le_iff.2 fun E' _ _ _ => ?_
  rw [extend_tensor]
  intro Y hY
  obtain ⟨W, W', ne, ne', -, deg_le⟩ := exists_deg_line_tensor_le _ _ hY
  have left : (W.asLattice.slopeOfLattice : EReal) ≤ M.absDeg 1 + (Real.log W.asLattice.rank / 2 : ℝ) :=
    calc (W.asLattice.slopeOfLattice : EReal) ≤ W.asLattice.muMax :=
      W.asLattice.mu_le_muMax le_rfl (Sat.eq_bot_iff.not.1 ne)
      _ ≤ W.asLattice.absDeg 1 + (Real.log W.asLattice.rank / 2 : ℝ) := muMax_le_absDeg _
      _ ≤ _ := add_le_add_left ((absDeg_sub_le W.2.le).trans (absDeg_extend_le E')) _
  have right : ((M'.extend E').metric.submoduleSlope W'.1 : EReal) ≤ M'.muMax :=
    ((M'.extend E').mu_le_muMax W'.2.le (Sat.eq_bot_iff.not.1 ne')).trans_eq (M'.muMax_extend E')
  refine le_trans ?_ (add_le_add (EReal.sub_le_of_le_add left) right)
  rw [← EReal.coe_sub, ← EReal.coe_add, EReal.coe_le_coe_iff]
  exact deg_le.trans_eq (add_sub_right_comm ..)

/-! ## Several factors -/

/-- The tensor product with `M` raises the degrees of lines by at most `t`. -/
private def TensorLe (M : HermitianLattice E ι ℂ) (t : ℝ) : Prop :=
  ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (F : HermitianLattice E κ ℂ), (F.tensor M).absDeg 1 ≤ F.absDeg 1 + t

variable {M : HermitianLattice E ι ℂ} {M' : HermitianLattice E κ ℂ} {t t' : ℝ}

private theorem tensorLe_of_muMax_le (h : M.muMax ≤ t) : M.TensorLe t :=
  fun _ _ _ F => (absDeg_tensor_le F M).trans (add_le_add_right h _)

omit [DecidableEq ι] [DecidableEq κ] in
/-- A sublattice, up to the names of the coordinates. -/
private theorem absDeg_le_of_le_reindex (e : κ ≃ ι) (le : M.carrierModule ≤ (M'.reindex e).carrierModule)
    (gram_eq : ∀ v a b, M.metric.gram v (e a) (e b) = M'.metric.gram v a b) {g : ℕ} : M.absDeg g ≤ M'.absDeg g := by
  have eq_sub : M = (M'.reindex e).sublattice M.carrierModule le := by
    refine HermitianLattice.ext rfl (Metric.ext (funext fun v => Matrix.ext fun a b => ?_))
    simpa [sublattice, reindex, Metric.reindex] using gram_eq v (e.symm a) (e.symm b)
  rw [← M'.absDeg_reindex e, eq_sub]
  exact absDeg_sub_le le

private theorem muMax_free_of_unique [Unique ι] : (free .std : HermitianLattice E ι ℂ).muMax = (0 : ℝ) := by
  rw [muMax_of_rk_one ((rk_eq_card _).trans Fintype.card_unique), deg_free_std]

omit [DecidableEq ι] in
private theorem TensorLe.absDeg_le (h : M.TensorLe t) : M.absDeg 1 ≤ t := by
  let F : HermitianLattice E Unit ℂ := free .std
  have le : M.carrierModule ≤ ((F.tensor M).reindex (Equiv.punitProd ι)).carrierModule := fun y hy => by
    have unit : y ∘ Equiv.punitProd ι = tensorOfTwo (fun _ => 1) y := funext fun _ => (one_mul _).symm
    exact (mem_reindex _).2 (unit ▸ mem_tensorBy (X := F.carrierModule)
      (mem_free.2 fun _ => isIntegral_one) hy)
  calc M.absDeg 1 ≤ (F.tensor M).absDeg 1 := absDeg_le_of_le_reindex _ le fun v a b => (one_mul _).symm
    _ ≤ F.absDeg 1 + t := h _ F
    _ ≤ (0 : ℝ) + t := add_le_add_left (absDeg_one_le_muMax.trans_eq muMax_free_of_unique) _
    _ = t := zero_add _

omit [DecidableEq κ] in
private theorem TensorLe.tensor (h : M.TensorLe t) (h' : M'.TensorLe t') : (M.tensor M').TensorLe (t + t') := by
  intro σ _ _ F
  have le : (F.tensor (M.tensor M')).carrierModule ≤
      (((F.tensor M).tensor M').reindex (Equiv.prodAssoc σ ι κ)).carrierModule := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨x, hx, z, hz, rfl⟩
    refine apply_mem_of_mem_tensorBy ((tensorOfTwo x).restrictScalars (𝓞 E)) (fun y hy w hw => ?_) hz
    have assoc : tensorOfTwo x (tensorOfTwo y w) ∘ Equiv.prodAssoc σ ι κ = tensorOfTwo (tensorOfTwo x y) w :=
      funext fun _ => (mul_assoc ..).symm
    exact (mem_reindex _).2 (assoc ▸ mem_tensorBy (mem_tensorBy hx hy) hw)
  calc (F.tensor (M.tensor M')).absDeg 1 ≤ ((F.tensor M).tensor M').absDeg 1 :=
        absDeg_le_of_le_reindex _ le fun v a b => (mul_assoc ..).symm
    _ ≤ (F.tensor M).absDeg 1 + t' := h' _ _
    _ ≤ F.absDeg 1 + t + t' := add_le_add_left (h σ F) _
    _ = F.absDeg 1 + (t + t' : ℝ) := by rw [EReal.coe_add, add_assoc]

/-- An injective map `A` of norm at most `c_v`; the map `1 ⊗ A` has the same properties. -/
private theorem TensorLe.of_mapsTo (h : M'.TensorLe t) {A : Matrix κ ι E} (hm : M.MapsTo A M')
    (hi : ∀ x ∈ M.carrierModule, A *ᵥ x = 0 → x = 0) {c : Place E ℂ → ℝ} (hc : ∀ v, 0 < c v)
    (hA : M.OpLe A M'.metric c) :
    M.TensorLe (t + mean fun v => Real.log (c v)) := by
  intro σ _ _ F
  have maps : (F.tensor M).MapsTo (1 ⊗ₖ A) (F.tensor M') := fun x hx =>
    tensorBy_mono (imageUnder_one _).le (Submodule.map_le_iff_le_comap.2 hm)
      ((tensorSpan_imageUnder 1 A F.carrierModule M.carrierModule).ge ⟨x, hx, rfl⟩)
  have inj x (hx : x ∈ (F.tensor M).carrierModule) (zero : ((1 : Matrix σ σ E) ⊗ₖ A) *ᵥ x = 0) : x = 0 := by
    ext ⟨a, b⟩
    have slice_mem : (fun b => x (a, b)) ∈ M.span :=
      row_mem_of_mem_tensorSpan ((span_tensorSpan F.carrierModule M.carrierModule).le (Submodule.subset_span hx)) a
    have slice_ker : A *ᵥ (fun b => x (a, b)) = 0 := by rw [← Matrix.one_kronecker_mulVec, zero]; rfl
    exact congrFun (Submodule.disjoint_def.1 (disjoint_span_ker hi) _ slice_mem slice_ker) b
  have bounded : (F.tensor M).OpLe (1 ⊗ₖ A) (F.tensor M').metric c := by
    refine (opLe_iff_fiber _ fun v => (hc v).le).2 fun v z hz => ?_
    obtain ⟨R, hR⟩ := F.metric.exists_root v
    have slices {τ : Type} [Fintype τ] [DecidableEq τ] (h' : Metric E τ ℂ) (z : σ × τ → ℂ) :
        (F.metric.kron h').squaredNormOver v z = ∑ k, h'.squaredNormOver v (∑ a, R k a • fun b => z (a, b)) :=
      Metric.sq_eq_sum_slices (.refl _) (fun _ _ _ _ => hR ▸ rfl) z
    have slice_mem k : (∑ a, R k a • fun b => z (a, b)) ∈ M.fiber v := Submodule.sum_mem _ fun a _ =>
      Submodule.smul_mem _ _ (row_mem_of_mem_tensorSpan ((spanAt_tensorSpan F.carrierModule M.carrierModule v).le hz) a)
    rw [Matrix.one_kronecker_map]
    simp only [HermitianLattice.tensor, slices, Matrix.one_kronecker_mulVec, Finset.mul_sum, ← mulVec_smul,
      ← mulVec_sum]
    exact Finset.sum_le_sum fun k _ => (M.opLe_iff_fiber fun v => (hc v).le).1 hA v _ (slice_mem k)
  refine (absDeg_le_of_mapsTo maps inj hc bounded).trans ((add_le_add_left (h σ F) _).trans_eq ?_)
  rw [Nat.cast_one, one_mul, EReal.coe_add, add_assoc]

/-- A map that multiplies all squared norms by `c`. -/
private theorem TensorLe.of_sqAt_eq (h : M'.TensorLe t) {A : Matrix κ ι E} (hm : M.MapsTo A M') {c : ℝ} (hc : 0 < c)
    (hA : ∀ v, ∀ x ∈ M.carrierModule, M'.metric.squaredNormAt v (A *ᵥ x) = c * M.metric.squaredNormAt v x) :
    M.TensorLe (t + Real.log c / 2) := by
  have inj := Metric.eq_zero_of_squaredNormAt_eq_mul (fun _ => hc) hA
  have bounded : M.OpLe A M'.metric fun _ => √c :=
    (opLe_iff _ fun _ => c.sqrt_nonneg).2 fun v x hx => by rw [hA v x hx, Real.sq_sqrt hc.le]
  simpa [Real.log_sqrt hc.le] using h.of_mapsTo hm inj (fun _ => Real.sqrt_pos.2 hc) bounded

variable {J : Type} [Fintype J] [DecidableEq J] {τ : J → Type} [∀ j, Fintype (τ j)] [∀ j, DecidableEq (τ j)]

/-- The induction on the number of factors that leads from Théorème 1.3 to Corollaire 5.5 of Gaudron and Rémond. -/
private theorem TensorLe.pi {M : ∀ j, HermitianLattice E (τ j) ℂ} {t : J → ℝ} (h : ∀ j, (M j).TensorLe (t j)) :
    (HermitianLattice.pi M).TensorLe (∑ j, t j) := by
  refine pi_induction (P := TensorLe) (fun e M t h => ?_) (tensorLe_of_muMax_le muMax_free_of_unique.le)
    TensorLe.tensor h
  obtain ⟨inj, eq_pull⟩ := M.reindex_eq_pull e
  simpa [eq_pull] using h.of_sqAt_eq (M := M.pull _ inj) (fun _ hx => hx) one_pos fun v x _ => by
    rw [one_mul, ← M.metric.squaredNormAt_pullBack _ inj]; rfl

omit [DecidableEq J] in
theorem coe_sum_ereal (t : J → ℝ) : ((∑ j, t j : ℝ) : EReal) = ∑ j, (t j : EReal) :=
  map_sum (⟨⟨Real.toEReal, rfl⟩, EReal.coe_add⟩ : ℝ →+ EReal) ..

/-- PAPER. Remark 25.18, second item (Gaudron and Rémond, Corollaire 5.5): every line of `M_1 ⊗ ⋯ ⊗ M_l`, over every
finite extension, has degree at most `∑ μ_max(M_i)`. -/
theorem absDeg_pi_le (M : ∀ j, HermitianLattice E (τ j) ℂ) : (HermitianLattice.pi M).absDeg 1 ≤ ∑ j, (M j).muMax := by
  by_cases zero : ∃ j, (M j).rank = 0
  · obtain ⟨j, hj⟩ := zero
    have rk_zero : (HermitianLattice.pi M).rank = 0 :=
      (rk_tensorSpanOfFamily fun j => (M j).finitelyGenerated).trans (Finset.prod_eq_zero (Finset.mem_univ j) hj)
    refine absDeg_le_iff.2 fun E' _ _ _ W hW => absurd (moduleRank_mono W.2.le) ?_
    exact not_le.2 ((rk_extendMod.trans rk_zero).trans_lt (hW ▸ one_pos))
  choose t ht using fun j => (M j).exists_muMax_eq (Nat.pos_of_ne_zero (not_exists.1 zero j))
  refine (TensorLe.pi fun j => tensorLe_of_muMax_le (ht j).le).absDeg_le.trans_eq ?_
  simp only [ht, coe_sum_ereal]

/-- PAPER. Remark 25.18, second item: the lines over `E` itself. -/
theorem deg_line_pi_le (M : ∀ j, HermitianLattice E (τ j) ℂ) {Y : (HermitianLattice.pi M).Saturated}
    (hY : QL.moduleRank Y.1 = 1) :
    ((HermitianLattice.pi M).metric.degree Y.1 : ℝ) ≤ ∑ j, (M j).muMax :=
  (deg_le_absDeg_self Y.2.le hY).trans (absDeg_pi_le M)

/-- The second item for a tensor product of tensor products, which is one tensor product up to the names of the
coordinates. -/
private theorem absDeg_pi_pi_le {σ : J → Type} [∀ j, Fintype (σ j)] [∀ j, DecidableEq (σ j)] {τ : ∀ j, σ j → Type}
    [∀ j s, Fintype (τ j s)] [∀ j s, DecidableEq (τ j s)] (M : ∀ j s, HermitianLattice E (τ j s) ℂ) :
    (HermitianLattice.pi fun j => HermitianLattice.pi (M j)).absDeg 1 ≤ ∑ j, ∑ s, (M j s).muMax := by
  let e : (∀ p : Σ j, σ j, τ p.1 p.2) ≃ ∀ j s, τ j s := Equiv.piCurry τ
  have le : (HermitianLattice.pi fun j => HermitianLattice.pi (M j)).carrierModule ≤
      ((HermitianLattice.pi fun p : Σ j, σ j => M p.1 p.2).reindex e).carrierModule := by
    refine (tensorSpanOfFamily_span _).le.trans (Submodule.span_le.2 ?_)
    rintro _ ⟨x, hx, rfl⟩
    choose y hy hxy using hx
    refine (mem_reindex _).2 (Set.mem_of_eq_of_mem (funext fun a => ?_)
      (mem_multiSpan (x := fun p : Σ j, σ j => y p.1 p.2) fun p => hy p.1 p.2))
    simp [tensorOfFamily, hxy, Fintype.prod_sigma, e, Equiv.piCurry, Sigma.curry]
  refine (absDeg_le_of_le_reindex e le fun v a b => ?_).trans ((absDeg_pi_le _).trans_eq (Fintype.sum_sigma _))
  simp [HermitianLattice.pi, Metric.pi, tensorMatrixOfFamily, Fintype.prod_sigma, e, Equiv.piCurry, Sigma.curry]

omit [∀ j, DecidableEq (τ j)] in
/-- The second item for lattices `M_j` with maps `A_j` into tensor products that multiply all squared norms by `c_j`. -/
theorem absDeg_pi_le_of_sqAt_eq {σ : J → Type} [∀ j, Fintype (σ j)] [∀ j, DecidableEq (σ j)] {τ' : ∀ j, σ j → Type}
    [∀ j s, Fintype (τ' j s)] [∀ j s, DecidableEq (τ' j s)] {M : ∀ j, HermitianLattice E (τ j) ℂ}
    {N : ∀ j s, HermitianLattice E (τ' j s) ℂ} {A : ∀ j, Matrix (∀ s, τ' j s) (τ j) E} {c : J → ℝ} (hc : ∀ j, 0 < c j)
    (maps : ∀ j, (M j).MapsTo (A j) (HermitianLattice.pi (N j)))
    (scales : ∀ j v, ∀ x ∈ (M j).carrierModule, (HermitianLattice.pi (N j)).metric.squaredNormAt v (A j *ᵥ x) =
      c j * (M j).metric.squaredNormAt v x) :
    (HermitianLattice.pi M).absDeg 1 ≤ ∑ j, ∑ s, (N j s).muMax + (∑ j, Real.log (c j) / 2 : ℝ) := by
  choose B _ left_inv using fun j =>
    exists_mulVec_mulVec_eq (Metric.eq_zero_of_squaredNormAt_eq_mul (fun _ => hc j) (scales j))
  have fixes x (hx : x ∈ (HermitianLattice.pi M).carrierModule) :
      tensorMatrixOfFamily B *ᵥ tensorMatrixOfFamily A *ᵥ x = x := by
    rw [mulVec_mulVec, tensorMatrixOfFamily_mul]
    exact tensorMatrixOfFamily_mulVec_eq_self (fun j y hy => (mulVec_mulVec ..).symm.trans (left_inv j y hy)) hx
  have inj x (hx : x ∈ (HermitianLattice.pi M).carrierModule) (zero : tensorMatrixOfFamily A *ᵥ x = 0) : x = 0 := by
    simpa [zero] using (fixes x hx).symm
  have bounded j : (M j).OpLe (A j) (HermitianLattice.pi (N j)).metric fun _ => √(c j) :=
    (opLe_iff _ fun _ => (c j).sqrt_nonneg).2 fun v x hx => by rw [scales j v x hx, Real.sq_sqrt (hc j).le]
  have sqrt_pos j : 0 < √(c j) := Real.sqrt_pos.2 (hc j)
  refine (absDeg_le_of_mapsTo (MapsTo.pi maps) inj (fun _ => Finset.prod_pos fun j _ => sqrt_pos j)
    (OpLe.pi (fun j _ => (sqrt_pos j).le) bounded)).trans (add_le_add (absDeg_pi_pi_le N) (le_of_eq ?_))
  simp [mean_const, Real.log_prod fun j _ => (sqrt_pos j).ne', fun j => Real.log_sqrt (hc j).le]

end QL.HermitianLattice
