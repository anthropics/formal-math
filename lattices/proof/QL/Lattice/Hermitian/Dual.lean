/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Lattice.Hermitian.Constructions
public import QL.Lattice.Hermitian.Module.PseudoBasis
import QL.Lattice.Hermitian.Module.Adapted
import QL.NumberField.Ideal.Basic

/-! # The dual lattice and the annihilators `W^⊥` -/

public section

namespace QL.HermitianLattice

open NumberField Matrix

variable {E 𝕜 : Type} [Field E] [NumberField E] [RCLike 𝕜] {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]
  {X Y : Submodule (𝓞 E) (ι → E)} (M : HermitianLattice E ι 𝕜) [M.Full]

/-- A lattice of full rank is `A (⨁ 𝔞_i e_i)` for an invertible matrix `A`. -/
theorem exists_eq_imageUnder_directSumOfIdeals :
    ∃ (𝔞 : ι → FractionalIdealOf E) (A : Matrix ι ι E),
      (∀ i, 𝔞 i ≠ 0) ∧ IsUnit A.det ∧ M.carrierModule = imageUnder A (directSumOfIdeals 𝔞) ∧
      dualModule M.carrierModule = imageUnder A⁻¹ᵀ (directSumOfIdeals fun i => (𝔞 i)⁻¹) := by
  obtain ⟨𝔞, e, hb⟩ := exists_isPseudoBasis M.finitelyGenerated
  replace hb := hb.comp_equiv (Fintype.equivFinOfCardEq M.rk_eq_card.symm)
  exact ⟨_, _, hb.ne, hb.eq_imageUnder_dual⟩

theorem dual_dual : M.dual.dual = M := by
  obtain ⟨𝔞, A, h0, hu, h1, h2⟩ := M.exists_eq_imageUnder_directSumOfIdeals
  refine HermitianLattice.ext ?_ M.metric.dualMetric_dualMetric
  change dualModule (dualModule M.carrierModule) = _
  rw [h2, dualModule_imageUnder, dualModule_directSumOfIdeals fun i => inv_ne_zero (h0 i), transpose_transpose,
    preimageUnder_eq_imageUnder (nonsing_inv_mul _ hu) (mul_nonsing_inv _ hu), h1]
  simp only [inv_inv]

/-- `W^⊥ = (M / W)^∨`. -/
theorem dual_pushForward [DecidableEq κ] {B : Matrix κ ι E} (hB : Function.Surjective B.mulVec) :
    (M.pushForward B hB).dual = M.dual.pull Bᵀ (injective_transpose_mulVec hB) :=
  HermitianLattice.ext (dualModule_imageUnder B M.carrierModule) (Metric.dualMetric_dualMetric _)

/-- `M^∨ / W^⊥ = W^∨`. -/
theorem dual_pull [DecidableEq κ] {A : Matrix ι κ E} (hA : Function.Injective A.mulVec) :
    (M.pull A hA).dual = M.dual.pushForward Aᵀ (Matrix.surjective_transpose_mulVec hA) := by
  refine HermitianLattice.ext (Submodule.ext fun u => ⟨fun hu => ?_, ?_⟩) ?_
  · obtain ⟨P, hP, hP'⟩ := (M.saturatedCut (LinearMap.range A.mulVecLin)).exists_proj
    obtain ⟨L, hL⟩ := mulVec_surjective_iff_exists_right_inverse.1 (Matrix.surjective_transpose_mulVec hA)
    replace hL : Lᵀ * A = 1 := by simpa using congrArg transpose hL
    have hPA : P * A = A := Matrix.ext_iff_mulVec.2 fun y => by
      rw [← mulVec_mulVec]
      exact hP' _ ((M.span_intersection _).ge ⟨Full.span_eq (M := M) ▸ Submodule.mem_top, y, rfl⟩)
    refine ⟨(Lᵀ * P)ᵀ *ᵥ u, fun x hx => ?_, ?_⟩
    · obtain ⟨hx', y, hy⟩ := hP x hx
      rw [mulVec_transpose, ← dotProduct_mulVec, ← mulVec_mulVec, ← hy, mulVecLin_apply, mulVec_mulVec, hL, one_mulVec]
      exact hu y (show A.mulVecLin y ∈ M.carrierModule from hy ▸ hx')
    · change Aᵀ *ᵥ _ = u
      rw [mulVec_mulVec, ← transpose_mul, Matrix.mul_assoc, hPA, hL, transpose_one, one_mulVec]
  · rintro ⟨w, hw, rfl⟩ y hy
    have := hw (A *ᵥ y) hy
    rwa [dotProduct_mulVec, ← mulVec_transpose] at this
  · change (M.metric.pullBack A hA).dualMetric = (M.metric.dualMetric.dualMetric.pullBack A hA).dualMetric
    rw [Metric.dualMetric_dualMetric]

theorem perp_eq_saturatedCut (W : M.Saturated) {B : Matrix κ ι E} (hk : LinearMap.ker B.mulVecLin = W.span) :
    M.perp W = M.dual.saturatedCut (LinearMap.range Bᵀ.mulVecLin) := by
  ext u
  rw [mem_perp]
  refine and_congr_right fun _ => ⟨fun hu => ?_, ?_⟩
  · obtain ⟨C, D, h⟩ := Matrix.exists_mul_add_mul_eq_one (hk.trans (range_subMat W.span).symm).le
    have h0 : (subMat W.span)ᵀ *ᵥ u = 0 := (forall_dotProduct_eq_zero_iff (range_subMat W.span)).1 hu
    refine ⟨Dᵀ *ᵥ u, ?_⟩
    rw [mulVecLin_apply, mulVec_mulVec, ← transpose_mul, eq_sub_of_add_eq' h, transpose_sub, transpose_mul, sub_mulVec,
      ← mulVec_mulVec, h0]
    simp
  · rintro ⟨w, rfl⟩ x hx
    rw [mulVecLin_apply, mulVec_transpose, ← dotProduct_mulVec, show B *ᵥ x = 0 from hk.ge (Submodule.subset_span hx),
      dotProduct_zero]

theorem span_perp (W : M.Saturated) {A : Matrix ι κ E} (hr : LinearMap.range A.mulVecLin = W.span) :
    (M.perp W).span = LinearMap.ker Aᵀ.mulVecLin := by
  have : (M.perp W).1 = M.dual.intersection (LinearMap.ker Aᵀ.mulVecLin) :=
    Submodule.ext fun u => M.mem_perp.trans (and_congr_right fun _ => forall_dotProduct_eq_zero_iff hr)
  rw [Sat.span, this, linearSpan, span_intersection, Full.span_eq, top_inf_eq]

theorem imageUnder_perp (W : M.Saturated) :
    imageUnder (quotientMatrix W.span)ᵀ (preimageUnder (quotientMatrix W.span)ᵀ M.dual.carrierModule) = (M.perp W).1 :=
  (M.dual.imageUnder_pull (injective_transpose_mulVec (quotientMatrix_surjective _))).trans
    (congrArg Subtype.val (M.perp_eq_saturatedCut W (ker_quotientMatrix _))).symm

/-! ## `W^⊥⊥ = W` -/

omit [NumberField E] in
/-- The members of `⨁ 𝔟_i e'_i` that vanish on `⨁_{i ∈ s} 𝔞_i e_i`, for dual bases `e` and `e'`. -/
private theorem vanish_iff {𝔞 𝔟 : ι → FractionalIdealOf E} {e e' : ι → ι → E} (b : IsPseudoBasis X 𝔞 e)
    (b' : IsPseudoBasis Y 𝔟 e') (h : ∀ i j, e' i ⬝ᵥ e j = if i = j then 1 else 0) (s : Set ι) {u : ι → E} :
    u ∈ ⨆ i ∈ sᶜ, idealLine (𝔟 i) (e' i) ↔ u ∈ Y ∧ ∀ x ∈ ⨆ i ∈ s, idealLine (𝔞 i) (e i), u ⬝ᵥ x = 0 := by
  classical
  refine ⟨fun hu => ⟨(iSup₂_le fun i _ => b'.eq ▸ le_iSup (fun i => idealLine (𝔟 i) (e' i)) i : _ ≤ Y) hu,
    fun x hx => ?_⟩, fun ⟨hu, h0⟩ => ?_⟩
  · obtain ⟨c, -, rfl⟩ := (b'.restrict sᶜ).mem_iff.1 hu
    obtain ⟨d, -, rfl⟩ := (b.restrict s).mem_iff.1 hx
    have ne (i : (sᶜ : Set ι)) (j : s) : i.1 ≠ j.1 := fun e => i.2 (e ▸ j.2)
    simp [sum_dotProduct, dotProduct_sum, h, ne]
  · obtain ⟨c, hc, rfl⟩ := b'.mem_iff.1 hu
    refine Submodule.sum_mem _ fun i _ => ?_
    by_cases hi : i ∈ s
    · obtain ⟨a, ha, a0⟩ := exists_mem_ne_zero (b.ne i)
      have coeff_zero : c i = 0 := by
        simpa [sum_dotProduct, h, a0] using
          h0 _ (Submodule.mem_iSup_of_mem i (Submodule.mem_iSup_of_mem hi (smul_mem_idealLine ha _)))
      simp [coeff_zero]
    · exact Submodule.mem_iSup_of_mem i (Submodule.mem_iSup_of_mem hi (smul_mem_idealLine (hc i) _))

/-- Proof of P01 Lemma 10.5 (Duality): `(⨁ 𝔞_i e_i)^∨ = ⨁ 𝔞_i⁻¹ e_i^∨`. -/
private theorem exists_dualBasis {𝔞 : ι → FractionalIdealOf E} {e : ι → ι → E} (hb : IsPseudoBasis X 𝔞 e) :
    ∃ e' : ι → ι → E, (∀ i j, e' i ⬝ᵥ e j = if i = j then 1 else 0) ∧
      IsPseudoBasis (dualModule X) (fun i => (𝔞 i)⁻¹) e' := by
  obtain ⟨hu, -, dual_eq⟩ := hb.eq_imageUnder_dual
  have inv_mul := nonsing_inv_mul _ hu
  have indep := linearIndependent_rows_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 (isUnit_nonsing_inv_det _ hu))
  generalize (of e)ᵀ⁻¹ = B at dual_eq inv_mul indep
  have rows : (fun i => Bᵀ *ᵥ Pi.single i 1) = B.row := by ext; simp
  refine ⟨B.row, fun i j => (congrFun₂ inv_mul i j).trans one_apply, ?_⟩
  rw [← rows] at indep ⊢
  exact dual_eq ▸ (isPseudoBasis_directSumOfIdeals fun i => inv_ne_zero (hb.ne i)).imageUnder indep

/-- Proof of P01 Lemma 10.5 (Duality): for `M = ⨁ 𝔞_i e_i` and `W = ⨁_{i ∈ s} 𝔞_i e_i` we have
`W^⊥ = ⨁_{i ∉ s} 𝔞_i⁻¹ e_i^∨`. -/
private theorem exists_perp_eq (W : M.Saturated) :
    ∃ (𝔞 : ι → FractionalIdealOf E) (e e' : ι → ι → E) (s : Set ι),
      IsPseudoBasis M.carrierModule 𝔞 e ∧ W.1 = (⨆ i ∈ s, idealLine (𝔞 i) (e i)) ∧
      (∀ i j, e' i ⬝ᵥ e j = if i = j then 1 else 0) ∧
      IsPseudoBasis (dualModule M.carrierModule) (fun i => (𝔞 i)⁻¹) e' ∧ (M.perp W).1 = ⨆ i ∈ sᶜ,
        idealLine (𝔞 i)⁻¹ (e' i) := by
  obtain ⟨𝔞, e, b⟩ := exists_isPseudoBasis (M.fg_of_le W.2.le)
  obtain ⟨𝔟, f, hb⟩ := b.exists_extend W.2
  obtain ⟨σ⟩ : Nonempty (ι ≃ Fin (QL.moduleRank W.1) ⊕ Fin (M.rank - QL.moduleRank W.1)) :=
    ⟨Fintype.equivOfCardEq (M.rk_eq_card.symm.trans hb.rk_eq)⟩
  have hW : W.1 = ⨆ j ∈ Set.range Sum.inl, idealLine (Sum.elim 𝔞 𝔟 j) (Sum.elim e f j) := by
    rw [iSup_range]
    exact b.eq
  generalize Sum.elim 𝔞 𝔟 = 𝔠, Sum.elim e f = g, Set.range Sum.inl = s at hb hW
  rw [← σ.iSup_comp] at hW
  replace hb := hb.comp_equiv σ
  obtain ⟨e', h, hb'⟩ := exists_dualBasis hb
  refine ⟨𝔠 ∘ σ, g ∘ σ, e', σ ⁻¹' s, hb, hW, h, hb', Submodule.ext fun u => ?_⟩
  rw [mem_perp, vanish_iff hb hb' h]
  exact and_congr_right' (forall_congr' fun _ => imp_congr_left (SetLike.ext_iff.1 hW _))

/-- Proof of P01 Lemma 10.5 (Duality): `W` is the set of elements at which `W^⊥` vanishes. -/
theorem mem_iff_perp (W : M.Saturated) {x : ι → E} :
    x ∈ W.1 ↔ x ∈ M.carrierModule ∧ ∀ u ∈ (M.perp W).1, x ⬝ᵥ u = 0 := by
  obtain ⟨𝔞, e, e', s, hb, hW, h, hb', hW'⟩ := M.exists_perp_eq W
  rw [hW', ← vanish_iff hb' hb (fun i j => by rw [dotProduct_comm, h]; simp only [eq_comm]), compl_compl, hW]

end QL.HermitianLattice
