/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Lattice.Hermitian.Degree.TopPower
import QL.Lattice.Hermitian.Module.Adapted
import QL.NumberField.Ideal.Basis

/-! # (Index) of P01 Lemma 10.5 -/

public section

namespace QL

open NumberField Module Matrix FractionalIdeal
open scoped nonZeroDivisors

variable {E 𝕜 : Type} [Field E] [NumberField E] [RCLike 𝕜] [AllPlaces E 𝕜] {ι : Type} [Fintype ι] {r : ℕ}
  {X Y : Submodule (𝓞 E) (ι → E)}

omit [Fintype ι] in
/-- The index of `⨁ 𝔟_i f_i` in `⨁ 𝔞_i e_i` for `f_i = ∑_j T_ij e_j`. -/
private theorem relIndex_eq {𝔞 𝔟 : Fin r → FractionalIdealOf E}
    {e : Fin r → ι → E} {T : Matrix (Fin r) (Fin r) E} (bY : IsPseudoBasis Y 𝔞 e)
    (bX : IsPseudoBasis X 𝔟 fun s => T s ᵥ* of e) (hT : T.det ≠ 0) (hXY : X ≤ Y) :
    (X.toAddSubgroup.relIndex Y.toAddSubgroup : ℚ) =
      |Algebra.norm ℚ T.det| * (∏ i, absNorm (𝔟 i)) / ∏ i, absNorm (𝔞 i) := by
  have injective : Function.Injective (of e)ᵀ.mulVec := mulVec_injective_iff.2 bY.indep
  have hX : X = imageUnder (of e)ᵀ (imageUnder Tᵀ (directSumOfIdeals 𝔟)) := by
    rw [imageUnder_imageUnder, ← transpose_mul]; exact bX.eq_imageUnder
  have hle : imageUnder Tᵀ (directSumOfIdeals 𝔟) ≤ directSumOfIdeals 𝔞 :=
    (Submodule.map_le_map_iff_of_injective injective _ _).1 (hX.ge.trans (hXY.trans bY.eq_imageUnder.le))
  obtain ⟨a, ha, da⟩ := NumberFields.exists_basis_directSumOfIdeals bY.ne
  obtain ⟨b, hb, db⟩ := NumberFields.exists_basis_directSumOfIdeals bX.ne
  let τ := (Tᵀ.toLinearEquiv' (invertibleOfIsUnitDet _ (det_transpose T ▸ hT.isUnit))).restrictScalars ℚ
  have index_eq_det := AddSubgroup.relIndex_eq_abs_det _ _ (Submodule.toAddSubgroup_mono hle) (b.map τ) a (by
    change (directSumOfIdeals 𝔟).toAddSubgroup.map τ.toAddEquiv.toAddMonoidHom = _
    rw [hb, AddMonoidHom.map_closure, ← Set.range_comp]; rfl) ha
  have det_mul := congrArg abs ((Pi.basis fun _ => integralBasis E).det_mul_det a (b.map τ))
  have det_τ : LinearMap.det τ.toLinearMap = Algebra.norm ℚ T.det :=
    (LinearMap.det_restrictScalars (f := toLin' Tᵀ)).trans (by rw [LinearMap.det_toLin', det_transpose])
  have index_map := AddSubgroup.relIndex_map_map_of_injective (f := (of e)ᵀ.mulVecLin.toAddMonoidHom)
    (imageUnder Tᵀ (directSumOfIdeals 𝔟)).toAddSubgroup (directSumOfIdeals 𝔞).toAddSubgroup injective
  rw [abs_mul, da, ← index_eq_det, Basis.coe_map, ← LinearEquiv.coe_coe, Basis.det_comp, abs_mul, db, det_τ] at det_mul
  rw [eq_div_iff (Finset.prod_ne_zero_iff.2 fun i _ => mt absNorm_eq_zero_iff.1 (bY.ne i)), ← det_mul, mul_comm,
    ← index_map]
  congr 3
  · exact congrArg Submodule.toAddSubgroup hX
  · exact congrArg Submodule.toAddSubgroup bY.eq_imageUnder

namespace HermitianLattice

variable {M : HermitianLattice E ι 𝕜}

omit [AllPlaces E 𝕜] in
/-- Proof of P01 Lemma 10.5 (Index): if `∧^r M = 𝔞 w`, then `∧^r X = 𝔞' w` with `𝔞' ⊆ 𝔞` and `[M : X] = Nm(𝔞') /
Nm(𝔞)`. -/
theorem IsPair.exists_sub (hX : X ≤ M.carrierModule) (hr : M.rank = r)
    (hr' : QL.moduleRank X = r) {𝔞 : FractionalIdealOf E} {w : IndexSubset (Fintype.card ι) r → E}
    (p : (M.power r).IsPair 𝔞 w) :
    ∃ 𝔞', ((M.sublattice X hX).power r).IsPair 𝔞' w ∧ 𝔞' ≤ 𝔞 ∧
      (X.toAddSubgroup.relIndex M.carrierModule.toAddSubgroup : ℚ) = absNorm 𝔞' / absNorm 𝔞 := by
  obtain ⟨𝔠, e, bM⟩ : ∃ (𝔠 : Fin r → FractionalIdealOf E) (e : Fin r → ι → E), IsPseudoBasis M.carrierModule 𝔠 e :=
    hr ▸ exists_isPseudoBasis M.finitelyGenerated
  obtain ⟨𝔟, f, bX⟩ : ∃ (𝔟 : Fin r → FractionalIdealOf E) (f : Fin r → ι → E), IsPseudoBasis X 𝔟 f :=
    hr' ▸ exists_isPseudoBasis (M.fg_of_le hX)
  choose T hT using fun s => (Submodule.mem_span_range_iff_exists_fun E).1
    ((bX.span_eq.ge.trans ((Submodule.span_mono hX).trans bM.span_eq.le)) (Submodule.subset_span ⟨s, rfl⟩))
  obtain rfl : f = fun s => of T s ᵥ* of e := funext fun s => by rw [vecMul_eq_sum]; exact (hT s).symm
  have pM := isPair_power bM
  have pX := isPair_power (M := M.sublattice X hX) bX
  obtain ⟨c, hc, rfl⟩ := exists_smul_eq_of_idealLine_eq pM.ne p.ne' (p.eq.symm.trans pM.eq)
  rw [powerVec_vecMul, hc, smul_smul] at pX
  have scalar_ne := left_ne_zero_of_smul pX.ne'
  have q : ((M.sublattice X hX).power r).IsPair (spanSingleton (𝓞 E)⁰ ((of T).det * c) * ∏ i, 𝔟 i) w :=
    ⟨mul_ne_zero (spanSingleton_ne_zero_iff.2 scalar_ne) pX.ne, p.ne', pX.eq.trans (idealLine_smul ..)⟩
  refine ⟨_, q, le_of_idealLine_le p.ne' (q.eq.ge.trans ((carrierModule_power_mono hX r).trans p.eq.le)), ?_⟩
  rw [relIndex_eq bM bX (left_ne_zero_of_mul scalar_ne) hX]
  simp only [map_mul, map_prod, absNorm_span_singleton, abs_mul]
  rw [mul_right_comm, mul_comm (_ * _), mul_div_mul_left _ _
    (abs_ne_zero.2 (Algebra.norm_ne_zero_iff.2 (right_ne_zero_of_mul scalar_ne)))]

/-- Proof of P01 Lemma 10.5 (Index): the formula for the degree of Definition 10.4. -/
theorem degTop_sub (hX : X ≤ M.carrierModule) (hr : QL.moduleRank X = M.rank) :
    (M.sublattice X hX).degTop =
    M.degTop - Real.log (X.toAddSubgroup.relIndex M.carrierModule.toAddSubgroup) / finrank ℚ E := by
  obtain ⟨𝔞, w, p⟩ := exists_isPair_power (M := M) rfl
  obtain ⟨𝔞', q, -, e⟩ := p.exists_sub hX rfl hr
  rw [degTop_eq_degOne (M := M.sublattice X hX) hr, degTop_eq_degOne rfl, p.degOne_eq, q.degOne_eq,
    ← Rat.cast_natCast, e, Rat.cast_div, Real.log_div (absNorm_pos q.ne).ne' (absNorm_pos p.ne).ne', Metric.pairDeg,
    Metric.pairDeg]
  change _ - mean (fun v => Real.log ((M.power _).metric.normAt v w)) = _
  ring

end HermitianLattice

theorem relIndex_ne_zero_iff (hY : Y.FG) (hXY : X ≤ Y) :
    X.toAddSubgroup.relIndex Y.toAddSubgroup ≠ 0 ↔ moduleRank X = moduleRank Y := by
  classical
  refine ⟨fun hi => le_antisymm (moduleRank_mono hXY) (Submodule.finrank_mono (Submodule.span_le.2 fun y hy => ?_)),
    fun hr => ?_⟩
  · obtain ⟨k, hk, -, hm⟩ := AddSubgroup.exists_nsmul_mem_of_relIndex_ne_zero hi (a := y) hy
    exact mem_linearSpan_of_smul_mem (Nat.cast_ne_zero.2 hk.ne') (Nat.cast_smul_eq_nsmul E k y ▸ hm.1)
  · obtain ⟨𝔞, w, p⟩ := HermitianLattice.exists_isPair_power (𝕜 := ℂ) (M := ⟨Y, hY, .std⟩) (r := moduleRank Y) rfl
    obtain ⟨𝔞', q, -, e⟩ := HermitianLattice.IsPair.exists_sub (𝕜 := ℂ) (M := ⟨Y, hY, .std⟩) hXY rfl hr p
    have index_pos := div_pos (absNorm_pos q.ne) (absNorm_pos p.ne)
    rw [← Rat.cast_div, ← e, Rat.cast_natCast] at index_pos
    exact (Nat.cast_pos.1 index_pos).ne'

namespace Metric

variable (h : Metric E ι 𝕜)

/-- PAPER. (Index) of P01 Lemma 10.5. -/
theorem deg_eq_sub_log_relIndex {𝕜 : Type} [RCLike 𝕜] [AllPlaces E 𝕜] (h : Metric E ι 𝕜) (hY : Y.FG) (hXY : X ≤ Y)
    (hi : X.toAddSubgroup.relIndex Y.toAddSubgroup ≠ 0) :
    h.degree X = h.degree Y - Real.log (X.toAddSubgroup.relIndex Y.toAddSubgroup) / finrank ℚ E := by
  have top_power := HermitianLattice.degTop_sub (M := ⟨Y, hY, h⟩) hXY ((relIndex_ne_zero_iff hY hXY).1 hi)
  rwa [HermitianLattice.degTop_eq_deg, HermitianLattice.degTop_eq_deg] at top_power

/-- By (Index), a sublattice of full rank has at most the degree of the lattice. -/
theorem deg_le_of_rk_eq (hY : Y.FG) (hXY : X ≤ Y) (hr : moduleRank X = moduleRank Y) : h.degree X ≤ h.degree Y := by
  rw [h.deg_eq_sub_log_relIndex hY hXY ((relIndex_ne_zero_iff hY hXY).2 hr)]
  exact sub_le_self _ (div_nonneg (Real.log_natCast_nonneg _) degree_pos.le)

/-- By (Index), a proper sublattice of full rank has a smaller degree. -/
theorem deg_lt_of_rk_eq (hY : Y.FG) (hXY : X < Y) (hr : moduleRank X = moduleRank Y) : h.degree X < h.degree Y := by
  have finite := (relIndex_ne_zero_iff hY hXY.le).2 hr
  have ne_one : X.toAddSubgroup.relIndex Y.toAddSubgroup ≠ 1 := fun e =>
    hXY.not_ge fun x hx => AddSubgroup.relIndex_eq_one.1 e hx
  rw [h.deg_eq_sub_log_relIndex hY hXY.le finite]
  exact sub_lt_self _ (div_pos (Real.log_pos (by norm_cast; omega)) degree_pos)

/-- The degree of `𝔞 X` for an ideal `𝔞` of `𝓞`. -/
theorem deg_ideal_smul (hX : X.FG) {𝔞 : Ideal (𝓞 E)} (h𝔞 : 𝔞 ≠ ⊥) :
    h.degree (𝔞 • X) = h.degree X - moduleRank X * Real.log (Ideal.absNorm 𝔞) / finrank ℚ E := by
  obtain ⟨𝔟, e, b⟩ := exists_isPseudoBasis hX
  have log_norm (i) : Real.log (FractionalIdeal.absNorm ((𝔞 : FractionalIdealOf E) * 𝔟 i) : ℚ) =
      Real.log (Ideal.absNorm 𝔞) + Real.log (FractionalIdeal.absNorm (𝔟 i) : ℚ) := by
    rw [map_mul, Rat.cast_mul, Real.log_mul (absNorm_pos (FractionalIdeal.coeIdeal_ne_zero.2 h𝔞)).ne'
      (absNorm_pos (b.ne i)).ne', FractionalIdeal.coeIdeal_absNorm, Rat.cast_natCast]
  rw [(b.ideal_smul h𝔞).deg_eq, b.deg_eq h]
  simp only [log_norm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

end Metric

/-- (Index) of P01 Lemma 10.5, last assertion, weak form. -/
theorem HermitianLattice.deg_le_satOf (M : HermitianLattice E ι 𝕜) (hX : X ≤ M.carrierModule) :
    M.metric.degree X ≤ M.metric.degree (M.saturationOf X).1 :=
  M.metric.deg_le_of_rk_eq (M.fg_of_le (M.saturationOf X).2.le) (le_satOf hX) (M.rk_satOf hX).symm

/-- PAPER. (Index) of P01 Lemma 10.5, last assertion. -/
theorem HermitianLattice.deg_lt_satOf {𝕜 : Type} [RCLike 𝕜] [AllPlaces E 𝕜] (M : HermitianLattice E ι 𝕜)
    (hX : X ≤ M.carrierModule) (hs : ¬M.IsSaturated X) :
    M.metric.degree X < M.metric.degree (M.saturationOf X).1 :=
  M.metric.deg_lt_of_rk_eq (M.fg_of_le (M.saturationOf X).2.le)
    ((le_satOf hX).lt_of_ne fun e => hs (e ▸ (M.saturationOf X).2))
    (M.rk_satOf hX).symm

end QL
