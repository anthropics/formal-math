/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Lattice.Hermitian.Degree.Transport
public import QL.Lattice.Hermitian.Dual

/-! # (Duality) of P01 Lemma 10.5 -/

public section

namespace QL.HermitianLattice

open NumberField Matrix
open scoped ComplexOrder

variable {E 𝕜 : Type} [Field E] [NumberField E] [RCLike 𝕜] [AllPlaces E 𝕜] {ι : Type} [Fintype ι] [DecidableEq ι]
  (M : HermitianLattice E ι 𝕜) [M.Full]

/-- Proof of P01 Lemma 10.5 (Duality): the Gram matrices of the dual basis are the inverses of the conjugates. -/
theorem deg_dual : M.dual.deg = -M.deg := by
  obtain ⟨𝔞, A, ne_zero, hu, mod_eq, dual_eq⟩ := M.exists_eq_imageUnder_directSumOfIdeals
  have hA := mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 hu)
  have hA' := mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det A⁻¹ᵀ).2 (by
    rw [det_transpose]; exact isUnit_nonsing_inv_det _ hu))
  have deg_eq := deg_ofIdeals (M.metric.pullBack A hA) ne_zero
  have deg_dual_eq := deg_ofIdeals (M.metric.dualMetric.pullBack _ hA') fun i => inv_ne_zero (ne_zero i)
  have gram_inv v : (M.metric.dualMetric.pullBack _ hA').gram v = ((M.metric.pullBack A hA).gram v)⁻¹ᵀ := by
    simp only [Metric.pullBack, Metric.dualMetric, Matrix.mul_inv_rev, transpose_map, transpose_mul,
      ← Matrix.inv_map_ringHom,
      ← conjTranspose_nonsing_inv, Matrix.mul_assoc]
    rfl
  have re_inv v :
      RCLike.re ((M.metric.pullBack A hA).gram v).det⁻¹ = (RCLike.re ((M.metric.pullBack A hA).gram v).det)⁻¹ := by
    rw [← RCLike.conj_eq_iff_re.1 ((M.metric.pullBack A hA).posDef v).det_pos.le.star_eq, ← RCLike.ofReal_inv,
      RCLike.ofReal_re, RCLike.ofReal_re]
  change M.metric.dualMetric.degree (dualModule M.carrierModule) = -M.metric.degree M.carrierModule
  rw [dual_eq, mod_eq, ← Metric.deg_pullBack _ hA (fg_directSumOfIdeals _), ← Metric.deg_pullBack _ hA'
    (fg_directSumOfIdeals _)]
  refine deg_dual_eq.trans (.trans ?_ (congrArg Neg.neg deg_eq).symm)
  simp only [gram_inv, det_transpose, det_nonsing_inv, Ring.inverse_eq_inv', re_inv, Real.log_inv, map_inv₀,
    Rat.cast_inv, mean_neg, Finset.sum_neg_distrib]
  ring

/-- (Duality) of P01 Lemma 10.5, first assertion. -/
theorem mu_dual : M.dual.slopeOfLattice = -M.slopeOfLattice := by
  change M.dual.deg / M.dual.rank = -(M.deg / M.rank)
  rw [deg_dual, rk_eq_card, rk_eq_card, neg_div]

/-- (Duality) of P01 Lemma 10.5: `W ↦ W^⊥` is a bijection onto the saturated submodules of `M^∨`. -/
theorem exists_iso_dual :
    ∃ e : Degree.Iso M.degree.dual M.dual.degree, ∀ W : M.Saturated, e (OrderDual.toDual W) = M.perp W := by
  have perp (W : M.Saturated) : M.rank - QL.moduleRank W.1 = QL.moduleRank (M.perp W).1 ∧
      M.metric.degree W.1 - M.deg = M.dual.metric.degree (M.perp W).1 := by
    have hB := quotientMatrix_surjective W.span
    obtain ⟨rk_add, deg_add⟩ := M.deg_imageUnder_pushForward W hB (ker_quotientMatrix _) W.2.le le_rfl
    have rk_perp := M.dual.rk_pull (injective_transpose_mulVec hB)
    have deg_perp := M.dual.deg_pull (injective_transpose_mulVec hB)
    rw [← M.dual_pushForward hB, rk_eq_card, ← (M.pushForward _ hB).rk_eq_card] at rk_perp
    rw [← M.dual_pushForward hB, deg_dual] at deg_perp
    rw [M.perp_eq_saturatedCut W (ker_quotientMatrix _)]
    refine ⟨((Nat.sub_eq_of_eq_add rk_add.symm).trans rk_perp :), .trans ?_ deg_perp⟩
    rw [deg, ← deg_add]
    simp [pushForward]
  refine ⟨⟨OrderEmbedding.ofMapLEIff (fun W => M.perp (OrderDual.ofDual W))
    fun b a => ⟨fun h x hx => ?_, fun h u hu => ?_⟩, ?_, fun W => (add_eq_left.2 moduleRank_bot).trans (perp _).1,
    fun W => (add_eq_left.2 M.dual.metric.deg_bot).trans (perp _).2⟩, fun _ => rfl⟩
  · exact (M.mem_iff_perp _).2 ⟨((M.mem_iff_perp _).1 hx).1, fun u hu => ((M.mem_iff_perp _).1 hx).2 u (h hu)⟩
  · exact M.mem_perp.2 ⟨(M.mem_perp.1 hu).1, fun x hx => (M.mem_perp.1 hu).2 x (h hx)⟩
  · have bidual : M.dual.dual.carrierModule = M.carrierModule := congrArg HermitianLattice.carrierModule M.dual_dual
    rw [Set.Icc_bot_top, Set.range_eq_univ]
    exact fun V => ⟨OrderDual.toDual ⟨(M.dual.perp V).1, bidual ▸ (M.dual.perp V).2⟩,
      Subtype.ext (Submodule.ext fun u => M.mem_perp.trans (M.dual.mem_iff_perp V).symm)⟩

/-- (Duality) of P01 Lemma 10.5, last assertion. -/
theorem muMax_dual : M.dual.muMax = -M.muMin :=
  M.exists_iso_dual.choose.muMax_eq.symm.trans (M.degree.muMaxOn_dual ⊥ ⊤)

omit [DecidableEq ι] [M.Full] in
/-- (Duality) of P01 Lemma 10.5 for a lattice of any rank. -/
theorem mu_dual_coords : M.coords.dual.slopeOfLattice = -M.slopeOfLattice ∧ M.coords.dual.muMax = -M.muMin := by
  rw [mu_dual, muMax_dual, mu_coords, muMin_coords]
  exact ⟨rfl, rfl⟩

end QL.HermitianLattice
