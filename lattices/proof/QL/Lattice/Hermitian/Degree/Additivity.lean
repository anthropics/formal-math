/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Lattice.Hermitian.Degree.Scaling
import QL.Lattice.Hermitian.Module.Adapted
import QL.Lattice.Hermitian.Metric.Quotient
import QL.LinAlg.Positive.Hermitian

/-! # (Additivity) and (Images) of P01 Lemma 10.5 -/

public section

namespace QL.HermitianLattice

open NumberField Module Matrix
open scoped ComplexOrder

variable {E 𝕜 : Type} [Field E] [NumberField E] [RCLike 𝕜] [AllPlaces E 𝕜] {ι κ : Type} [Fintype ι] [Fintype κ]
  {X : Submodule (𝓞 E) (ι → E)} (M : HermitianLattice E ι 𝕜)

/-- (Additivity) of P01 Lemma 10.5, for any matrix `B` with kernel `W_E` and any sublattice `X ⊇ W`. -/
theorem deg_imageUnder_pushForward [DecidableEq ι] [DecidableEq κ] (W : M.Saturated) {B : Matrix κ ι E}
    (hB : Function.Surjective B.mulVec) (hk : LinearMap.ker B.mulVecLin = W.span) (hW : W.1 ≤ X)
    (hX : X ≤ M.carrierModule) :
    QL.moduleRank (imageUnder B X) + QL.moduleRank W.1 = QL.moduleRank X ∧
      (M.metric.pushForward B hB).degree (imageUnder B X) + M.metric.degree W.1 = M.metric.degree X := by
  obtain ⟨𝔞, e, hb⟩ := exists_isPseudoBasis (M.fg_of_le W.2.le)
  obtain ⟨𝔟, f, hc⟩ := hb.exists_extend (M := (M.sublattice X hX)) ⟨hW, fun x hx => W.2.mem x (hX hx)⟩
  replace hc : IsPseudoBasis X _ _ := hc
  have hk' : LinearMap.ker B.mulVecLin = Submodule.span E (Set.range e) := hk.trans hb.span_eq
  have hd := hc.imageUnder_inr hk'
  refine ⟨by rw [hd.rk_eq, hc.rk_eq]; simp [add_comm], ?_⟩
  have ker_eq : LinearMap.ker B.mulVecLin = LinearMap.range (of e)ᵀ.mulVecLin := by rw [range_mulVecLin, hk']; rfl
  obtain ⟨C, D, sum_one⟩ := Matrix.exists_mul_add_mul_eq_one ker_eq.le
  have kills : B * (of e)ᵀ = 0 := Matrix.ext_iff_mulVec.2 fun x => by
    simpa using (ker_eq.ge ⟨x, rfl⟩ : B *ᵥ (of e)ᵀ *ᵥ x = 0)
  have log_det v : Real.log (M.metric.gramDeterminant v (Sum.elim e f)) =
      Real.log (M.metric.gramDeterminant v e) +
        Real.log ((M.metric.pushForward B hB).gramDeterminant v fun j => B *ᵥ f j) := by
    rw [← Real.log_mul (M.metric.gramDeterminant_pos v hb.indep).ne' (Metric.gramDeterminant_pos _ v hd.indep).ne']
    have kills_at : B.map v * (of e)ᵀ.map v = 0 := by rw [← Matrix.map_mul, kills, Matrix.map_zero _ (map_zero _)]
    have sum_one_at : (of e)ᵀ.map v * C.map v + D.map v * B.map v = 1 := by
      rw [← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_add _ (map_add _), sum_one,
        Matrix.map_one _ (map_zero _) (map_one _)]
    have product :=
      Matrix.det_gram_fromCols (M.metric.posDef v) (M.metric.posDef_pushForward_inv hB v)
        ((of f)ᵀ.map v) kills_at sum_one_at
    have cols : (of (Sum.elim e f))ᵀ.map v = fromCols ((of e)ᵀ.map v) ((of f)ᵀ.map v) := by
      ext i (j | j) <;> rfl
    have image : (of fun j => B *ᵥ f j)ᵀ.map v = B.map v * (of f)ᵀ.map v := by
      rw [← Matrix.map_mul]; rfl
    refine congrArg _ (RCLike.ofReal_injective (K := 𝕜) ?_)
    simp only [RCLike.ofReal_mul, Metric.coe_gramDeterminant, Metric.gramOf_eq, det_transpose, Metric.gram_pushForward,
      cols, image, product]
  rw [hd.deg_eq, hb.deg_eq, hc.deg_eq]
  simp only [log_det, mean_add, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  ring

theorem rk_subquotient_add [DecidableEq ι] {a b : M.Saturated} (h : a ≤ b) :
    (M.subquotient a b).rank + QL.moduleRank a.1 = QL.moduleRank b.1 :=
  (M.deg_imageUnder_pushForward a (quotientMatrix_surjective _) (ker_quotientMatrix _) h b.2.le).1

theorem deg_subquotient_add [DecidableEq ι] {a b : M.Saturated} (h : a ≤ b) :
    (M.subquotient a b).deg + M.metric.degree a.1 = M.metric.degree b.1 :=
  (M.deg_imageUnder_pushForward a (quotientMatrix_surjective _) (ker_quotientMatrix _) h b.2.le).2

/-- (Additivity) of P01 Lemma 10.5. -/
theorem deg_eq_add_quotient [DecidableEq ι] (W : M.Saturated) : M.deg = W.asLattice.deg + (M.quotient W).deg :=
  (M.deg_subquotient_add (b := ⊤) le_top).symm.trans (add_comm ..)

theorem rk_eq_add_quotient [DecidableEq ι] (W : M.Saturated) : M.rank = W.asLattice.rank + (M.quotient W).rank :=
  (M.rk_subquotient_add (b := ⊤) le_top).symm.trans (add_comm ..)

theorem rk_quotient_pos [DecidableEq ι] {W : M.Saturated} (h : W ≠ ⊤) : 0 < (M.quotient W).rank :=
  Nat.pos_of_ne_zero fun e => h
    (Saturated.eq_of_le_of_rk_le le_top ((M.rk_eq_add_quotient W).trans (add_eq_left.2 e)).le)

/-- (Images) of P01 Lemma 10.5. The kernel `Z` is saturated: it is `M.saturatedCut (ker A)`. -/
theorem mu_quotient_le_mu_imageUnder_operatorNorm {𝕜 : Type} [RCLike 𝕜] [AllPlaces E 𝕜] (M : HermitianLattice E ι 𝕜)
    [DecidableEq ι] (A : Matrix κ ι E) (h' : Metric E κ 𝕜) (hZ : M.saturatedCut (LinearMap.ker A.mulVecLin) ≠ ⊤) :
    (M.quotient (M.saturatedCut (LinearMap.ker A.mulVecLin))).slopeOfLattice ≤
      h'.submoduleSlope (imageUnder A M.carrierModule) + mean fun v => Real.log (M.operatorNorm A h' v) := by
  have norm_pos := M.operatorNorm_pos (h' := h') (M.saturatedCut_ker_ne_top.1 hZ)
  have norm_le := M.opLe_operatorNorm (A := A) (h' := h')
  set Z := M.saturatedCut (LinearMap.ker A.mulVecLin)
  have surjective := quotientMatrix_surjective Z.span
  have ker_eq := ker_quotientMatrix Z.span
  set B := quotientMatrix Z.span
  obtain ⟨C, factor, induced_le⟩ := norm_le.exists_pushForward (fun v => (norm_pos v).le) surjective
    (ker_eq.trans_le Z.span_le) (ker_eq.trans_le (Submodule.span_le.2 fun _ h => h.2))
  have injective := eq_zero_of_mem_imageUnder (X := M.carrierModule) factor fun x hx h =>
    ker_eq.ge (Submodule.subset_span ⟨hx, h⟩)
  have rk_eq : QL.moduleRank (imageUnder A M.carrierModule) = (M.quotient Z).rank := by
    rw [← factor, ← imageUnder_imageUnder]
    exact rk_imageUnder injective
  have rk_pos : (0 : ℝ) < (M.quotient Z).rank := Nat.cast_pos.2 (M.rk_quotient_pos hZ)
  have deg_le : (M.quotient Z).deg ≤ h'.degree (imageUnder C (imageUnder B M.carrierModule)) +
      (M.quotient Z).rank * (mean fun v => Real.log (M.operatorNorm A h' v ^ 2)) / 2 :=
    (M.pushForward B surjective).metric.deg_le_deg_imageUnder (M.pushForward B surjective).finitelyGenerated injective
      h' (fun v => pow_pos (norm_pos v) 2) ((opLe_iff _ fun v => (norm_pos v).le).1 induced_le)
  rw [imageUnder_imageUnder, factor] at deg_le
  simp only [Real.log_pow, mean_mul_left, Nat.cast_ofNat] at deg_le
  change (M.quotient Z).deg / (M.quotient Z).rank ≤ _
  rw [Metric.submoduleSlope, rk_eq, div_add' _ _ _ rk_pos.ne']
  exact div_le_div_of_nonneg_right (by linarith) rk_pos.le

/-- (Images) of P01 Lemma 10.5 with any bounds `c_v > 0` for the norms `‖f‖_v`. -/
theorem mu_quotient_le_mu_imageUnder [DecidableEq ι] {A : Matrix κ ι E} {h' : Metric E κ 𝕜} {c : Place E 𝕜 → ℝ}
    (hc : ∀ v, 0 < c v) (hA : M.OpLe A h' c) (hZ : M.saturatedCut (LinearMap.ker A.mulVecLin) ≠ ⊤) :
    (M.quotient (M.saturatedCut (LinearMap.ker A.mulVecLin))).slopeOfLattice ≤
      h'.submoduleSlope (imageUnder A M.carrierModule) + mean fun v => Real.log (c v) :=
  (M.mu_quotient_le_mu_imageUnder_operatorNorm A h' hZ).trans
    (add_le_add_right (hA.mean_log_operatorNorm_le hc (M.saturatedCut_ker_ne_top.1 hZ)) _)

/-- (Images) of P01 Lemma 10.5 without division. -/
theorem deg_sub_le_deg_imageUnder {A : Matrix κ ι E} {h' : Metric E κ 𝕜} {c : Place E 𝕜 → ℝ} (hc : ∀ v, 0 < c v)
    (hA : M.OpLe A h' c) :
    QL.moduleRank (imageUnder A M.carrierModule) + QL.moduleRank (M.intersection (LinearMap.ker A.mulVecLin)) = M.rank ∧
      M.deg - M.metric.degree (M.intersection (LinearMap.ker A.mulVecLin)) ≤
        h'.degree (imageUnder A M.carrierModule) + QL.moduleRank (imageUnder A M.carrierModule) *
          mean fun v => Real.log (c v) := by
  classical
  set Z := M.saturatedCut (LinearMap.ker A.mulVecLin)
  have rk_add : QL.moduleRank (imageUnder A M.carrierModule) + QL.moduleRank Z.1 = M.rank := M.rk_imageUnder_add A
  refine ⟨rk_add, ?_⟩
  rcases eq_or_ne Z ⊤ with e | hZ
  · have all : M.intersection (LinearMap.ker A.mulVecLin) = M.carrierModule := Sat.eq_top_iff.1 e
    have zero : QL.moduleRank (imageUnder A M.carrierModule) = 0 :=
      add_eq_right.1 (rk_add.trans (congrArg QL.moduleRank all).symm)
    rw [zero, moduleRank_eq_zero_iff.1 zero, all]
    simp
  have rk_eq : (M.quotient Z).rank = QL.moduleRank (imageUnder A M.carrierModule) :=
    add_left_cancel ((M.rk_eq_add_quotient Z).symm.trans (rk_add.symm.trans (add_comm _ _)))
  have rk_pos : (0 : ℝ) < QL.moduleRank (imageUnder A M.carrierModule) := Nat.cast_pos.2 (rk_eq ▸ M.rk_quotient_pos hZ)
  have images : (M.quotient Z).deg / (M.quotient Z).rank ≤ _ := M.mu_quotient_le_mu_imageUnder hc hA hZ
  rw [rk_eq, Metric.submoduleSlope, div_add' _ _ _ rk_pos.ne', div_le_div_iff_of_pos_right rk_pos] at images
  have additivity : M.deg = M.metric.degree (M.intersection _) + _ := M.deg_eq_add_quotient Z
  linarith

end QL.HermitianLattice
