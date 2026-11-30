/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Lattice.Hermitian.Degree.TopPower
public import QL.Lattice.Hermitian.OperatorNorm
import QL.Lattice.Hermitian.Module.Adapted
import QL.LinAlg.Positive.Hermitian
import QL.NumberField.Place.Span
public import QL.LinAlg.Positive.SimDiag
import QL.LinAlg.Matrix.Select

/-! # The degree under injective maps and changes of the metric (P01 Lemma 10.5, (Scaling), (Images)) -/

public section

namespace QL

open NumberField Module Matrix
open scoped ComplexOrder

variable {E 𝕜 : Type} [Field E] [NumberField E] [RCLike 𝕜] [AllPlaces E 𝕜] {ι κ : Type} [Fintype ι] [Fintype κ]
  {r : ℕ} {X : Submodule (𝓞 E) (ι → E)}

namespace HermitianLattice

variable {M : HermitianLattice E ι 𝕜} {M' : HermitianLattice E κ 𝕜} {A : Matrix κ ι E} {𝔞 : FractionalIdealOf E}
  {w : IndexSubset (Fintype.card ι) r → E}

section
omit [AllPlaces E 𝕜]

/-- The vector `w` with `∧^r M = 𝔞 w` is a multiple of `e_1 ∧ … ∧ e_r`. -/
private theorem IsPair.exists_eq_smul (hr : M.rank = r) (p : (M.power r).IsPair 𝔞 w) :
    ∃ (𝔠 : Fin r → FractionalIdealOf E) (e : Fin r → ι → E) (a : E), IsPseudoBasis M.carrierModule 𝔠 e ∧
      w = a • powerVec e := by
  subst hr
  obtain ⟨𝔠, e, b⟩ := exists_isPseudoBasis M.finitelyGenerated
  obtain ⟨a, ha, -⟩ := exists_smul_eq_of_idealLine_eq p.ne (isPair_power b).ne' ((isPair_power b).eq.symm.trans p.eq)
  exact ⟨𝔠, e, a, b, ha⟩

/-- Proof of P01 Lemma 10.5 (Images): for a bijection `f : M → M'`, if `∧^r M = 𝔞 w`, then `∧^r M' = 𝔞 w'` for
`w' = (∧^r f)(w)`. -/
theorem IsPair.image (hm : M'.carrierModule = imageUnder A M.carrierModule)
    (hi : ∀ x ∈ M.carrierModule, A *ᵥ x = 0 → x = 0) (hr : M.rank = r) (p : (M.power r).IsPair 𝔞 w) :
    (M'.power r).IsPair 𝔞 (powerMat r A *ᵥ w) := by
  refine ⟨p.ne, ?_, by rw [carrierModule_power_imageUnder hm, p.eq, imageUnder_idealLine]⟩
  obtain ⟨𝔠, e, a, b, rfl⟩ := p.exists_eq_smul hr
  rw [mulVec_smul, powerMat_mulVec]
  exact smul_ne_zero (left_ne_zero_of_smul p.ne') (isPair_power (hm ▸ b.imageUnder
    (b.indep.map (f := A.mulVecLin) (b.span_eq ▸ disjoint_span_ker hi)))).ne'

/-- Proof of P01 Lemma 10.5 (Images): `|w'|_v ≤ ‖f‖_v^r |w|_v`. -/
theorem IsPair.normAt_image_le {c : Place E 𝕜 → ℝ} (hc : ∀ v, 0 ≤ c v) (hA : M.OpLe A M'.metric c) (hr : M.rank = r)
    (p : (M.power r).IsPair 𝔞 w) (v : Place E 𝕜) :
    (M'.power r).metric.normAt v (powerMat r A *ᵥ w) ≤ c v ^ r * (M.power r).metric.normAt v w := by
  obtain ⟨𝔠, e, a, b, rfl⟩ := p.exists_eq_smul hr
  rw [mulVec_smul, powerMat_mulVec, Metric.normAt_smul, Metric.normAt_smul, mul_left_comm]
  refine mul_le_mul_of_nonneg_left ((sq_le_sq₀ (by exact Real.sqrt_nonneg _)
    (by exact mul_nonneg (pow_nonneg (hc v) _) (Real.sqrt_nonneg _))).1 ?_) (norm_nonneg _)
  rw [mul_pow, Metric.normAt_sq, Metric.normAt_sq, squaredNormAt_powerVec, squaredNormAt_powerVec,
    Metric.gramDeterminant_eq, Metric.gramDeterminant_eq, Metric.gramOf_eq, Metric.gramOf_eq, det_transpose,
    det_transpose, ← pow_mul, mul_comm r, pow_mul]
  refine (Matrix.re_det_le_pow_mul ((M.metric.pullBack (of e)ᵀ (mulVec_injective_iff.2 b.indep)).posDef v)
    ((M'.metric.posDef v).posSemidef.conjTranspose_mul_mul_same _) (M.metric.conj_le_smul fun x => ?_)).trans_eq
    (by rw [Fintype.card_fin]; rfl)
  have bound := (M.opLe_iff_fiber hc).1 hA v _ (map_mulVec_mem_spanAt (A := (of e)ᵀ)
    ((range_mulVecLin _).trans b.span_eq.symm).le v x)
  have image : (of fun j => A *ᵥ e j)ᵀ.map v = A.map v * (of e)ᵀ.map v := by
    rw [← Matrix.map_mul]; rfl
  rwa [image, ← mulVec_mulVec]

end

/-- Proof of P01 Lemma 10.5 (Images): `deg M' ≥ deg M - r mean_v log ‖f‖_v` for a bijection `f : M → M'`. -/
theorem degTop_sub_le_degTop (hm : M'.carrierModule = imageUnder A M.carrierModule)
    (hi : ∀ x ∈ M.carrierModule, A *ᵥ x = 0 → x = 0) {c : Place E 𝕜 → ℝ} (hc : ∀ v, 0 < c v)
    (hA : M.OpLe A M'.metric c) :
    M.degTop - M.rank * mean (fun v => Real.log (c v)) ≤ M'.degTop := by
  obtain ⟨𝔞, w, p⟩ := exists_isPair_power (M := M) rfl
  have q := p.image hm hi rfl
  have mean_le := mean_le_mean fun v => (Real.log_le_log (Metric.normAt_pos _ v q.ne')
    (p.normAt_image_le (fun v => (hc v).le) hA rfl v)).trans_eq
      (Real.log_mul (pow_pos (hc v) _).ne' (Metric.normAt_pos _ v p.ne').ne')
  simp only [Real.log_pow, mean_add, mean_mul_left] at mean_le
  rw [degTop_eq_degOne rfl, degTop_eq_degOne (M := M') (hm ▸ rk_imageUnder hi), p.degOne_eq, q.degOne_eq,
    Metric.pairDeg, Metric.pairDeg]
  linarith

end HermitianLattice

namespace Metric

variable (h : Metric E ι 𝕜)

/-- (Scaling) of P01 Lemma 10.5, for the degree. The families `u` that conjugation fixes are the families over the
Archimedean places. -/
theorem deg_smul (hX : X.FG) (u : Place E 𝕜 → ℝ) (hu : ∀ v, 0 < u v) (hs : ∀ v, u (star v) = u v) :
    (h.smul u hu hs).degree X = h.degree X - moduleRank X * (mean fun v => Real.log (u v)) / 2 := by
  obtain ⟨𝔞, e, b⟩ := exists_isPseudoBasis hX
  have log_det (v : Place E 𝕜) : Real.log ((h.smul u hu hs).gramDeterminant v e) =
      moduleRank X * Real.log (u v) + Real.log (h.gramDeterminant v e) := by
    have scaled : (h.smul u hu hs).gramOf v e = (u v : 𝕜) • h.gramOf v e := by
      ext i l
      simp [gramOf, bilinearAt, form_eq, smul, smul_mulVec, RCLike.real_smul_eq_coe_mul]
    rw [gramDeterminant_eq, scaled, det_smul, Fintype.card_fin, ← RCLike.ofReal_pow, RCLike.re_ofReal_mul,
      ← gramDeterminant_eq, Real.log_mul (pow_pos (hu v) _).ne' (h.gramDeterminant_pos v b.indep).ne', Real.log_pow]
  rw [b.deg_eq, b.deg_eq h]
  simp only [log_det, mean_add, mean_mul_left]
  ring

/-- (Scaling) of P01 Lemma 10.5, for a family `u` over the Archimedean places. -/
theorem mu_smul (hX : X.FG) (h0 : X ≠ ⊥) (u : Place E 𝕜 → ℝ) (hu : ∀ v, 0 < u v)
    (hs : ∀ v, u (star v) = u v) :
    (h.smul u hu hs).submoduleSlope X = h.submoduleSlope X - (mean fun v => Real.log (u v)) / 2 := by
  have rk_ne : (moduleRank X : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (mt moduleRank_eq_zero_iff.1 h0)
  rw [submoduleSlope, submoduleSlope, h.deg_smul hX]
  field_simp

/-- A map that is injective on `X` and multiplies the form at `v` by at most `u_v` (proof of P01 Lemma 10.5 (Images),
last step). -/
theorem deg_le_deg_imageUnder (hX : X.FG) {A : Matrix κ ι E} (hA : ∀ x ∈ X, A *ᵥ x = 0 → x = 0) (h' : Metric E κ 𝕜)
    {u : Place E 𝕜 → ℝ} (hu : ∀ v, 0 < u v)
    (hle : ∀ v, ∀ x ∈ X, h'.squaredNormAt v (A *ᵥ x) ≤ u v * h.squaredNormAt v x) :
    h.degree X ≤ h'.degree (imageUnder A X) + moduleRank X * (mean fun v => Real.log (u v)) / 2 := by
  have norm_le : HermitianLattice.OpLe ⟨X, hX, h⟩ A h' fun v => √(u v) :=
    (HermitianLattice.opLe_iff _ fun _ => Real.sqrt_nonneg _).2 (by simpa only [Real.sq_sqrt (hu _).le] using hle)
  have top_power :=
    HermitianLattice.degTop_sub_le_degTop (M := ⟨X, hX, h⟩) (M' := ⟨imageUnder A X, hX.map _, h'⟩) rfl hA
    (fun v => Real.sqrt_pos.2 (hu v)) norm_le
  simp only [HermitianLattice.degTop_eq_deg, Real.log_sqrt (hu _).le, div_eq_inv_mul _ (2 : ℝ),
    mean_mul_left] at top_power
  linarith

/-- A map that multiplies the form at `v` by `u_v`. -/
theorem deg_imageUnder_eq (hX : X.FG) {A : Matrix κ ι E} (h' : Metric E κ 𝕜) {u : Place E 𝕜 → ℝ} (hu : ∀ v, 0 < u v)
    (he : ∀ v, ∀ x ∈ X, h'.squaredNormAt v (A *ᵥ x) = u v * h.squaredNormAt v x) :
    h'.degree (imageUnder A X) = h.degree X - moduleRank X * (mean fun v => Real.log (u v)) / 2 := by
  have hA := eq_zero_of_squaredNormAt_eq_mul hu he
  have forward := h.deg_le_deg_imageUnder hX hA h' hu fun v x hx => (he v x hx).le
  obtain ⟨L, hm, hL⟩ := exists_mulVec_mulVec_eq hA
  have inverse_injective : ∀ y ∈ imageUnder A X, L *ᵥ y = 0 → y = 0 := by
    rintro _ ⟨x, hx, rfl⟩ e
    exact (congrArg A.mulVec ((hL x hx).symm.trans e)).trans (mulVec_zero A)
  have inverse_scales : ∀ v, ∀ y ∈ imageUnder A X, h.squaredNormAt v (L *ᵥ y) ≤ (u v)⁻¹ * h'.squaredNormAt v y := by
    rintro v _ ⟨x, hx, rfl⟩
    exact ((congrArg _ (hL x hx)).trans ((inv_mul_eq_iff_eq_mul₀ (hu v).ne').2 (he v x hx)).symm).le
  have backward := h'.deg_le_deg_imageUnder (X := imageUnder A X) (hX.map _) inverse_injective h
    (fun v => inv_pos.2 (hu v)) inverse_scales
  simp only [hm, rk_imageUnder hA, Real.log_inv, mean_neg] at backward
  linarith

/-- A map that keeps the forms keeps the degree. -/
theorem deg_imageUnder_of_isometry (hX : X.FG) {A : Matrix κ ι E} (h' : Metric E κ 𝕜)
    (he : ∀ v, ∀ x ∈ X, h'.squaredNormAt v (A *ᵥ x) = h.squaredNormAt v x) :
    h'.degree (imageUnder A X) = h.degree X := by
  simpa using h.deg_imageUnder_eq hX h' (u := fun _ => 1) (fun _ => one_pos) (by simpa using he)

/-- A larger metric gives a smaller degree. -/
theorem deg_anti (hX : X.FG) {h' : Metric E ι 𝕜} (hle : ∀ v, ∀ x ∈ X, h.squaredNormAt v x ≤ h'.squaredNormAt v x) :
    h'.degree X ≤ h.degree X := by
  classical
  simpa [imageUnder_one] using h'.deg_le_deg_imageUnder hX (A := 1) (by simp) h (fun _ => one_pos) (by simpa using hle)

theorem deg_pullBack {A : Matrix ι κ E} (hA : Function.Injective A.mulVec) {Z : Submodule (𝓞 E) (κ → E)} (hZ : Z.FG) :
    (h.pullBack A hA).degree Z = h.degree (imageUnder A Z) :=
  ((h.pullBack A hA).deg_imageUnder_of_isometry hZ h fun v x _ => (h.squaredNormAt_pullBack A hA v x).symm).symm

end Metric

namespace HermitianLattice

variable (M : HermitianLattice E ι 𝕜)

theorem deg_pull {A : Matrix ι κ E} (hA : Function.Injective A.mulVec) :
    (M.pull A hA).deg = M.metric.degree (M.intersection (LinearMap.range A.mulVecLin)) := by
  rw [← M.imageUnder_pull hA]
  exact M.metric.deg_pullBack hA (M.pull A hA).finitelyGenerated

theorem rk_deg_reindex (e : ι ≃ κ) : (M.reindex e).rank = M.rank ∧ (M.reindex e).deg = M.deg := by
  classical
  obtain ⟨hA, h⟩ := M.reindex_eq_pull e
  rw [h, M.rk_pull, M.deg_pull, range_submatrix_one, show M.intersection ⊤ = _ from inf_top_eq _]
  exact ⟨rfl, rfl⟩

end HermitianLattice

end QL
