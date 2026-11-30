/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Number.Quotients
public import QL.NumberField.Place.Vector
import QL.LinAlg.Positive.Hermitian
import QL.NumberField.Place.Mean
import QL.LinAlg.Positive.Factor

/-! # Metrics on `E^ι` (P01 Definitions 10.3, 15.4) -/

public section

namespace QL.Metric

open NumberField Matrix
open scoped InnerProductSpace ComplexOrder

variable {E 𝕜 : Type} [Field E] [RCLike 𝕜] {ι κ : Type}

theorem isSymm (h : Metric E ι 𝕜) {v : Place E 𝕜} (hv : star v = v) : (h.gram v).IsSymm :=
  (h.gram_star v).symm.trans (congrArg _ hv)

/-- The metric `u h = (u_v h_v)`. -/
@[expose]
def smul (h : Metric E ι 𝕜) (u : Place E 𝕜 → ℝ) (hu : ∀ v, 0 < u v) (hs : ∀ v, u (star v) = u v := by intro; rfl) :
    Metric E ι 𝕜 :=
  ⟨fun v => u v • h.gram v, fun v => (h.posDef v).smul (hu v), fun v => by rw [hs, h.gram_star, transpose_smul]⟩

/-- The same metric with the coordinates renamed. -/
@[expose] def reindex (h : Metric E ι 𝕜) (e : ι ≃ κ) : Metric E κ 𝕜 :=
  ⟨fun v => (h.gram v).reindex e e, fun v => (h.posDef v).submatrix e.symm.injective,
    fun v => congrArg (Matrix.reindex e e) (h.gram_star v)⟩

variable [Fintype ι] [Fintype κ] (h : Metric E ι 𝕜)

theorem form_eq (v : Place E 𝕜) (x y : ι → 𝕜) : h.form v x y = star y ⬝ᵥ h.gram v *ᵥ x := rfl

theorem ext_form {h h' : Metric E ι 𝕜} (e : ∀ v x y, h.form v x y = h'.form v x y) : h = h' := by
  classical
  ext v i j
  simpa [form_eq] using e v (Pi.single j 1) (Pi.single i 1)

/-- `|x|_v = h_v(x, x)^(1/2)`. -/
@[expose] noncomputable def normAt (v : Place E 𝕜) (x : ι → E) : ℝ := h.normOver v (atPlace v x)

theorem star_form (v : Place E 𝕜) (x y : ι → 𝕜) : star (h.form v x y) = h.form v y x := by
  rw [form_eq, form_eq, star_dotProduct, star_star, star_mulVec, (h.posDef v).isHermitian.eq, dotProduct_mulVec]

theorem coe_squaredNormOver (v : Place E 𝕜) (x : ι → 𝕜) : (h.squaredNormOver v x : 𝕜) = h.form v x x :=
  RCLike.conj_eq_iff_re.1 (h.star_form v x x)

theorem squaredNormOver_nonneg (v : Place E 𝕜) (x : ι → 𝕜) : 0 ≤ h.squaredNormOver v x :=
  (h.posDef v).posSemidef.re_dotProduct_nonneg x

theorem squaredNormOver_pos (v : Place E 𝕜) {x : ι → 𝕜} (hx : x ≠ 0) : 0 < h.squaredNormOver v x :=
  (h.posDef v).re_dotProduct_pos hx

theorem form_smul_left (v : Place E 𝕜) (a : 𝕜) (x y : ι → 𝕜) : h.form v (a • x) y = a * h.form v x y :=
  map_smul ..

theorem form_smul_right (v : Place E 𝕜) (a : 𝕜) (x y : ι → 𝕜) : h.form v x (a • y) = star a * h.form v x y :=
  LinearMap.map_smulₛₗ₂ ..

theorem squaredNormOver_smul (v : Place E 𝕜) (a : 𝕜) (x : ι → 𝕜) :
    h.squaredNormOver v (a • x) = ‖a‖ ^ 2 * h.squaredNormOver v x := by
  rw [squaredNormOver, form_smul_left, form_smul_right, ← mul_assoc, RCLike.star_def, RCLike.mul_conj,
    ← RCLike.ofReal_pow, RCLike.re_ofReal_mul, squaredNormOver]

theorem normOver_sq (v : Place E 𝕜) (x : ι → 𝕜) : h.normOver v x ^ 2 = h.squaredNormOver v x :=
  Real.sq_sqrt (h.squaredNormOver_nonneg v x)

theorem squaredNormAt_nonneg (v : Place E 𝕜) (x : ι → E) : 0 ≤ h.squaredNormAt v x := h.squaredNormOver_nonneg v _

theorem squaredNormAt_pos (v : Place E 𝕜) {x : ι → E} (hx : x ≠ 0) : 0 < h.squaredNormAt v x :=
  h.squaredNormOver_pos v (mt (atPlace_eq_zero v).1 hx)

theorem normAt_sq (v : Place E 𝕜) (x : ι → E) : h.normAt v x ^ 2 = h.squaredNormAt v x := h.normOver_sq v _

theorem normAt_pos (v : Place E 𝕜) {x : ι → E} (hx : x ≠ 0) : 0 < h.normAt v x :=
  Real.sqrt_pos.2 (h.squaredNormAt_pos v hx)

theorem normAt_smul (v : Place E 𝕜) (a : E) (x : ι → E) : h.normAt v (a • x) = ‖v a‖ * h.normAt v x := by
  rw [normAt, normAt, normOver, normOver, map_smulₛₗ, squaredNormOver_smul,
    Real.sqrt_mul' _ (h.squaredNormOver_nonneg v _), Real.sqrt_sq (norm_nonneg _)]

theorem bilinearAt_smul_left (v : Place E 𝕜) (a : E) (x y : ι → E) :
    h.bilinearAt v (a • x) y = v a * h.bilinearAt v x y := by
  rw [bilinearAt, bilinearAt, map_smulₛₗ, form_smul_left]

theorem bilinearAt_smul_right (v : Place E 𝕜) (a : E) (x y : ι → E) :
    h.bilinearAt v x (a • y) = star (v a) * h.bilinearAt v x y := by
  rw [bilinearAt, bilinearAt, map_smulₛₗ, form_smul_right]

theorem form_star (v : Place E 𝕜) (x y : ι → 𝕜) : h.form (star v) (star x) (star y) = star (h.form v x y) := by
  rw [star_form, form_eq, form_eq, star_star, h.gram_star, mulVec_transpose, dotProduct_comm, dotProduct_mulVec]

theorem bilinearAt_star (v : Place E 𝕜) (x y : ι → E) : h.bilinearAt (star v) x y = star (h.bilinearAt v x y) :=
  h.form_star v ..

theorem form_pullBack (A : Matrix ι κ E) (hA : Function.Injective A.mulVec) (v : Place E 𝕜) (x y : κ → 𝕜) :
    (h.pullBack A hA).form v x y = h.form v (A.map v *ᵥ x) (A.map v *ᵥ y) :=
  (sesq_mulVec ..).symm

theorem bilinearAt_pullBack (A : Matrix ι κ E) (hA : Function.Injective A.mulVec) (v : Place E 𝕜) (x y : κ → E) :
    (h.pullBack A hA).bilinearAt v x y = h.bilinearAt v (A *ᵥ x) (A *ᵥ y) := by
  simp only [bilinearAt, form_pullBack, atPlace_mulVec]

theorem squaredNormAt_pullBack (A : Matrix ι κ E) (hA : Function.Injective A.mulVec) (v : Place E 𝕜) (x : κ → E) :
    (h.pullBack A hA).squaredNormAt v x = h.squaredNormAt v (A *ᵥ x) :=
  congrArg RCLike.re (h.bilinearAt_pullBack A hA v x x)

theorem squaredNormOver_smul_metric (u : Place E 𝕜 → ℝ) (hu : ∀ v, 0 < u v) (hs : ∀ v, u (star v) = u v)
    (v : Place E 𝕜) (x : ι → 𝕜) : (h.smul u hu hs).squaredNormOver v x = u v * h.squaredNormOver v x := by
  simp [squaredNormOver, form_eq, smul, smul_mulVec, RCLike.smul_re]

open scoped MatrixOrder in
/-- A bound between two pulled-back norms, in the Loewner order. -/
theorem conj_le_smul {σ : Type} [Fintype σ] {h' : Metric E κ 𝕜} {v : Place E 𝕜} {P : Matrix ι σ 𝕜} {F : Matrix κ σ 𝕜}
    {c : ℝ} (le : ∀ y, h'.squaredNormOver v (F *ᵥ y) ≤ c * h.squaredNormOver v (P *ᵥ y)) :
    Fᴴ * h'.gram v * F ≤ c • (Pᴴ * h.gram v * P) := by
  refine le_iff.2 (posSemidef_iff_dotProduct_mulVec.2
    ⟨((isHermitian_conjTranspose_mul_mul _ (h.posDef v).isHermitian).smul (.all c)).sub
      (isHermitian_conjTranspose_mul_mul _ (h'.posDef v).isHermitian), fun y => ?_⟩)
  simp only [sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul, ← mulVec_mulVec, dotProduct_mulVec _ _ᴴ,
    ← star_mulVec, ← form_eq, ← coe_squaredNormOver, RCLike.real_smul_eq_coe_mul, sub_nonneg]
  exact_mod_cast le y

omit [Fintype κ] in
theorem gramOf_eq (v : Place E 𝕜) (e : κ → ι → E) :
    h.gramOf v e = (((of e)ᵀ.map v)ᴴ * h.gram v * (of e)ᵀ.map v)ᵀ := by
  ext i l
  simp [gramOf, bilinearAt, form_eq, mul_apply, dotProduct, mulVec, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

theorem posDef_gramOf (v : Place E 𝕜) {e : κ → ι → E} (he : LinearIndependent E e) : (h.gramOf v e).PosDef :=
  h.gramOf_eq v e ▸ ((h.pullBack (of e)ᵀ (mulVec_injective_iff.2 he)).posDef v).transpose

theorem coe_gramDeterminant [DecidableEq κ] (v : Place E 𝕜) (e : κ → ι → E) :
    (h.gramDeterminant v e : 𝕜) = (h.gramOf v e).det := by
  refine RCLike.conj_eq_iff_re.1 ?_
  rw [← RCLike.star_def, ← det_conjTranspose]
  exact congrArg det (Matrix.ext fun i l => h.star_form ..)

theorem gramDeterminant_pos [DecidableEq κ] (v : Place E 𝕜) {e : κ → ι → E} (he : LinearIndependent E e) :
    0 < h.gramDeterminant v e :=
  (RCLike.pos_iff.1 (h.posDef_gramOf v he).det_pos).1

theorem gram_pushForward [DecidableEq ι] [DecidableEq κ] {B : Matrix κ ι E} (hB : Function.Surjective B.mulVec)
    (v : Place E 𝕜) : (h.pushForward B hB).gram v = (B.map v * (h.gram v)⁻¹ * (B.map v)ᴴ)⁻¹ := by
  simp only [pushForward, dualMetric, pullBack, transpose_nonsing_inv, transpose_mul, transpose_transpose,
    Matrix.mul_assoc]
  rfl

@[simp] theorem dualMetric_dualMetric [DecidableEq ι] : h.dualMetric.dualMetric = h :=
  Metric.ext (funext fun v => by
    simp only [dualMetric, transpose_nonsing_inv, transpose_transpose]
    exact nonsing_inv_nonsing_inv _ (h.posDef v).det_pos.ne'.isUnit)

theorem exists_root (v : Place E 𝕜) : ∃ R : Matrix ι ι 𝕜, h.gram v = Rᴴ * R := by
  classical
  exact (h.posDef v).exists_conjTranspose_mul.imp fun _ hR => hR.2

/-- `𝕜^ι` with `h_v` is isometric to the standard Hermitian space. -/
theorem exists_isometry (v : Place E 𝕜) :
    ∃ e : (ι → 𝕜) ≃ₗ[𝕜] EuclideanSpace 𝕜 ι, (∀ x y, h.form v x y = ⟪e y, e x⟫_𝕜) ∧ ∀ x, h.normOver v x = ‖e x‖ := by
  classical
  obtain ⟨R, unit, hR⟩ := (h.posDef v).exists_conjTranspose_mul
  have := invertibleOfIsUnitDet R unit
  let e := (R.toLinearEquiv' this).trans (WithLp.linearEquiv 2 𝕜 (ι → 𝕜)).symm
  have he (x y) : h.form v x y = ⟪e y, e x⟫_𝕜 := by
    change _ = ⟪WithLp.toLp 2 (R *ᵥ y), WithLp.toLp 2 (R *ᵥ x)⟫_𝕜
    rw [EuclideanSpace.inner_toLp_toLp, form_eq, hR, ← mulVec_mulVec, dotProduct_mulVec, star_mulVec, dotProduct_comm]
  exact ⟨e, he, fun x => by rw [normOver, squaredNormOver, he, norm_eq_sqrt_re_inner (𝕜 := 𝕜)]⟩

/-- The Cauchy–Schwarz inequality. -/
theorem norm_form_le (v : Place E 𝕜) (x y : ι → 𝕜) : ‖h.form v x y‖ ≤ h.normOver v x * h.normOver v y := by
  obtain ⟨e, he, hn⟩ := h.exists_isometry v
  rw [he, hn, hn, mul_comm]
  exact norm_inner_le_norm ..

/-! ## The dual metric -/

private theorem form_dual [DecidableEq ι] (v : Place E 𝕜) (u x : ι → 𝕜) :
    h.form v x (star (h.dualMetric.gram v *ᵥ u)) = u ⬝ᵥ x := by
  rw [form_eq, star_star, dualMetric, mulVec_transpose, ← dotProduct_mulVec, mulVec_mulVec,
    nonsing_inv_mul _ (h.posDef v).det_pos.ne'.isUnit, one_mulVec]

private theorem dotProduct_dual [DecidableEq ι] (v : Place E 𝕜) (u : ι → 𝕜) :
    u ⬝ᵥ star (h.dualMetric.gram v *ᵥ u) = h.dualMetric.squaredNormOver v u := by
  rw [coe_squaredNormOver, ← star_form, form_eq, dotProduct_star, dotProduct_comm]

private theorem normOver_dual [DecidableEq ι] (v : Place E 𝕜) (u : ι → 𝕜) :
    h.normOver v (star (h.dualMetric.gram v *ᵥ u)) = h.dualMetric.normOver v u := by
  rw [normOver, squaredNormOver, form_dual, dotProduct_dual, RCLike.ofReal_re, normOver]

/-- P01 Definition 15.4, last clause: the norm of `h.dualMetric` is dual to that of `h` … -/
theorem norm_dotProduct_le [DecidableEq ι] (v : Place E 𝕜) (u x : ι → 𝕜) :
    ‖u ⬝ᵥ x‖ ≤ h.dualMetric.normOver v u * h.normOver v x := by
  rw [← h.form_dual v, ← normOver_dual, mul_comm]
  exact h.norm_form_le ..

/-- Definition 15.4, last clause: … and the bound is attained. -/
theorem exists_norm_dotProduct_eq [DecidableEq ι] (v : Place E 𝕜) (u : ι → 𝕜) :
    ∃ x, h.normOver v x = h.dualMetric.normOver v u ∧ u ⬝ᵥ x = h.dualMetric.squaredNormOver v u ∧
      (star v = v → star u = u → star x = x) :=
  ⟨_, h.normOver_dual v u, h.dotProduct_dual v u, fun hv hu => by
    rw [star_star, star_mulVec, hu, (h.dualMetric.posDef v).isHermitian.eq, ← mulVec_transpose,
      (h.dualMetric.isSymm hv).eq]⟩

/-! ## Maps that scale the forms -/

variable [NumberField E] [AllPlaces E 𝕜] {X : Submodule (𝓞 E) (ι → E)} {h} {h' : Metric E κ 𝕜} {A : Matrix κ ι E}

/-- A map that multiplies the form at `v` by `u_v > 0` on `X` is injective on `X`. -/
theorem eq_zero_of_squaredNormAt_eq_mul {u : Place E 𝕜 → ℝ} (hu : ∀ v, 0 < u v)
    (he : ∀ v, ∀ x ∈ X, h'.squaredNormAt v (A *ᵥ x) = u v * h.squaredNormAt v x) : ∀ x ∈ X, A *ᵥ x = 0 → x = 0 :=
  fun x hx e => by
  by_contra h0
  obtain ⟨v⟩ : Nonempty (Place E 𝕜) := inferInstance
  simpa [e, squaredNormAt, squaredNormOver, form_eq] using (mul_pos (hu v) (h.squaredNormAt_pos v h0)).trans_eq
    (he v x hx).symm

theorem eq_zero_of_squaredNormAt_eq (he : ∀ v, ∀ x ∈ X, h'.squaredNormAt v (A *ᵥ x) = h.squaredNormAt v x) :
    ∀ x ∈ X, A *ᵥ x = 0 → x = 0 :=
  eq_zero_of_squaredNormAt_eq_mul (u := 1) (fun _ => one_pos) (by simpa using he)

end QL.Metric
