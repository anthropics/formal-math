/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Gauss.Form.Basic
import QL.LinAlg.Positive.Relative
import QL.Num.Special.Exp
import QL.LinAlg.Positive.RankOne

/-! # Tail bounds for discrete Gaussians, in coordinates (P01 A.2 (b), A.3)

For a form `B ≥ 0` and the inner product `S`, the operator `A` with `B(z, z) = S(z, A z)` has trace `(S⁻¹ * B).trace`,
and `‖A‖ ≤ α` is `(α • S - B).PosSemidef`. -/

namespace QL

open scoped Real Matrix MatrixOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {S B : Matrix ι ι ℝ} {α τ x : ℝ}

/-- Markov's inequality for the exponential moment of `B`, before the choice of `u` (proof of A.2 (b)). The form
`S - u B` is the squared norm of `T⁻¹ z`, and `det T` is the square root of `det S / det (S - u B)`. -/
private theorem quad_tail_aux (hS : S.PosDef) (hB : B.PosSemidef) (hτ : (S⁻¹ * B).trace ≤ τ)
    (hα : (α • S - B).PosSemidef) {u : ℝ} (hu : 0 ≤ u) (hu1 : u * α < 1) (r : ℝ) (c : ι → ℝ) :
    (formLaw S c).prob {z | r ≤ quad B fun i => z i - c i} ≤
      formMass S 0 / formMass S c * Real.exp (u * τ / (1 - u * α) / 2 - π * (u * r)) := by
  obtain ⟨_, a, d⟩ := exists_simDiag hS hB.isHermitian
  have eigen_le (i) : u * a i ≤ u * α := mul_le_mul_of_nonneg_left ((d.le_smul_iff α).1 (Matrix.le_iff.2 hα) i) hu
  have hT : (S - u • B).PosDef := (d.posDef_sub_iff u).2 fun i => (eigen_le i).trans_lt hu1
  have det_le : S.det / (S - u • B).det ≤ Real.exp (u * τ / (1 - u * α)) :=
    calc _ = ∏ i, (1 - u * a i)⁻¹ := by
          rw [d.det_sub, div_mul_cancel_left₀ hS.det_pos.ne', ← Finset.prod_inv_distrib]
      _ ≤ ∏ i, Real.exp (u * a i / (1 - u * a i)) := Finset.prod_le_prod₀
          (fun i _ => inv_nonneg.2 (by linarith [eigen_le i])) fun i _ =>
            Real.inv_one_sub_le_exp ((eigen_le i).trans_lt hu1)
      _ ≤ ∏ i, Real.exp (u * a i / (1 - u * α)) := by
          gcongr ∏ _, Real.exp (?_ / ?_) with i
          exacts [le_rfl, by linarith [eigen_le i]]
      _ ≤ _ := by
          rw [← Real.exp_sum, ← Finset.sum_div, ← Finset.mul_sum]
          gcongr
          exact d.trace_inv_mul.ge.trans hτ
  have mass_le : formMass (S - u • B) c ≤ √(S.det / (S - u • B).det) * formMass S 0 :=
    formMass_le_of_le hS hT (fun y => by simpa using mul_nonneg hu (hB.quad_nonneg y)) c
  have markov := pr_gaussianLaw_le (gaussSummable_form hS c) (gaussSummable_form hT c) (t := u * r)
    (A := {z | r ≤ quad B fun i => z i - c i}) fun z hz => by
      simp only [map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      linarith [mul_le_mul_of_nonneg_left (show r ≤ _ from hz) hu]
  calc _ ≤ Real.exp (-π * (u * r)) * formMass (S - u • B) c / formMass S c := markov
    _ ≤ Real.exp (-π * (u * r)) * (√(Real.exp (u * τ / (1 - u * α))) * formMass S 0) / formMass S c := by
        gcongr
        exact mass_le.trans (by gcongr)
    _ = _ := by
        rw [← Real.exp_half, sub_eq_add_neg (_ / 2), Real.exp_add, neg_mul]
        ring

/-- Lemma A.2 (b); `τ` and `α > 0` bound the trace and the norm of the operator. -/
public theorem formLaw_quad_tail (hS : S.PosDef) (hB : B.PosSemidef) (hτ : (S⁻¹ * B).trace ≤ τ) (hα0 : 0 < α)
    (hα : (α • S - B).PosSemidef) (hx : 0 ≤ x) (c : ι → ℝ) :
    (formLaw S c).prob {z | (√τ + √(2 * x * α)) ^ 2 / (2 * π) ≤ quad B fun i => z i - c i} ≤
      formMass S 0 / formMass S c * Real.exp (-x) := by
  have one_le : 1 ≤ formMass S 0 / formMass S c := (one_le_div (formMass_pos hS c)).2 (formMass_le_zero hS c)
  rcases hx.eq_or_lt with rfl | hx
  · simpa using (PMF.pr_le_one _ _).trans one_le
  have trace_nonneg := Matrix.trace_inv_mul_nonneg hS hB
  rcases (trace_nonneg.trans hτ).eq_or_lt with rfl | τ_pos
  · have vanishes := Matrix.le_trace_smul hS hB
    rw [hτ.antisymm trace_nonneg, zero_smul] at vanishes
    rw [Set.eq_empty_of_forall_notMem (s := {z | _}) fun z hz => ?_, PMF.pr_empty]
    · positivity
    have nonpos := quad_mono vanishes fun i => z i - c i
    refine absurd (show _ ≤ _ from hz) (not_le.2 (lt_of_le_of_lt (b := 0) (by simpa using nonpos) ?_))
    positivity
  have p_pos : 0 < √τ := by positivity
  have q_pos : 0 < √(2 * x * α) := by positivity
  have p_sq := Real.sq_sqrt τ_pos.le
  have q_sq : √(2 * x * α) ^ 2 = 2 * x * α := Real.sq_sqrt (by positivity)
  generalize √τ = p, √(2 * x * α) = q at *
  set θ := p + q with hθ
  set u := q / α / θ with hu
  have one_sub : 1 - u * α = p / θ := by rw [hu, hθ]; field
  have exponent : u * τ / (1 - u * α) / 2 - π * (u * (θ ^ 2 / (2 * π))) = -x :=
    calc _ = u / 2 * (p * θ - θ ^ 2) := by rw [one_sub, ← p_sq]; field
      _ = -(q ^ 2 / (2 * α)) := by rw [hu, hθ]; field
      _ = -x := by rw [q_sq]; field
  exact exponent ▸ quad_tail_aux hS hB hτ hα (by positivity) (sub_pos.1 (one_sub ▸ by positivity)) _ c

/-- The mass outside a ball, by comparison with twice the width. -/
public theorem formLaw_quad_tail_two (hS : S.PosDef) (r : ℝ) :
    (formLaw S 0).prob {z | r ≤ quad S fun i => (z i : ℝ)} ≤ Real.exp (-π * (3 / 4 * r)) * 2 ^ Fintype.card ι := by
  have scales := gaussScales_form hS
  have mass := scales.mass_mul_le one_pos one_le_two
  have markov := pr_gaussianLaw_le (scales.summable one_pos) (scales.summable two_pos) (t := 3 / 4 * r)
    (A := {z | r ≤ quad S fun i => (z i : ℝ)}) fun z (hz : r ≤ _) => by linarith
  simp only [one_pow, div_one, mul_one] at mass markov
  simp only [formLaw, Pi.zero_apply, sub_zero]
  refine markov.trans ?_
  rw [mul_div_assoc]
  gcongr
  rwa [div_le_iff₀ (gaussianSum_pos (gaussSummable_form_zero hS))]

/-- Remark A.3, first sentence, as `(a + a')² ≤ 2 a² + 2 a'²`. -/
public theorem formLaw_quad_tail_weak (hS : S.PosDef) (hB : B.PosSemidef) (hτ : (S⁻¹ * B).trace ≤ τ) (hα0 : 0 < α)
    (hα : (α • S - B).PosSemidef) (hx : 0 ≤ x) (c : ι → ℝ) :
    (formLaw S c).prob {z | (τ + 2 * x * α) / π ≤ quad B fun i => z i - c i} ≤
      formMass S 0 / formMass S c * Real.exp (-x) := by
  refine (PMF.pr_mono _ fun z hz => ?_).trans (formLaw_quad_tail hS hB hτ hα0 hα hx c)
  refine le_trans ?_ (Set.mem_ofPred_eq ▸ hz :)
  grw [Real.sq_sqrt_add_sqrt_le ((Matrix.trace_inv_mul_nonneg hS hB).trans hτ) (by positivity),
    mul_div_mul_left _ _ two_ne_zero]

/-- A.2 (b) for `A = 1`. -/
public theorem formLaw_norm_tail (hS : S.PosDef) (hx : 0 ≤ x) (c : ι → ℝ) :
    (formLaw S c).prob {z | (√(Fintype.card ι) + √(2 * x)) ^ 2 / (2 * π) ≤ quad S fun i => z i - c i} ≤
      formMass S 0 / formMass S c * Real.exp (-x) := by
  have hu : IsUnit S.det := hS.isUnit_det
  simpa using formLaw_quad_tail (τ := Fintype.card ι) hS hS.posSemidef (by simp [Matrix.nonsing_inv_mul S hu])
    zero_lt_one (by simpa using Matrix.PosSemidef.zero) hx c

/-- The same in the form of A.3. -/
public theorem formLaw_norm_tail_weak (hS : S.PosDef) (hx : 0 ≤ x) (c : ι → ℝ) :
    (formLaw S c).prob {z | (Fintype.card ι + 2 * x) / π ≤ quad S fun i => z i - c i} ≤
      formMass S 0 / formMass S c * Real.exp (-x) := by
  simpa using formLaw_quad_tail_weak (τ := Fintype.card ι) hS hS.posSemidef
    (by simp [Matrix.nonsing_inv_mul S hS.isUnit_det]) zero_lt_one (by simpa using Matrix.PosSemidef.zero) hx c

/-- A.2 (b) for the operator of rank one of a functional `w` of squared dual norm at most `q > 0`. By Remark A.3, second
sentence, its trace and its norm are `S⁻¹(w, w)`. -/
public theorem formLaw_linear_tail (hS : S.PosDef) {w : ι → ℝ} {q : ℝ} (hq : 0 < q) (hw : quad S⁻¹ w ≤ q) (hx : 0 ≤ x)
    (c : ι → ℝ) :
    (formLaw S c).prob {z | (1 + √(2 * x)) ^ 2 / (2 * π) * q ≤ (w ⬝ᵥ fun i => z i - c i) ^ 2} ≤
      formMass S 0 / formMass S c * Real.exp (-x) := by
  have threshold : (√q + √(2 * x * q)) ^ 2 / (2 * π) = (1 + √(2 * x)) ^ 2 / (2 * π) * q := by
    rw [Real.sqrt_mul' _ hq.le, ← one_add_mul, mul_pow, Real.sq_sqrt hq.le, mul_div_right_comm]
  simpa only [threshold, quad_vecMulVec] using formLaw_quad_tail hS
    (Matrix.posSemidef_vecMulVec_self w) ((trace_mul_vecMulVec ..).trans_le hw) hq
    (Matrix.le_iff.1 ((vecMulVec_le_smul_iff hS hq.le).2 hw)) hx c

/-- The same in the form of A.3. -/
public theorem formLaw_linear_tail_weak (hS : S.PosDef) {w : ι → ℝ} {q : ℝ} (hq : 0 < q) (hw : quad S⁻¹ w ≤ q)
    (hx : 0 ≤ x) (c : ι → ℝ) :
    (formLaw S c).prob {z | (1 + 2 * x) / π * q ≤ (w ⬝ᵥ fun i => z i - c i) ^ 2} ≤
      formMass S 0 / formMass S c * Real.exp (-x) := by
  have threshold : (q + 2 * x * q) / π = (1 + 2 * x) / π * q := by ring
  simpa only [threshold, quad_vecMulVec] using formLaw_quad_tail_weak hS
    (Matrix.posSemidef_vecMulVec_self w) ((trace_mul_vecMulVec ..).trans_le hw) hq
    (Matrix.le_iff.1 ((vecMulVec_le_smul_iff hS hq.le).2 hw)) hx c

end QL
