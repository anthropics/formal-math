/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Gauss.Continuous.Normal
import QL.Prob.Measure.JointDensity
import QL.Analysis.Operator.DetTrace

/-! # The product of two Gaussian functions

For `z`, `e` of squared widths `R`, `H`, the vector `t = A z + e` has the squared width `sumWidth`, and
given `t` the vector `z` has the center `postCenter` and the squared width `postWidth`. -/

public section

namespace QL

open MeasureTheory Module Real ContinuousLinearMap Operator
open scoped InnerProductSpace

variable {F F' : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [NormedAddCommGroup F']
  [InnerProductSpace ℝ F'] [FiniteDimensional ℝ F'] {R : Op F} {H : Op F'} {r s : ℝ}

/-- `Σ₊ = H + A R A*` -/
@[expose] noncomputable def sumWidth (R : Op F) (H : Op F') (A : F →L[ℝ] F') : Op F' :=
  H + A ∘L R ∘L A.adjoint

/-- `Σ_* = (R⁻¹ + A* H⁻¹ A)⁻¹` -/
@[expose] noncomputable def postWidth (R : Op F) (H : Op F') (A : F →L[ℝ] F') : Op F :=
  inv (inv R + A.adjoint ∘L inv H ∘L A)

/-- `t ↦ Σ_* A* H⁻¹ t` -/
@[expose] noncomputable def postCenter (R : Op F) (H : Op F') (A : F →L[ℝ] F') : F' →L[ℝ] F :=
  postWidth R H A ∘L A.adjoint ∘L inv H

variable (hR : IsPositiveDefinite R) (hH : IsPositiveDefinite H) (A : F →L[ℝ] F')

section
include hR hH

theorem pos_sumWidth : IsPositiveDefinite (sumWidth R H A) :=
  hH.add (conj_adjoint A R ▸ conj_nonneg A.adjoint hR.nonneg)

private theorem pos_precision : IsPositiveDefinite (inv R + A.adjoint ∘L inv H ∘L A) :=
  hR.inv.add (conj_nonneg A hH.inv.nonneg)

theorem pos_postWidth : IsPositiveDefinite (postWidth R H A) := (pos_precision hR hH A).inv

theorem postCenter_sumWidth (u : F') : postCenter R H A (sumWidth R H A u) = R (A.adjoint u) := by
  have precision : (inv R + A.adjoint ∘L inv H ∘L A) (R (A.adjoint u)) = A.adjoint (inv H (sumWidth R H A u)) := by
    simp [sumWidth, hR.inv_apply, hH.inv_apply]
  rw [postCenter, comp_apply, comp_apply, ← precision]
  exact (pos_precision hR hH A).inv_apply _

/-- Completing the square. -/
theorem rhoOp_mul_rhoOp (z : F) (t : F') : rhoOp R z * rhoOp H (t - A z) =
    rhoOp (sumWidth R H A) t * rhoOp (postWidth R H A) (z - postCenter R H A t) := by
  have hS := pos_sumWidth hR hH A
  obtain ⟨u, rfl⟩ : ∃ u, sumWidth R H A u = t := ⟨_, hS.apply_inv t⟩
  have symmR (x y) : ⟪R x, inv R y⟫_ℝ = ⟪x, y⟫_ℝ := by rw [hR.symm.apply_clm, hR.apply_inv]
  have symmH (x y) : ⟪H x, inv H y⟫_ℝ = ⟪x, y⟫_ℝ := by rw [hH.symm.apply_clm, hH.apply_inv]
  rw [postCenter_sumWidth hR hH, rhoOp_apply hS, rhoOp, rhoOp, rhoOp, postWidth, (pos_precision hR hH A).inv_inv,
    ← exp_add, ← exp_add]
  simp only [qf_eq, sumWidth, add_apply, comp_apply, map_add, map_sub, inner_add_left, inner_add_right,
    inner_sub_left, inner_sub_right, hR.inv_apply, hH.inv_apply, symmR, symmH, adjoint_inner_right]
  simp only [real_inner_comm u, ← adjoint_inner_left A, real_inner_comm z]
  ring_nf

end

theorem sumWidth_smul_one (r s : ℝ) : sumWidth (r ^ 2 • 1) (s ^ 2 • 1) A = s ^ 2 • 1 + r ^ 2 • (A ∘L A.adjoint) := by
  simp [sumWidth, one_def]

theorem postWidth_smul_one_id (hr : 0 < r) (hs : 0 < s) :
    postWidth (r ^ 2 • 1) (s ^ 2 • 1) (.id ℝ F) = (r * s / √(r ^ 2 + s ^ 2)) ^ 2 • 1 := by
  rw [postWidth, inv_smul_one (by positivity), inv_smul_one (by positivity), adjoint_id, id_comp, comp_id,
    ← add_smul, inv_smul_one (by positivity), div_pow, sq_sqrt (by positivity)]
  congr 1
  field

variable [MeasurableSpace F] [BorelSpace F] {T : Op F}

include hR in
/-- The convolution of the Gaussian function with a Gaussian measure, which may be degenerate, is proportional to a
Gaussian function (P03, proof of Lemma 16.2). -/
theorem integral_rhoOp_sub_normal (hT : 0 ≤ T) (y : F) :
    ∫ x, rhoOp R (y - x) ∂normal T = √R.det / √(R + T).det * rhoOp (R + T) y := by
  have hS := hR.add hT
  have bound (x : F) : ‖rhoOp R x‖ ≤ 1 := (norm_of_nonneg (rhoOp_pos ..).le).trans_le (rhoOp_le_one hR x)
  have cont : Continuous fun y => ∫ x, rhoOp R (y - x) ∂normal T :=
    continuous_of_dominated (fun _ => by fun_prop) (fun _ => .of_forall fun _ => bound _) (integrable_const 1)
      (.of_forall fun _ => by fun_prop)
  have density : normal T ∗ normal R = volume.withDensity fun y =>
      .ofReal ((∫ x, rhoOp R (y - x) ∂normal T) / √R.det) := by
    rw [normal_eq_withDensity hR, Measure.conv_withDensity _ (by fun_prop)]
    congr with y
    rw [← integral_div, ofReal_integral_eq_lintegral_ofReal
      (Integrable.div_const (.of_bound (by fun_prop) 1 (.of_forall fun _ => bound _)) _)
      (.of_forall fun _ => (div_pos (rhoOp_pos ..) hR.sqrt_det_pos).le)]
  rw [normal_conv hT hR.nonneg, add_comm, normal_eq_withDensity hS,
    withDensity_eq_iff_of_sigmaFinite (by fun_prop) (cont.div_const _).measurable.ennreal_ofReal.aemeasurable]
    at density
  have same : (fun y => rhoOp (R + T) y / √(R + T).det) = fun y => (∫ x, rhoOp R (y - x) ∂normal T) / √R.det := by
    refine (Continuous.ae_eq_iff_eq volume (by fun_prop) (by fun_prop)).1 (density.mono fun z hz => ?_)
    exact (ENNReal.ofReal_eq_ofReal_iff (div_pos (rhoOp_pos ..) hS.sqrt_det_pos).le
      (div_nonneg (integral_nonneg fun _ => (rhoOp_pos ..).le) (sqrt_nonneg _))).1 hz
  rw [div_mul_eq_mul_div, mul_div_assoc, congrFun same y, mul_div_cancel₀ _ hR.sqrt_det_pos.ne']

end QL
