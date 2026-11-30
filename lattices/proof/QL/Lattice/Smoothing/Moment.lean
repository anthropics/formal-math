/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Lattice.Notions
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import QL.Lattice.Smoothing.Smooth
import QL.Num.Interval.Tactic
import QL.Lattice.Gauss.Law.Basic
import QL.Lattice.Gauss.Mass.PoissonDeriv
import QL.Analysis.Operator.DetTrace
public import PaperDetails.Common.Laws

/-! # First and second moments above the smoothing parameter [MR07, Lemma 4.2] (P02, Lemma 5.3 (a), (b)) -/

public section

namespace QL

open Euclid Real Submodule
open scoped InnerProductSpace

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {L : Submodule ℤ F} {e s : ℝ}
  {c : F}

/-- A weight that vanishes at `0` is absorbed by passing from the width `1` to `√2`. -/
private theorem tsum_le_mul (h : IsDiscreteLattice L) {g : F → ℝ} (hg : Mild g) {k : ℝ} (h0 : g 0 = 0)
    (le : ∀ x, g x ≤ k * exp (π * ‖x‖ ^ 2 / 2)) :
    ∑' w : L, gaussianWeight 1 (w : F) * g w ≤ k * gaussianMass √2 ((L : Set F) \ {0}) := by
  have h2 : (0 : ℝ) < √2 := by positivity
  have e : gaussianMass √2 ((L : Set F) \ {0}) = ∑' w : L, ({0}ᶜ : Set F).indicator (gaussianWeight √2) (w + 0) := by
    simp only [tsum_indicator_gaussianWeight, sub_zero, Set.sdiff_eq, SetLike.setOfPred_mem_eq]
  rw [e, ← tsum_mul_left]
  refine (hg.summable h one_pos).tsum_le_tsum (fun w => ?_) ((summable_indicator_gaussianWeight h h2 0 _).mul_left k)
  by_cases hw : (w : F) = 0
  · simp [hw, h0]
  · refine (mul_le_mul_of_nonneg_left (le _) (gaussianWeight_pos ..).le).trans_eq ?_
    rw [add_zero, Set.indicator_of_mem (by exact hw), mul_left_comm, ← mul_one √2, ← gaussianWeight_mul_exp one_pos,
        one_pow, mul_one]

/-- P02, proof of Lemma 5.3: `t e^(-π t²/2) < 0.35`. -/
private theorem mul_exp_lt (t : ℝ) : t * exp (-π * t ^ 2 / 2) < 0.35 := by
  have root : 1.648 ≤ exp (1 / 2) := by interval
  have tangent : 1.648 * (π * t ^ 2 / 2 - 1 / 2 + 1) ≤ exp (1 / 2) * exp (π * t ^ 2 / 2 - 1 / 2) :=
    mul_le_mul root (add_one_le_exp _) (by linarith [show 0 ≤ π * t ^ 2 by positivity]) (exp_pos _).le
  rw [← exp_add, add_sub_cancel] at tangent
  rw [neg_mul, neg_div, exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (exp_pos _)]
  nlinarith [mul_le_mul_of_nonneg_right pi_gt_d2.le (sq_nonneg t), sq_nonneg (t - 0.55)]

/-- P02, proof of Lemma 5.3: `t² e^(-π t²/2) < 0.24`. -/
private theorem sq_mul_exp_lt (t : ℝ) : t ^ 2 * exp (-π * t ^ 2 / 2) < 0.24 := by
  have e_ge : 2.7 ≤ exp 1 := by interval
  have tangent : π * t ^ 2 / 2 ≤ exp (π * t ^ 2 / 2 - 1) := (sub_add_cancel _ 1).ge.trans (add_one_le_exp _)
  have shifted : exp (π * t ^ 2 / 2) = exp 1 * exp (π * t ^ 2 / 2 - 1) := by rw [← exp_add, add_sub_cancel]
  rw [neg_mul, neg_div, exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (exp_pos _), shifted]
  nlinarith [mul_le_mul_of_nonneg_right pi_gt_d2.le (sq_nonneg t), exp_pos (π * t ^ 2 / 2 - 1)]

private theorem le_mul_exp {a k t : ℝ} (lt : a * exp (-π * t ^ 2 / 2) < k) : a ≤ k * exp (π * t ^ 2 / 2) := by
  rw [neg_mul, neg_div, exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (exp_pos _)] at lt
  exact lt.le

private theorem tsum_norm_le (h : IsDiscreteLattice L) :
    ∑' w : L, gaussianWeight 1 (w : F) * ‖(w : F)‖ ≤ 0.35 * gaussianMass √2 ((L : Set F) \ {0}) :=
  tsum_le_mul h (by fun_prop) norm_zero fun x => le_mul_exp (mul_exp_lt ‖x‖)

private theorem tsum_sq_le (h : IsDiscreteLattice L) :
    ∑' w : L, gaussianWeight 1 (w : F) * ‖(w : F)‖ ^ 2 ≤ 0.24 * gaussianMass √2 ((L : Set F) \ {0}) :=
  tsum_le_mul h (g := fun x => ‖x‖ ^ 2) (by fun_prop) (by simp) fun x => le_mul_exp (sq_mul_exp_lt ‖x‖)

/-- The mean of a linear form is the form at the mean. -/
theorem inner_mean_cosetLaw (h : IsDiscreteLattice L) (hs : 0 < s) (c p : F) :
    ⟪p, ∑' x, (cosetLaw L s c).real x • x⟫_ℝ = (cosetLaw L s c).expectation fun x => ⟪p, x⟫_ℝ :=
  ((innerSL ℝ p).map_tsum (Mild.id.summable_cosetLaw h hs c)).trans (tsum_congr fun _ => real_inner_smul_right ..)

section
variable (h : IsDiscreteLattice L) (he : gaussianMass √2 ((dual L : Set F) \ {0}) ≤ e) (he' : e ≤ 1 / 2)
  (hc : c ∈ linearSpan L)
include h he he' hc

private theorem abs_div_le {S b : ℝ} {f g : dual L → ℝ} (e' : |S| = (covolume L)⁻¹ * |∑' w, f w|) (hg : HasSum g b)
    (le : ∀ w, |f w| ≤ g w) : |S / rhoCoset 1 L c| ≤ 2 * b := by
  have hZ := rhoCoset_pos h one_pos c
  have fl : flatness L 1 ≤ e :=
    (flatness_anti (s := (√2)⁻¹) h (by positivity) (inv_le_one_of_one_le₀ (by simp))).trans
      (by rwa [flatness_eq, inv_inv])
  have det_pos := inv_pos.2 h.covol_pos
  have le_mass : (1 - e) * (covolume L)⁻¹ ≤ rhoCoset 1 L c := by simpa using (rhoCoset_mem_Icc h one_pos fl hc).1
  have half_le : 1 / 2 * (covolume L)⁻¹ ≤ rhoCoset 1 L c := le_trans (by gcongr; linarith) le_mass
  have sum_le : |∑' w, f w| ≤ b := tsum_of_norm_bounded (f := f) hg le
  have nonneg := (abs_nonneg _).trans sum_le
  calc |S / rhoCoset 1 L c| = (covolume L)⁻¹ * |∑' w, f w| / rhoCoset 1 L c := by rw [abs_div, e', abs_of_pos hZ]
    _ ≤ (covolume L)⁻¹ * b / (1 / 2 * (covolume L)⁻¹) := by gcongr
    _ = 2 * b := by field_simp

private theorem abs_ex_inner_le (p : F) : |(cosetLaw L 1 c).expectation fun x => ⟪p, x⟫_ℝ| ≤ 0.7 * e * ‖p‖ := by
  have := tsum_gaussianWeight_mul_inner h hc (starProjection_apply_mem _ p)
  simp only [fun y : L =>
    Submodule.starProjection_inner_of_mem (add_mem (subset_span y.2) hc : (y : F) + c ∈ linearSpan L),
    fun w : dual L => Submodule.starProjection_inner_of_mem (w.2.1 : (w : F) ∈ linearSpan L)] at this
  rw [ex_cosetLaw h one_pos]
  refine (abs_div_le h he he' hc (by rw [this, abs_mul, abs_of_pos (inv_pos.2 h.covol_pos)])
    ((Mild.id.norm.summable h.isLat_dual one_pos).hasSum.mul_left ‖p‖) fun w => ?_).trans ?_
  · rw [abs_mul, abs_mul, abs_of_pos (gaussianWeight_pos ..), mul_left_comm ‖p‖]
    exact mul_le_mul_of_nonneg_left ((mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)).trans
      (abs_real_inner_le_norm ..)) (gaussianWeight_pos ..).le
  · linarith [mul_le_mul_of_nonneg_left ((tsum_norm_le h.isLat_dual).trans (mul_le_mul_of_nonneg_left he (by norm_num)))
      (norm_nonneg p)]

private theorem abs_cov_le (p q : F) :
    |(cosetLaw L 1 c).expectation (fun x => ⟪p, x⟫_ℝ * ⟪q, x⟫_ℝ) - ⟪p, (linearSpan L).starProjection q⟫_ℝ / (2 * π)| ≤
      2 * ∑' w : dual L, gaussianWeight 1 (w : F) * |⟪p, w⟫_ℝ * ⟪q, w⟫_ℝ| := by
  have := tsum_gaussianWeight_mul_inner_mul_inner h hc (starProjection_apply_mem _ p) (starProjection_apply_mem _ q)
  simp only [fun y : L =>
    Submodule.starProjection_inner_of_mem (add_mem (subset_span y.2) hc : (y : F) + c ∈ linearSpan L),
    fun w : dual L => Submodule.starProjection_inner_of_mem (w.2.1 : (w : F) ∈ linearSpan L),
    Submodule.starProjection_inner_of_mem (starProjection_apply_mem (linearSpan L) q)] at this
  have hZ := (rhoCoset_pos h one_pos c).ne'
  have s₁ := (by fun_prop : Mild fun x => ⟪p, x⟫_ℝ * ⟪q, x⟫_ℝ).summable_coset_mul h one_pos c
  rw [ex_cosetLaw h one_pos, div_sub' hZ, rhoCoset, ← tsum_mul_right,
    ← s₁.tsum_sub ((summable_rho h one_pos c).mul_right _)]
  simp only [← mul_sub]
  refine abs_div_le h he he' hc (by rw [this, abs_mul, abs_neg, abs_of_pos (inv_pos.2 h.covol_pos)])
    ((by fun_prop : Mild fun w => |⟪p, w⟫_ℝ * ⟪q, w⟫_ℝ|).summable h.isLat_dual one_pos).hasSum fun w => ?_
  rw [abs_mul, abs_mul _ (cos _), abs_of_pos (gaussianWeight_pos ..)]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)) (gaussianWeight_pos ..).le

private theorem sum_abs_cov_le {ι : Type} [Fintype ι] {v : ι → F} (hv : Orthonormal ℝ v) :
    ∑ i, |(cosetLaw L 1 c).expectation (fun x => ⟪v i, x⟫_ℝ * ⟪v i, x⟫_ℝ) -
      ⟪v i, (linearSpan L).starProjection (v i)⟫_ℝ / (2 * π)| ≤
      0.5 * e := by
  have sm (i) := (by fun_prop : Mild fun w => |⟪v i, w⟫_ℝ * ⟪v i, w⟫_ℝ|).summable h.isLat_dual one_pos
  refine (Finset.sum_le_sum fun i _ => abs_cov_le h he he' hc (v i) (v i)).trans ?_
  rw [← Finset.mul_sum, ← Summable.tsum_finsetSum fun i _ => sm i]
  have bessel := (summable_sum fun i (_ : i ∈ Finset.univ) => sm i).tsum_le_tsum (fun w => by
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left (le_of_eq_of_le ?_ (hv.sum_inner_products_le (s := Finset.univ) (w : F)))
      (gaussianWeight_pos ..).le
    simp only [← sq, abs_pow, norm_eq_abs]) ((Mild.id.norm.pow 2).summable h.isLat_dual one_pos)
  linarith [gaussianMass_nonneg √2 ((dual L : Set F) \ {0}), tsum_sq_le h.isLat_dual]

omit h he he' hc in
/-- PAPER. P02 Lemma 5.3 (a): `‖E x‖ ≤ 0.7 ε̄`. -/
theorem norm_mean_cosetLaw_le (h : IsDiscreteLattice L) (he : gaussianMass √2 ((dual L : Set F) \ {0}) ≤ e)
    (he' : e ≤ 1 / 2) (hc : c ∈ linearSpan L) : ‖∑' x, (cosetLaw L 1 c).real x • x‖ ≤ 0.7 * e := by
  set m := ∑' x, (cosetLaw L 1 c).real x • x
  have := (le_abs_self _).trans (inner_mean_cosetLaw h one_pos c m ▸ abs_ex_inner_le h he he' hc m)
  rw [real_inner_self_eq_norm_mul_norm] at this
  rcases (norm_nonneg m).eq_or_lt with h0 | h0
  · linarith [gaussianMass_nonneg √2 ((dual L : Set F) \ {0})]
  · exact le_of_mul_le_mul_right this h0

end

/-- PAPER. P02 Lemma 5.3 (b); P03 Lemma 1.6: `T` is the map `E[x xᵀ] - Id_W / 2π`, which is `covMap` below. -/
theorem traceNorm_cov_cosetLaw_le (h : IsDiscreteLattice L) (he : gaussianMass √2 ((dual L : Set F) \ {0}) ≤ e)
    (he' : e ≤ 1 / 2) (hc : c ∈ linearSpan L) {T : F →ₗ[ℝ] F} (hT : T.IsSymmetric) (e' : ∀ p p', ⟪p, T p'⟫_ℝ =
      (cosetLaw L 1 c).expectation (fun x => ⟪p, x⟫_ℝ * ⟪p', x⟫_ℝ) - ⟪p, (linearSpan L).starProjection p'⟫_ℝ /
        (2 * π)) :
    traceNorm hT ≤ 0.5 * e := by
  refine le_of_eq_of_le (Finset.sum_congr rfl fun i _ => ?_)
    (sum_abs_cov_le h he he' hc (hT.eigenvectorBasis rfl).orthonormal)
  rw [← e', hT.apply_eigenvectorBasis, real_inner_smul_right, real_inner_self_eq_norm_sq,
    (hT.eigenvectorBasis rfl).orthonormal.1, one_pow, mul_one]
  rfl

/-- The map `E[x xᵀ] - Id_W / 2π` for `x ∼ D_(L + c)`. -/
@[expose] noncomputable def covMap (L : Submodule ℤ F) (c : F) : F →ₗ[ℝ] F :=
  ∑ i, (innerₗ F (stdOrthonormalBasis ℝ F i)).smulRight
      (∑' x, (cosetLaw L 1 c).real x • ⟪stdOrthonormalBasis ℝ F i, x⟫_ℝ • x) -
    (2 * π)⁻¹ • ((linearSpan L).starProjection : F →ₗ[ℝ] F)

theorem inner_covMap (h : IsDiscreteLattice L) (c p p' : F) :
    ⟪p, covMap L c p'⟫_ℝ =
      (cosetLaw L 1 c).expectation (fun x => ⟪p, x⟫_ℝ * ⟪p', x⟫_ℝ) - ⟪p, (linearSpan L).starProjection p'⟫_ℝ /
      (2 * π) := by
  set u := stdOrthonormalBasis ℝ F
  have e (q : F) : HasSum (fun x => (cosetLaw L 1 c).real x * (⟪q, x⟫_ℝ * ⟪p, x⟫_ℝ))
      ⟪p, ∑' x, (cosetLaw L 1 c).real x • ⟪q, x⟫_ℝ • x⟫_ℝ := by
    simpa [inner_smul_right] using
      ((by fun_prop : Mild fun x => ⟪q, x⟫_ℝ • x).summable_cosetLaw h one_pos c).hasSum.mapL (innerSL ℝ p)
  rw [covMap, LinearMap.sub_apply, inner_sub_right, LinearMap.sum_apply, inner_sum, LinearMap.smul_apply,
    inner_smul_right, div_eq_inv_mul]
  refine congrArg (· - _) ?_
  simp only [LinearMap.smulRight_apply, innerₗ_apply_apply, inner_smul_right]
  refine (hasSum_sum fun i _ => (e (u i)).mul_left ⟪u i, p'⟫_ℝ).tsum_eq.symm.trans (tsum_congr fun x => ?_)
  beta_reduce
  rw [← u.sum_inner_mul_inner p' x, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [real_inner_comm p']; ring

theorem isSymmetric_covMap (h : IsDiscreteLattice L) (c : F) : (covMap L c).IsSymmetric := fun p p' => by
  rw [real_inner_comm, inner_covMap h, inner_covMap h, ← inner_starProjection_left_eq_right, real_inner_comm p (_ : F)]
  simp only [mul_comm]

/-- Lemma 5.3 (b) of P02 for the map itself. -/
theorem traceNorm_covMap_le (h : IsDiscreteLattice L) (he : gaussianMass √2 ((dual L : Set F) \ {0}) ≤ e)
    (he' : e ≤ 1 / 2) (hc : c ∈ linearSpan L) : traceNorm (isSymmetric_covMap h c) ≤ 0.5 * e :=
  traceNorm_cov_cosetLaw_le h he he' hc _ (inner_covMap h c)

/-- Lemma 5.3 (a), (b) of P02 in the forms that are used: linear forms, bilinear forms, the trace. -/
theorem moments_cosetLaw (h : IsDiscreteLattice L) (he : gaussianMass √2 ((dual L : Set F) \ {0}) ≤ e) (he' : e ≤ 1 / 2)
    (hc : c ∈ linearSpan L) (p p' : F) : |(cosetLaw L 1 c).expectation fun x => ⟪p, x⟫_ℝ| ≤ 0.7 * e * ‖p‖ ∧
    |(cosetLaw L 1 c).expectation (fun x => ⟪p, x⟫_ℝ * ⟪p', x⟫_ℝ) - ⟪p, (linearSpan L).starProjection p'⟫_ℝ / (2 * π)| ≤
      0.5 * e * (‖p‖ * ‖p'‖) ∧
    |(cosetLaw L 1 c).expectation (fun x => ‖x‖ ^ 2) - latticeRank L / (2 * π)| ≤ 0.5 * e := by
  have b := traceNorm_covMap_le h he he' hc
  refine ⟨abs_ex_inner_le h he he' hc p, inner_covMap h c p p' ▸ (abs_inner_le_traceNorm _ p p').trans (by gcongr),
    le_trans ?_ b⟩
  set u := (isSymmetric_covMap h c).eigenvectorBasis rfl
  have ev (i) : (isSymmetric_covMap h c).eigenvalues rfl i = ⟪u i, covMap L c (u i)⟫_ℝ := by
    rw [(isSymmetric_covMap h c).apply_eigenvectorBasis, real_inner_smul_right, real_inner_self_eq_norm_sq,
      u.orthonormal.1 i, one_pow, mul_one]
    rfl
  refine le_of_eq_of_le (congrArg _ ?_) (Finset.abs_sum_le_sum_abs ..)
  have tr : ∑ i, ⟪u i, (linearSpan L).starProjection (u i)⟫_ℝ = latticeRank L := by
    rw [h.rk_eq_finrank_linearSpan, ← LinearMap.IsProj.trace (f := ((linearSpan L).starProjection : F →ₗ[ℝ] F))
      ⟨starProjection_apply_mem _, fun _ hx => starProjection_eq_self_iff.2 hx⟩, LinearMap.trace_eq_sum_inner _ u]
    rfl
  simp only [ev, inner_covMap h, Finset.sum_sub_distrib, tr, ex_cosetLaw h one_pos, ← Finset.sum_div]
  have sm (i) := (by fun_prop : Mild fun x => ⟪u i, x⟫_ℝ * ⟪u i, x⟫_ℝ).summable_coset_mul h one_pos c
  rw [← Summable.tsum_finsetSum fun i _ => sm i]
  congr 2
  refine tsum_congr fun y => ?_
  rw [← Finset.mul_sum]
  simp only [← sq]
  exact congrArg _ (u.sum_sq_inner_right (y + c)).symm

end QL
