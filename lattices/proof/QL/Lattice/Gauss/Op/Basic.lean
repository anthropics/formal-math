/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Gauss.Continuous.Normal
public import QL.Lattice.Gauss.Law.Basic
public import QL.Lattice.Torus.Haar
public import QL.Analysis.Operator.Sqrt
import QL.Analysis.Operator.DetTrace

/-! # Gaussian masses and discrete Gaussians whose squared width is a positive operator

Everything is the spherical case of width 1 for the lattice `T^(-1/2) L`. -/

public section

namespace QL

open MeasureTheory Module Real Euclid LinearMap Operator
open scoped InnerProductSpace

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L : Submodule ℤ F} {T : Op F} {s ε : ℝ}

theorem flatOp_smul_one (s : ℝ) : flatOp L (s ^ 2 • 1) = gaussianMass s⁻¹ ((dual L : Set F) \ {0}) := by
  simp [flatOp, gaussianSum, gaussianMass, gaussianWeight, mul_comm]

variable [FiniteDimensional ℝ F]

/-- GUARD. `ρ_s = ρ_{s²I}`, for the sums over cosets. -/
theorem rhoOpCoset_smul_one (hs : s ≠ 0) (c : F) : rhoOpCoset (s ^ 2 • 1) L c = rhoCoset s L c := by
  simp only [rhoOpCoset, rhoCoset, rhoOp_smul_one hs]

theorem gaussSummable_qf (h : IsDiscreteLattice L) (hT : IsPositiveDefinite T) (c : F) :
    GaussSummable fun y : L => qf T (y + c) := by
  obtain ⟨δ, hδ, le⟩ := hT.exists_smul_one_le
  refine GaussSummable.of_le (summable_rho h (inv_pos.2 (sqrt_pos.2 hδ)) c) fun y => (qf_mono le _).trans_eq' ?_
  rw [inv_pow, sq_sqrt hδ.le, div_inv_eq_mul, mul_comm, qf_smul, qf_one]

theorem gaussSummable_qf_subset (h : IsDiscreteLattice L) (hT : IsPositiveDefinite T) {Z : Set F} (hZ : Z ⊆ L) :
    GaussSummable fun y : Z => qf T y := by
  simpa [GaussSummable, Function.comp_def] using Summable.comp_injective (gaussSummable_qf h hT 0)
      (Set.inclusion_injective hZ)

theorem summable_rhoOp (h : IsDiscreteLattice L) (hT : IsPositiveDefinite T) (c : F) :
    Summable fun y : L => rhoOp T (y + c) :=
  gaussSummable_qf h hT.inv c

@[sign] theorem rhoOpCoset_pos (h : IsDiscreteLattice L) (hT : IsPositiveDefinite T) (c : F) : 0 < rhoOpCoset T L c :=
  gaussianSum_pos (summable_rhoOp h hT c)

theorem latticeLawOp_real (h : IsDiscreteLattice L) (hT : IsPositiveDefinite T) (c : F) (y : L) :
    (latticeLawOp L T c).real y = rhoOp T (y - c) / rhoOpCoset T L (-c) := by
  simp only [latticeLawOp, sub_eq_add_neg]
  exact gaussianLaw_real (summable_rhoOp h hT (-c)) y

theorem latticeLawOp_apply (h : IsDiscreteLattice L) (hT : IsPositiveDefinite T) (c : F) (y : L) :
    latticeLawOp L T c y = .ofReal (rhoOp T (y - c) / rhoOpCoset T L (-c)) := by
  rw [← latticeLawOp_real h hT, PMF.ofReal_real]

theorem latticeLawOp_smul_one (h : IsDiscreteLattice L) (hs : 0 < s) (c : F) :
    latticeLawOp L (s ^ 2 • 1) c = latticeGaussian L s c :=
  PMF.ext_real fun y => by
    rw [latticeLawOp_real h (Operator.pos_sq_smul_one hs.ne'),
      latticeGaussian_real h hs, rhoOp_smul_one hs.ne', rhoOpCoset_smul_one hs.ne']

/-! ## Reduction to the spherical Gaussian, Poisson summation -/

section
variable (hT : IsPositiveDefinite T)

/-- The root of `T`. -/
private noncomputable def root : F ≃ₗ[ℝ] F :=
  .ofBijective (CFC.sqrt T).toLinearMap (ContinuousLinearMap.isUnit_iff_bijective.1 hT.sqrt.isUnit)

private theorem rhoOpCoset_eq (c : F) :
    rhoOpCoset T L c = rhoCoset 1 (linearImage (root hT).symm.toLinearMap L) ((root hT).symm c) := by
  rw [rhoCoset, tsum_linearImage (root hT).symm.injective L fun y => gaussianWeight 1 (y + (root hT).symm c)]
  refine tsum_congr fun y => ?_
  rw [← rhoOp_sqrt hT]
  exact congrArg _ (((root hT).apply_symm_apply _).symm.trans (congrArg (root hT) (map_add ..)))

/-- The dual lattices correspond under the root. -/
private noncomputable def dualEquiv (full : linearSpan L = ⊤) :
    dual L ≃ dual (linearImage (root hT).symm.toLinearMap L) :=
  (root hT).toEquiv.subtypeEquiv fun w => by
    rw [dual_linearImage_equiv full, LinearEquiv.symm_symm, show (root hT).toLinearMap.adjoint = _ from
      hT.sqrt.symm.adjoint_eq]
    exact ⟨fun h => ⟨w, h, rfl⟩, fun ⟨_, h, e⟩ => (root hT).injective e ▸ h⟩

end

/-- Poisson summation for an operator `Σ`. -/
theorem rhoOpCoset_poisson (h : IsDiscreteLattice L) (full : linearSpan L = ⊤) (hT : IsPositiveDefinite T) (c : F) :
    (rhoOpCoset T L c : ℂ) = (√T.det / covolume L : ℝ) * ∑' w : dual L,
      (exp (-π * qf T w) : ℂ) * Complex.exp (2 * π * Complex.I * (⟪(w : F), c⟫_ℝ : ℝ)) := by
  have det : LinearMap.det (root hT).toLinearMap = √T.det := det_sqrt hT.nonneg
  rw [rhoOpCoset_eq hT, rhoCoset_poisson (h.isLat_linearImage (by simp)) one_pos
      ((linearSpan_linearImage_of_surjective (root hT).symm.surjective full).ge trivial),
    h.covol_linearImage_equiv full, LinearEquiv.det_coe_symm, det, abs_inv, abs_of_pos hT.sqrt_det_pos, one_pow,
    one_div, mul_inv, inv_inv, ← div_eq_mul_inv, ← (dualEquiv hT full).tsum_eq]
  refine congrArg _ (tsum_congr fun w => ?_)
  rw [qf_eq_norm_sqrt hT.nonneg, gaussianWeight, inv_one, one_pow, div_one,
    show ⟪(dualEquiv hT full w : F), (root hT).symm c⟫_ℝ =
    ⟪(w : F), c⟫_ℝ from ((sqrt_symm T).apply_clm ..).trans (congrArg _ ((root hT).apply_symm_apply c))]
  rfl

/-- The real form. -/
theorem poissonSum_op (h : IsDiscreteLattice L) (full : linearSpan L = ⊤) (hT : IsPositiveDefinite T) :
    PoissonSum (rhoOpCoset T L) (√T.det / covolume L) (fun w : dual L => qf T w) fun w c => ⟪(w : F), c⟫_ℝ :=
  have summable := gaussSummable_qf_subset h.isLat_dual hT subset_rfl
  ⟨div_pos hT.sqrt_det_pos h.covol_pos, summable, by simp, by simp, by simp,
    fun c => summable.eq_cos (rhoOpCoset_poisson h full hT c)⟩

theorem flatOp_eq_sub_one (h : IsDiscreteLattice L) (hT : IsPositiveDefinite T) :
    flatOp L T = (gaussianSum fun w : dual L => qf T w) - 1 :=
  gaussianSum_diff (gaussSummable_qf_subset h.isLat_dual hT subset_rfl) (zero_mem _) (by simp)

theorem rhoOpCoset_mem (h : IsDiscreteLattice L) (full : linearSpan L = ⊤) (hT : IsPositiveDefinite T)
    (le : flatOp L T ≤ ε) (c : F) :
    rhoOpCoset T L c ∈ Set.Icc ((1 - ε) * (√T.det / covolume L)) ((1 + ε) * (√T.det / covolume L)) :=
  (poissonSum_op h full hT).mem_Icc (flatOp_eq_sub_one h hT ▸ le) c

end QL
