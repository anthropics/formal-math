/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Gauss.Int.Mass
public import QL.Lattice.Gauss.Law.Basic
public import QL.Lattice.Euclid.Integer.Points
public import QL.Gauss.Int.Law
import QL.Lattice.Gauss.Law.Image

/-! # Gaussians on lattices of rank one and on `ℤ^ι` -/

public section

namespace QL

open Euclid Real Set Submodule

variable {ι : Type} {s : ℝ}

section
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {x : F}

/-! ## Lattices of rank one -/

theorem rhoCoset_span_singleton (hx : x ≠ 0) (s t : ℝ) : rhoCoset s (span ℤ {x}) (t • x) = intMass (s / ‖x‖) (-t) := by
  have : IsAddTorsionFree F := .of_isTorsionFree ℝ F
  refine ((LinearEquiv.toSpanNonzeroSingleton ℤ F x hx).toEquiv.tsum_eq _).symm.trans (tsum_congr fun z => ?_)
  change gaussianWeight s (z • x + t • x) = _
  rw [gaussianWeight, ← Int.cast_smul_eq_zsmul ℝ, ← add_smul, norm_smul, mul_pow, norm_eq_abs, sq_abs]
  simp only [sub_neg_eq_add, div_pow, div_div_eq_mul_div]

theorem gaussianMass_span_singleton (hx : x ≠ 0) (s : ℝ) :
    gaussianMass s (span ℤ {x} : Set F) = intMass (s / ‖x‖) 0 := by
  simpa using rhoCoset_span_singleton hx s 0

variable [FiniteDimensional ℝ F]

theorem Euclid.flatness_span_singleton (hx : x ≠ 0) (hs : 0 < s) : flatness (span ℤ {x}) s = intMass
    (s / ‖x‖)⁻¹ 0 - 1 := by
  have := norm_ne_zero_iff.2 hx
  rw [flatness_eq_sub_one (isLat_span_singleton hx) hs, dual_span_singleton hx,
    gaussianMass_span_singleton (by simp [hx]), norm_smul, norm_of_nonneg (by positivity)]
  congr 2
  field_simp

theorem Euclid.flatness_int (hs : 0 < s) : flatness (span ℤ {(1 : ℝ)}) s = intMass s⁻¹ 0 - 1 := by
  simp [flatness_span_singleton one_ne_zero hs]

end

/-! ## The discrete Gaussian on `ℤ^ι` has independent coordinates -/

variable [Fintype ι] {ε : ℝ}

private theorem norm_sq_div (s : ℝ) (c : EuclideanSpace ℝ ι) (z : ι → ℤ) :
    ‖integerPoint z - c‖ ^ 2 / s ^ 2 = ∑ i, (z i - c i) ^ 2 / s ^ 2 := by
  simp [EuclideanSpace.real_norm_sq_eq, Finset.sum_div]

theorem rhoCoset_integerLattice (hs : 0 < s) (c : EuclideanSpace ℝ ι) :
    rhoCoset s (integerLattice ι) (-c) = ∏ i, intMass s (c i) := by
  refine .trans ?_ (gaussianLaw_sum fun i => gaussSummable_int hs (c i)).2.1
  rw [rhoCoset, ← (intCoords ι).toEquiv.tsum_eq]
  exact tsum_congr fun z => congrArg (exp <| -π * ·) (sub_eq_add_neg (integerPoint z) c ▸ norm_sq_div s c z)

theorem gaussianMass_integerLattice (hs : 0 < s) :
    gaussianMass s (integerLattice ι : Set (EuclideanSpace ℝ ι)) = intMass s 0 ^ Fintype.card ι := by
  simpa using rhoCoset_integerLattice (ι := ι) hs 0

theorem real_pi_integerGaussianAt (hs : 0 < s) (c : EuclideanSpace ℝ ι) (z : ι → ℤ) :
    (PMF.pi fun i => integerGaussianAt s (c i)).real z =
      gaussianWeight s (integerPoint z - c) / rhoCoset s (integerLattice ι) (-c) := by
  simp only [PMF.real_pi, integerGaussianAt_real hs, Finset.prod_div_distrib, rhoCoset_integerLattice hs,
    gaussianWeight,
    norm_sq_div, Finset.mul_sum, exp_sum]

theorem latticeGaussian_intCoords (hs : 0 < s) (c : EuclideanSpace ℝ ι) (z : ι → ℤ) :
    latticeGaussian (integerLattice ι) s c (intCoords ι z) = PMF.pi (fun i => integerGaussianAt s (c i)) z := by
  rw [← PMF.ofReal_real, ← PMF.ofReal_real, latticeGaussian_real isLat_integerLattice hs, real_pi_integerGaussianAt hs,
    coe_intCoords]

theorem map_intCoords_pi_integerGaussianAt (hs : 0 < s) (c : EuclideanSpace ℝ ι) :
    (PMF.pi fun i => integerGaussianAt s (c i)).map (intCoords ι) = latticeGaussian (integerLattice ι) s c :=
  PMF.ext_real fun y => by
    obtain ⟨z, rfl⟩ := (intCoords ι).surjective y
    rw [PMF.real_map_of_injective _ (intCoords ι).injective, PMF.real, PMF.real, latticeGaussian_intCoords hs]

theorem Euclid.flatness_integerLattice (hs : 0 < s) :
    flatness (integerLattice ι) s = intMass s⁻¹ 0 ^ Fintype.card ι - 1 := by
  rw [flatness_eq_sub_one isLat_integerLattice hs, dual_integerLattice, gaussianMass_integerLattice (inv_pos.2 hs)]

theorem Euclid.flatness_integerLattice_le [Nonempty ι] (hε : 0 < ε)
    (h : √(log (2 * Fintype.card ι * (1 + 1 / ε)) / π) ≤ s) :
    flatness (integerLattice ι) s ≤ ε := by
  obtain ⟨hs, pow⟩ := intMass_inv_pow_le hε Fintype.card_pos h
  rwa [flatness_integerLattice hs, sub_le_iff_le_add']

end QL
