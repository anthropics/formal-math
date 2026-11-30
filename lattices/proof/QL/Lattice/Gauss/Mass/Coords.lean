/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Gauss.Form.Basic
public import QL.Lattice.Euclid.Dual.Basic
import QL.LinAlg.Positive.Factor
import QL.LinAlg.Matrix.Inverse

/-! # Gaussian masses and discrete Gaussians of a lattice in the coordinates of a basis (P01, A.2)

A lattice `L` of any rank lies in a Euclidean space `F`; the paper's `L_ℝ` is its span `linearSpan L`. -/

public section

namespace QL

open Euclid Module
open scoped Real InnerProductSpace Matrix

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L : Submodule ℤ F} {s : ℝ} {c : F} {ι : Type}
  [Fintype ι] {b : ι → F}

/-- The form `‖∑ x_i b_i‖² / s²`. -/
noncomputable abbrev gramWidth (b : ι → F) (s : ℝ) : Matrix ι ι ℝ := (s ^ 2)⁻¹ • Matrix.gram ℝ b

/-- The law of the coordinates of a sample from `D_(L,s,c)`, for a basis `b` of `L`. -/
@[expose] noncomputable def coordLaw (b : ι → F) (s : ℝ) (c : F) : PMF (ι → ℤ) :=
  gaussianLaw fun z => ‖∑ i, z i • b i - c‖ ^ 2 / s ^ 2

theorem inner_sum_smul (v : F) (b : ι → F) (t : ι → ℝ) : ⟪v, ∑ i, t i • b i⟫_ℝ = (fun i => ⟪v, b i⟫_ℝ) ⬝ᵥ t := by
  simp [inner_sum, real_inner_smul_right, dotProduct, mul_comm]

theorem quad_gramWidth (b : ι → F) (s : ℝ) (t : ι → ℝ) : quad (gramWidth b s) t = ‖∑ i, t i • b i‖ ^ 2 / s ^ 2 := by
  rw [map_smul, Pi.smul_apply, quad_gram, smul_eq_mul, div_eq_inv_mul]

namespace IsBasis

variable (hb : IsBasis b L)
include hb

theorem point_sub (z : ι → ℤ) (t : ι → ℝ) : (hb.point z : F) - ∑ i, t i • b i = ∑ i, (z i - t i) • b i := by
  simp only [coe_point, latticePoint_apply, sub_smul, Finset.sum_sub_distrib, Int.cast_smul_eq_zsmul]

theorem normSq_point (s : ℝ) (t : ι → ℝ) (z : ι → ℤ) :
    ‖(hb.point z : F) - ∑ i, t i • b i‖ ^ 2 / s ^ 2 = quad (gramWidth b s) fun i => z i - t i := by
  rw [point_sub, quad_gramWidth]

theorem posDef_gramWidth (hs : 0 < s) : (gramWidth b s).PosDef := hb.posDef_gram.smul (by positivity)

theorem inv_sqrt_det [FiniteDimensional ℝ F] [DecidableEq ι] (hs : 0 < s) :
    (√(gramWidth b s).det)⁻¹ = s ^ latticeRank L / covolume L := by
  rw [Matrix.det_smul, ← hb.covol_sq, hb.latticeRank_eq_card, ← inv_pow, pow_right_comm, ← mul_pow,
    Real.sqrt_sq (by positivity [hb.isLat.covol_pos]), mul_inv, inv_pow, inv_inv, div_eq_mul_inv]

theorem rhoCoset_eq_formMass (s : ℝ) (t : ι → ℝ) : rhoCoset s L (-∑ i, t i • b i) = formMass (gramWidth b s) t := by
  rw [rhoCoset, ← hb.point.toEquiv.tsum_eq, formMass, gaussianSum]
  exact tsum_congr fun z => by rw [← hb.normSq_point, gaussianWeight, sub_eq_add_neg]; rfl

theorem rhoCoset_sum_eq_formMass (s : ℝ) (t : ι → ℝ) : rhoCoset s L (∑ i, t i • b i) = formMass (gramWidth b s) t := by
  simpa [formMass_neg] using hb.rhoCoset_eq_formMass s (-t)

theorem gaussianMass_eq_formMass (s : ℝ) : gaussianMass s (L : Set F) = formMass (gramWidth b s) 0 := by
  simpa using hb.rhoCoset_eq_formMass s 0

theorem coordLaw_eq_formLaw (s : ℝ) (t : ι → ℝ) : coordLaw b s (∑ i, t i • b i) = formLaw (gramWidth b s) t := by
  simp only [coordLaw, formLaw, ← latticePoint_apply, ← hb.coe_point, hb.normSq_point]

theorem quad_inv_inner_le [DecidableEq ι] (hs : 0 < s) (v : F) :
    quad (gramWidth b s)⁻¹ (fun i => ⟪v, b i⟫_ℝ) ≤ s ^ 2 * ‖v‖ ^ 2 := by
  refine quad_inv_le_of_forall (hb.posDef_gramWidth hs) (by positivity) fun t => ?_
  rw [← inner_sum_smul, quad_gramWidth, mul_comm (s ^ 2), mul_assoc, mul_div_cancel₀ _ (by positivity), ← mul_pow]
  exact sq_le_sq' (abs_le.1 (abs_real_inner_le_norm _ _)).1 (real_inner_le_norm _ _)

end IsBasis

section
variable {m : ℕ} {b : Fin m → F} (hb : IsBasis b L)
include hb

/-- Norms and inner products of dual vectors, in the coordinates of the dual basis. -/
theorem IsBasis.exists_dual_coords (hs : 0 < s) :
    ∃ e : (Fin m → ℤ) ≃ Euclid.dual L,
      (∀ w, ‖(e w : F)‖ ^ 2 / s⁻¹ ^ 2 = quad (gramWidth b s)⁻¹ fun j => (w j : ℝ)) ∧
      ∀ w (t : Fin m → ℝ), ⟪(e w : F), ∑ i, t i • b i⟫_ℝ = (fun j => (w j : ℝ)) ⬝ᵥ t := by
  refine ⟨hb.dual.point.toEquiv, fun w => ?_, fun w t => ?_⟩ <;>
    simp only [LinearEquiv.coe_toEquiv, hb.dual.coe_point, latticePoint_eq_sum_cast ℝ]
  · rw [Matrix.inv_smul_of_ne (by positivity), ← gram_dualFamily hb.indep, ← inv_pow, quad_gramWidth]
  · simp [inner_sum_smul, sum_inner, real_inner_smul_left, inner_dualFamily hb.indep, dotProduct]

theorem IsBasis.gaussianMass_dual_eq_formMass (hs : 0 < s) :
    gaussianMass s⁻¹ (Euclid.dual L : Set F) = formMass (gramWidth b s)⁻¹ 0 := by
  obtain ⟨e, he, -⟩ := hb.exists_dual_coords hs
  rw [formMass_zero, gaussianSum, gaussianMass]
  exact (e.tsum_eq _).symm.trans (tsum_congr fun w => by rw [← he, gaussianWeight])

end

omit [InnerProductSpace ℝ F] in
/-- The points of `L` are listed by `p`. -/
theorem gaussianSum_listed {ι : Type*} (e : ι ≃ L) {p : ι → F} (he : ∀ z, ↑(e z) = p z) (s : ℝ) (c : F) :
    gaussianSum (fun z => ‖p z + c‖ ^ 2 / s ^ 2) = rhoCoset s L c :=
  funext he ▸ gaussianSum_equiv e fun y => ‖(y : F) + c‖ ^ 2 / s ^ 2

variable [FiniteDimensional ℝ F]

/-- PAPER. P01 Section A.2, notation: the Gaussian masses `ρ_s(L + c)` are sums of convergent series. -/
theorem summable_rho (h : IsDiscreteLattice L) (hs : 0 < s) (c : F) :
    Summable fun y : L => gaussianWeight s (y + c) := by
  obtain ⟨b, hb⟩ := exists_isBasis h
  obtain ⟨t, ht⟩ := hb.exists_coords ((linearSpan L).starProjection_apply_mem (-c))
  refine GaussSummable.of_le (q := fun y : L => ‖(y : F) - ∑ i, t i • b i‖ ^ 2 / s ^ 2) ?_ fun y => ?_
  · rw [← gaussSummable_equiv hb.point.toEquiv]
    simpa only [← hb.normSq_point] using! gaussSummable_form (hb.posDef_gramWidth hs) t
  · have := (linearSpan L).norm_starProjection_apply_le (y + c)
    rw [map_add, Submodule.starProjection_eq_self_iff.2 (Submodule.subset_span y.2)] at this
    rw [ht, map_neg, sub_neg_eq_add]
    gcongr

section
variable (h : IsDiscreteLattice L) (hs : 0 < s)
include h hs

/-- `summable_rho` in the form that the rules for `gaussianLaw` ask for. -/
theorem gaussSummable_lattice (c : F) : GaussSummable fun y : L => ‖(y : F) - c‖ ^ 2 / s ^ 2 := by
  simpa only [gaussianWeight, sub_eq_add_neg] using summable_rho h hs (-c)

variable {ι : Type*} (e : ι ≃ L) {p : ι → F} (he : ∀ z, ↑(e z) = p z)
include he

@[inherit_doc gaussianSum_listed]
theorem gaussSummable_listed (c : F) : GaussSummable fun z => ‖p z - c‖ ^ 2 / s ^ 2 :=
  funext he ▸ (gaussSummable_equiv e (q := fun y => ‖(y : F) - c‖ ^ 2 / s ^ 2)).2 (gaussSummable_lattice h hs c)

@[inherit_doc gaussianSum_listed]
theorem map_gaussianLaw_listed_equiv [Nonempty ι] (c : F) :
    (gaussianLaw fun z => ‖p z - c‖ ^ 2 / s ^ 2).map e = latticeGaussian L s c := by
  rw [← funext he, latticeGaussian, ← gaussianLaw_map_equiv e (gaussSummable_lattice h hs c)]

@[inherit_doc gaussianSum_listed]
theorem map_gaussianLaw_listed [Nonempty ι] (c : F) :
    (gaussianLaw fun z => ‖p z - c‖ ^ 2 / s ^ 2).map p = (latticeGaussian L s c).map (↑) := by
  rw [← map_gaussianLaw_listed_equiv h hs e he, PMF.map_comp, ← funext he]
  rfl

end

namespace IsBasis

variable (hb : IsBasis b L) (hs : 0 < s)
include hb hs

theorem map_coordLaw (c : F) : (coordLaw b s c).map hb.point = latticeGaussian L s c :=
  map_gaussianLaw_listed_equiv hb.isLat hs hb.point.toEquiv hb.coe_point c

/-- Probabilities for `D_(L,s,c)` in coordinates. -/
theorem pr_latticeGaussian (t : ι → ℝ) (p : F → Prop) :
    (latticeGaussian L s (∑ i, t i • b i)).prob {y | p ((y : F) - ∑ i, t i • b i)} =
      (formLaw (gramWidth b s) t).prob {z | p (∑ i, (z i - t i) • b i)} := by
  simp only [← hb.map_coordLaw hs, PMF.pr_map, hb.coordLaw_eq_formLaw, ← hb.point_sub]
  rfl

end IsBasis

end QL
