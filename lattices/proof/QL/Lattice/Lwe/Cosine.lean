/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Lattice.Lwe.Torus
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import QL.Num.Round.Places

/-! # The cosines by which a candidate for the secret of LWE samples is tested -/

public section

namespace QL.Common

open Real MeasureTheory Matrix

variable {k q p : ℕ} [NeZero q]

/-- `cos (2π l (b - ⟨a, s⟩/q))` for the sample `(a, b)`. -/
@[expose] noncomputable def cosAt (l : ℕ) (s : Fin k → ZMod q) (y : Pair k q) : ℝ :=
  (fourier l (y.2 - ZMod.toAddCircle (y.1 ⬝ᵥ s))).re

theorem cosAt_mem (l : ℕ) (s : Fin k → ZMod q) (y) : cosAt l s y ∈ Set.Icc (-1 : ℝ) 1 :=
  abs_le.1 ((Complex.abs_re_le_norm _).trans_eq (Circle.norm_coe _))

theorem measurable_cosAt (l : ℕ) (s : Fin k → ZMod q) : Measurable (cosAt l s) :=
  measurable_from_prod_countable_right fun a => by unfold cosAt; fun_prop

theorem integral_cosAt (l : ℕ) (s : Fin k → ZMod q) (ν : Measure UnitAddCircle) [IsProbabilityMeasure ν] :
    ∫ y, cosAt l s y ∂noisySample ν s = (∫ b, fourier l b ∂ν).re := by
  have int : Integrable (fun b => fourier l b) ν :=
    .of_bound (by fun_prop) 1 (ae_of_all _ fun _ => (Circle.norm_coe _).le)
  rw [noisySample, integral_map (measurable_shiftPair s).aemeasurable (measurable_cosAt l s).aestronglyMeasurable,
    ← RCLike.re_to_complex, ← integral_re int]
  simp only [cosAt, shiftPair, add_sub_cancel_right]
  exact (integral_fun_snd (fun b : UnitAddCircle => (fourier (l : ℤ) b).re)).trans (by simp)

theorem integral_cosAt_torusSample {α : ℝ} (l : ℕ) (s : Fin k → ZMod q) :
    ∫ y, cosAt l s y ∂torusSample α s = exp (-π * l ^ 2 * α ^ 2) := by
  rw [integral_cosAt, integral_fourier_torusNoise, Complex.ofReal_re, Int.cast_natCast, mul_right_comm]

/-- The truncation changes a cosine by at most `2π l / 2^p`. -/
theorem abs_cos_trunc_sub_le (l : ℕ) (s : Fin k → ZMod q) (y : Pair k q) :
    |cos (2 * π * l * ((trunc p y.2).val / 2 ^ p - (y.1 ⬝ᵥ s).val / q)) - cosAt l s y| ≤ 2 * π * l / 2 ^ p := by
  obtain ⟨a, b⟩ := y
  have digits : ((trunc p b).val : ℝ) = ⌊2 ^ p * b.rep⌋ := by rw [← val_trunc, Int.cast_natCast]
  rw [digits, cosAt, ← coe_rep b, rep_coe, Int.fract_eq_self.2 ⟨rep_nonneg b, rep_lt_one b⟩]
  generalize b.rep = x
  have angle : 2 * π * Complex.I * ((l : ℕ) : ℤ) * (x - (a ⬝ᵥ s).val / q : ℝ) / (1 : ℝ) =
      (2 * π * l * (x - (a ⬝ᵥ s).val / q) : ℝ) * Complex.I := by
    push_cast
    ring
  have error : |⌊2 ^ p * x⌋ / 2 ^ p - x| ≤ 1 / 2 ^ p := by
    simpa [toPlaces, mul_comm] using abs_toPlaces_sub_le p x
  rw [ZMod.toAddCircle_apply, ← AddCircle.coe_sub, fourier_coe_apply, angle, Complex.exp_ofReal_mul_I_re]
  refine (abs_cos_sub_cos_le ..).trans ?_
  rw [← mul_sub, sub_sub_sub_cancel_right, abs_mul, abs_of_nonneg (by positivity), div_eq_mul_one_div (2 * π * l)]
  gcongr

/-- If `s ≠ s'`, the distribution of `⟨a, s - s'⟩/q` has a period that is not an integer. -/
theorem integral_cosAt_of_ne {s s' : Fin k → ZMod q} (h : s ≠ s') (ν : Measure UnitAddCircle) [IsProbabilityMeasure ν] :
    ∫ y, cosAt 1 s' y ∂noisySample ν s = 0 := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 h
  have characters : ∑ a, ZMod.stdAddChar (a ⬝ᵥ (s - s')) = 0 := (AddChar.sum_eq_zero_iff_ne_zero
    (ψ := ZMod.stdAddChar.compAddMonoidHom ((dotProductBilin ℤ ℤ).flip (s - s')).toAddMonoidHom)).2 fun e =>
    hj (sub_eq_zero.1 (ZMod.injective_stdAddChar (by simpa using DFunLike.congr_fun e (Pi.single j 1))))
  have split (z : Pair k q) : cosAt 1 s' (shiftPair s z) = (ZMod.stdAddChar (z.1 ⬝ᵥ (s - s')) * fourier 1 z.2).re := by
    simp [cosAt, shiftPair, ZMod.stdAddChar_apply, ZMod.toCircle, add_sub_assoc, AddCircle.toCircle_add, mul_comm,
      ← map_sub]
    rfl
  have int : Integrable (fun z : Pair k q => ZMod.stdAddChar (z.1 ⬝ᵥ (s - s')) * fourier 1 z.2)
      ((uniformLaw _).toMeasure.prod ν) :=
    .mul_prod (f := fun a => ZMod.stdAddChar (a ⬝ᵥ (s - s'))) .of_finite
      (.of_bound (f := fourier 1) (by fun_prop) 1 (ae_of_all _ fun _ => (Circle.norm_coe _).le))
  rw [noisySample, integral_map (measurable_shiftPair s).aemeasurable (measurable_cosAt 1 s').aestronglyMeasurable]
  simp only [split, ← RCLike.re_to_complex]
  rw [integral_re int, integral_prod_mul (fun a => ZMod.stdAddChar (a ⬝ᵥ (s - s'))), PMF.integral_toMeasure]
  simp only [PMF.real, PMF.uniformOfFintype_apply, tsum_fintype, ← Finset.smul_sum, characters]
  simp

end QL.Common
