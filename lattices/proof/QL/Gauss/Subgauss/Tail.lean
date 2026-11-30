/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Gauss.Subgauss.Basic
public import QL.Gauss.Weight.TailFn
import Mathlib.Analysis.Real.Pi.Bounds
import QL.Analysis.Measure.Integrable
import QL.Prob.Measure.Bounded
import QL.Gauss.Continuous.Moments
import QL.Prob.Tail.Chernoff
public import PaperDetails.Common.GaussianMeasure

/-! # Subgaussian random vectors: the exponential moment of the squared norm, and tails -/

public section

namespace QL

open Module Real MeasureTheory
open scoped InnerProductSpace

variable {F Ω : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F]
  [BorelSpace F] [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → F} {s t : ℝ}

namespace SubgaussUpTo

variable {B : ℝ} (h : SubgaussUpTo B P X s) (hX : AEMeasurable X P) (hs : 0 < s)
include h hX hs

/-- The defining inequality, integrated in `a` against the Gaussian of width `√x / s`. -/
theorem exp_sq_moment {x : ℝ} (h0 : 0 < x) (h1 : x < 1) : ∫⁻ ω, ENNReal.ofReal (exp (π * x * ‖X ω‖ ^ 2 / s ^ 2)) ∂P ≤
    ENNReal.ofReal (B * (√(1 - x))⁻¹ ^ finrank ℝ F) := by
  have hB := h.one_le
  have width : π * s ^ 2 * (√x / s) ^ 2 = π * x := by rw [div_pow, sq_sqrt h0.le]; field
  obtain ⟨int, square⟩ := integral_exp_norm_sq_gaussianMeasure (F := F) (s := √x / s) (a := π * s ^ 2) (by positivity)
    (width ▸ mul_lt_of_lt_one_right pi_pos h1)
  calc _ = ∫⁻ ω, ∫⁻ a, .ofReal (exp (2 * π * ⟪a, X ω⟫_ℝ)) ∂gaussianMeasure F (√x / s) ∂P := by
        simp only [real_inner_comm (X _), lintegral_exp_inner_gaussianMeasure, div_pow, sq_sqrt h0.le, ← mul_div_assoc,
          div_mul_eq_mul_div]
    _ = ∫⁻ a, ∫⁻ ω, .ofReal (exp (2 * π * ⟪a, X ω⟫_ℝ)) ∂P ∂gaussianMeasure F (√x / s) :=
        lintegral_lintegral_swap (by unfold Function.uncurry; fun_prop)
    _ ≤ ∫⁻ a, .ofReal (B * exp (π * s ^ 2 * ‖a‖ ^ 2)) ∂gaussianMeasure F (√x / s) := lintegral_mono h
    _ = _ := by
        rw [← ofReal_integral_eq_lintegral_ofReal (int.const_mul B) (.of_forall fun _ => by positivity),
          integral_const_mul, square, width, mul_div_cancel_left₀ _ pi_ne_zero]

/-- Markov's inequality for `exp (π x ‖X‖² / s²)`. -/
theorem norm_sq_tail {x : ℝ} (h0 : 0 < x) (h1 : x < 1) (t : ℝ) :
    P.real {ω | t * s ^ 2 ≤ ‖X ω‖ ^ 2} ≤ B * (√(1 - x))⁻¹ ^ finrank ℝ F * exp (-(π * x * t)) := by
  have hB := h.one_le
  refine (measureReal_mono fun ω (hω : _ ≤ _) => ?_).trans
    (Measure.real_le_mul_exp_neg (by fun_prop) (by positivity) (h.exp_sq_moment hX hs h0 h1) _)
  rw [Set.mem_ofPred_eq, le_div_iff₀ (by positivity), mul_assoc _ t]
  gcongr

/-- For `B ≤ 2` the `ψ₂`-norm of a linear form is at most `5/4 s ‖a‖`. -/
theorem psi_two (hB : B ≤ 2) (a : F) {r : ℝ} (hr : 5 / 4 * s * ‖a‖ < r) :
    ∫⁻ ω, .ofReal (exp (⟪a, X ω⟫_ℝ ^ 2 / r ^ 2)) ∂P ≤ 2 := by
  have r_pos : 0 < r := hr.trans_le' (by positivity)
  have form : SubgaussUpTo B P (fun ω => ⟪a, X ω⟫_ℝ) (4 / 5 * r) := by
    refine div_mul_cancel₀ (4 / 5 * r) hs.ne' ▸ h.comp (innerₗ F a) fun x => (norm_inner_le_norm a x).trans ?_
    gcongr
    rw [le_div_iff₀ hs]
    linarith
  have moment := form.exp_sq_moment (by fun_prop) (by positivity) (x := 5 / 9) (by norm_num) (by norm_num)
  rw [show √(1 - 5 / 9) = 2 / 3 from (sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)).2 (by norm_num),
    finrank_self] at moment
  have tangent (z : ℝ) : exp (z ^ 2 / r ^ 2) ≤ 1 / 2 + 1 / 2 * exp (π * (5 / 9) * ‖z‖ ^ 2 / (4 / 5 * r) ^ 2) := by
    have : exp (z ^ 2 / r ^ 2) ^ 2 ≤ exp (π * (5 / 9) * ‖z‖ ^ 2 / (4 / 5 * r) ^ 2) := by
      rw [← exp_nat_mul, exp_le_exp, norm_eq_abs, sq_abs, mul_pow, ← div_mul_div_comm]
      gcongr
      linarith [pi_gt_three, show π * (5 / 9) / (4 / 5) ^ 2 = π * (125 / 144) by ring]
    nlinarith [sq_nonneg (exp (z ^ 2 / r ^ 2) - 1)]
  calc _ ≤ ∫⁻ ω, .ofReal (1 / 2) +
          .ofReal (1 / 2) * .ofReal (exp (π * (5 / 9) * ‖⟪a, X ω⟫_ℝ‖ ^ 2 / (4 / 5 * r) ^ 2)) ∂P :=
        lintegral_mono fun ω => by
          rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by norm_num) (by positivity)]
          exact ENNReal.ofReal_le_ofReal (tangent _)
    _ ≤ .ofReal (1 / 2) + .ofReal (1 / 2) * .ofReal (B * (2 / 3)⁻¹ ^ 1) := by
        rw [lintegral_add_left measurable_const, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        simpa using mul_le_mul_right moment _
    _ ≤ 2 := by
        rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by norm_num) (by positivity [h.one_le])]
        exact ENNReal.ofReal_le_of_le_toReal (by norm_num; linarith)

section
omit [FiniteDimensional ℝ F]

/-- Markov's inequality for `exp (2 π t ⟪a, X⟫ / (s ‖a‖))`. -/
theorem inner_tail (ht : 0 ≤ t) {a : F} (ha : a ≠ 0) :
    P.real {ω | t * s * ‖a‖ ≤ ⟪a, X ω⟫_ℝ} ≤ B * exp (-π * t ^ 2) := by
  have hB := h.one_le
  refine (measureReal_mono fun ω hω => ?_).trans ((Measure.real_le_mul_exp_neg (by fun_prop) (by positivity)
    (h ((t / (s * ‖a‖)) • a)) (2 * π * t ^ 2)).trans_eq ?_)
  · rw [Set.mem_ofPred_eq, real_inner_smul_left]
    exact le_of_eq_of_le (by field_simp) (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hω (by positivity : 0 ≤ t / (s * ‖a‖))) (by positivity))
  · rw [mul_assoc, ← exp_add, norm_smul, mul_pow, norm_eq_abs, sq_abs]
    congr 2
    field

/-- The bound for `a` and for `-a`. -/
theorem abs_inner_tail (ht : 0 ≤ t) {a : F} (ha : a ≠ 0) :
    P.real {ω | t * s * ‖a‖ ≤ |⟪a, X ω⟫_ℝ|} ≤ 2 * B * exp (-π * t ^ 2) := by
  have lower := h.inner_tail hX hs ht (neg_ne_zero.2 ha)
  simp only [norm_neg, inner_neg_left, le_neg (b := ⟪_, _⟫_ℝ)] at lower
  linarith [measureReal_le_abs_le (μ := P) (fun ω => ⟪a, X ω⟫_ℝ) (t * s * ‖a‖), h.inner_tail hX hs ht ha]

end

end SubgaussUpTo

namespace Subgauss

/-- The bound of `norm_tail_markov` at `x = 1 - 1/(2 π c²)`. -/
theorem markov_eq_tailFn {c : ℝ} (hc : 0 < c) (k : ℕ) :
    (1 - (1 - 1 / (2 * π * c ^ 2))) ^ (-(k / 2) : ℝ) * exp (-π * (1 - 1 / (2 * π * c ^ 2)) * c ^ 2 * k) =
      tailFn c ^ k := by
  have root : (1 - (1 - 1 / (2 * π * c ^ 2))) ^ (-(k / 2) : ℝ) = (c * √(2 * π)) ^ k := by
    rw [sub_sub_cancel, one_div, inv_rpow (by positivity), rpow_neg (by positivity), inv_inv, div_eq_inv_mul,
      rpow_mul (by positivity), rpow_natCast, ← one_div, ← sqrt_eq_rpow, sqrt_mul' _ (sq_nonneg c), sqrt_sq hc.le,
      mul_comm]
  have exponent : -π * (1 - 1 / (2 * π * c ^ 2)) * c ^ 2 * k = k * (1 / 2 - π * c ^ 2) := by field
  rw [root, exponent, exp_nat_mul, tailFn_eq, mul_pow _ (exp _)]

theorem one_sub_one_div_mem {c : ℝ} (hc : 1 ≤ c) : 1 - 1 / (2 * π * c ^ 2) ∈ Set.Ioo (0 : ℝ) 1 := by
  have one_lt : 1 < 2 * π * c ^ 2 := by nlinarith [one_le_pow₀ hc (n := 2), pi_gt_three]
  exact ⟨sub_pos.2 ((div_lt_one (by positivity)).2 one_lt), sub_lt_self _ (by positivity)⟩

variable (h : Subgauss P X s) (hX : AEMeasurable X P) (hs : 0 < s)
include h hX hs

/-- Markov's inequality for `exp (π x ‖X‖² / s²)`. -/
theorem norm_tail_markov {c x : ℝ} (hc : 0 ≤ c) (pos : 0 < x) (lt : x < 1) :
    P.real {ω | c * s * √(finrank ℝ F) ≤ ‖X ω‖} ≤
      (1 - x) ^ (-(finrank ℝ F / 2) : ℝ) * exp (-π * x * c ^ 2 * finrank ℝ F) :=
  calc P.real {ω | c * s * √(finrank ℝ F) ≤ ‖X ω‖} ≤ P.real {ω | c ^ 2 * finrank ℝ F * s ^ 2 ≤ ‖X ω‖ ^ 2} := by
        refine measureReal_mono fun ω hω => ?_
        have squares := pow_le_pow_left₀ (by positivity : 0 ≤ c * s * √(finrank ℝ F)) hω 2
        rwa [mul_pow, mul_pow, sq_sqrt (by positivity), mul_right_comm] at squares
    _ ≤ (√(1 - x))⁻¹ ^ finrank ℝ F * exp (-(π * x * (c ^ 2 * finrank ℝ F))) := by
        simpa only [one_mul] using h.upTo.norm_sq_tail hX hs pos lt _
    _ = _ := by
        rw [sqrt_eq_rpow, ← rpow_neg (sub_pos.2 lt).le, ← rpow_mul_natCast (sub_pos.2 lt).le]
        ring_nf

/-- The tail of the norm: `norm_tail_markov` and `markov_eq_tailFn`. -/
theorem norm_tail_tailFn {c : ℝ} (hc : 1 ≤ c) :
    P.real {ω | c * s * √(finrank ℝ F) ≤ ‖X ω‖} ≤ tailFn c ^ finrank ℝ F :=
  (h.norm_tail_markov hX hs (zero_le_one.trans hc) (one_sub_one_div_mem hc).1 (one_sub_one_div_mem hc).2).trans_eq
    (markov_eq_tailFn (one_pos.trans_le hc) _)

/-- The tails of the norm and of a linear form, in any Euclidean space. -/
theorem tail : P.real {ω | s * √(finrank ℝ F) ≤ ‖X ω‖} ≤ 0.179 ^ finrank ℝ F ∧
    ∀ t, 0 < t → ∀ a : F, a ≠ 0 → P.real {ω | t * s * ‖a‖ ≤ |⟪a, X ω⟫_ℝ|} ≤ 2 * exp (-π * t ^ 2) := by
  refine ⟨?_, fun t ht a ha => by simpa using h.upTo.abs_inner_tail hX hs ht.le ha⟩
  calc _ ≤ tailFn 1 ^ finrank ℝ F := by simpa only [one_mul] using h.norm_tail_tailFn hX hs le_rfl
    _ ≤ 0.179 ^ finrank ℝ F := tailFn_one_pow_le _

/-- The exponential moment of `‖X‖²`, for a random vector with values in the subspace `W`. -/
theorem integral_exp_norm_sq_le {W : Submodule ℝ F} (hW : ∀ᵐ ω ∂P, X ω ∈ W) :
    Integrable (fun ω => exp (π * ‖X ω‖ ^ 2 / (2 * s ^ 2))) P ∧
      ∫ ω, exp (π * ‖X ω‖ ^ 2 / (2 * s ^ 2)) ∂P ≤ √2 ^ finrank ℝ W := by
  have : BorelSpace W := Subtype.borelSpace (W : Set F)
  have moment := (h.upTo.proj W).exp_sq_moment
    (W.orthogonalProjectionOnto.continuous.measurable.comp_aemeasurable hX) hs one_half_pos one_half_lt_one
  have same : (fun ω => ENNReal.ofReal (exp (π * (1 / 2) * ‖W.orthogonalProjectionOnto (X ω)‖ ^ 2 / s ^ 2))) =ᵐ[P]
      fun ω => .ofReal (exp (π * ‖X ω‖ ^ 2 / (2 * s ^ 2))) := hW.mono fun ω hω => by
    simp only [W.orthogonalProjectionOnto_mem_subspace_eq_self ⟨_, hω⟩, ← Submodule.norm_coe]
    ring_nf
  rw [lintegral_congr_ae same, one_mul, sub_half, one_div, sqrt_inv, inv_inv] at moment
  exact integrable_and_integral_le (AEMeasurable.aestronglyMeasurable (by fun_prop)) (fun _ => (exp_pos _).le)
    (by positivity) moment

end Subgauss

end QL
