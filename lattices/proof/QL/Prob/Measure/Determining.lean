/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.MeasureTheory.Function.AEEqOfIntegral

/-! # Families of functions that determine finite measures; characteristic functions -/

public section

namespace MeasureTheory

/-- Let the bounded functions `χ k` determine finite measures. An integrable function that is orthogonal to all of them
is zero: its positive and its negative part are densities of the same measure. -/
theorem ae_eq_zero_of_determining {α κ : Type*} [MeasurableSpace α] {μ : Measure α} {χ : κ → α → ℂ} {f : α → ℝ}
    (meas : ∀ k, AEStronglyMeasurable (χ k) μ) (bound : ∀ k x, ‖χ k x‖ ≤ 1)
    (determine : ∀ ν ν' : Measure α, IsFiniteMeasure ν → IsFiniteMeasure ν' →
      (∀ k, ∫ x, χ k x ∂ν = ∫ x, χ k x ∂ν') → ν = ν')
    (hf : Integrable f μ) (h0 : ∀ k, ∫ x, f x • χ k x ∂μ = 0) : f =ᵐ[μ] 0 := by
  have density {g : α → ℝ} (hg : Integrable g μ) (k : κ) :
      ∫ x, χ k x ∂(μ.withDensity fun x => .ofReal (g x)) = ∫ x, max (g x) 0 • χ k x ∂μ := by
    rw [integral_withDensity_eq_integral_toReal_smul₀ hg.aemeasurable.ennreal_ofReal (by simp)]
    simp only [ENNReal.toReal_ofReal']
  have int {g : α → ℝ} (hg : Integrable g μ) (k : κ) : Integrable (fun x => max (g x) 0 • χ k x) μ :=
    hg.pos_part.smul_bdd 1 (meas k) (ae_of_all _ (bound k))
  have same : (μ.withDensity fun x => .ofReal (f x)) = μ.withDensity fun x => .ofReal ((-f) x) := by
    refine determine _ _ (isFiniteMeasure_withDensity_ofReal hf.2) (isFiniteMeasure_withDensity_ofReal hf.neg.2)
      fun k => ?_
    rw [density hf, density hf.neg, ← sub_eq_zero, ← integral_sub (int hf k) (int hf.neg k), ← h0 k]
    simp only [← sub_smul, Pi.neg_apply, max_zero_sub_max_neg_zero_eq_self]
  refine hf.ae_eq_zero_of_forall_setIntegral_eq_zero fun s hs _ => ?_
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hf.integrableOn, ← withDensity_apply _ hs,
    ← withDensity_apply _ hs, same]
  exact sub_self _

open scoped InnerProductSpace

variable {F F' : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F]
  [BorelSpace F] [NormedAddCommGroup F'] [InnerProductSpace ℝ F'] [FiniteDimensional ℝ F'] [MeasurableSpace F']
  [BorelSpace F']

/-- An integrable function whose Fourier transform against `μ` vanishes is zero. -/
theorem ae_eq_zero_of_fourier {μ : Measure F} {f : F → ℝ} (hf : Integrable f μ)
    (h0 : ∀ t, ∫ v, f v • Complex.exp (⟪v, t⟫_ℝ * Complex.I) ∂μ = 0) : f =ᵐ[μ] 0 :=
  ae_eq_zero_of_determining (fun _ => by fun_prop) (fun _ _ => (Complex.norm_exp_ofReal_mul_I _).le)
    (fun _ _ _ _ same => Measure.ext_of_charFun (funext fun t => by simpa only [charFun_apply] using same t)) hf h0

theorem charFun_map_linear (μ : Measure F) (A : F →ₗ[ℝ] F') (y : F') :
    charFun (μ.map A) y = charFun μ (A.adjoint y) := by
  rw [charFun_apply, charFun_apply, integral_map (by fun_prop) (by fun_prop)]
  simp only [LinearMap.adjoint_inner_right]

end MeasureTheory
