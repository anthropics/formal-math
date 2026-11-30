/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.MeasureTheory.Measure.Tilted
public import QL.Prob.Distance.Proportional
import Mathlib.MeasureTheory.Integral.Pi
import QL.Prob.Measure.Pi
import QL.Prob.Measure.Kernel
import QL.Prob.Measure.Density
import QL.Prob.Measure.Unfold

/-! # The law `μ.tilted f`, whose density with respect to `μ` is proportional to `exp f` -/

public section

open Real
open scoped ENNReal

namespace MeasureTheory

variable {α β : Type} [MeasurableSpace α] [MeasurableSpace β] {μ ν : Measure α} {f : α → ℝ}

theorem tilted_eq_smul (μ : Measure α) (hf : Measurable f) :
    μ.tilted f = (∫⁻ x, .ofReal (exp (f x)) ∂μ)⁻¹ • μ.withDensity fun x => .ofReal (exp (f x)) := by
  by_cases int : Integrable (fun x => exp (f x)) μ
  · rcases eq_zero_or_neZero μ with rfl | _
    · simp
    rw [← ofReal_integral_eq_lintegral_ofReal int (.of_forall fun _ => (exp_pos _).le), Measure.tilted,
      ← withDensity_smul _ hf.exp.ennreal_ofReal]
    simp [ENNReal.ofReal_div_of_pos (integral_exp_pos int), ENNReal.div_eq_inv_mul, Pi.smul_def]
  · rw [tilted_of_not_integrable int, not_ne_iff.1 (mt (lintegral_ofReal_ne_top_iff_integrable
      hf.exp.aestronglyMeasurable (.of_forall fun _ => (exp_pos _).le)).1 int), ENNReal.inv_top, zero_smul]

/-- A probability measure whose density is proportional to `exp f`. -/
theorem eq_tilted [IsProbabilityMeasure ν] (hf : Measurable f) {c : ℝ≥0∞}
    (h : ν = μ.withDensity fun x => c * .ofReal (exp (f x))) : ν = μ.tilted f := by
  replace h := h.trans (withDensity_smul c hf.exp.ennreal_ofReal)
  have total : c * ∫⁻ x, .ofReal (exp (f x)) ∂μ = 1 := by simpa [h] using measure_univ (μ := ν)
  rwa [tilted_eq_smul μ hf, ← ENNReal.eq_inv_of_mul_eq_one_left total]

theorem map_tilted_comp (μ : Measure α) {g : α → β} (hg : Measurable g) {f : β → ℝ} (hf : Measurable f) :
    (μ.tilted fun a => f (g a)).map g = (μ.map g).tilted f := by
  rw [Measure.tilted, Measure.tilted, integral_map hg.aemeasurable hf.exp.aestronglyMeasurable]
  exact map_withDensity_comp μ hg (f := fun y => .ofReal (exp (f y) / _)) (by fun_prop)

theorem tilted_smul {c : ℝ≥0∞} (h0 : c ≠ 0) (ht : c ≠ ∞) (hf : Measurable f) : (c • μ).tilted f = μ.tilted f := by
  rw [tilted_eq_smul _ hf, tilted_eq_smul _ hf, lintegral_smul_measure, withDensity_smul_measure, smul_smul,
    smul_eq_mul, ENNReal.mul_inv (.inl h0) (.inl ht), mul_right_comm, ENNReal.inv_mul_cancel h0 ht, one_mul]

theorem prod_tilted (μ : Measure α) (ν : Measure β) [SFinite μ] [SFinite ν] (hf : Measurable f) {g : β → ℝ}
    (hg : Measurable g) : (μ.tilted f).prod (ν.tilted g) = (μ.prod ν).tilted fun p => f p.1 + g p.2 := by
  rw [Measure.tilted, Measure.tilted, Measure.tilted, prod_withDensity (by fun_prop) (by fun_prop)]
  simp only [exp_add, integral_prod_mul (fun x => exp (f x)) fun y => exp (g y), ← div_mul_div_comm]
  exact congrArg _ (funext fun p => (ENNReal.ofReal_mul (by positivity)).symm)

theorem pi_tilted (μ : Measure α) [SigmaFinite μ] (hf : Measurable f) (m : ℕ) :
    (Measure.pi fun _ : Fin m => μ.tilted f) = (Measure.pi fun _ => μ).tilted fun x => ∑ i, f (x i) := by
  have finite : SigmaFinite (μ.tilted f) := inferInstance
  rw [Measure.tilted] at finite ⊢
  rw [pi_withDensity _ (by fun_prop), Measure.tilted]
  simp only [exp_sum, integral_fintype_prod_eq_prod fun _ x => exp (f x), ← Finset.prod_div_distrib]
  exact congrArg _ (funext fun p => (ENNReal.ofReal_prod_of_nonneg fun _ _ => by positivity).symm)

theorem measurable_tilted (μ : Measure α) [SFinite μ] {f : β → α → ℝ} (hf : Measurable f.uncurry) :
    Measurable fun t => μ.tilted (f t) := by
  refine Measure.measurable_measure.2 fun A hA => ?_
  simp only [tilted_apply' _ _ hA]
  exact (hf.exp.div (hf.exp.stronglyMeasurable.integral_prod_right'.measurable.comp
    measurable_fst)).ennreal_ofReal.lintegral_prod_right'

end MeasureTheory

namespace QL

open MeasureTheory

/-- The first coordinate is drawn first: its weight is multiplied by the mass of its fiber. -/
theorem exists_tilted_eq_bind {α β : Type} [MeasurableSpace α] [MeasurableSpace β] (μ : Measure α) (ν : Measure β)
    [SFinite ν] [NeZero ν] {f : α → ℝ} {g : α → β → ℝ} (hf : Measurable f) (hg : Measurable g.uncurry)
    (int : ∀ x, Integrable (fun y => exp (g x y)) ν) {T : Measure (α × β)} [IsProbabilityMeasure T]
    (hT : T = (μ.prod ν).tilted fun p => f p.1 + g p.1 p.2) : ∃ first : Measure α, IsProbabilityMeasure first ∧
      Proportional 1 first (μ.withDensity fun x => .ofReal (exp (f x)) * ∫⁻ y, .ofReal (exp (g x y)) ∂ν) ∧
      T = first.bind fun x => (ν.tilted (g x)).map (Prod.mk x) := by
  have prob (x) := isProbabilityMeasure_tilted (int x)
  let mass (x : α) := ∫⁻ y, .ofReal (exp (g x y)) ∂ν
  have mass_ne_zero (x) : mass x ≠ 0 := by
    simp only [mass, ← ofReal_integral_eq_lintegral_ofReal (int x) (.of_forall fun _ => (exp_pos _).le)]
    exact (ENNReal.ofReal_pos.2 (integral_exp_pos (int x))).ne'
  have given := Measure.measurable_map₂ (measurable_tilted ν hg) (f := Prod.mk) measurable_id
  let first := (∫⁻ p, .ofReal (exp (f p.1 + g p.1 p.2)) ∂μ.prod ν)⁻¹ •
    μ.withDensity fun x => .ofReal (exp (f x)) * mass x
  suffices steps : T = first.bind fun x => (ν.tilted (g x)).map (Prod.mk x) by
    have total := measure_univ (μ := T)
    rw [steps, Measure.bind_apply .univ given.aemeasurable] at total
    have : IsProbabilityMeasure first := ⟨by simpa using total⟩
    exact ⟨first, this, .of_eq_smul rfl, steps⟩
  have weight := hg.exp.ennreal_ofReal
  have fibers := (((Unfolds.fst (μ.withDensity fun x => .ofReal (exp (f x))) ν).withDensity weight).rescale
    weight.lintegral_prod_right' mass_ne_zero fun x => (int x).lintegral_lt_top.ne).bind_eq
  simp only [← map_withDensity_comp _ measurable_prodMk_left weight] at fibers
  rw [← withDensity_mul _ (by fun_prop) weight.lintegral_prod_right', prod_withDensity_left (by fun_prop),
    ← withDensity_mul _ (by fun_prop) weight] at fibers
  rw [hT, tilted_eq_smul _ (by fun_prop), Measure.bind_smul _ _ given.aemeasurable]
  simp only [tilted_eq_smul _ hg.of_uncurry_left, Measure.map_smul _ measurable_prodMk_left.aemeasurable]
  exact congrArg _ (by simpa only [exp_add, ENNReal.ofReal_mul (exp_pos _).le] using! fibers.symm)

end QL
