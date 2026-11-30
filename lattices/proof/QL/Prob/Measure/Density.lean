/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-! # Measures with a density

Images of such measures, and the calculus for a density `p` with values in `[0, ∞) ⊆ ℝ`: integrals, masses, densities
relative to a measure with a density, and comparison. -/

public section

open scoped ENNReal

namespace MeasureTheory

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {m : Measure α}

theorem map_withDensity_comp (μ : Measure α) {g : α → β} (hg : Measurable g) {f : β → ℝ≥0∞} (hf : Measurable f) :
    (μ.withDensity fun a => f (g a)).map g = (μ.map g).withDensity f := by
  ext s hs
  rw [Measure.map_apply hg hs, withDensity_apply _ (hg hs), withDensity_apply _ hs, setLIntegral_map hs hf hg]

theorem withDensity_map_add {G : Type*} [AddGroup G] [MeasurableSpace G] [MeasurableAdd G] {μ : Measure G}
    [μ.IsAddLeftInvariant] {g : G → ℝ≥0∞} (hg : Measurable g) (y : G) :
    (μ.withDensity g).map (y + ·) = μ.withDensity fun x => g (-y + x) := by
  have h := map_withDensity_comp μ (measurable_const_add y) (hg.comp (measurable_const_add (-y)))
  simpa [map_add_left_eq_self, Function.comp_def] using h

/-- A measure below `c ν` has a density with respect to `ν` that is at most `c`. -/
theorem Measure.rnDeriv_le_of_le_smul {μ ν : Measure α} [IsFiniteMeasure μ] [SigmaFinite ν] {c : ℝ≥0∞}
    (h : μ ≤ c • ν) : μ.rnDeriv ν ≤ᵐ[ν] fun _ => c :=
  ae_le_of_forall_setLIntegral_le_of_sigmaFinite (μ.measurable_rnDeriv ν) fun s _ _ => by
    rw [setLIntegral_rnDeriv (absolutelyContinuous_of_le_smul h), setLIntegral_const]
    exact h s

/-! ## Real densities -/

variable {p q : α → ℝ} {c : ℝ}

theorem withDensity_ofReal_mono (le : ∀ x, p x ≤ q x) :
    (m.withDensity fun x => .ofReal (p x)) ≤ m.withDensity fun x => .ofReal (q x) :=
  withDensity_mono (.of_forall fun x => ENNReal.ofReal_le_ofReal (le x))

theorem smul_withDensity_ofReal (hc : 0 ≤ c) :
    ENNReal.ofReal c • (m.withDensity fun x => .ofReal (p x)) = m.withDensity fun x => .ofReal (c * p x) := by
  simp only [← withDensity_smul' _ _ ENNReal.ofReal_ne_top, ENNReal.ofReal_mul hc, Pi.smul_def, smul_eq_mul]

/-- A measure below `c ν` has a density with values in `[0, c]`. -/
theorem Measure.exists_density_le {μ ν : Measure α} [IsFiniteMeasure μ] [SigmaFinite ν] (hc : 0 ≤ c)
    (h : μ ≤ ENNReal.ofReal c • ν) :
    ∃ p : α → ℝ, Measurable p ∧ (μ = ν.withDensity fun x => .ofReal (p x)) ∧ ∀ x, 0 ≤ p x ∧ p x ≤ c := by
  refine ⟨fun x => min (μ.rnDeriv ν x).toReal c, by fun_prop, ?_,
    fun x => ⟨le_min ENNReal.toReal_nonneg hc, min_le_right _ _⟩⟩
  refine (withDensity_rnDeriv_eq μ ν (absolutelyContinuous_of_le_smul h)).symm.trans
    (withDensity_congr_ae ((rnDeriv_le_of_le_smul h).mono fun x hx => ?_))
  beta_reduce
  rw [min_eq_left (ENNReal.toReal_le_of_le_ofReal hc hx), ENNReal.ofReal_toReal (ne_top_of_le_ne_top (by simp) hx)]

variable (hp : Measurable p) (nonneg : ∀ x, 0 ≤ p x)
include hp nonneg

/-- Densities multiply. -/
theorem withDensity_ofReal_withDensity_ofReal (hq : Measurable q) :
    ((m.withDensity fun x => .ofReal (p x)).withDensity fun x => .ofReal (q x)) =
      m.withDensity fun x => .ofReal (p x * q x) := by
  simp only [← withDensity_mul _ hp.ennreal_ofReal hq.ennreal_ofReal, ENNReal.ofReal_mul (nonneg _), Pi.mul_def]

theorem integral_withDensity_ofReal {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : α → E) :
    ∫ x, f x ∂(m.withDensity fun x => .ofReal (p x)) = ∫ x, p x • f x ∂m := by
  rw [integral_withDensity_eq_integral_toReal_smul hp.ennreal_ofReal (by simp)]
  simp only [ENNReal.toReal_ofReal (nonneg _)]

theorem integrable_withDensity_ofReal_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : α → E} :
    Integrable f (m.withDensity fun x => .ofReal (p x)) ↔ Integrable (fun x => p x • f x) m := by
  rw [integrable_withDensity_iff_integrable_smul' hp.ennreal_ofReal (by simp)]
  simp only [ENNReal.toReal_ofReal (nonneg _)]

theorem measureReal_withDensity_ofReal {B : Set α} (hB : MeasurableSet B) :
    (m.withDensity fun x => .ofReal (p x)).real B = ∫ x in B, p x ∂m := by
  rw [Measure.real, withDensity_apply _ hB,
    integral_eq_lintegral_of_nonneg_ae (.of_forall nonneg) hp.aestronglyMeasurable]

/-- The density of a finite measure is integrable. -/
theorem integrable_density [IsFiniteMeasure (m.withDensity fun x => .ofReal (p x))] : Integrable p m := by
  simpa using (integrable_withDensity_ofReal_iff hp nonneg).1 (integrable_const (1 : ℝ))

end MeasureTheory
