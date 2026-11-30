/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import QL.Tactic.Small
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.Analysis.InnerProductSpace.LinearMap

/-! # Measurable and integrable functions; Bochner and Lebesgue integrals -/

public section

open scoped ENNReal

theorem Real.measurable_round : Measurable (round : ℝ → ℤ) := by
  simp only [funext round_eq]
  exact Int.measurable_floor.comp (measurable_id.add_const _)

namespace MeasureTheory

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ}

theorem integrable_iSup {ι : Type*} [Finite ι] {f : ι → α → ℝ} (hf : ∀ i, Integrable (f i) μ) :
    Integrable (fun a => ⨆ i, f i a) μ := by
  have := Fintype.ofFinite ι
  refine (integrable_finsetSum Finset.univ fun i _ => (hf i).norm).mono'
    (AEMeasurable.iSup fun i => (hf i).aemeasurable).aestronglyMeasurable (.of_forall fun a => ?_)
  cases isEmpty_or_nonempty ι
  · simp
  obtain ⟨i, hi⟩ := exists_eq_ciSup_of_finite (f := fun i => f i a)
  exact hi ▸ Finset.single_le_sum (f := fun i => ‖f i a‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ i)

/-- A Lipschitz function of a vector in `L^p` is in `L^p`. -/
theorem memLp_comp_of_lipschitz {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F] [IsFiniteMeasure μ]
    {K : NNReal} {g : E → F} (hg : LipschitzWith K g) {u : α → E} {p : ℝ≥0∞} (hu : MemLp u p μ) :
    MemLp (fun o => g (u o)) p μ := by
  have centered : LipschitzWith K fun x => g x - g 0 := .of_dist_le_mul fun x y => by simpa using hg.dist_le_mul x y
  exact ((centered.comp_memLp (by simp) hu).add (memLp_const (g 0))).ae_eq (.of_forall fun _ => sub_add_cancel _ _)

theorem integrable_comp_of_lipschitz {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F] [IsFiniteMeasure μ]
    {K : NNReal} {g : E → F} (hg : LipschitzWith K g) {u : α → E} (hu : Integrable u μ) :
    Integrable (fun o => g (u o)) μ :=
  memLp_one_iff_integrable.1 (memLp_comp_of_lipschitz hg (memLp_one_iff_integrable.2 hu))

theorem MemLp.integrable_bilin {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] (β : E →L[ℝ] F →L[ℝ] G) {u : α → E} {v : α → F}
    (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) : Integrable (fun a => β (u a) (v a)) μ :=
  memLp_one_iff_integrable.1 (β.memLp_of_bilin 1 hu hv)

theorem MemLp.integrable_inner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {u v : α → E}
    (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) : Integrable (fun a => inner ℝ (u a) (v a)) μ :=
  hu.integrable_bilin (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ) hv

/-- A bound for the Lebesgue integral of a nonnegative function is one for its Bochner integral. -/
theorem integrable_and_integral_le (meas : AEStronglyMeasurable f μ) (nonneg : ∀ x, 0 ≤ f x) {C : ℝ} (hC : 0 ≤ C)
    (le : ∫⁻ x, .ofReal (f x) ∂μ ≤ .ofReal C) : Integrable f μ ∧ ∫ x, f x ∂μ ≤ C :=
  ⟨(lintegral_ofReal_ne_top_iff_integrable meas (.of_forall nonneg)).1 (ne_top_of_le_ne_top ENNReal.ofReal_ne_top le),
    (integral_eq_lintegral_of_nonneg_ae (.of_forall nonneg) meas).trans_le (ENNReal.toReal_le_of_le_ofReal hC le)⟩

theorem ofReal_integral_le (hf : Integrable f μ) : .ofReal (∫ x, f x ∂μ) ≤ ∫⁻ x, .ofReal (f x) ∂μ := by
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hf]
  exact (ENNReal.ofReal_le_ofReal (sub_le_self _ ENNReal.toReal_nonneg)).trans ENNReal.ofReal_toReal_le

theorem integral_odd {G E : Type*} [AddGroup G] [MeasurableSpace G] [MeasurableNeg G] {μ : Measure G} [μ.IsNegInvariant]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : G → E} (hf : ∀ y, f (-y) = -f y) : ∫ y, f y ∂μ = 0 := by
  have h := integral_neg_eq_self f μ
  simp only [hf, integral_neg] at h
  simpa using (two_smul ℝ _).trans (neg_eq_iff_add_eq_zero.1 h)

end MeasureTheory
