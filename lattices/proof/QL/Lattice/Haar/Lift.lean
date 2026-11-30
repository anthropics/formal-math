/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Lattice.Haar.Domain

/-! # The invariant probability measure on `SL_n(ℝ)/SL_n(ℤ)`

It lifts to a left invariant measure on `SL_n(ℝ)`; so it is unique, and it is given by the cone measure on a fundamental
domain. -/

public section

namespace QL.Haar

open MeasureTheory Matrix QuotientGroup
open scoped ENNReal

variable {n : ℕ} {μ μ' : Measure (LatticeSpace n)} {F : Set (SL n)}

/-- The lift of `μ` to `SL_n(ℝ)`. -/
private noncomputable def lift (μ : Measure (LatticeSpace n)) (hF : IsDomain F) : Measure (SL n) :=
  .sum fun γ : integerSubgroup n => μ.map fun x => hF.sec x * γ

private theorem lintegral_lift (hF : IsDomain F) {f : SL n → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ B, f B ∂lift μ hF = ∫⁻ x, ∑' γ : integerSubgroup n, f (x.out * γ) ∂μ := by
  have hm (γ : integerSubgroup n) : Measurable fun x => hF.sec x * γ := hF.measurable_sec.mul_const _
  simp only [lift, lintegral_sum_measure, lintegral_map hf (hm _)]
  rw [← lintegral_tsum fun γ => (hf.fun_comp (hm γ)).aemeasurable]
  exact lintegral_congr fun x => by rw [← tsum_out_mk, hF.mk_sec]

private theorem lift_domain (hμ : IsHaarRandom μ) (hF : IsDomain F) (δ : integerSubgroup n) :
    lift μ hF ((· * δ.1) ⁻¹' F) = 1 := by
  have := hμ.isProbability
  rw [← lintegral_indicator_one (measurable_mul_const _ hF.1),
    lintegral_lift hF (measurable_one.indicator (measurable_mul_const _ hF.1)), ← measure_univ (μ := μ),
    ← lintegral_one]
  refine lintegral_congr fun x => Eq.trans ?_ (hF.tsum_indicator 1 x.out)
  rw [← (Equiv.mulRight δ).tsum_eq fun γ => F.indicator _ (x.out * γ.1)]
  refine tsum_congr fun γ => ?_
  rw [Equiv.coe_mulRight, Subgroup.coe_mul, ← mul_assoc]
  rfl

private theorem coneMeasure_eq_lift (hμ : IsHaarRandom μ) (hF : IsDomain F) :
    coneMeasure n = coneMeasure n F • lift μ hF := by
  have : SigmaFinite (lift μ hF) :=
    Measure.sigmaFinite_of_countable (Set.countable_range fun γ : integerSubgroup n => (· * γ.1) ⁻¹' F)
    (by rintro _ ⟨γ, rfl⟩; simp [lift_domain hμ]) hF.iUnion
  have : (lift μ hF).IsMulLeftInvariant := ⟨fun g => by
    ext S hS
    have meas : Measurable (S.indicator (1 : SL n → ℝ≥0∞)) := measurable_one.indicator hS
    rw [← lintegral_indicator_one hS, ← lintegral_indicator_one hS, lintegral_map meas (measurable_const_mul g),
      lintegral_lift hF meas, lintegral_lift hF (meas.fun_comp (measurable_const_mul g)),
      ← MeasurePreserving.lintegral_comp ⟨measurable_const_smul g, hμ.invariant g⟩ (measurable_tsum_out meas)]
    refine lintegral_congr fun x => ?_
    rw [← MulAction.Quotient.mk_smul_out, tsum_out_mk]
    simp only [smul_eq_mul, mul_assoc]⟩
  have h : lift μ hF F = 1 := by simpa using lift_domain hμ hF 1
  simpa [h] using measure_eq_div_smul (coneMeasure n) (lift μ hF) (s := F) (by simp [h]) (by simp [h])

/-- Unfolding. -/
theorem IsHaarRandom.unfold (hμ : IsHaarRandom μ) (hF : IsDomain F) {f : SL n → ℝ≥0∞} (hf : Measurable f) :
    coneMeasure n F * ∫⁻ x, ∑' γ : integerSubgroup n, f (x.out * γ) ∂μ = ∫⁻ B, f B ∂coneMeasure n := by
  conv_rhs => rw [coneMeasure_eq_lift hμ hF, lintegral_smul_measure, lintegral_lift hF hf, smul_eq_mul]

theorem IsHaarRandom.coneMeasure_ne_top (hμ : IsHaarRandom μ) (hF : IsDomain F) : coneMeasure n F ≠ ∞ := fun h => by
  obtain ⟨t, -, -, pos, finite⟩ := Measure.exists_subset_measure_lt_top hF.1 (pos_iff_ne_zero.2 hF.coneMeasure_ne_zero)
  rw [coneMeasure_eq_lift hμ hF, h, Measure.smul_apply, smul_eq_mul] at pos finite
  rw [ENNReal.top_mul fun e => by simp [e] at pos] at finite
  exact finite.false

/-- The integral over a fundamental domain. -/
theorem IsHaarRandom.setLIntegral (hμ : IsHaarRandom μ) (hF : IsDomain F) {φ : LatticeSpace n → ℝ≥0∞}
    (hφ : Measurable φ) :
    ∫⁻ B in F, φ (QuotientGroup.mk B) ∂coneMeasure n = coneMeasure n F * ∫⁻ x, φ x ∂μ := by
  rw [← lintegral_indicator hF.1, ← hμ.unfold hF ((hφ.fun_comp measurable_mk).indicator hF.1)]
  simp only [hF.tsum_indicator, QuotientGroup.out_eq']

theorem IsHaarRandom.eq (hμ : IsHaarRandom μ) (hF : IsDomain F) {A : Set (LatticeSpace n)} (hA : MeasurableSet A) :
    μ A = coneMeasure n (F ∩ QuotientGroup.mk ⁻¹' A) / coneMeasure n F := by
  rw [ENNReal.eq_div_iff hF.coneMeasure_ne_zero (hμ.coneMeasure_ne_top hF), ← lintegral_indicator_one hA,
    ← hμ.setLIntegral hF (measurable_one.indicator hA), Set.inter_comm, ← Measure.restrict_apply (measurable_mk hA),
    ← lintegral_indicator_one (measurable_mk hA)]
  rfl

/-- The invariant probability measure is unique. -/
theorem IsHaarRandom.unique (hμ : IsHaarRandom μ) (hμ' : IsHaarRandom μ') : μ = μ' := by
  obtain ⟨F, hF⟩ := exists_isDomain n
  ext A hA
  rw [hμ.eq hF hA, hμ'.eq hF hA]

/-- An involution of `SL_n(ℝ)` that preserves `SL_n(ℤ)` preserves `μ`. -/
theorem IsHaarRandom.preserving_aut (hμ : IsHaarRandom μ) {σ : SL n → SL n} (hm : Measurable σ)
    (hσ : ∀ A B, σ (A * B) = σ A * σ B) (hi : ∀ A, σ (σ A) = A)
    (hΓ : ∀ γ ∈ integerSubgroup n, σ γ ∈ integerSubgroup n) :
    MeasurePreserving (fun x => QuotientGroup.mk (σ x.out)) μ μ := by
  have descends (B : SL n) :
      (QuotientGroup.mk (σ (QuotientGroup.mk B : LatticeSpace n).out) : LatticeSpace n) = QuotientGroup.mk (σ B) := by
    obtain ⟨γ, e⟩ := mk_out_eq_mul (integerSubgroup n) B
    rw [e, hσ, mk_mul_of_mem _ (hΓ _ γ.2)]
  have meas : Measurable fun x : LatticeSpace n => (QuotientGroup.mk (σ x.out) : LatticeSpace n) := by
    simp only [measurable_iff_mk, descends]
    exact measurable_mk.comp hm
  have := hμ.isProbability
  refine ⟨meas, IsHaarRandom.unique ⟨⟨by simp [Measure.map_apply meas]⟩, fun g => ?_⟩ hμ⟩
  conv_rhs => rw [← hμ.invariant (σ g)]
  rw [Measure.map_map (measurable_const_smul g) meas, Measure.map_map meas (measurable_const_smul _)]
  congr 1
  ext x
  rw [Function.comp_apply, Function.comp_apply, ← MulAction.Quotient.mk_smul_out _ (σ g), descends, smul_eq_mul, hσ, hi]
  rfl

end QL.Haar
