/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Prob.Coupling.Lifts
public import QL.Prob.Coupling.Measure
import QL.Prob.Distance.Measure
import QL.Prob.Distance.Rules
import QL.Prob.Measure.Mixture
import QL.Analysis.Measure.Integrable
import QL.Prob.Measure.Interval

/-! # `Lifts` for the expectation of a law: where it comes from and what it gives -/

public section

open MeasureTheory
open scoped ENNReal

namespace QL.Lifts

variable {α α' β γ : Type} [MeasurableSpace β] {ν : Measure β} {R : α → β → Prop} {δ δ' : ℝ}

/-! ## Discrete distributions on the left -/

section
variable {μ μ' : PMF α}

theorem toMeasure (μ : PMF α) (φ : α → β) : Lifts μ.lex (μ.map φ).toMeasure (fun a b => φ a = b) 0 :=
  fun _ _ hg _ hf => le_add_right ((PMF.tsum_mul_mono fun a _ =>
    hf a _ rfl).trans_eq (μ.lintegral_toMeasure_map φ hg).symm)

theorem pmf_of_tv (h : Lifts μ.lex ν R δ) (h0 : 0 ≤ δ) (le : μ'.totalVariation μ ≤ δ') : Lifts μ'.lex ν R (δ + δ') :=
  h.of_le h0 ((μ'.tv_nonneg μ).trans le) fun _ h1 => (μ'.tsum_mul_le_add_tv μ h1).trans (by grw [le])

theorem and_support (h : Lifts μ.lex ν R δ) : Lifts μ.lex ν (fun a b => R a b ∧ a ∈ μ.support) δ := by
  intro f g hg h1 hf
  calc μ.lex f ≤ μ.lex (μ.support.indicator f) := PMF.tsum_mul_mono fun _ ha => (Set.indicator_of_mem ha f).ge
    _ ≤ _ := h _ g hg (fun a => (Set.indicator_le_self _ _ a).trans (h1 a)) fun a b r =>
        Set.indicator_apply_le' (fun ha => hf a b ⟨r, ha⟩) fun _ => zero_le

theorem pmf_map (h : Lifts μ.lex ν R δ) (φ : α → α') {Q : α' → β → Prop} (hQ : ∀ a b, R a b → Q (φ a) b) :
    Lifts (μ.map φ).lex ν Q δ := μ.lex_map φ ▸ h.comap φ hQ

/-- The first choices are discrete and agree except with probability `δ`. -/
theorem mix (le : μ'.totalVariation μ ≤ δ) (h0' : 0 ≤ δ') {B : α → Expect γ} (hB : ∀ a, (B a).Sub) {K : α → Measure β}
    {Q : γ → β → Prop} (h : ∀ a ∈ μ.support, Lifts (B a) (K a) Q δ') :
    Lifts (fun f => ∑' a, μ' a * B a f) (μ.mix K) Q (δ + δ') := fun f g hg h1 hf => by
  beta_reduce
  grw [μ'.tsum_mul_le_add_tv μ fun a => hB a f h1, PMF.tsum_mul_mono fun a ha => h a ha f g hg h1 hf, le,
    ENNReal.ofReal_add ((μ'.tv_nonneg μ).trans le) h0', add_comm (ENNReal.ofReal δ), ← add_assoc]
  rw [PMF.tsum_mul_add, PMF.tsum_mul_const, PMF.lintegral_mix]

end

/-! ## Measures on the left -/

section
variable [MeasurableSpace α] {μ : Measure α}

theorem refl (μ : Measure α) : Lifts (lintegral μ) μ Eq 0 := fun _ _ _ _ hf =>
  le_add_right (lintegral_mono fun a => hf a a rfl)

/-- Measurable test functions suffice. -/
theorem of_measurable (h : ∀ f g, Measurable f → Measurable g → (∀ a, f a ≤ 1) → (∀ a b, R a b → f a ≤ g b) →
    ∫⁻ a, f a ∂μ ≤ ∫⁻ b, g b ∂ν + .ofReal δ) : Lifts (lintegral μ) ν R δ := fun f g hg h1 hf =>
  have ⟨f', meas, le, same⟩ := exists_measurable_le_lintegral_eq μ f
  same.trans_le (h f' g meas hg (fun a => (le a).trans (h1 a)) fun a b r => (le a).trans (hf a b r))

theorem of_coupled (h : Measure.Coupled R μ ν δ) : Lifts (lintegral μ) ν R δ := of_measurable fun f g hf hg h1 le => by
  obtain ⟨_, _, P, _, X, Y, hX, hY, bad⟩ := h
  have h0 : 0 ≤ δ := measureReal_nonneg.trans bad
  have off_bad : Lifts (lintegral P) P (fun ω ω' => ω = ω' ∧ ω' ∉ {ω | ¬R (X ω) (Y ω)}) (0 + δ) :=
    (refl P).except le_rfl h0 ((ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) h0).2 bad)
  rw [← hX.lintegral_comp hf, ← hY.lintegral_comp hg, ← zero_add δ]
  refine off_bad _ _ (hg.comp hY.measurable) (fun _ => h1 _) ?_
  rintro ω _ ⟨rfl, related⟩
  exact le _ _ (not_not.1 related)

/-- The left variable is discrete and a function of the right one. -/
theorem of_measurePreserving [DiscreteMeasurableSpace α] {μ : PMF α} {φ : β → α}
    (h : MeasurePreserving φ ν μ.toMeasure) : Lifts μ.lex ν (fun a b => a = φ b) 0 := fun f g _ _ hf => by
  rw [μ.lex_eq_lintegral, ← h.lintegral_comp .of_discrete]
  exact le_add_right (lintegral_mono fun b => hf _ b rfl)

/-- A coin shows `true` if a uniform number in `[0, 1]` is less than the probability of `true`. -/
theorem coin (μ : PMF Bool) :
    Lifts μ.lex (volume.restrict (Set.Icc (0 : ℝ) 1)) (fun b u => b = decide (u < μ.real true)) 0 :=
  of_measurePreserving μ.measurePreserving_toss

theorem real_le [IsProbabilityMeasure ν] (h : Lifts (lintegral μ) ν R δ) (h0 : 0 ≤ δ) {s : Set α} (hs : MeasurableSet s)
    {t : Set β} (ht : MeasurableSet t) (le : ∀ a b, R a b → a ∈ s → b ∈ t) : μ.real s ≤ ν.real t + δ := by
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  rw [ENNReal.ofReal_add measureReal_nonneg h0, ofReal_measureReal]
  exact (Expect.pr_lintegral μ hs).ge.trans (h.expect_pr_le ht le)

variable [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]

/-- Real functions with values in an interval of length `D`. -/
theorem integral_le (h : Lifts (lintegral μ) ν R δ) (h0 : 0 ≤ δ) {f : α → ℝ} {g : β → ℝ} (hf : Integrable f μ)
    (hg : Measurable g) (hg' : Integrable g ν) {x D : ℝ} (hD : 0 < D) (f1 : ∀ᵐ a ∂μ, f a ≤ x + D)
    (g0 : ∀ᵐ b ∂ν, x ≤ g b) (le : ∀ a b, R a b → f a ≤ g b) : ∫ a, f a ∂μ ≤ ∫ b, g b ∂ν + D * δ := by
  have rescaled {X : Type} [MeasurableSpace X] {ρ : Measure X} [IsProbabilityMeasure ρ] {u : X → ℝ}
      (hu : Integrable u ρ) : ∫ a, (u a - x) / D ∂ρ = (∫ a, u a ∂ρ - x) / D := by simp [integral_div, integral_sub hu]
  have int_f : Integrable (fun a => (f a - x) / D) μ := (hf.sub (integrable_const x)).div_const D
  have int_g : Integrable (fun b => (g b - x) / D) ν := (hg'.sub (integrable_const x)).div_const D
  have g_nonneg : 0 ≤ᵐ[ν] fun b => (g b - x) / D := g0.mono fun b hb => div_nonneg (sub_nonneg.2 hb) hD.le
  have f_le_one : ∀ᵐ a ∂μ, ENNReal.ofReal ((f a - x) / D) ≤ 1 :=
    f1.mono fun a ha => ENNReal.ofReal_le_one.2 ((div_le_one hD).2 (by linarith))
  have lifted : ENNReal.ofReal (∫ a, (f a - x) / D ∂μ) ≤ .ofReal (∫ b, (g b - x) / D ∂ν + δ) :=
    calc ENNReal.ofReal (∫ a, (f a - x) / D ∂μ) ≤ ∫⁻ a, .ofReal ((f a - x) / D) ∂μ := ofReal_integral_le int_f
      _ = ∫⁻ a, min (.ofReal ((f a - x) / D)) 1 ∂μ :=
          lintegral_congr_ae (f_le_one.mono fun a ha => (min_eq_left ha).symm)
      _ ≤ ∫⁻ b, .ofReal ((g b - x) / D) ∂ν + .ofReal δ :=
          h _ _ (by fun_prop) (fun _ => min_le_right ..) fun a b r => (min_le_left ..).trans (by grw [le a b r])
      _ = .ofReal (∫ b, (g b - x) / D ∂ν + δ) := by
          rw [← ofReal_integral_eq_lintegral_ofReal int_g g_nonneg,
            ENNReal.ofReal_add (integral_nonneg_of_ae g_nonneg) h0]
  rw [ENNReal.ofReal_le_ofReal_iff (add_nonneg (integral_nonneg_of_ae g_nonneg) h0), rescaled hf, rescaled hg',
    div_add' _ _ _ hD.ne', div_le_div_iff_of_pos_right hD] at lifted
  linarith

/-- Functions with values in an interval of length `D` that differ by at most `e b` where `R` holds. -/
theorem abs_integral_sub_le (h : Lifts (lintegral μ) ν R δ) (h0 : 0 ≤ δ) {f : α → ℝ} {g e : β → ℝ} (hf : Measurable f)
    (hg : Measurable g) (he : Measurable e) (he' : Integrable e ν) (e0 : ∀ b, 0 ≤ e b) {x D : ℝ} (hD : 0 < D)
    (f1 : ∀ᵐ a ∂μ, f a ∈ Set.Icc x (x + D)) (g1 : ∀ᵐ b ∂ν, g b ∈ Set.Icc x (x + D))
    (le : ∀ a b, R a b → |f a - g b| ≤ e b) : |∫ a, f a ∂μ - ∫ b, g b ∂ν| ≤ ∫ b, e b ∂ν + D * δ := by
  have int_f : Integrable f μ := .of_mem_Icc _ _ hf.aemeasurable f1
  have int_g : Integrable g ν := .of_mem_Icc _ _ hg.aemeasurable g1
  have upper : ∫ a, f a ∂μ ≤ ∫ b, g b + e b ∂ν + D * δ := by
    refine h.integral_le h0 (g := fun b => g b + e b) int_f (hg.add he) (int_g.add he') hD (f1.mono fun _ => And.right)
      ?_ fun a b r => ?_
    · exact g1.mono fun b hb => hb.1.trans (le_add_of_nonneg_right (e0 b))
    · linarith [(abs_le.1 (le a b r)).2]
  have lower : ∫ a, -f a ∂μ ≤ ∫ b, -g b + e b ∂ν + D * δ := by
    refine h.integral_le h0 (f := fun a => -f a) (g := fun b => -g b + e b) int_f.neg (hg.neg.add he)
      (int_g.neg.add he') hD (x := -x - D) ?_ ?_ fun a b r => ?_
    · exact f1.mono fun a ha => by simpa using ha.1
    · exact g1.mono fun b hb => by linarith [hb.2, e0 b]
    · linarith [(abs_le.1 (le a b r)).1]
  rw [integral_add int_g he'] at upper
  rw [integral_add int_g.fun_neg he', integral_neg, integral_neg] at lower
  exact abs_le.2 ⟨by linarith, by linarith⟩

end

/-! ## Discrete distributions as measures -/

variable {μ : PMF α} [IsProbabilityMeasure ν] (h : Lifts μ.lex ν R δ) (h0 : 0 ≤ δ)
include h h0

theorem abs_ex_sub_le {f : α → ℝ} {g e : β → ℝ} (hg : Measurable g) (he : Measurable e) (he' : Integrable e ν)
    (e0 : ∀ b, 0 ≤ e b) (f1 : ∀ a, f a ∈ Set.Icc 0 1) (g1 : ∀ b, g b ∈ Set.Icc 0 1)
    (le : ∀ a b, R a b → |f a - g b| ≤ e b) : |μ.expectation f - ∫ b, g b ∂ν| ≤ ∫ b, e b ∂ν + δ := by
  let : MeasurableSpace α := ⊤
  rw [← μ.integral_eq_ex, ← one_mul δ]
  exact (μ.lex_eq_lintegral ▸ h).abs_integral_sub_le h0 measurable_from_top hg he he' e0 (x := 0) one_pos
    (.of_forall (by simpa using f1)) (.of_forall (by simpa using g1)) le

end QL.Lifts
