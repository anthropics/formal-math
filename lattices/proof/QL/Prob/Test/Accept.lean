/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDetails.P03.Acceptance
public import Mathlib.Probability.Distributions.Gaussian.Real
import QL.Prob.Measure.Kernel
import QL.Prob.Distance.Measure
import QL.Prob.Measure.Bounded
import QL.Prob.Measure.Mixture
public import Mathlib.Analysis.InnerProductSpace.Positive
public import PaperDetails.Common.Laws
public import PaperDetails.Common.Mixtures

/-! # Acceptance functions: measurable functions with values in `[0, 1]`, and their means -/

public section

namespace QL

open MeasureTheory

variable {α V W : Type} [MeasurableSpace V] [MeasurableSpace W] {f : V → ℝ}

namespace IsAcceptanceFunction

theorem of_mem (hf : Measurable f) (h : ∀ x, f x ∈ Set.Icc 0 1) : IsAcceptanceFunction f :=
  ⟨hf, fun x => (h x).1, fun x => (h x).2⟩

theorem zero : IsAcceptanceFunction fun _ : V => 0 := of_mem measurable_const fun _ => by simp

theorem indicator {S : Set V} (hS : MeasurableSet S) : IsAcceptanceFunction (S.indicator 1) :=
  of_mem (measurable_one.indicator hS) S.indicator_one_mem_Icc

theorem of_countable [Countable V] [MeasurableSingletonClass V] (h : ∀ x, f x ∈ Set.Icc 0 1) : IsAcceptanceFunction f :=
  of_mem (measurable_of_countable _) h

section
variable (hf : IsAcceptanceFunction f)
include hf

theorem mem (x : V) : f x ∈ Set.Icc 0 1 := ⟨hf.nonneg x, hf.le_one x⟩

theorem abs_le (x : V) : |f x| ≤ 1 := (abs_of_nonneg (hf.nonneg x)).trans_le (hf.le_one x)

theorem abs_sub_half_le (x : V) : |f x - 1 / 2| ≤ 1 / 2 :=
  _root_.abs_le.2 ⟨by linarith [hf.nonneg x], by linarith [hf.le_one x]⟩

theorem comp {g : W → V} (hg : Measurable g) : IsAcceptanceFunction fun x => f (g x) :=
  ⟨hf.measurable.comp hg, fun _ => hf.nonneg _, fun _ => hf.le_one _⟩

/-- The answer is negated. -/
theorem one_sub : IsAcceptanceFunction fun x => 1 - f x :=
  ⟨hf.measurable.const_sub 1, fun x => sub_nonneg.2 (hf.le_one x), fun x => sub_le_self _ (hf.nonneg x)⟩

/-- An algorithm that aborts rejects. -/
theorem ite (p : Prop) [Decidable p] : IsAcceptanceFunction fun x => if p then f x else 0 := by
  split
  exacts [hf, zero]

theorem integrable {μ : Measure V} [IsFiniteMeasure μ] : Integrable f μ :=
  .of_mem_Icc 0 1 hf.measurable.aemeasurable (.of_forall hf.mem)

theorem integral_mem (μ : Measure V) [IsProbabilityMeasure μ] : ∫ x, f x ∂μ ∈ Set.Icc (0 : ℝ) 1 :=
  μ.integral_mem_Icc hf.mem

theorem integral_one_sub (μ : Measure V) [IsProbabilityMeasure μ] : ∫ x, 1 - f x ∂μ = 1 - ∫ x, f x ∂μ :=
  (integral_sub (integrable_const 1) hf.integrable).trans (by simp)

theorem abs_integral_sub_le_tv (μ ν : Measure V) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    |∫ x, f x ∂μ - ∫ x, f x ∂ν| ≤ μ.totalVariation ν :=
  Measure.abs_integral_sub_le_tv μ ν hf.measurable hf.nonneg hf.le_one

theorem integral_mix (c : PMF α) (μ : α → Measure V) [∀ a, IsProbabilityMeasure (μ a)] :
    ∫ x, f x ∂c.mix μ = c.expectation fun a => ∫ x, f x ∂μ a :=
  c.integral_mix μ hf.integrable

variable {K : W → Measure V} [∀ y, IsProbabilityMeasure (K y)]

/-- The mean under a law that depends on a point. -/
theorem integral_left (hK : Measurable K) : IsAcceptanceFunction fun y => ∫ x, f x ∂K y :=
  of_mem (Measure.measurable_integral_left hK hf.measurable) fun _ => hf.integral_mem _

theorem integral_bind (μ : Measure W) [IsProbabilityMeasure μ] (hK : Measurable K) :
    ∫ x, f x ∂μ.bind K = ∫ y, ∫ x, f x ∂K y ∂μ :=
  haveI := Measure.isProbabilityMeasure_bind_of_measurable (μ := μ) hK
  (Measure.integral_bind_eq hK hf.integrable).2

end

/-- The mean over the second coordinate. -/
theorem integral_right {f : V × W → ℝ} (hf : IsAcceptanceFunction f) (μ : Measure W) [IsProbabilityMeasure μ] :
    IsAcceptanceFunction fun x => ∫ y, f (x, y) ∂μ :=
  of_mem hf.measurable.stronglyMeasurable.integral_prod_right'.measurable fun _ =>
    (hf.comp measurable_prodMk_left).integral_mem μ

variable {f : α → V → ℝ}

/-- The function is chosen at random. -/
theorem ex [Finite α] (h : ∀ a, IsAcceptanceFunction (f a)) (c : PMF α) :
    IsAcceptanceFunction fun x => c.expectation (f · x) := by
  cases nonempty_fintype α
  refine of_mem ?_ fun x => c.ex_mem_Icc fun a => (h a).mem x
  simp only [PMF.ex_fintype]
  exact Finset.measurable_sum _ fun a _ => (h a).measurable.const_mul _

theorem integral_ex [Countable α] (h : ∀ a, IsAcceptanceFunction (f a)) (c : PMF α) {μ : Measure V}
    [IsProbabilityMeasure μ] :
    ∫ x, c.expectation (f · x) ∂μ = c.expectation fun a => ∫ x, f a x ∂μ := by
  let _ : MeasurableSpace α := ⊤
  have joint : IsAcceptanceFunction f.uncurry :=
    of_mem (measurable_from_prod_countable_right fun a => (h a).measurable) fun p => (h p.1).mem p.2
  simp only [← PMF.integral_eq_ex]
  exact (integral_integral_swap joint.integrable).symm

end IsAcceptanceFunction

end QL
