/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Gauss.Subgauss.Basic
public import QL.Analysis.Matrix.OpNorm
public import QL.Prob.Pmf.Pi
import QL.Prob.Pmf.Indep
import QL.Gauss.Subgauss.Moments
import QL.Gauss.Subgauss.Tail

/-! # Subgaussian random vectors on discrete probability spaces -/

public section

namespace QL

open Module Real MeasureTheory
open scoped InnerProductSpace Matrix.Norms.L2Operator

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {α β : Type}
  {s t : ℝ}

namespace PSubgaussUpTo

variable {μ : PMF α} {X : α → F} {B : ℝ} (h : PSubgaussUpTo B μ X s) (hs : 0 < s)
include h hs

theorem psi_two (hB : B ≤ 2) (a : F) {r : ℝ} (hr : 5 / 4 * s * ‖a‖ < r) :
    ∑' x, μ x * .ofReal (exp (⟪a, X x⟫_ℝ ^ 2 / r ^ 2)) ≤ 2 := by
  let : MeasurableSpace α := ⊤
  borelize F
  rw [← PMF.lintegral_toMeasure]
  exact SubgaussUpTo.psi_two h measurable_from_top.aemeasurable hs hB a hr

omit [FiniteDimensional ℝ F]

theorem abs_inner_tail (ht : 0 ≤ t) {a : F} (ha : a ≠ 0) :
    μ.prob {x | t * s * ‖a‖ ≤ |⟪a, X x⟫_ℝ|} ≤ 2 * B * exp (-π * t ^ 2) := by
  let : MeasurableSpace α := ⊤
  borelize F
  rw [← PMF.real_toMeasure _ MeasurableSpace.measurableSet_top]
  exact SubgaussUpTo.abs_inner_tail h measurable_from_top.aemeasurable hs ht ha

end PSubgaussUpTo

/-- A real random variable. -/
theorem PSubgaussUpTo.abs_tail {B : ℝ} {μ : PMF α} {X : α → ℝ} (h : PSubgaussUpTo B μ X s) (hs : 0 < s) (ht : 0 ≤ t) :
    μ.prob {x | t * s ≤ |X x|} ≤ 2 * B * exp (-π * t ^ 2) := by
  simpa using h.abs_inner_tail hs ht one_ne_zero

namespace PSubgauss

variable {μ : PMF α} {X : α → F} {Y : β → F}

section
omit [FiniteDimensional ℝ F]

theorem map_iff {g : α → β} : PSubgauss (μ.map g) Y s ↔ PSubgauss μ (fun a => Y (g a)) s := by
  simp only [psubgauss_iff, PMF.tsum_map_mul]

end

variable (h : PSubgauss μ X s)
include h

theorem ex_norm_pow_le (hs : 0 < s) {W : Submodule ℝ F} (hW : ∀ a ∈ μ.support, X a ∈ W) :
    (μ.expectation fun a => ‖X a‖ ^ 2) ≤ finrank ℝ W * s ^ 2 / (2 * π) ∧
      (μ.expectation fun a => ‖X a‖ ^ 4) ≤ 0.235 * finrank ℝ W ^ 2 * s ^ 4 := by
  let : MeasurableSpace α := ⊤
  borelize F
  have ⟨second, fourth⟩ := Subgauss.integral_norm_pow_le h measurable_from_top.aemeasurable hs (μ.ae_of_support hW)
  simpa only [PMF.integral_eq_ex] using And.intro second.2 fourth.2

omit [FiniteDimensional ℝ F]

theorem ex_inner_sq_le (y : F) : (Summable fun a => μ.real a * ⟪X a, y⟫_ℝ ^ 2) ∧
    (μ.expectation fun a => ⟪X a, y⟫_ℝ ^ 2) ≤ s ^ 2 * ‖y‖ ^ 2 / (2 * π) := by
  let : MeasurableSpace α := ⊤
  borelize F
  simpa only [PMF.integrable_iff_summable, PMF.integral_eq_ex] using
    And.intro (Subgauss.integrable_inner_pow h measurable_from_top.aemeasurable y).1
      (Subgauss.integral_inner_sq_le h measurable_from_top.aemeasurable y)

theorem ex_inner_pow_four_le (hs : 0 < s) (y : F) : (Summable fun a => μ.real a * ⟪X a, y⟫_ℝ ^ 4) ∧
    (μ.expectation fun a => ⟪X a, y⟫_ℝ ^ 4) ≤ 0.235 * s ^ 4 * ‖y‖ ^ 4 := by
  let : MeasurableSpace α := ⊤
  borelize F
  simpa only [PMF.integrable_iff_summable, PMF.integral_eq_ex] using
    And.intro (Subgauss.integrable_inner_pow h measurable_from_top.aemeasurable y).2
      (Subgauss.integral_inner_pow_four_le h measurable_from_top.aemeasurable hs y)

end PSubgauss

end QL
