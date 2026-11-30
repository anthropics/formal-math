/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Prob.Pmf.Indep

/-! # Biased bits -/

public section

namespace PMF

theorem pr_bernoulliReal {x : ℝ} (h : x ∈ Set.Icc 0 1) : (bernoulliReal x).prob {true} = x := by
  simp [bernoulliReal, real, min_eq_left (ENNReal.ofReal_le_one.2 h.2), h.1]

theorem real_bernoulliReal {x : ℝ} (h : x ∈ Set.Icc 0 1) :
    (bernoulliReal x).real true = x ∧ (bernoulliReal x).real false = 1 - x := by
  rw [real_false, ← pr_singleton, pr_bernoulliReal h]
  exact ⟨rfl, rfl⟩

theorem bernoulliReal_pr (μ : PMF Bool) : bernoulliReal (μ.prob {true}) = μ :=
  ext_bool (pr_bernoulliReal (μ.pr_mem_Icc _))

theorem tv_bernoulliReal {x y : ℝ} (hx : x ∈ Set.Icc 0 1) (hy : y ∈ Set.Icc 0 1) :
    (bernoulliReal x).totalVariation (bernoulliReal y) = |x - y| := by
  rw [tv_bool, ← pr_singleton, ← pr_singleton, pr_bernoulliReal hx, pr_bernoulliReal hy]

end PMF
