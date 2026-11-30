/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.Probability.Distributions.Uniform

/-! Probabilities and means as real numbers, the statistical distance, biased bits, the uniform law on a set. -/

@[expose] public section

namespace PMF

open scoped ENNReal

variable {α : Type*}

/-- The weights of a distribution as real numbers. -/
noncomputable def real (μ : PMF α) (a : α) : ℝ := (μ a).toReal

/-- The expectation of a real function (`0` if the series does not converge). -/
noncomputable def expectation (μ : PMF α) (f : α → ℝ) : ℝ := ∑' a, μ.real a * f a

/-- The statistical distance. -/
noncomputable def totalVariation (μ ν : PMF α) : ℝ := 1 / 2 * ∑' a, |μ.real a - ν.real a|

/-- A bit that is `1` with probability `x`, for `0 ≤ x ≤ 1`. -/
noncomputable def bernoulliReal (x : ℝ) : PMF Bool :=
  .ofFintype (fun b => bif b then min (.ofReal x) 1 else 1 - min (.ofReal x) 1) (by simp)

open Classical in
/-- The uniform law on the members of `S` (a set, a `Finset`, a subgroup), if their number is finite and positive;
else a point mass. -/
noncomputable def uniformOnSet {σ : Type*} [Membership α σ] [Nonempty α] (S : σ) : PMF α :=
  if h : {a | a ∈ S}.Finite ∧ ∃ a, a ∈ S then uniformOfFinset h.1.toFinset (h.1.toFinset_nonempty.2 h.2)
  else pure (Classical.arbitrary α)

end PMF
