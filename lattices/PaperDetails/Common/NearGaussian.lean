/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDefs.Common.Lattices
public import PaperDefs.Common.Probability

/-! Laws near a discrete Gaussian on a coset. -/

@[expose] public section

namespace QL.Common

/-- The probability of `A` under the discrete Gaussian `D_(Z,s)` on a coset `Z` of a lattice. -/
noncomputable def gaussianProbability {F : Type} [NormedAddCommGroup F] (s : ℝ) (Z A : Set F) : ℝ :=
  gaussianMass s (Z ∩ A) / gaussianMass s Z

/-- The law `μ` of an output (`none`: no output) is within `ε` of `D_(L+c,s)` in statistical distance. -/
def NearGaussian {d n : ℕ} (B : RatMatrix d n) (c : RatVector d) (s ε : ℝ) (μ : PMF (Option (RatVector d))) : Prop :=
  ∀ A : Set (EuclideanSpace ℝ (Fin d)),
    |μ.prob {o | ∃ v ∈ o, toSpace v ∈ A} - gaussianProbability s {y | y - toSpace c ∈ latticeOf B} A| ≤ ε

end QL.Common
