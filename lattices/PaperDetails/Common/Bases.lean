/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
public import Mathlib.Probability.Distributions.Uniform
public import PaperDetails.Common.Reduce
public import PaperDetails.Common.Linear

/-! Operations on rational vectors and on bases that are the columns of a matrix, as the texts of algorithms read
them. -/

@[expose] public section

namespace QL.Common

open Matrix

variable {d n : ℕ}

/-- The Gram matrix of the columns for the standard inner product. -/
def colGram (B : RatMatrix d n) : RatMatrix n n := Bᵀ * B

/-- The coordinates in the basis `B` of the orthogonal projection of `t` to the span of `B`. -/
noncomputable def coords (B : RatMatrix d n) (t : RatVector d) : RatVector n := (colGram B)⁻¹ *ᵥ (Bᵀ *ᵥ t)

/-- The dual basis. -/
noncomputable def dualOf (B : RatMatrix d n) : RatMatrix d n := B * (colGram B)⁻¹

/-- The first member of the list that is closest to `t` in the Euclidean norm. -/
def closest (t : RatVector d) (l : List (RatVector d)) : Option (RatVector d) :=
  l.argmin fun v => (v - t) ⬝ᵥ (v - t)

/-- The first shortest member of the list in the Euclidean norm. -/
def shortest (l : List (RatVector d)) : Option (RatVector d) := l.argmin fun v => v ⬝ᵥ v

end QL.Common
