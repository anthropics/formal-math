/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.Data.List.Sort

/-! Paper 2: the greedy algorithm (before Lemma 3.9). -/

@[expose] public section

namespace QL.P02

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

open Classical in
/-- The greedy algorithm on a list of objects that stand for the vectors `f u`: it orders the list by nondecreasing norm
(vectors of equal norm keep their order) and, in this order, selects each vector that is not in the span of those
selected before. -/
noncomputable def greedyOn {α : Type} (f : α → F) (S : List α) : List α :=
  (S.insertionSort fun u v => ‖f u‖ ≤ ‖f v‖).foldl
    (fun T u => if f u ∈ Submodule.span ℝ (f '' {x | x ∈ T}) then T else T ++ [u]) []

end QL.P02
