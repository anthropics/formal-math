/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.LinearAlgebra.Matrix.Gershgorin
public import QL.Tactic.Small

/-! # Eigenvalues and the sums of the rows -/

public section

/-- The eigenvalues are bounded by the absolute row sums. -/
theorem Matrix.norm_le_of_hasEigenvalue {K ι : Type*} [NormedField K] [Fintype ι] [DecidableEq ι] {A : Matrix ι ι K}
    {μ : K} {c : ℝ} (h : Module.End.HasEigenvalue (toLin' A) μ) (rows : ∀ k, ∑ j, ‖A k j‖ ≤ c) : ‖μ‖ ≤ c :=
  have ⟨k, ball⟩ := eigenvalue_mem_ball h
  (norm_le_of_mem_closedBall ball).trans ((Finset.add_sum_erase _ _ (Finset.mem_univ k)).trans_le (rows k))
