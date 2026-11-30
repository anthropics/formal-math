/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDetails.P02.QuantumStep
public import QLStatement.Base.Math.Measure
import QL.P02.Q.Step
import QL.Lattice.Euclid.Flag.Basic
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.NumberTheory.Zsqrtd.GaussianInt

/-! # The quantum step (paper 2, Theorem 19.6; paper 3, Theorem 2.6) -/

public section

namespace QL.P02

theorem quantumStep : QuantumStep := fun _ _ _ _ _ _ _ hb hk hn hn' hl hs =>
  ⟨fun _ _ _ D hS => ⟨D.rhoSet_dual_le hb hs hS, fun _ _ hr =>
      have ⟨independent, near, _⟩ := D.runs_law hb hk hn hn' hl hs hS (hr · |>.1) (hr · |>.2)
      ⟨independent, near⟩⟩,
    fun _ => rhoSet_dual_le_inv_succProb hb hs, fun κ _ inv hS => rhoSet_dual_le_inv_kernel hb.isLat hs κ inv hS rfl⟩

end QL.P02
