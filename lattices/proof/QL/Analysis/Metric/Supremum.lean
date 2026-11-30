/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import QL.Tactic.Small
import Mathlib.Analysis.Normed.Module.RCLike.Real

/-! # Suprema of families of functions -/

public section

namespace QL

open Set
open scoped RealInnerProductSpace

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [Nontrivial F]

instance : Nonempty (Metric.sphere (0 : F) 1) := (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype

/-- The support function of the unit sphere is the norm. -/
theorem iSup_add_inner (c : ℝ) (w : F) :
    ⨆ v : Metric.sphere (0 : F) 1, (c + ⟪v.1, w⟫) = c + ‖w‖ := by
  have upper (v : Metric.sphere (0 : F) 1) : c + ⟪v.1, w⟫ ≤ c + ‖w‖ := by simpa using real_inner_le_norm v.1 w
  refine (ciSup_le upper).antisymm ?_
  rcases eq_or_ne w 0 with rfl | hw
  · simp
  · exact le_ciSup_of_le ⟨_, Set.forall_mem_range.2 upper⟩ ⟨‖w‖⁻¹ • w, by simp [norm_smul, hw]⟩
      (by simp [real_inner_smul_left, sq, hw])

end QL
