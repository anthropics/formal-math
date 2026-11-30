/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Prob.Pmf.Basic

/-! # The number of leading ones -/

public section

namespace PMF

/-- The number of bits equal to `1` before the first `0` in an unbounded sequence of uniform bits. -/
@[expose] noncomputable def leadingOnes : PMF ℕ := ⟨fun t => 2⁻¹ ^ (t + 1), by
  rw [ENNReal.summable.hasSum_iff, ENNReal.tsum_geometric_add_one, ENNReal.one_sub_inv_two, inv_inv,
    ENNReal.inv_mul_cancel (by simp) (by simp)]⟩

theorem real_leadingOnes (t : ℕ) : leadingOnes.real t = 2⁻¹ ^ (t + 1) := by simp [real, leadingOnes, DFunLike.coe]

end PMF
