/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.Num.Real.Root
public import QL.Ket.State.Basic
public import PaperDetails.Common.Probability
import QL.Prob.Pmf.Basic

/-! # The state whose amplitudes are the square roots of a distribution

In names of lemmas `root` stands for `squareRootState`. -/

public section

namespace QL.Ket

open Crypto.Quantum

variable {Z : Type}

theorem norm_root_sq (μ : PMF Z) (z : Z) : ‖squareRootState μ z‖ ^ 2 = μ.real z := by
  simp [squareRootState, μ.real_nonneg]

theorem hasSum_norm_root_sq (μ : PMF Z) : HasSum (fun z => ‖squareRootState μ z‖ ^ 2) 1 := by
  simpa only [norm_root_sq] using μ.hasSum_real

theorem nsq_root [Fintype Z] (μ : PMF Z) : nsq (squareRootState μ) = 1 := by
  simpa [nsq, tsum_fintype] using (hasSum_norm_root_sq μ).tsum_eq

/-- From the distance of the weights to the distance of the states. -/
theorem sqrt_tsum_root_sub_le (μ ν : PMF Z) :
    √(∑' z, ‖squareRootState μ z - squareRootState ν z‖ ^ 2) ≤ √(2 * μ.totalVariation ν) := by
  have hs := (μ.summable_real.sub ν.summable_real).abs
  have le (z) : ‖squareRootState μ z - squareRootState ν z‖ ^ 2 ≤ |μ.real z - ν.real z| := by
    rw [squareRootState, squareRootState, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    exact Real.sq_sqrt_sub_sqrt_le ..
  refine Real.sqrt_le_sqrt (((hs.of_nonneg_of_le (fun _ => sq_nonneg _) le).tsum_le_tsum le hs).trans_eq ?_)
  rw [PMF.totalVariation]; ring

end QL.Ket
