/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Prob.Pmf.Weighted

/-! # Distributions on the natural numbers that are given by their tails -/

public section

namespace QL

open Set Filter Topology

variable {G : ℕ → ℝ}

/-- The numbers `G m` decrease from a positive number to zero. -/
structure Decays (G : ℕ → ℝ) : Prop where
  anti : Antitone G
  pos : 0 < G 0
  lim : Tendsto G atTop (𝓝 0)

/-- The number `i` has the probability `(G i - G (i + 1)) / G 0`. -/
@[expose] noncomputable def ofTails (G : ℕ → ℝ) : PMF ℕ := .weighted (fun i => .ofReal (G i - G (i + 1))) 0

namespace Decays

variable (h : Decays G)
include h

theorem step_nonneg (i : ℕ) : 0 ≤ G i - G (i + 1) := sub_nonneg.2 (h.anti i.le_succ)

theorem hasSum : HasSum (fun i => G i - G (i + 1)) (G 0) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg h.step_nonneg]
  simpa only [Finset.sum_range_sub', sub_zero] using h.lim.const_sub (G 0)

theorem real_ofTails (i : ℕ) : (ofTails G).real i = (G i - G (i + 1)) / G 0 := by
  have sum := h.hasSum
  rw [ofTails, PMF.real_weighted_ofReal h.step_nonneg sum.summable (sum.tsum_eq ▸ h.pos), sum.tsum_eq]

theorem pr_Iio (m : ℕ) : (ofTails G).prob (Iio m) = 1 - G m / G 0 := by
  induction m with
  | zero => simp [h.pos.ne']
  | succ m ih => linarith [(ofTails G).real_eq_pr_Iio_sub m, h.real_ofTails m, sub_div (G m) (G (m + 1)) (G 0)]

end Decays

end QL
