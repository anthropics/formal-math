/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/-
Zeta23/XiPrime/Coeff/LT.lean — elementary facts about the parameter L_T := ½ l(T) + iπ/4  (Defs.LT),
collected in a single home for use by Coeff.lean and Coeff/Reexpansion.lean.  Canonical names are unprimed.
-/
import Zeta23.XiPrime.Defs

noncomputable section

namespace Zeta23
namespace XiPrime

lemma re_LT (T : ℝ) : (LT T).re = l T / 2 := by simp [LT]

lemma im_LT (T : ℝ) : (LT T).im = Real.pi / 4 := by simp [LT]

lemma abs_im_LT_le (T : ℝ) : |(LT T).im| ≤ 1 := by
  rw [im_LT, abs_of_nonneg (by positivity)]
  linarith [Real.pi_le_four]

lemma norm_base_ge {Lb : ℝ → ℂ} (hre : ∀ T, (Lb T).re = l T / 2) (T : ℝ) : l T / 2 ≤ ‖Lb T‖ := by
  rw [← hre T]; exact (le_abs_self _).trans (Complex.abs_re_le_norm _)

lemma norm_LT_ge (T : ℝ) : l T / 2 ≤ ‖LT T‖ := norm_base_ge re_LT T

end XiPrime
end Zeta23
