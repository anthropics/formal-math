/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/-
A Dirichlet series with general complex coefficients against the Weil test
weight on a vertical line: delegates to `Zeta23.WeilEF.dirichlet_line`.
-/
import Zeta23.WeilEF.Main

noncomputable section

namespace Zeta23
namespace XiPrime

open Complex MeasureTheory
open Zeta23.WeilEF (Hfn)

/-- Continuity of `t ↦ LSeries a (c + it)` along the vertical line `Re s = c`. -/
theorem continuous_LSeries_line (a : ℕ → ℂ) (c : ℝ)
    (ha : Summable (fun N : ℕ => ‖a N‖ * (N : ℝ) ^ (-c))) :
    Continuous (fun t : ℝ => LSeries a ((c : ℂ) + t * I)) :=
  Zeta23.WeilEF.continuous_LSeries_line a c ha

/-- **(EF3)**: `(1/2π) ∫_ℝ H(c+it) · Σ_N a_N N^{-(c+it)} dt = Σ_N a_N N^{-1/2} k(log N)`. -/
theorem dirichlet_line {k : ℝ → ℂ} (hk : ContDiff ℝ 2 k) (hkc : HasCompactSupport k) (c : ℝ)
    (a : ℕ → ℂ) (ha : Summable (fun N : ℕ => ‖a N‖ * (N : ℝ) ^ (-c))) :
    Integrable (fun t : ℝ => Hfn k ((c : ℂ) + t * I) * LSeries a ((c : ℂ) + t * I)) ∧
    (1 / (2 * Real.pi) : ℂ) * (∫ t : ℝ, Hfn k ((c : ℂ) + t * I) * LSeries a ((c : ℂ) + t * I))
      = ∑' N : ℕ, a N / ((Real.sqrt N : ℝ) : ℂ) * k (Real.log N) :=
  Zeta23.WeilEF.dirichlet_line hk hkc c a ha

/-- The mirrored weight: `(1/2π) ∫ H(1−c−it) · L(a, c+it) dt = Σ_N a_N N^{-1/2} k(−log N)`. -/
theorem dirichlet_line_mirror {k : ℝ → ℂ} (hk : ContDiff ℝ 2 k) (hkc : HasCompactSupport k)
    (c : ℝ) (a : ℕ → ℂ) (ha : Summable (fun N : ℕ => ‖a N‖ * (N : ℝ) ^ (-c))) :
    Integrable (fun t : ℝ => Hfn k (1 - c - t * I) * LSeries a ((c : ℂ) + t * I)) ∧
    (1 / (2 * Real.pi) : ℂ) * (∫ t : ℝ, Hfn k (1 - c - t * I) * LSeries a ((c : ℂ) + t * I))
      = ∑' N : ℕ, a N / ((Real.sqrt N : ℝ) : ℂ) * k (-Real.log N) := by
  have heq : (fun t : ℝ => Hfn k (1 - c - t * I) * LSeries a ((c : ℂ) + t * I))
      = fun t : ℝ => Hfn (fun u => k (-u)) ((c : ℂ) + t * I) * LSeries a ((c : ℂ) + t * I) := by
    funext t; rw [Zeta23.WeilEF.Hfn_mirror k c t]
  rw [heq]
  exact dirichlet_line (hk.comp contDiff_neg) (hkc.comp_homeomorph (Homeomorph.neg ℝ)) c a ha

end XiPrime
end Zeta23
