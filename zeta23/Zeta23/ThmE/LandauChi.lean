/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/-
Zeta23/ThmE/LandauChi.lean — Landau partial fraction for L'/L(s,χ) (χ nontrivial):
transplant of Zeta23/WeilEF/Landau.lean's zeta_logDeriv_partial_fraction via the f-generic
Zeta23.WeilEF.logDeriv_partial_fraction_disk.  Simpler than the ζ-case: L(·,χ) is entire
(no pole exclusion) and the growth bound (LGrowth.LFunction_growth_right_uniform) is uniform
over the whole disk and fully explicit (8q(|Im|+3)); the center lower bound is
LGrowth.LFunction_lower_bound_two (1/3).
-/
import Zeta23.WeilEF.Landau
import Zeta23.ThmE.LGrowth

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Complex MeasureTheory Real Set
open scoped BigOperators

namespace Zeta23
namespace ThmE

variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}

/-- **Partial fraction for L'/L(s,χ) at height t** (|t| ≥ 6, χ ≠ 1): a finite set Z — the
L-zeros within distance (22/25)·(91/50) of 2+it — with Σ-multiplicity ≤ C·log(q(|t|+3)) and
L'/L(s) = Σ_{ρ ∈ Z} m_ρ/(s−ρ) + O(log(q(|t|+3))) on the ball of radius 3/2 around 2+it. -/
theorem L_logDeriv_partial_fraction (hχ1 : χ ≠ 1) : ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 6 ≤ |t| →
    ∃ Z : Finset ℂ,
      ((Z : Set ℂ) = {ρ ∈ Metric.closedBall (2 + t * I) (22/25 * (91/50)) | χ.LFunction ρ = 0}) ∧
      ((∑ ρ ∈ Z, (analyticOrderNatAt χ.LFunction ρ : ℝ))
        ≤ C * Real.log ((q : ℝ) * (|t| + 3))) ∧
      ∀ s ∈ Metric.closedBall (2 + t * I) (3/2), χ.LFunction s ≠ 0 →
        ‖logDeriv χ.LFunction s - ∑ ρ ∈ Z, (analyticOrderNatAt χ.LFunction ρ : ℂ) / (s - ρ)‖
          ≤ C * Real.log ((q : ℝ) * (|t| + 3)) := by
  let D : Zeta23.WeilEF.TwoLineLandauData :=
    { f := χ.LFunction
      scale := (q : ℝ)
      t₀ := 6
      c₀ := 1 / 3
      C₀ := 16
      A := 1
      hscale := by exact_mod_cast NeZero.pos q
      hc₀ := by norm_num
      hC₀ := by norm_num
      hA := zero_le_one
      hfa := fun _ _ s _ => (DirichletCharacter.differentiable_LFunction hχ1).analyticAt s
      hlow := fun _ _ => LFunction_lower_bound_two (by simp)
      hgrow := fun t _ w hw => by
        rw [Metric.mem_closedBall, Complex.dist_eq] at hw
        have hwre : (0.15 : ℝ) ≤ w.re := by
          have h := Complex.abs_re_le_norm (w - (2 + t * I))
          simp at h; linarith [(abs_le.mp (h.trans hw)).1]
        have hwim : |w.im| ≤ |t| + 2 := by
          have h := Complex.abs_im_le_norm (w - (2 + t * I))
          simp at h
          have h3 := abs_sub_abs_le_abs_sub w.im t
          linarith [h.trans hw]
        rw [Real.rpow_one]
        calc ‖χ.LFunction w‖ ≤ 8 * q * (|w.im| + 3) := LFunction_growth_right_uniform hχ1 hwre
          _ ≤ 16 * ((q : ℝ) * (|t| + 3)) := by
              have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
              nlinarith [abs_nonneg t] }
  obtain ⟨C, hC, hpf⟩ := D.logDeriv_partial_fraction_of
  exact ⟨C, hC, fun t ht => (hpf t ht).2⟩

end ThmE
end Zeta23
