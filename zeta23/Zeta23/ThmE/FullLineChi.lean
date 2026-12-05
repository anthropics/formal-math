/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/-
Zeta23/ThmE/FullLineChi.lean — statements for the χ-EF endgame: good heights for L(s,χ)
and zero-sum summability.
All ζ-side templates are named in each docstring; the f-generic machinery
(vertical_line_shift, norm_Hfn_le, exists_far_point, FoldChi, LGrowth) is proved
elsewhere in the repository.
-/
import Zeta23.ThmE.ContourChi
import Zeta23.ThmE.LocalCountChi
import Zeta23.ThmE.GzGpChi
import Zeta23.WeilEF.GoodHeights
import Zeta23.WeilEF.ZeroSummabilityGen

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Complex MeasureTheory Real Set Topology Filter DirichletCharacter
open scoped BigOperators

namespace Zeta23
namespace ThmE

open Zeta23.WeilEF

variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}

/-- a zero of L(·,χ) (χ ≠ 1) in the closed ball of radius r < 2 about 2 + t i is a nontrivial zero. -/
lemma isNontrivialZeroL_of_mem_closedBall (hχ1 : χ ≠ 1) {t r : ℝ} (hr : r < 2) {ρ : ℂ}
    (hρ : ρ ∈ Metric.closedBall (2 + t * I) r) (hz : χ.LFunction ρ = 0) : IsNontrivialZeroL χ ρ := by
  rw [Metric.mem_closedBall, dist_eq_norm] at hρ
  have hre : |ρ.re - 2| ≤ r := by
    have := Complex.abs_re_le_norm (ρ - (2 + t * I))
    simp at this; linarith
  refine ⟨hz, by rw [abs_le] at hre; linarith, ?_⟩
  by_contra h
  exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ1) (not_lt.mp h) hz

/-- Good heights for L(s,χ) (delegates to `Zeta23.WeilEF.good_heights_of`). -/
theorem good_heights_chi (hq : 1 < q) (hprim : χ.IsPrimitive) :
    ∃ C : ℝ, 0 < C ∧ ∀ j : ℕ, 7 ≤ j →
    ∃ R : ℝ, (j : ℝ) ≤ R ∧ R ≤ (j : ℝ) + 1 ∧
    ∀ s : ℂ, (s.im = R ∨ s.im = -R) → 1/2 ≤ s.re → s.re ≤ 2 →
      χ.LFunction s ≠ 0 ∧
      ‖logDeriv χ.LFunction s‖ ≤ C * (Real.log ((q:ℝ) * ((j : ℝ) + 3))) ^ 2 := by
  have hχ1 : χ ≠ 1 := ne_one_of_primitive hq hprim
  have hs : LSeam χ := LSeam_of hq hprim
  obtain ⟨C, hC, hpf⟩ := L_logDeriv_partial_fraction hχ1
  obtain ⟨A₀, hA₀, hloc⟩ := localCountChi hq hprim
  exact good_heights_of (LZeros hs) χ.LFunction (q : ℝ) (by exact_mod_cast hq.le) hC hpf hA₀
    (fun t => by rw [LZeros_N]; exact hloc t)
    (fun hρ hz => by rw [LZeros_carrier]; exact isNontrivialZeroL_of_mem_closedBall hχ1 (by norm_num) hρ hz)

/-- Zero-sum summability for L(s,χ) (template: Zeta23.WeilEF.EF_zero_sum_summable via the
local count; with good_heights_chi). -/
theorem EF_zero_sum_summable_chi (hq : 1 < q) (hprim : χ.IsPrimitive)
    {k : ℝ → ℂ} (hk : ContDiff ℝ 2 k) (hkc : HasCompactSupport k) :
    Summable (fun ρ : (LZeros (LSeam_of hq hprim)).carrier =>
      (((LZeros (LSeam_of hq hprim)).mult ρ : ℂ)) * paperFT k (gammaOf ρ)) := by
  obtain ⟨A₀, hA₀, hloc⟩ := localCountChi hq hprim
  have hloc' : ∀ t : ℝ, ((LZeros (LSeam_of hq hprim)).N t (t + 1) : ℝ) ≤ A₀ * Real.log (|t| + 3) := by
    intro t; rw [LZeros_N]; exact hloc t
  exact Zeta23.WeilEF.EF_zero_sum_summable_gen (LZeros (LSeam_of hq hprim)) hA₀ hloc' hk hkc

end ThmE
end Zeta23
