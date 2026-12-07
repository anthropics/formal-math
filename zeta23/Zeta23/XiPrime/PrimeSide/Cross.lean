/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/-
Zeta23/XiPrime/PrimeSide/Cross.lean — generalised-coefficient prime side:
[prop:cross](i) for the density P_c with arbitrary complex coefficients (`c 1 = 0`),
instantiated from `PrimeSide.abs_Mform_u_PcDir_of_localHyps`.
-/
import Zeta23.XiPrime.PrimeSide.Density

noncomputable section

open Real Filter MeasureTheory Set Finset
open scoped BigOperators

namespace Zeta23
namespace XiPrime

open PrimeSide

/-- **[prop:cross](i) for P_c** with arbitrary complex coefficients (`c 1 = 0`):
`|𝓜[μ, P_c]| ≤ C · l · L · S₁(c; X)` for `T ≥ T₀`, constants depending on H-Γ only. -/
theorem cross_muPc {cϱ lam : ℝ} (hΓ : Zeta23.GammaFacts) (_hlam : 0 < lam ∧ lam ≤ 1) :
    ∃ C T₀ : ℝ, ∀ (p : Setting) (F : LocalFun) (c : ℕ → ℂ), p.lam = lam → T₀ ≤ p.T →
      LocalHypsCore cϱ p F → c 1 = 0 →
      |Mform F.Phi p.T Zeta23.mu (Pc p.X c)| ≤ C * (p.l * p.L * S1 c p.X) := by
  obtain ⟨T₁, hT₁⟩ := mu_abs_le_l hΓ
  obtain ⟨Cd, hCd⟩ := hΓ.deriv_bound
  have hμ : ContDiff ℝ 1 Zeta23.mu := hΓ.smooth.of_le (by exact_mod_cast le_top)
  refine ⟨4 * (4 + |Cd|) / Real.log 2, max T₁ 1, fun p F c _hplam hT hF hc1 => ?_⟩
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hsum : ∑ n ∈ Finset.Ioc 0 ⌊p.X⌋₊, ‖c n‖ / (Real.sqrt n * Real.log n)
      ≤ S1 c p.X / Real.log 2 := by
    unfold S1; rw [Finset.sum_div]
    refine Finset.sum_le_sum fun n hn => ?_
    rcases Nat.lt_or_ge n 2 with h2 | h2
    · have hn1 : n = 1 := by have := (Finset.mem_Ioc.mp hn).1; omega
      subst hn1; simp [hc1]
    · rw [div_div]
      exact div_le_div_of_nonneg_left (norm_nonneg _)
        (mul_pos (Real.sqrt_pos.2 (by exact_mod_cast (by omega : 0 < n))) hlog2)
        (mul_le_mul_of_nonneg_left (Real.log_le_log (by norm_num) (by exact_mod_cast h2))
          (Real.sqrt_nonneg _))
  change |Mform F.Phi p.T Zeta23.mu (PcDir p.X c)| ≤ _
  refine (abs_Mform_u_PcDir_of_localHyps hF ((le_max_right _ _).trans hT) hμ zero_le_one
    (fun τ hτ => by simpa using hT₁ p ((le_max_left _ _).trans hT) τ hτ) hCd hc1).trans ?_
  have hl0 : 0 ≤ p.l := by linarith [hF.one_le_l]
  have hL0 : 0 ≤ p.L := hF.L_pos.le
  calc 4 * (4 * 1 + |Cd|) * p.l * p.L * _
      ≤ 4 * (4 * 1 + |Cd|) * p.l * p.L * (S1 c p.X / Real.log 2) := by gcongr
    _ = 4 * (4 + |Cd|) / Real.log 2 * (p.l * p.L * S1 c p.X) := by ring

end XiPrime
end Zeta23
