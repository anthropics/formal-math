/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/-
Zeta23/ThmE/CrossMuPChi.lean — [prop:cross] (i) for L(s,χ): `𝓜[μ_χ, P_{X,χ}] ≪_q l √X`,
instantiated from `PrimeSide.abs_Mform_u_PcDir_eventually`.
-/
import Zeta23.PrimeSideA.CrossMuPCore
import Zeta23.ThmE.PrimeSideChi

noncomputable section

open MeasureTheory Real Set Finset Complex
open scoped BigOperators ArithmeticFunction

namespace Zeta23
namespace ThmE

open Zeta23.PrimeSide

/-- **[prop:cross](i) for L(s,χ)**: `|𝓜[μ_χ, P_{X,χ}]| ≪_q l √X`. -/
theorem prop_cross_muP_chi_proved {κ q : ℕ} {c : ℕ → ℂ} {cϱ lam : ℝ}
    (hΓq : GammaFactsChi κ q) (hcheb : ChebyshevMertens) (hc : CoeffOK q c) (hq : 1 ≤ q)
    (hlam : 0 < lam ∧ lam ≤ 1) :
    ∃ C : ℝ, EventuallyAtCore cϱ lam (fun p F =>
      |Mform F.Phi p.T (muq κ q) (PXc c p.X)| ≤ C * (Zeta23.l p.T * Real.sqrt p.X)) := by
  obtain ⟨Cμ, T₁, hCμ, hT₁⟩ := muq_abs_le κ q hΓq hq
  obtain ⟨Cd, hCd⟩ := hΓq.deriv_bound
  let c' : ℕ → ℂ := fun n => -((Λ n : ℝ) : ℂ) * c n
  have hPXc : ∀ X, PXc c X = PcDir X c' := fun X => by
    funext τ
    rw [PXc_eq_sum_cos_sin, PcDir, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (Finset.mem_Ioc.mp hn).1
    rw [Real.rpow_neg hn0.le, ← Real.sqrt_eq_rpow]
    have hre : (c' n).re = -(Λ n : ℝ) * (c n).re := by simp [c']
    have him : (c' n).im = -(Λ n : ℝ) * (c n).im := by simp [c']
    rw [hre, him]; field_simp; ring
  have hc' : ∀ n, ‖c' n‖ ≤ Λ n := fun n => by
    calc ‖c' n‖ = Λ n * ‖c n‖ := by simp [c', abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      _ ≤ Λ n * 1 := mul_le_mul_of_nonneg_left (hc.norm_le n) ArithmeticFunction.vonMangoldt_nonneg
      _ = Λ n := mul_one _
  simpa only [hPXc] using abs_Mform_u_PcDir_eventually (cϱ := cϱ) hcheb hlam
    (hΓq.smooth.of_le (by exact_mod_cast le_top)) hCμ.le hT₁ hCd hc'

end ThmE
end Zeta23
