/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/-
Part of the Zeta23 formalization of
  "More than two thirds of the zeros of the Riemann zeta function lie on the critical line".
Imported by PrimeSideA.lean.
-/
import Zeta23.PrimeSideA.Basic
import Zeta23.PrimeSideA.CrossMuPCore

/-!
# [prop:cross] (i): `𝓜[μ, P_X] ≪ l √X` (the paper §5.4), instantiated from `abs_Mform_u_PcDir_eventually`.
-/

noncomputable section

open MeasureTheory Real Set Finset
open scoped BigOperators ArithmeticFunction

namespace Zeta23
namespace PrimeSide

section CrossMuP
variable (cϱ lam : ℝ)

/-- **[prop:cross] (i)** (§5.4): `𝓜[μ, P_X] ≪ l √X`. -/
theorem prop_cross_muP (hΓ : Zeta23.GammaFacts) (hcheb : Zeta23.ChebyshevMertens)
    (hlam : 0 < lam ∧ lam ≤ 1) :
    ∃ C : ℝ, EventuallyAtCore cϱ lam (fun p F =>
      |Mform F.Phi p.T Zeta23.mu (Zeta23.PX p.X)| ≤ C * (p.l * Real.sqrt p.X)) := by
  obtain ⟨T₁, hT₁⟩ := mu_abs_le_l hΓ
  obtain ⟨Cd, hCd⟩ := hΓ.deriv_bound
  let c : ℕ → ℂ := fun n => -((Λ n : ℝ) : ℂ)
  have hPX : ∀ X, Zeta23.PX X = PcDir X c := fun X => by
    funext τ; simp [PX_eq, PcDir, c, primeRange, acoef, ycoef, div_eq_mul_inv, Finset.mul_sum]
    exact Finset.sum_congr rfl fun n _ => by ring
  simpa only [hPX] using abs_Mform_u_PcDir_eventually (cϱ := cϱ) hcheb hlam
    (hΓ.smooth.of_le (by exact_mod_cast le_top)) (Cμ := 1) (T₁ := T₁) (Cd := Cd) zero_le_one
    (fun p hp τ hτ => by simpa using hT₁ p hp τ hτ) hCd (c := c)
    (fun n => by simp [c, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg])

end CrossMuP

end PrimeSide
end Zeta23
