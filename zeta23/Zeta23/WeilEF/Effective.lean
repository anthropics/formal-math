/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/-
Zeta23/WeilEF/Effective.lean — effective-EF extractions: explicit numeric constants for the
three remaining existential links in the EF pipeline.

E1. zeta_growth_quarter_explicit : ∀ s, 1/4 ≤ re ≤ 2 → 1 ≤ |im| → ‖ζ s‖ ≤ C₁ * |im| ^ 1
    with a named rational C₁ (the Euler–Maclaurin riemannZeta0
    pieces are all explicitly bounded inside).
E2. zeta_local_zero_count_explicit : N(t,t+1] ≤ A₀ * log(|t|+3) with named A₀
    (ZerosBound at radii (0.84, 0.95)-ish × the B from E1).
E3. mu_increment_explicit : |μ(t+r) − μ(t)| ≤ K(|r| + r²)/t with named K (from
    digamma_stirling's ≤ 3/im² remainder + the explicit main-term derivative).
-/
import Zeta23.RvM.LocalCount
import Zeta23.RvM.CountByIntegral
import Zeta23.WeilEF.Landau
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Zeta23.ThmE.GammaFactsChiProof

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Complex MeasureTheory Real Set

namespace Zeta23
namespace WeilEF

/-! ## E1: explicit growth constant on the quarter-strip -/

/-! ## E1b: the partial fraction with fully numeric constant
`zeta_logDeriv_partial_fraction_explicit` is the forall-form of
Zeta23.WeilEF.zeta_logDeriv_partial_fraction (Landau.lean) with constant 135000000: the same
proof body with the growth input specialized to A := 1, C0 := 13/2 (from
zeta_growth_quarter_explicit, `simpa [Real.rpow_one]`), so A' = max 1 0 = 1, C0 + 2 = 17/2,
and the final numeric fold
  (44795000*50/91)*(log 3 + log (17/2) + 1 + 1) <= 135000000
via log 3 <= 9/8 (3 <= e^(9/8): e*e^(1/8) >= 2.7182818*(1+1/8) = 3.058, add_one_le_exp),
log (17/2) <= log 9 = 2*log 3 <= 9/4; sum <= 43/8; 24612638*43/8 <= 132293000.
-/

/-! ## E3: explicit mu-increment constant -/

/-! ## E2(i): explicit local zero count away from the origin -/

/-! ## E2(iii) brick 1: the Gamma-norm bound -/

/-- ξ(s) := s(s−1)/2·Λ₀(s) + 1/2 — ENTIRE by construction (Λ₀ = completedRiemannZeta₀),
and equal to s(s−1)/2·Λ(s) away from {0, 1} (algebra with Λ = Λ₀ − 1/s − 1/(1−s)). -/
noncomputable def xi (s : ℂ) : ℂ := s * (s - 1) / 2 * completedRiemannZeta₀ s + 1/2

theorem xi_differentiable : Differentiable ℂ xi := by
  unfold xi
  exact (((differentiable_id.mul (differentiable_id.sub_const 1)).div_const 2).mul
    differentiable_completedZeta₀).add_const _

theorem xi_eq (s : ℂ) (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    xi s = s * (s - 1) / 2 * completedRiemannZeta s := by
  unfold xi
  rw [completedRiemannZeta_eq]
  have h1s : (1:ℂ) - s ≠ 0 := sub_ne_zero.mpr (Ne.symm hs1)
  field_simp
  ring

/-- The ξ functional equation ξ(1−s) = ξ(s). -/
theorem xi_one_sub (s : ℂ) : xi (1 - s) = xi s := by
  unfold xi
  rw [completedRiemannZeta₀_one_sub]
  ring

theorem xi_two : xi 2 = (Real.pi : ℂ) / 6 := by
  rw [xi_eq 2 (by norm_num) (by norm_num)]
  have hΓ : Complex.Gammaℝ 2 ≠ 0 := by
    rw [Complex.Gammaℝ_def]
    refine mul_ne_zero ?_ ?_
    · exact Complex.cpow_ne_zero_iff.mpr (Or.inl (by
        exact_mod_cast Real.pi_ne_zero))
    · rw [show (2:ℂ)/2 = 1 by norm_num, Complex.Gamma_one]
      norm_num
  have hz : riemannZeta 2 = completedRiemannZeta 2 / Complex.Gammaℝ 2 :=
    riemannZeta_def_of_ne_zero (by norm_num)
  have hΛ2 : completedRiemannZeta 2 = Complex.Gammaℝ 2 * riemannZeta 2 := by
    rw [hz]
    field_simp
  rw [hΛ2]
  have hΓval : Complex.Gammaℝ 2 = 1 / (Real.pi : ℂ) := by
    rw [Complex.Gammaℝ_def, show (2:ℂ)/2 = 1 by norm_num, Complex.Gamma_one, mul_one,
      show (-(2:ℂ))/2 = -1 by norm_num]
    rw [Complex.cpow_neg_one]
    norm_num
  have hζ2 : riemannZeta 2 = (Real.pi : ℂ) ^ 2 / 6 := riemannZeta_two
  rw [hΓval, hζ2]
  field_simp
  ring

end WeilEF
end Zeta23
