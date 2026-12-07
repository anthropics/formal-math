/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/-
Zeta23/XiPrime/PrimeSide/Abel.lean — ξ′ generalised-coefficient prime side: the
partial-summation step with a general diagonal density, instantiated from
`PrimeSide.abel_sum_density_general`.
-/
import Zeta23.PrimeSideB.PP

noncomputable section

open Real Finset MeasureTheory

namespace Zeta23
namespace XiPrime

/-- **Abel summation against a density.**  If the partial sums satisfy
`|Σ_{k≤t} c_k − l²·∫_0^{log t/l} D| ≤ η` for `1 ≤ t ≤ e^L`, and `g ∈ C¹`, `|g′| ≤ 2`, `g ≡ 0` on `[L,∞)`,
then `|Σ_{n≤e^L} c_n g(log n) − l·∫_0^L D(y/l) g(y) dy| ≤ 2ηL`. -/
theorem abel_sum_density {c : ℕ → ℝ} (hc0 : c 0 = 0) {D : ℝ → ℝ} (hD : Continuous D)
    {lT L η : ℝ} (hl : 0 < lT) (hL : 0 < L)
    (hS : ∀ t : ℝ, 1 ≤ t → t ≤ Real.exp L →
      |(∑ k ∈ Finset.Ioc 0 ⌊t⌋₊, c k) - lT ^ 2 * ∫ s in (0:ℝ)..(Real.log t / lT), D s| ≤ η)
    {g : ℝ → ℝ} (hgd : Differentiable ℝ g) (hg'c : Continuous (deriv g))
    (hg'le : ∀ y : ℝ, |deriv g y| ≤ 2) (hgsupp : ∀ y : ℝ, L ≤ y → g y = 0) :
    |(∑ n ∈ Finset.Ioc 0 ⌊Real.exp L⌋₊, c n * g (Real.log n))
        - lT * ∫ y in (0:ℝ)..L, (D (y / lT) * g y)| ≤ 2 * η * L := by
  have hρ : Continuous (fun y : ℝ => lT * D (y / lT)) :=
    continuous_const.mul (hD.comp (continuous_id.div_const lT))
  have hS' : ∀ t ∈ Set.Ioc (1 : ℝ) (Real.exp L),
      |(∑ k ∈ Finset.Ioc 0 ⌊t⌋₊, c k) - ∫ y in (0 : ℝ)..Real.log t, lT * D (y / lT)| ≤ η := by
    intro t ht
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_div D hl.ne',
      zero_div, smul_eq_mul, ← mul_assoc, ← sq]
    exact hS t ht.1.le ht.2
  have hgen := PrimeSide.abel_sum_density_general hc0 hρ continuous_const hL hS' hgd hg'c hg'le hgsupp
  have hmain : ∫ y in (0 : ℝ)..L, g y * (lT * D (y / lT)) =
      lT * ∫ y in (0 : ℝ)..L, (D (y / lT) * g y) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun y _ => by ring
  rw [hmain, intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hgen
  linarith

end XiPrime
end Zeta23
