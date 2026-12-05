/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/-
Zeta23/ThmD/PP.lean
The single changed proof step of §7.1 (the paper, text preceding [eq:ratio-general]):
  "the last step of Proposition [prop:PP] is replaced by partial summation from [eq:cheb2]:
   since |g'| ≤ ‖(φ²)'‖₁ ≤ 2,
   Σ_{n≤X} a_n² g(y_n) = ∫_0^L g(y)·y dy + O(L²) = (L³/2)·J + O(L²)."
Consumed by the FactsD instance for the Montgomery–Taylor window (sumJ field).
-/
import Zeta23.PrimeSideB.PP
import Zeta23.ThmD.Window

noncomputable section

open Real Finset
open scoped ArithmeticFunction

namespace Zeta23
namespace ThmD

/-- **The partial-summation step, abstract in the weights** (Abel summation): for any weight
sequence 'c' with c 0 = c 1 = 0 whose partial sums satisfy the [eq:cheb2a]-shape
|Σ_{k≤t} c k − (log t)²/2| ≤ C₀ log t (t ≥ 2), and any C¹ g with |g'| ≤ 2, g ≡ 0 on [L,∞):
  Σ_{n≤X} c n · g(log n) = ∫_0^L g(y)·y dy + O(L²),   X = e^L. -/
theorem abel_sum_close {c : ℕ → ℝ} {C₀ : ℝ} (hc0 : c 0 = 0) (hc1 : c 1 = 0)
    (hC₀ : ∀ t : ℝ, 2 ≤ t →
      |(∑ k ∈ Finset.Ioc 0 ⌊t⌋₊, c k) - Real.log t ^ 2 / 2| ≤ C₀ * Real.log t) :
    ∀ (L X : ℝ) (g : ℝ → ℝ), 8 ≤ L → X = Real.exp L →
      Differentiable ℝ g → Continuous (deriv g) → (∀ y : ℝ, |deriv g y| ≤ 2) →
      (∀ y : ℝ, L ≤ y → g y = 0) →
      |(∑ n ∈ PrimeSide.primeRange X, c n * g (Real.log n)) - ∫ y in (0:ℝ)..L, g y * y|
        ≤ (2 * |C₀| + 10) * L ^ 2 := by
  intro L X g hL hX hgd hg'c hg'le hgsupp
  subst hX
  have hS : ∀ t ∈ Set.Ioc (1 : ℝ) (Real.exp L),
      |(∑ k ∈ Finset.Ioc 0 ⌊t⌋₊, c k) - ∫ y in (0 : ℝ)..Real.log t, y|
        ≤ |C₀| * Real.log t + 1 := by
    intro t ht
    have hlogt : 0 ≤ Real.log t := Real.log_nonneg ht.1.le
    rw [integral_id, zero_pow two_ne_zero, sub_zero]
    rcases le_or_gt 2 t with h2 | h2
    · exact (hC₀ t h2).trans
        (by nlinarith [le_abs_self C₀, hlogt])
    · have hfl : ⌊t⌋₊ = 1 :=
        (Nat.floor_eq_iff (by linarith [ht.1] : (0 : ℝ) ≤ t)).2
          ⟨by push_cast; linarith [ht.1], by push_cast; linarith⟩
      rw [hfl, show Finset.Ioc 0 1 = {1} from rfl, Finset.sum_singleton, hc1, zero_sub,
        abs_neg, abs_of_nonneg (by positivity)]
      have hlog2 : Real.log t ≤ 1 :=
        (Real.log_le_log (by linarith [ht.1]) h2.le).trans
          (by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)])
      nlinarith [abs_nonneg C₀, hlogt]
  have hgen := PrimeSide.abel_sum_density_general hc0 (ρ := fun y : ℝ => y)
    (E := fun y : ℝ => |C₀| * y + 1) continuous_id (by fun_prop) (by linarith : (0 : ℝ) < L)
    hS hgd hg'c hg'le hgsupp
  have hEeval : 2 * ∫ y in (0 : ℝ)..L, (|C₀| * y + 1) = |C₀| * L ^ 2 + 2 * L := by
    rw [intervalIntegral.integral_add
      ((show Continuous (fun y : ℝ => |C₀| * y) by fun_prop).intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _), intervalIntegral.integral_const_mul,
      integral_id, intervalIntegral.integral_const, smul_eq_mul]
    ring
  rw [hEeval] at hgen
  exact hgen.trans (by nlinarith [abs_nonneg C₀, sq_nonneg L])

/-- **[thm:D proof], the partial-summation step** (replaces [eq:gbounds]+sandwich):
for any C¹ weight g with |g'| ≤ 2 and g ≡ 0 on [L, ∞),
  Σ_{n≤X} Λ(n)²/n · g(log n) = ∫_0^L g(y)·y dy + O(L²),   X = e^L
(from [eq:cheb2] by Abel summation). -/
theorem sumA2g_close (hcheb : Zeta23.ChebyshevMertens) :
    ∃ C : ℝ, 0 < C ∧ ∀ (L X : ℝ) (g : ℝ → ℝ), 8 ≤ L → X = Real.exp L →
      Differentiable ℝ g → Continuous (deriv g) → (∀ y : ℝ, |deriv g y| ≤ 2) →
      (∀ y : ℝ, L ≤ y → g y = 0) →
      |PrimeSide.sumA2g X g - ∫ y in (0:ℝ)..L, g y * y| ≤ C * L ^ 2 := by
  obtain ⟨C₀, hC₀⟩ := hcheb.cheb2a
  refine ⟨2 * |C₀| + 10, by positivity, fun L X g hL hX hgd hg'c hg'le hgsupp => ?_⟩
  exact abel_sum_close (c := fun n => (ArithmeticFunction.vonMangoldt n : ℝ) ^ 2 / n)
    (by simp) (by simp [ArithmeticFunction.vonMangoldt_apply_one]) hC₀ L X g hL hX hgd hg'c
    hg'le hgsupp

end ThmD
end Zeta23
