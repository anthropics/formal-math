/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/-
Zeta23/XiPrime/ZeroCount/GenericRvM.lean — generic Riemann–von Mangoldt main-term assembly.

Thin instantiation of `Zeta23.RvM.rvM_main_scaled` at `scale = 1`, `μ = Zeta23.mu`, `ell = ell1`.
-/
import Zeta23.XiPrime.ZeroCount.Basic
import Zeta23.RvM.Generic

open Complex Set Filter Topology MeasureTheory intervalIntegral
open scoped ComplexConjugate

noncomputable section

namespace Zeta23
namespace XiPrime
namespace ZeroCount
namespace GenericRvM

open Zeta23.RvM (halfContour)

/-- **(B) Riemann–von Mangoldt main term, generic** (delegates to `Zeta23.RvM.rvM_main_scaled`). -/
theorem rvM_main_of (Zc : ZeroConfig) (Good : ℝ → Prop) (Λ : ℂ → ℂ) {a₀ : ℝ} (ha₀ : 0 ≤ a₀)
    (hgood : ∀ a : ℝ, a₀ ≤ a → ∃ T ∈ Icc a (a + 1), Good T)
    (hcount : ∀ T₁ T₂ : ℝ, a₀ ≤ T₁ → T₁ ≤ T₂ → Good T₁ → Good T₂ →
      (Zc.N T₁ T₂ : ℝ) = (1 / Real.pi) * (halfContour (logDeriv Λ) T₁ T₂).im)
    (hres : ∃ C K T₀ : ℝ, 0 < C ∧ 0 ≤ K ∧ ∀ T₁ T₂ : ℝ, T₀ ≤ T₁ → T₁ ≤ T₂ → Good T₁ → Good T₂ →
      |(halfContour (logDeriv Λ) T₁ T₂).im - (halfContour (logDeriv Complex.Gammaℝ) T₁ T₂).im|
        ≤ C * Real.log (|T₁| + 3) + K + C * Real.log (|T₂| + 3))
    (hloc : ∃ A₀ : ℝ, 1 ≤ A₀ ∧ ∀ t : ℝ, (Zc.N t (t + 1) : ℝ) ≤ A₀ * Real.log (|t| + 3)) :
    ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → |(Zc.N T (2 * T) : ℝ) - T / (2 * Real.pi) * ell1 T| ≤ C * Real.log T := by
  obtain ⟨CY, KY, TY, hCY, hKY, hYb⟩ := hres
  obtain ⟨A₀, hA₀1, hA₀⟩ := hloc
  have hΓ : GammaFacts := Zeta23.gammaFacts
  obtain ⟨Cμ, Tμ, hCμ⟩ := hΓ.int_mu
  obtain ⟨CM, hCM0, hCM⟩ := Zeta23.RvM.mu_le_log hΓ
  refine ⟨2 * (4 * CY + KY + 4 * A₀ + 4 * CM + |Cμ|),
    max (max (max (TY + 1) (Tμ + 1)) 4) (a₀ + 1), fun T hT => ?_⟩
  have hT4 : 4 ≤ T := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hT)
  have hmain := Zeta23.RvM.rvM_main_scaled Zc Good Λ mu ell1
    (scale := 1) (a₀ := a₀) (CY := CY) (KY := KY) (TY := TY) (A₀ := A₀) (CM := CM)
    (Cμ := Cμ) (Tμ := Tμ) le_rfl ha₀ hCY.le hKY (by linarith) hCM0.le hgood
    (fun T₁ T₂ h1 h12 hg1 hg2 => hcount T₁ T₂ (le_trans (le_max_left _ _) h1) h12.le hg1 hg2)
    (fun T₁ T₂ h1 h12 hg1 hg2 => by
      have h1T₁ : 1 ≤ T₁ := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) h1)
      have hgam := Zeta23.RvM.gamma_side (T₁ := T₁) (T₂ := T₂) (by linarith) (by linarith)
      have hpi : Real.pi * ∫ t in T₁..T₂, mu t = (halfContour (logDeriv Complex.Gammaℝ) T₁ T₂).im := by
        rw [← hgam]; field_simp [Real.pi_ne_zero]
      rw [hpi, one_mul, one_mul]
      exact hYb T₁ T₂ (le_trans (le_max_right _ _) h1) h12.le hg1 hg2)
    (fun t => by rw [one_mul]; exact hA₀ t)
    (Zeta23.RvM.mu_continuous hΓ)
    (fun τ hτ => by rw [one_mul]; exact hCM τ hτ) hCμ T hT
  rw [one_mul] at hmain
  have hlog : Real.log (T + 2) ≤ 2 * Real.log T := by
    calc Real.log (T + 2) ≤ Real.log (T ^ 2) := Real.log_le_log (by linarith) (by nlinarith)
      _ = 2 * Real.log T := by rw [Real.log_pow]; push_cast; ring
  have hC0 : 0 ≤ 4 * CY + KY + 4 * A₀ + 4 * CM + |Cμ| := by positivity
  exact hmain.trans (by calc _ ≤ (4 * CY + KY + 4 * A₀ + 4 * CM + |Cμ|) * (2 * Real.log T) :=
        mul_le_mul_of_nonneg_left hlog hC0
    _ = _ := by ring)

end GenericRvM
end ZeroCount
end XiPrime
end Zeta23
