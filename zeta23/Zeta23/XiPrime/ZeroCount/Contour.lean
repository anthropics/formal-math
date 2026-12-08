/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/-
Zeta23/XiPrime/ZeroCount/Contour.lean — the argument principle for ξ′ on [−1,2]×[T₁,T₂] and the fold onto the
right half-contour.  ξ′-analogue of Zeta23/RvM/CountByIntegral.lean + Zeta23/RvM/Fold.lean;
simpler than Λ there because ξ′ is ENTIRE and its symmetries ξ′(1−s) = −ξ′(s), ξ′(s̄) = conj ξ′(s) hold
everywhere, so logDeriv ξ′(1−s̄) = −conj logDeriv ξ′(s) at every s (Seam.lean).
  N_{ξ′}(T₁,T₂) = (1/π)·Im ∫_L ξ″/ξ′,  L = [½+iT₁ → 2+iT₁ → 2+iT₂ → ½+iT₂]  (good heights T₁ < T₂).
-/
import Zeta23.XiPrime.Seam

open Complex Set Filter Topology MeasureTheory intervalIntegral
open scoped ComplexConjugate

noncomputable section

namespace Zeta23
namespace XiPrime
namespace ZeroCount

/-- T is a zero-free ordinate for ξ′: no zero of ξ′ (any real part) has Im ρ = T. -/
def GoodHeight (T : ℝ) : Prop := ∀ ρ : ℂ, IsXiDerivZero ρ → ρ.im ≠ T

/-- every unit interval [a, a+1] contains a good height (finitely many ordinates per window). -/
theorem exists_goodHeight (hs : XiDerivSeam) (a : ℝ) : ∃ T ∈ Icc a (a + 1), GoodHeight T := by
  have hfin : ((fun ρ : ℂ => ρ.im) '' ({ρ | IsXiDerivZero ρ} ∩ {ρ | a < ρ.im ∧ ρ.im ≤ a + 1})).Finite :=
    (hs.finite_window a (a + 1)).image _
  have hinf : (Ioo a (a + 1)).Infinite := Ioo_infinite (by linarith)
  obtain ⟨T, hT, hTnot⟩ := (hinf.sdiff hfin).nonempty
  refine ⟨T, ⟨hT.1.le, hT.2.le⟩, ?_⟩
  intro ρ hρ him
  apply hTnot
  exact ⟨ρ, ⟨hρ, by rw [him]; exact hT.1, by rw [him]; exact hT.2.le⟩, him⟩

/-- a good height for two windows at once: T ∈ [a,a+1] avoiding the ordinates of all zeros. (same proof) -/
theorem goodHeight_xiDeriv_ne_zero {T : ℝ} (hg : GoodHeight T) {s : ℂ} (hs : s.im = T) : xiDeriv s ≠ 0 :=
  fun h => hg s h hs

/-- **N_{ξ′}(T₁,T₂) as a contour integral**: (1/2πi)∮_{∂([−1,2]×[T₁,T₂])} ξ″/ξ′ = Ncount T₁ T₂ for good
heights T₁ ≤ T₂ (all zeros have 0 < Re < 1 by (F2), so none sit on the vertical edges). -/
theorem rectangleIntegral'_logDeriv_xiDeriv_eq_Ncount (hF2 : XiDerivZerosInStrip) (hs : XiDerivSeam)
    {T₁ T₂ : ℝ} (hT : T₁ ≤ T₂) (hg₁ : GoodHeight T₁) (hg₂ : GoodHeight T₂) :
    RectangleIntegral' (logDeriv xiDeriv) (-1 + T₁ * I) (2 + T₂ * I) = (Ncount T₁ T₂ : ℂ) := by
  have hset : zerosIn T₁ T₂ = {ρ | IsXiDerivZero ρ} ∩ {ρ | T₁ < ρ.im ∧ ρ.im ≤ T₂} := by
    ext ρ; simp [zerosIn]
  rw [Ncount, hset]
  exact Zeta23.Analytic.rectangleIntegral'_logDeriv_strip_eq_finsum hT (xiDeriv_analyticOnNhd _)
    (hs.finite_window T₁ T₂) (fun _ => Iff.rfl) hF2 hg₁ hg₂ (fun _ _ => rfl)

/-! ### the fold -/

/-- logDeriv ξ′ is continuous along the whole horizontal line at a good height. -/
lemma continuous_logDeriv_xiDeriv_horizontal {T : ℝ} (hg : GoodHeight T) :
    Continuous fun σ : ℝ => logDeriv xiDeriv (σ + T * I) :=
  continuous_iff_continuousAt.mpr fun σ =>
    (((xiDeriv_analyticAt _).deriv.continuousAt.div (xiDeriv_analyticAt _).continuousAt
      (goodHeight_xiDeriv_ne_zero hg (by simp))).comp
      (f := fun σ : ℝ => (σ : ℂ) + T * I) (by fun_prop))

/-- **the fold**: for good heights T₁ ≤ T₂,
∮_{∂([−1,2]×[T₁,T₂])} ξ″/ξ′ = 2i · Im(halfContour (ξ″/ξ′) T₁ T₂). -/
theorem rectangleIntegral_logDeriv_xiDeriv_eq_halfContour {T₁ T₂ : ℝ}
    (hg₁ : GoodHeight T₁) (hg₂ : GoodHeight T₂) :
    RectangleIntegral (logDeriv xiDeriv) (-1 + T₁ * I) (2 + T₂ * I)
      = 2 * I * ((Zeta23.RvM.halfContour (logDeriv xiDeriv) T₁ T₂).im : ℂ) :=
  Zeta23.RvM.rectangleIntegral_eq_halfContour_of_fold
    (continuous_logDeriv_xiDeriv_horizontal hg₁) (continuous_logDeriv_xiDeriv_horizontal hg₂)
    (fun _ _ => logDeriv_xiDeriv_one_sub_conj _) (fun _ _ => logDeriv_xiDeriv_one_sub_conj _)
    (fun _ _ => logDeriv_xiDeriv_one_sub_conj _)

/-- **N_{ξ′}(T₁,T₂) = (1/π)·Im ∫_L ξ″/ξ′** for good heights T₁ ≤ T₂. -/
theorem Ncount_eq_im_halfContour (hF2 : XiDerivZerosInStrip) (hs : XiDerivSeam) {T₁ T₂ : ℝ}
    (h12 : T₁ ≤ T₂) (hg₁ : GoodHeight T₁) (hg₂ : GoodHeight T₂) :
    (Ncount T₁ T₂ : ℝ)
      = (1 / Real.pi) * (Zeta23.RvM.halfContour (logDeriv xiDeriv) T₁ T₂).im :=
  Zeta23.RvM.natCast_eq_im_halfContour (rectangleIntegral'_logDeriv_xiDeriv_eq_Ncount hF2 hs h12 hg₁ hg₂)
    (rectangleIntegral_logDeriv_xiDeriv_eq_halfContour hg₁ hg₂)

end ZeroCount
end XiPrime
end Zeta23
