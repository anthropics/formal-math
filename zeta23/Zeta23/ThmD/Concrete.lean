/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/-
Zeta23/ThmD/Concrete.lean — the concrete FactsD instance.
Plugs BridgeD (`P.localFunD`, `localHypsCoreD_eventually`) into `PrimeSide.concreteTraceFactsBase`,
with the `[thm:D]`-specific fields (`ab_range`, `sumJ`) shared with `Zeta23/ThmDE/Concrete.lean`.
-/
import Zeta23.PrimeSideB.Traces
import Zeta23.ThmD.Traces
import Zeta23.ThmD.BridgeD

noncomputable section

open Real Filter Topology MeasureTheory
open scoped BigOperators ArithmeticFunction

namespace Zeta23
namespace ThmD

open PrimeSide PaperParams

variable (P : Params)

/-- the concrete D-data: the abstract prime-side expressions evaluated at the
Montgomery–Taylor window data P.localFunD T, plus the moment J_T of [eq:abJ]. -/
def concreteDataD (Z : ZeroConfig) : DataD P :=
  { concreteDataOf P P.localFunD Z with
    JT := fun T => 2 / P.L T ^ 3 * ∫ y in (0 : ℝ)..(P.L T), (P.localFunD T).g y * y }

variable {P}

/-- the CoreD analogue of LocalHypsEventually (= the conclusion of
BridgeD.localHypsCoreD_eventually). -/
def LocalHypsCoreDEventually (P : Params) : Prop :=
  ∃ T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
    PrimeSide.LocalHypsCore (cDT P.ϱ P.lam) (P.toSetting T) (P.localFunD T)

/-- The `sumJ` value `2/L³ ∫ g·y` is at most `1` for the Montgomery–Taylor window. -/
lemma sumA2g_JT_le_one (hP : P.Valid) {T : ℝ} (hL0 : 0 < P.L T) (hLw : 2 * P.w ≤ P.L T)
    (hF : PrimeSide.LocalHypsCore (cDT P.ϱ P.lam) (P.toSetting T) (P.localFunD T)) :
    2 / P.L T ^ 3 * ∫ y in (0 : ℝ)..(P.L T), (P.localFunD T).g y * y ≤ 1 := by
  have hw0 : 0 < P.w := by linarith [hP.one_le_w]
  have hg := gD_deriv_facts hP.taper hP.lam_pos hP.lam_le_one hw0 hLw
  have hgle : ∀ y ∈ Set.Icc (0 : ℝ) (P.L T), (P.localFunD T).g y * y ≤ P.L T * y := fun y hy =>
    mul_le_mul_of_nonneg_right
      ((hF.g_le_Aphi y).trans ((hF.Aphi_le y).trans
        (max_le (by simp only [Params.toSetting_L]; linarith [abs_nonneg y]) hL0.le)))
      hy.1
  have hIle : ∫ y in (0 : ℝ)..(P.L T), (P.localFunD T).g y * y
      ≤ ∫ y in (0 : ℝ)..(P.L T), P.L T * y :=
    intervalIntegral.integral_mono_on hL0.le
      ((hg.1.continuous.mul continuous_id).intervalIntegrable 0 (P.L T))
      ((continuous_const.mul continuous_id).intervalIntegrable 0 (P.L T)) hgle
  have hIval : ∫ y in (0 : ℝ)..(P.L T), P.L T * y = P.L T ^ 3 / 2 := by
    rw [intervalIntegral.integral_const_mul, integral_id]; ring
  calc 2 / P.L T ^ 3 * ∫ y in (0 : ℝ)..(P.L T), (P.localFunD T).g y * y
      ≤ 2 / P.L T ^ 3 * (P.L T ^ 3 / 2) :=
        mul_le_mul_of_nonneg_left (hIval ▸ hIle) (by positivity)
    _ = 1 := by field_simp

/-- Shared `ab_range` field for the Montgomery–Taylor window (`ζ` and `L(s, χ)`). -/
lemma concreteAbRangeD (hP : P.Valid) (hLoc : LocalHypsCoreDEventually P) :
    ∀ᶠ T in atTop,
      1 / 2 ≤ (P.localFunD T).b ∧ (P.localFunD T).b ≤ (P.localFunD T).a ∧
        (P.localFunD T).a ≤ 1 ∧
        0 ≤ 2 / P.L T ^ 3 * ∫ y in (0 : ℝ)..(P.L T), (P.localFunD T).g y * y ∧
        2 / P.L T ^ 3 * ∫ y in (0 : ℝ)..(P.L T), (P.localFunD T).g y * y ≤ 1 := by
  obtain ⟨T₀, hT₀⟩ := hLoc
  filter_upwards [eventually_ge_atTop T₀, eventually_L_ge P hP.lam_pos 8,
    eventually_L_ge P hP.lam_pos (2 * P.w)] with T hT hL8 hLw
  have hF := hT₀ T hT
  have hL0 : 0 < P.L T := by linarith
  exact ⟨hF.b_ge_half, hF.b_le_a, hF.a_le_one,
    mul_nonneg (by positivity) (intervalIntegral.integral_nonneg hL0.le
      fun y hy => mul_nonneg (hF.g_nonneg y) hy.1),
    sumA2g_JT_le_one hP hL0 hLw hF⟩

/-- Shared `sumJ` field builder from an Abel-summation closeness bound (`sumA2g_close` or
`sumA2gCoprime_close`). -/
lemma concreteSumJD (hP : P.Valid) (sumF : ℝ → (ℝ → ℝ) → ℝ)
    (hclose : ∃ C : ℝ, 0 < C ∧ ∀ (L X : ℝ) (g : ℝ → ℝ), 8 ≤ L → X = Real.exp L →
      Differentiable ℝ g → Continuous (deriv g) → (∀ y : ℝ, |deriv g y| ≤ 2) →
      (∀ y : ℝ, L ≤ y → g y = 0) → |sumF X g - ∫ y in (0 : ℝ)..L, g y * y| ≤ C * L ^ 2) :
    EvBound (fun T => sumF (P.X T) (P.localFunD T).g -
      P.L T ^ 3 / 2 * (2 / P.L T ^ 3 * ∫ y in (0 : ℝ)..(P.L T), (P.localFunD T).g y * y))
      (fun T => P.L T ^ 2) := by
  obtain ⟨C, hC0, hC⟩ := hclose
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp (eventually_L_ge P hP.lam_pos 8)
  obtain ⟨T₂, hT₂⟩ := eventually_atTop.mp (eventually_L_ge P hP.lam_pos (2 * P.w))
  refine ⟨C, hC0, max T₁ T₂, fun T hT => ?_⟩
  have hL8 : 8 ≤ P.L T := hT₁ T ((le_max_left _ _).trans hT)
  have hLw : 2 * P.w ≤ P.L T := hT₂ T ((le_max_right _ _).trans hT)
  have hw0 : 0 < P.w := by linarith [hP.one_le_w]
  have hL0 : 0 < P.L T := by linarith
  have hg := gD_deriv_facts hP.taper hP.lam_pos hP.lam_le_one hw0 hLw
  have hgsupp : ∀ y : ℝ, P.L T ≤ y → (P.localFunD T).g y = 0 := fun y hy => by
    show Params.autocorr (fun u => phiD P.ϱ P.lam (P.L T) P.w u ^ 2) y = 0
    refine Taper.autocorr_eq_zero_of_support _ (M := P.L T / 2)
      (fun u hu => by rw [phiD_eq_zero hP.taper hw0 hu, zero_pow two_ne_zero]) ?_
    rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ y)]; linarith
  have key := hC (P.L T) (P.X T) (P.localFunD T).g hL8 rfl hg.1 hg.2.1 hg.2.2 hgsupp
  have e : P.L T ^ 3 / 2 * (2 / P.L T ^ 3 * ∫ y in (0 : ℝ)..(P.L T), (P.localFunD T).g y * y)
      = ∫ y in (0 : ℝ)..(P.L T), (P.localFunD T).g y * y := by field_simp
  dsimp only
  rw [e]
  exact key

/-- **FactsD for the concrete Montgomery–Taylor data.** -/
theorem concreteFactsD {Z : ZeroConfig} (hP : P.Valid) (inp : PaperInputs Z)
    (hLoc : LocalHypsCoreDEventually P) : FactsD (concreteDataD P Z) :=
  ⟨concreteTraceFactsBase hP inp hLoc,
    concreteAbRangeD hP hLoc,
    concreteSumJD hP sumA2g (ThmD.sumA2g_close inp.cheb)⟩

/-- **TracesBoundsD for the concrete Montgomery–Taylor window.** -/
theorem tracesBoundsD_concrete {Z : ZeroConfig} (hP : P.Valid) (inp : PaperInputs Z)
    (hLoc : LocalHypsCoreDEventually P) :
    TracesBoundsD P (concreteDataD P Z).aT (concreteDataD P Z).bT (concreteDataD P Z).JT
      (concreteDataD P Z).trG (concreteDataD P Z).trG2 (concreteDataD P Z).Ncnt :=
  tracesBoundsD_of_factsD _ (concreteFactsD hP inp hLoc)

end ThmD
end Zeta23
