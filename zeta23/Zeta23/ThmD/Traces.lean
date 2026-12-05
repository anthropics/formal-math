/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/-
Zeta23/ThmD/Traces.lean — window-general traces assembly.
[eq:ratio-general]: the window-general [thm:traces] assembly.  Mirrors Zeta23/PrimeSideB.lean's
Data/Facts → TracesBounds pipeline with TWO changes (paper §7.1):
 * the [eq:gbounds] sandwich fields (sum_lower/sum_upper, forcing Σa_n²g ≈ L³/6 i.e. J = 1/3)
   are replaced by the moment field sumJ : Σ_{n≤X} a_n² g(y_n) = (L³/2)·J_T + O(L²)
   (discharged for the concrete window by ThmD/PP.lean sumA2g_close + Window.lean jD_close);
 * b is kept symbolic (no b_lower ≈ 1); only 1/2 ≤ b ≤ a ≤ 1 is carried (true for the
   Montgomery–Taylor window: b* = 1/2 + sin(2ϑ)/(4ϑ) > 1/2, minus O(w/L)).
Conclusion: TracesBoundsD (Zeta23/ThmD/AssemblyD.lean) with ratio constant
cRatio λ₁ a b J = λ₁a²/(b + λ₁²J).
-/
import Zeta23.PrimeSideB
import Zeta23.ThmD.AssemblyD
import Zeta23.ThmD.PP

noncomputable section

open Real Filter

namespace Zeta23
namespace ThmD

/-- the abstract data of the D-assembly: PrimeSideB's Data plus the window moment J_T
([eq:abJ]: J := (2/L³)∫_0^L g(y)·y dy). -/
structure DataD (P : Params) extends PrimeSide.Data P where
  /-- J := (2/L³) ∫_0^L g(y) y dy [eq:abJ]. -/
  JT : ℝ → ℝ

variable {P : Params} (D : DataD P)

/-- Window-general `[thm:traces]` hypotheses over an arbitrary density log `ell1f ≥ l`
(extends `PrimeSide.TraceFactsBase`; instantiated at `ell1` for `ζ` and `ell1q q` for `L(s, χ)`). -/
structure FactsDG (ell1f : ℝ → ℝ) (D : DataD P) : Prop
    extends toTraceFactsBase : PrimeSide.TraceFactsBase ell1f D.toData where
  /-- window-general [eq:abJ] ranges: 1/2 ≤ b ≤ a ≤ 1 and 0 ≤ J ≤ 1 eventually. -/
  ab_range : ∀ᶠ T in atTop,
    1 / 2 ≤ D.bT T ∧ D.bT T ≤ D.aT T ∧ D.aT T ≤ 1 ∧ 0 ≤ D.JT T ∧ D.JT T ≤ 1
  /-- the §7.1 partial-summation step in place of the sandwich:
  Σ_{n≤X} a_n² g(y_n) = (L³/2)·J_T + O(L²). -/
  sumJ : EvBound (fun T => D.sumL2g T - P.L T ^ 3 / 2 * D.JT T) (fun T => P.L T ^ 2)

/-- The `ζ`-instance of `FactsDG` (`ell1f = ell1`). -/
abbrev FactsD (D : DataD P) : Prop := FactsDG ell1 D

/-- The pointwise inequality behind the D-version of [eq:tr2] ([eq:ratio-general] main term):
with the window moments b, J symbolic and the partial-summation input |S − L³J/2| ≤ Cs·L²
in place of the flat-top sandwich, |G2 − (TL/2π)(bℓ² + L²J)| ≤ C·E·(TL/2π)(bℓ² + L²J).
Simpler than PrimeSide.tr2_pointwise: no (b−1)-collapse is needed since b stays in the main term. -/
theorem tr2D_pointwise (T L ℓ lT X E S I2 b J G2 w CR Cμ Cs : ℝ)
    (hT : 1 ≤ T) (hL : 1 ≤ L) (hl : 1 ≤ lT) (hlog : 1 ≤ Real.log lT) (hX : 1 ≤ X)
    (hℓl : lT ≤ ℓ) (hLl : L ≤ lT) (hw : 1 ≤ w) (_hL2w : 2 * w ≤ L)
    (hb : 1 / 2 ≤ b) (hb1 : b ≤ 1) (hJ0 : 0 ≤ J)
    (hE0 : 0 ≤ E) (hEw : w / L ≤ E) (hEmid : (lT ^ 2 + X) * Real.log lT / (T * lT) ≤ E)
    (hCR : 0 ≤ CR) (hCμ : 0 ≤ Cμ) (hCs : 0 ≤ Cs)
    (hR : |G2 - (2 * π * b * L * I2 + T / π * S)| ≤ CR * (L * lT * Real.log lT * (lT ^ 2 + X)))
    (hμ : |I2 - T * ℓ ^ 2 / (4 * π ^ 2)| ≤ Cμ * (T * ℓ ^ 2 / (4 * π ^ 2) / lT ^ 2))
    (hSJ : |S - L ^ 3 * J / 2| ≤ Cs * L ^ 2) :
    |G2 - T * L / (2 * π) * (b * ℓ ^ 2 + L ^ 2 * J)|
      ≤ (4 * π * CR + 2 * Cμ + 4 * Cs) * (E * (T * L / (2 * π) * (b * ℓ ^ 2 + L ^ 2 * J))) := by
  have hπ : 0 < π := Real.pi_pos
  have hMa : T * L * ℓ ^ 2 / (2 * π * 2) ≤ T * L / (2 * π) * (b * ℓ ^ 2 + L ^ 2 * J) := by
    have h1 : T * L * ℓ ^ 2 / (2 * π * 2) = T * L / (2 * π) * (ℓ ^ 2 / 2) := by ring
    rw [h1]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    nlinarith [sq_nonneg ℓ, sq_nonneg L]
  have hcore := PrimeSide.tr2_pointwise_of T L ℓ lT X E S (L ^ 3 * J / 2) I2 b
    (T * L / (2 * π) * (b * ℓ ^ 2 + L ^ 2 * J)) G2 w 2 CR Cμ Cs
    hT hL hl hlog hX hℓl hLl hw (by norm_num) (by linarith) hb1 hMa
    hE0 hEw hEmid hCR hCμ hCs hR hμ hSJ
  have hm : b * (T * L * ℓ ^ 2 / (2 * π)) + T / π * (L ^ 3 * J / 2)
      = T * L / (2 * π) * (b * ℓ ^ 2 + L ^ 2 * J) := by ring
  have hc : 2 * π * 2 * CR + 2 * Cμ + 2 * 2 * Cs = 4 * π * CR + 2 * Cμ + 4 * Cs := by ring
  rw [hm, hc] at hcore
  exact hcore

/-- from `f → 0`: eventually `C * f T ≤ 1/2` (used for the `Cᵢ·𝓔_T ≤ 1/2` side conditions of
`ratioD_pointwise`, here and in ThmDE.Traces). -/
theorem eventually_const_mul_le_half {f : ℝ → ℝ} (hf : Tendsto f atTop (nhds 0)) {C : ℝ}
    (hC : 0 < C) : ∀ᶠ T in atTop, C * f T ≤ 1 / 2 := by
  filter_upwards [hf.eventually (Iio_mem_nhds (show (0:ℝ) < 1 / (2 * C) by positivity))] with T hT
  rw [lt_div_iff₀ (by positivity)] at hT
  linarith

/-- The pointwise inequality behind [eq:ratio-general], every quantity a real variable; the
identity cRatio(L/ℓ; a, b, J)·N · (TL/2π)(bℓ² + L²J) = (aL)²N · Tℓ/2π is where the
window-general constant is checked (mirrors PrimeSide.ratio_pointwise; a stays on tr G̃). -/
theorem ratioD_pointwise (T L ℓ lT E N G G2 A aa b J C₁ C₂ : ℝ)
    (hT : 1 ≤ T) (hL : 0 < L) (hℓ1 : 1 ≤ ℓ) (hℓl : lT ≤ ℓ) (hN0 : 0 < N) (hE0 : 0 ≤ E)
    (hET : 1 / T ≤ E) (hA : 0 ≤ A) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (ha : 1 / 2 ≤ aa) (hb : 1 / 2 ≤ b) (hJ0 : 0 ≤ J)
    (hs1 : C₁ * E ≤ 1 / 2) (hs2 : C₂ * E ≤ 1 / 2) (hTA : 2 * π * A ≤ T)
    (h1 : |G - aa * L * N| ≤ C₁ * (E * (aa * L * N)))
    (h2 : |G2 - T * L / (2 * π) * (b * ℓ ^ 2 + L ^ 2 * J)|
      ≤ C₂ * (E * (T * L / (2 * π) * (b * ℓ ^ 2 + L ^ 2 * J))))
    (hN : |N - T * ℓ / (2 * π)| ≤ A * lT) :
    |G ^ 2 / G2 - cRatio (L / ℓ) aa b J * N|
      ≤ 2 * (2 * π * A + 5 * C₁ + C₂) * (E * (cRatio (L / ℓ) aa b J * N)) := by
  have hπ : 0 < π := Real.pi_pos
  have hT0 : 0 < T := by linarith
  have hℓ0 : 0 < ℓ := by linarith
  have ha0 : 0 < aa := by linarith
  have hb0 : 0 < b := by linarith
  have hden : 0 < b * ℓ ^ 2 + L ^ 2 * J := by
    have : 0 < b * ℓ ^ 2 := by positivity
    nlinarith [mul_nonneg (sq_nonneg L) hJ0]
  have hM0 : 0 < T * L / (2 * π) * (b * ℓ ^ 2 + L ^ 2 * J) := by positivity
  have hdenR : 0 < b + (L / ℓ) ^ 2 * J := by
    have : 0 ≤ (L / ℓ) ^ 2 * J := by positivity
    linarith
  have hcR0 : 0 < cRatio (L / ℓ) aa b J := by unfold cRatio; exact div_pos (by positivity) hdenR
  have hkey : cRatio (L / ℓ) aa b J * (T * L / (2 * π) * (b * ℓ ^ 2 + L ^ 2 * J))
      = (aa * L) ^ 2 * (T * ℓ / (2 * π)) := by unfold cRatio; field_simp; try ring
  exact PrimeSide.ratio_pointwise_of T L ℓ lT E N G G2
    (T * L / (2 * π) * (b * ℓ ^ 2 + L ^ 2 * J)) aa (cRatio (L / ℓ) aa b J) A C₁ C₂
    hT hL hℓ1 hℓl hN0 hE0 hET hA hC₁ hC₂ ha0 hM0 hcR0 hs1 hs2 hTA hkey h1 h2 hN

/-- The `[eq:tr1]'` estimate for a window-general trace package, shared by the ζ and χ
assemblies: only the triple `(trG, aT, Ncnt)` and the two threshold facts enter. -/
lemma tr1'D_gen {P : Params} {trG aT Ncnt bT : ℝ → ℝ}
    (hlam : 0 < P.lam) (hw1 : 1 ≤ P.w)
    (hprop : EvBound (fun T => trG T - aT T * P.L T * Ncnt T)
      (fun T => P.L T * Real.sqrt (P.X T)))
    (hab : ∀ᶠ T in atTop, 1 / 2 ≤ bT T ∧ bT T ≤ aT T ∧ aT T ≤ 1)
    (hTN : ∀ᶠ T in atTop, T ≤ 4 * π * Ncnt T)
    (hNpos : ∀ᶠ T in atTop, 0 < Ncnt T) :
    EvBound (fun T => trG T - aT T * P.L T * Ncnt T)
      (fun T => P.calE T * (aT T * P.L T * Ncnt T)) := by
  obtain ⟨C₁, hC₁, h1⟩ := hprop.eventually_le
  have hw : 0 ≤ P.w := by linarith
  refine EvBound.of_eventually_le (c := 8 * π * C₁) (by positivity) ?_
  filter_upwards [h1, hab, PaperParams.calE_ge_rpow hlam hw,
    PaperParams.calE_nonneg_eventually hlam hw, hTN, hNpos,
    Filter.eventually_ge_atTop 1, PaperParams.eventually_L_ge P hlam 1]
    with T h1 hab hEr hE0 hTN hN0 hT1 hL1
  obtain ⟨hb2, hba, ha1⟩ := hab
  have hT0 : 0 < T := by linarith
  have hL0 : 0 ≤ P.L T := by linarith
  have ha2 : 1 / 2 ≤ aT T := le_trans hb2 hba
  have hB : C₁ * (P.L T * Real.sqrt (P.X T))
      ≤ 8 * π * C₁ * (P.calE T * (aT T * P.L T * Ncnt T)) := by
    have hs : Real.sqrt (P.X T) ≤ T ^ (P.lam / 2 - 1) * T := by
      rw [PaperParams.rpow_half_sub_one_mul hT0]
      exact PaperParams.sqrt_X_le_rpow P hlam hT0
    have hs2 : T ^ (P.lam / 2 - 1) * T ≤ P.calE T * (4 * π * Ncnt T) :=
      mul_le_mul hEr hTN hT0.le hE0
    calc C₁ * (P.L T * Real.sqrt (P.X T))
        ≤ C₁ * (P.L T * (P.calE T * (4 * π * Ncnt T))) := by gcongr; exact hs.trans hs2
      _ = 4 * π * C₁ * (P.calE T * (P.L T * Ncnt T)) := by ring
      _ ≤ 4 * π * C₁ * (P.calE T * ((2 * aT T) * P.L T * Ncnt T)) := by
          have h2a : (1:ℝ) ≤ 2 * aT T := by linarith
          have hnn : 0 ≤ P.calE T := hE0
          have hLN : 0 ≤ P.L T * Ncnt T := mul_nonneg hL0 hN0.le
          calc 4 * π * C₁ * (P.calE T * (P.L T * Ncnt T))
              = 4 * π * C₁ * (P.calE T * (1 * P.L T * Ncnt T)) := by ring
            _ ≤ 4 * π * C₁ * (P.calE T * (2 * aT T * P.L T * Ncnt T)) := by
                gcongr
      _ = 8 * π * C₁ * (P.calE T * (aT T * P.L T * Ncnt T)) := by ring
  exact le_trans h1 hB

section assemblyD
variable {ell1f : ℝ → ℝ} {D} (h : FactsDG ell1f D)
include h

/-- the D-form of [eq:tr1]': tr G̃ = a L N (1 + O(𝓔)) — a STAYS (no collapse to 1). -/
private lemma tr1'D : EvBound (fun T => D.trG T - D.aT T * P.L T * D.Ncnt T)
    (fun T => P.calE T * (D.aT T * P.L T * D.Ncnt T)) :=
  tr1'D_gen h.lam_pos h.one_le_w h.prop_trace
    (h.ab_range.mono fun _ h => ⟨h.1, h.2.1, h.2.2.1⟩)
    h.toTraceFactsBase.T_le_Ncnt h.toTraceFactsBase.Ncnt_pos

/-- the D main term: (TL/2π)(b ell1f² + L² J) [eq:ratio-general]. -/
private def mainTr2D (P : Params) (ell1f : ℝ → ℝ) (D : DataD P) (T : ℝ) : ℝ :=
  T * P.L T / (2 * π) * (D.bT T * ell1f T ^ 2 + P.L T ^ 2 * D.JT T)

/-- the D-form of [eq:tr2], second form: tr G̃² = (TL/2π)(b ell1f² + L²J)(1 + O(𝓔_T)). -/
private lemma tr2D : EvBound (fun T => D.trG2 T - mainTr2D P ell1f D T)
    (fun T => P.calE T * mainTr2D P ell1f D T) := by
  have hlam := h.lam_pos
  have hw1 := h.one_le_w
  have hw : 0 ≤ P.w := by linarith
  obtain ⟨CR, hCR, hR⟩ := h.toTraceFactsBase.tr2_first.eventually_le
  obtain ⟨Cμ, hCμ, hμ⟩ := h.muints2.eventually_le
  obtain ⟨Cs, hCs, hsj⟩ := h.sumJ.eventually_le
  refine EvBound.of_eventually_le (c := 4 * π * CR + 2 * Cμ + 4 * Cs) (by positivity) ?_
  filter_upwards [hR, hμ, hsj, h.ab_range, h.ell1_ge, h.toTraceFactsBase.regime,
    PaperParams.calE_ge_w_div_L hlam hw, PaperParams.calE_ge_mid hlam hw,
    PaperParams.calE_nonneg_eventually hlam hw, PaperParams.eventually_L_ge P hlam (2 * P.w)]
    with T hR hμ hsj hab hle hreg hEw hEmid hE0 hL2w
  obtain ⟨hT, hl, hlog, hL, hX, hLl, hXT⟩ := hreg
  obtain ⟨hb2, hba, ha1, hJ0, -⟩ := hab
  have hSJ : |D.sumL2g T - P.L T ^ 3 * D.JT T / 2| ≤ Cs * P.L T ^ 2 := by
    have e : P.L T ^ 3 * D.JT T / 2 = P.L T ^ 3 / 2 * D.JT T := by ring
    rw [e]
    exact hsj
  exact tr2D_pointwise T (P.L T) (ell1f T) (l T) (P.X T) (P.calE T) (D.sumL2g T) (D.intMu2 T)
    (D.bT T) (D.JT T) (D.trG2 T) P.w CR Cμ Cs hT hL hl hlog hX hle hLl hw1 hL2w
    hb2 (hba.trans ha1) hJ0 hE0 hEw hEmid hCR.le hCμ.le hCs.le hR hμ hSJ

/-- Shared `1 / T ≤ calE T` helper for `ratioD` and `frhatD`. -/
private lemma eventually_calE_inv_le :
    ∀ᶠ T in atTop, 1 ≤ T → 1 / T ≤ P.calE T := by
  have hlam1 := h.lam_le_one
  filter_upwards [PaperParams.calE_ge_rpow h.lam_pos (by linarith [h.one_le_w])] with T hEr hT
  refine le_trans ?_ hEr
  rw [one_div, ← Real.rpow_neg_one]
  exact Real.rpow_le_rpow_of_exponent_le hT (by linarith [h.lam_pos])

/-- the D-form of [eq:ratio]: (tr G̃)²/tr G̃² = cRatio(L/ell1f; a, b, J)·N·(1 + O(𝓔_T)). -/
private lemma ratioD : EvBound
    (fun T => D.trG T ^ 2 / D.trG2 T - cRatio (P.L T / ell1f T) (D.aT T) (D.bT T) (D.JT T) * D.Ncnt T)
    (fun T => P.calE T * (cRatio (P.L T / ell1f T) (D.aT T) (D.bT T) (D.JT T) * D.Ncnt T)) := by
  have hlam := h.lam_pos
  have hlam1 := h.lam_le_one
  have hw : 0 ≤ P.w := by linarith [h.one_le_w]
  obtain ⟨C₁, hC₁, h1⟩ := (tr1'D h).eventually_le
  obtain ⟨C₂, hC₂, h2⟩ := (tr2D h).eventually_le
  obtain ⟨A, hA, hN⟩ := h.rvm.eventually_le
  have hcal := PaperParams.calE_tendsto_zero hlam hlam1 hw
  refine EvBound.of_eventually_le (c := 2 * (2 * π * A + 5 * C₁ + C₂)) (by positivity) ?_
  filter_upwards [h1, h2, hN, eventually_const_mul_le_half hcal hC₁,
    eventually_const_mul_le_half hcal hC₂, h.ell1_ge, h.toTraceFactsBase.regime, h.ab_range,
    eventually_calE_inv_le h, PaperParams.calE_nonneg_eventually hlam hw,
    h.toTraceFactsBase.Ncnt_pos, Filter.eventually_ge_atTop (2 * π * A)]
    with T h1 h2 hN hs1 hs2 hle ⟨hT, hl, _, hL, _, _, _⟩ ⟨hb2, hba, _, hJ0, _⟩ hET hE0 hN0 hTA
  exact ratioD_pointwise T (P.L T) (ell1f T) (l T) (P.calE T) (D.Ncnt T) (D.trG T) (D.trG2 T)
    A (D.aT T) (D.bT T) (D.JT T) C₁ C₂ hT (by linarith) (hl.trans hle) hle
    hN0 hE0 (hET hT) hA.le hC₁.le hC₂.le (hb2.trans hba) hb2 hJ0 hs1 hs2 hTA h1 h2 hN

end assemblyD

/-- pointwise form of the hat-units Frobenius bound: the positive part of
G2/(aL)² − (1/cRatio)N is ≤ (4πA + 2C₂)·E·((1/cRatio)N). -/
theorem frhatD_pointwise (T L ℓ lT E N G2 A aa b J C₂ : ℝ)
    (hT : 1 ≤ T) (hL : 0 < L) (hℓ1 : 1 ≤ ℓ) (hℓl : lT ≤ ℓ) (hN0 : 0 < N) (hE0 : 0 ≤ E)
    (hET : 1 / T ≤ E) (hA : 0 ≤ A) (hC₂ : 0 ≤ C₂)
    (ha : 1 / 2 ≤ aa) (hb : 1 / 2 ≤ b) (hJ0 : 0 ≤ J)
    (hTA : 4 * π * A ≤ T)
    (h2 : |G2 - T * L / (2 * π) * (b * ℓ ^ 2 + L ^ 2 * J)|
      ≤ C₂ * (E * (T * L / (2 * π) * (b * ℓ ^ 2 + L ^ 2 * J))))
    (hN : |N - T * ℓ / (2 * π)| ≤ A * lT) :
    max (G2 / (aa * L) ^ 2 - (cRatio (L / ℓ) aa b J)⁻¹ * N) 0
      ≤ (4 * π * A + 2 * C₂) * (E * ((cRatio (L / ℓ) aa b J)⁻¹ * N)) := by
  have hπ : 0 < π := Real.pi_pos
  have hT0 : 0 < T := by linarith
  have hℓ0 : 0 < ℓ := by linarith
  have ha0 : 0 < aa := by linarith
  have hb0 : 0 < b := by linarith
  set M₂ := T * L / (2 * π) * (b * ℓ ^ 2 + L ^ 2 * J) with hM₂def
  have hdenR : 0 < b + (L / ℓ) ^ 2 * J := by
    have : 0 ≤ (L / ℓ) ^ 2 * J := by positivity
    linarith
  have hc0 : 0 < cRatio (L / ℓ) aa b J := by
    unfold cRatio
    apply div_pos (by positivity) hdenR
  have hcinv0 : 0 ≤ (cRatio (L / ℓ) aa b J)⁻¹ := (inv_pos.mpr hc0).le
  -- the N-free key identity
  have keyc : cRatio (L / ℓ) aa b J * M₂ = (aa * L) ^ 2 * (T * ℓ / (2 * π)) := by
    rw [hM₂def]
    unfold cRatio
    field_simp
    try ring
  have hM2aL : M₂ / (aa * L) ^ 2 = (cRatio (L / ℓ) aa b J)⁻¹ * (T * ℓ / (2 * π)) := by
    rw [eq_comm, inv_mul_eq_div, div_eq_div_iff hc0.ne' (by positivity : ((aa * L) ^ 2 : ℝ) ≠ 0)]
    linear_combination -keyc
  -- N vs Tℓ/2π
  have hNlow : T * ℓ / (4 * π) ≤ N := by
    have h1 := (abs_le.mp hN).1
    have hAl : A * lT ≤ T * ℓ / (4 * π) := by
      calc A * lT ≤ A * ℓ := by
            apply mul_le_mul_of_nonneg_left hℓl hA
        _ ≤ T / (4 * π) * ℓ := by
            apply mul_le_mul_of_nonneg_right _ hℓ0.le
            rw [le_div_iff₀ (by positivity)]
            linarith
        _ = T * ℓ / (4 * π) := by ring
    have he : T * ℓ / (4 * π) = T * ℓ / (2 * π) - T * ℓ / (4 * π) := by ring
    linarith
  have hTl2N : T * ℓ / (2 * π) ≤ 2 * N := by
    have he : T * ℓ / (2 * π) = 2 * (T * ℓ / (4 * π)) := by ring
    linarith
  have hAlEN : A * lT ≤ 4 * π * A * (E * N) := by
    calc A * lT ≤ A * ℓ := mul_le_mul_of_nonneg_left hℓl hA
      _ ≤ A * (4 * π * N / T) := by
          apply mul_le_mul_of_nonneg_left _ hA
          rw [le_div_iff₀ hT0]
          calc ℓ * T = 2 * π * (T * ℓ / (2 * π)) := by field_simp; try ring
            _ ≤ 2 * π * (2 * N) := by gcongr
            _ = 4 * π * N := by ring
      _ = 4 * π * A * ((1 / T) * N) := by field_simp; try ring
      _ ≤ 4 * π * A * (E * N) := by
          have h0 : 0 ≤ N := hN0.le
          gcongr
  -- the positive-part bound
  have hup : G2 / (aa * L) ^ 2 - (cRatio (L / ℓ) aa b J)⁻¹ * N
      ≤ (4 * π * A + 2 * C₂) * (E * ((cRatio (L / ℓ) aa b J)⁻¹ * N)) := by
    have hG2 : G2 ≤ M₂ + C₂ * (E * M₂) := by
      have := (abs_le.mp h2).2
      linarith
    have hM₂0 : 0 ≤ M₂ := by
      rw [hM₂def]
      have : 0 ≤ b * ℓ ^ 2 + L ^ 2 * J := by positivity
      positivity
    have step1 : G2 / (aa * L) ^ 2 ≤ (1 + C₂ * E) * (M₂ / (aa * L) ^ 2) := by
      rw [div_le_iff₀ (by positivity : (0:ℝ) < (aa * L) ^ 2)]
      calc G2 ≤ M₂ + C₂ * (E * M₂) := hG2
        _ = (1 + C₂ * E) * M₂ := by ring
        _ = (1 + C₂ * E) * (M₂ / (aa * L) ^ 2) * (aa * L) ^ 2 := by
            field_simp
    rw [hM2aL] at step1
    have step2 : (1 + C₂ * E) * ((cRatio (L / ℓ) aa b J)⁻¹ * (T * ℓ / (2 * π)))
        - (cRatio (L / ℓ) aa b J)⁻¹ * N
        ≤ (cRatio (L / ℓ) aa b J)⁻¹ * (A * lT)
          + C₂ * E * ((cRatio (L / ℓ) aa b J)⁻¹ * (2 * N)) := by
      have hd : T * ℓ / (2 * π) - N ≤ A * lT := by
        have := (abs_le.mp hN).1
        linarith
      have e : (1 + C₂ * E) * ((cRatio (L / ℓ) aa b J)⁻¹ * (T * ℓ / (2 * π)))
          - (cRatio (L / ℓ) aa b J)⁻¹ * N
          = (cRatio (L / ℓ) aa b J)⁻¹ * (T * ℓ / (2 * π) - N)
            + C₂ * E * ((cRatio (L / ℓ) aa b J)⁻¹ * (T * ℓ / (2 * π))) := by
        ring
      rw [e]
      have t1' : (cRatio (L / ℓ) aa b J)⁻¹ * (T * ℓ / (2 * π) - N)
          ≤ (cRatio (L / ℓ) aa b J)⁻¹ * (A * lT) :=
        mul_le_mul_of_nonneg_left hd hcinv0
      have t2' : C₂ * E * ((cRatio (L / ℓ) aa b J)⁻¹ * (T * ℓ / (2 * π)))
          ≤ C₂ * E * ((cRatio (L / ℓ) aa b J)⁻¹ * (2 * N)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul_of_nonneg_left hTl2N hcinv0
      linarith
    have t3' : (cRatio (L / ℓ) aa b J)⁻¹ * (A * lT)
        ≤ 4 * π * A * (E * ((cRatio (L / ℓ) aa b J)⁻¹ * N)) := by
      calc (cRatio (L / ℓ) aa b J)⁻¹ * (A * lT)
          ≤ (cRatio (L / ℓ) aa b J)⁻¹ * (4 * π * A * (E * N)) :=
            mul_le_mul_of_nonneg_left hAlEN hcinv0
        _ = 4 * π * A * (E * ((cRatio (L / ℓ) aa b J)⁻¹ * N)) := by ring
    calc G2 / (aa * L) ^ 2 - (cRatio (L / ℓ) aa b J)⁻¹ * N
        ≤ (1 + C₂ * E) * ((cRatio (L / ℓ) aa b J)⁻¹ * (T * ℓ / (2 * π)))
          - (cRatio (L / ℓ) aa b J)⁻¹ * N := by linarith
      _ ≤ (cRatio (L / ℓ) aa b J)⁻¹ * (A * lT)
          + C₂ * E * ((cRatio (L / ℓ) aa b J)⁻¹ * (2 * N)) := step2
      _ ≤ 4 * π * A * (E * ((cRatio (L / ℓ) aa b J)⁻¹ * N))
          + 2 * C₂ * (E * ((cRatio (L / ℓ) aa b J)⁻¹ * N)) := by
          have e2 : C₂ * E * ((cRatio (L / ℓ) aa b J)⁻¹ * (2 * N))
              = 2 * C₂ * (E * ((cRatio (L / ℓ) aa b J)⁻¹ * N)) := by ring
          linarith [t3', e2.le, e2.ge]
      _ = (4 * π * A + 2 * C₂) * (E * ((cRatio (L / ℓ) aa b J)⁻¹ * N)) := by ring
  exact max_le hup (by positivity)

/-- the frhat field: the D-form hat-units second-moment upper bound over arbitrary `ell1f ≥ l`. -/
private lemma frhatD {ell1f : ℝ → ℝ} {D : DataD P} (h : FactsDG ell1f D) : EvBound
    (fun T => max (D.trG2 T / (D.aT T * P.L T) ^ 2
        - (cRatio (P.L T / ell1f T) (D.aT T) (D.bT T) (D.JT T))⁻¹ * D.Ncnt T) 0)
    (fun T => P.calE T * ((cRatio (P.L T / ell1f T) (D.aT T) (D.bT T) (D.JT T))⁻¹ * D.Ncnt T)) := by
  have hlam := h.lam_pos
  have hw : 0 ≤ P.w := by linarith [h.one_le_w]
  obtain ⟨C₂, hC₂, h2⟩ := (tr2D h).eventually_le
  obtain ⟨A, hA, hN⟩ := h.rvm.eventually_le
  refine EvBound.of_eventually_le (c := 4 * π * A + 2 * C₂) (by positivity) ?_
  filter_upwards [h2, hN, h.ell1_ge, h.toTraceFactsBase.regime, h.ab_range,
    eventually_calE_inv_le h, PaperParams.calE_nonneg_eventually hlam hw,
    h.toTraceFactsBase.Ncnt_pos, Filter.eventually_ge_atTop (4 * π * A)]
    with T h2 hN hle ⟨hT, hl, _, hL, _, _, _⟩ ⟨hb2, hba, _, hJ0, _⟩ hET hE0 hN0 hTA
  rw [abs_of_nonneg (le_max_right _ _)]
  exact frhatD_pointwise T (P.L T) (ell1f T) (l T) (P.calE T) (D.Ncnt T) (D.trG2 T)
    A (D.aT T) (D.bT T) (D.JT T) C₂ hT (by linarith) (hl.trans hle)
    hle hN0 hE0 (hET hT) hA.le hC₂.le (hb2.trans hba) hb2 hJ0 hTA h2 hN

/-- **[eq:ratio-general] assembly** over an arbitrary density log `ell1f ≥ l`
(shared by `ζ` and `L(s, χ)`). -/
theorem tracesBoundsDG_of_factsDG {ell1f : ℝ → ℝ} (h : FactsDG ell1f D) :
    TracesBoundsDG P (fun T => P.L T / ell1f T) D.aT D.bT D.JT D.trG D.trG2 D.Ncnt where
  tr1 := h.prop_trace
  ratio := ratioD h
  frhat := frhatD h

/-- **[eq:ratio-general] assembly** for `ζ` (`ell1f = ell1`). -/
theorem tracesBoundsD_of_factsD (h : FactsD D) :
    TracesBoundsD P D.aT D.bT D.JT D.trG D.trG2 D.Ncnt :=
  tracesBoundsDG_of_factsDG D h

end ThmD
end Zeta23
