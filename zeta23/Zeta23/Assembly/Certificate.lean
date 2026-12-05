/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/-
Zeta23/Assembly/Certificate.lean — the §6 certificate abstracted over the second moment: for any
zero configuration and window parameters, with the zero-side block/tail inputs as usual, if eventually
tr Ĝ ≥ (1−δ)N  and  ‖Ĝ‖_F² ≤ (κ+δ)N  (every δ > 0), then every count satisfying the fixed-T seam
inequality is eventually at least (2 − κ − ε)N(T,2T)  (every ε > 0).  At κ = 1/λ₁ + λ₁/3 this is the
paper's H(λ₁).  The arithmetic lives entirely in the two moment hypotheses; no prime side, no
zero-counting formula and no explicit formula is consumed here.
-/
import Zeta23.Assembly

open Filter Asymptotics Topology Real RHLinalg

noncomputable section

namespace Zeta23
namespace Assembly

/-! ## Seam-agnostic count certificates (for the multiplicity-aware rank–trace variants:
the zero-side inequality arrives as the hypothesis h0, so the same algebra serves N₀* (seamA),
the c = 2 multiplicity-aware N₀ˢ seam, and the c = 3 N_d seam). -/

/-- Generic count certificate, function-abstract form (serves both c = 2 and c = 3). -/
theorem count_certificate_fn_gen (a_tr a_N a_NII a_B scale κ : ℝ)
    (ha_tr : 0 ≤ a_tr) (hscale : 0 < scale) {N NII tr fr B lower : ℝ → ℝ}
    (hfr0 : ∀ᶠ T in atTop, 0 ≤ fr T)
    (h0 : ∀ᶠ T in atTop,
      a_tr * tr T - fr T - a_N * N T - a_NII * NII T
        - B T * (a_B + 2 * Real.sqrt (fr T) + B T) ≤ scale * lower T)
    (hB0 : ∀ᶠ T in atTop, 0 ≤ B T)
    (hBto : Tendsto B atTop (𝓝 0))
    (hNII_o : NII =o[atTop] N)
    (hNtop : Tendsto N atTop atTop)
    (htrace : ∀ δ > (0:ℝ), ∀ᶠ T in atTop, (1 - δ) * N T ≤ tr T)
    (hfrob : ∀ δ > (0:ℝ), ∀ᶠ T in atTop, fr T ≤ (κ + δ) * N T) :
    EpsLowerBound ((a_tr - a_N - κ) / scale) lower N := by
  intro ε hε
  set δ : ℝ := ε * scale / (a_tr + 4) with hδdef
  have hδ : 0 < δ := div_pos (mul_pos hε hscale) (by linarith)
  have hκδ0 : 0 ≤ κ + δ := by
    by_contra h
    rw [not_le] at h
    obtain ⟨T, hT1, hT2, hT3⟩ :=
      ((hfrob δ hδ).and ((hNtop.eventually_ge_atTop 1).and hfr0)).exists
    have : fr T < 0 := lt_of_le_of_lt hT1 (mul_neg_of_neg_of_pos h (by linarith))
    linarith
  have hot := err_isLittleO (N := N) (R₁ := fun _ => 0) (R₂ := fun _ => 0)
    (NII := NII) (B := B) (cl := fun _ => κ + δ) (K := κ + δ)
    hNtop (isLittleO_zero _ _) (isLittleO_zero _ _) hNII_o hBto
    (Eventually.of_forall fun _ => ⟨hκδ0, le_rfl⟩)
  have hNII_ex : ∀ᶠ T in atTop, (a_NII - 3) * NII T ≤ δ * N T := by
    have hpos : 0 < |a_NII - 3| + 1 := by positivity
    filter_upwards [hNII_o.def (div_pos hδ hpos), hNtop.eventually_ge_atTop 0] with T h hN0
    simp only [Real.norm_eq_abs, abs_of_nonneg hN0] at h
    have h1 : (a_NII - 3) * NII T ≤ |a_NII - 3| * |NII T| := by
      rw [← abs_mul]; exact le_abs_self _
    have h2 : |a_NII - 3| * |NII T| ≤ (|a_NII - 3| + 1) * |NII T| :=
      mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    have h3 : (|a_NII - 3| + 1) * |NII T| ≤ δ * N T := by
      have := mul_le_mul_of_nonneg_left h hpos.le
      rwa [← mul_assoc, mul_div_cancel₀ _ hpos.ne'] at this
    linarith
  have hB_ex : ∀ᶠ T in atTop, (a_B - 4) * B T ≤ δ * N T := by
    have hB1 : ∀ᶠ T in atTop, B T ≤ 1 :=
      hBto.eventually (eventually_le_nhds (show (0:ℝ) < 1 by norm_num))
    filter_upwards [hB1, hB0, hNtop.eventually_ge_atTop ((|a_B - 4| + 1) / δ)] with T h1 h0 hN
    have h2 : |a_B - 4| + 1 ≤ δ * N T := by rwa [div_le_iff₀ hδ, mul_comm] at hN
    have h3 : (a_B - 4) * B T ≤ |a_B - 4| * 1 := by
      calc (a_B - 4) * B T ≤ |a_B - 4| * B T := mul_le_mul_of_nonneg_right (le_abs_self _) h0
        _ ≤ |a_B - 4| * 1 := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
    linarith
  have hmain : ∀ᶠ T in atTop, ((a_tr - a_N - κ) / scale - ε) * N T ≤ lower T := by
    filter_upwards [h0, hB0, htrace δ hδ, hfrob δ hδ, hot.def hδ, hNII_ex, hB_ex,
      hNtop.eventually_ge_atTop 0] with T hA hB₀ htr hfr hhot hnii hb hN0
    simp only [Real.norm_eq_abs, mul_zero, zero_add, add_zero, abs_of_nonneg hN0] at hhot
    have hhot' : 3 * NII T + B T * (4 + 2 * Real.sqrt ((κ + δ) * N T) + B T) ≤ δ * N T :=
      (le_abs_self _).trans hhot
    have hsq : Real.sqrt (fr T) ≤ Real.sqrt ((κ + δ) * N T) := Real.sqrt_le_sqrt hfr
    have hBsq : B T * Real.sqrt (fr T) ≤ B T * Real.sqrt ((κ + δ) * N T) :=
      mul_le_mul_of_nonneg_left hsq hB₀
    have htr' : a_tr * ((1 - δ) * N T) ≤ a_tr * tr T := mul_le_mul_of_nonneg_left htr ha_tr
    have hδeq : (a_tr + 4) * δ = ε * scale := by
      simp only [hδdef]; exact mul_div_cancel₀ _ (by linarith)
    have hscale_le : ((a_tr - a_N - κ) - ε * scale) * N T ≤ scale * lower T := by
      nlinarith [hA, htr', hfr, hhot', hnii, hb, hBsq, hδeq]
    have hdiv : ((a_tr - a_N - κ) / scale - ε) * scale = (a_tr - a_N - κ) - ε * scale := by
      field_simp
    nlinarith [hscale_le, hdiv, hscale]
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp hmain
  exact ⟨T₀, fun T hT => hT₀ T hT⟩

/-- Parameterized count certificate for any `ZeroConfig` and `Params` (serves both `c = 2`
with `(4, 2, 3, 4, 1)` and `c = 3` with `(6, 3, 5, 6, 2)`). -/
theorem count_certificate_gen (a_tr a_N a_NII a_B scale : ℝ) (ha_tr : 0 ≤ a_tr) (hscale : 0 < scale)
    (Z : ZeroConfig) (P : Params) (κ : ℝ) (lower : ℝ → ℝ) (θ₀ : ℝ → ℝ)
    (h0 : ∀ᶠ T in atTop, a_tr * rtrace (P.hat T (Z.Gz P T)) - frobSq (P.hat T (Z.Gz P T))
      - a_N * (Z.N T (2 * T) : ℝ) - a_NII * (NII Z T : ℝ)
      - θ₀ T / (P.a T * P.L T)
          * (a_B + 2 * Real.sqrt (frobSq (P.hat T (Z.Gz P T))) + θ₀ T / (P.a T * P.L T))
      ≤ scale * lower T)
    (hB0 : ∀ᶠ T in atTop, 0 ≤ θ₀ T / (P.a T * P.L T))
    (hBto : Tendsto (fun T => θ₀ T / (P.a T * P.L T)) atTop (𝓝 0))
    (hNII_o : (fun T => (NII Z T : ℝ)) =o[atTop] (fun T => (Z.N T (2 * T) : ℝ)))
    (hNtop : Tendsto (fun T => (Z.N T (2 * T) : ℝ)) atTop atTop)
    (htrace : ∀ δ > (0:ℝ), ∀ᶠ T in atTop,
      (1 - δ) * (Z.N T (2 * T) : ℝ) ≤ rtrace (P.hat T (Z.Gz P T)))
    (hfrob : ∀ δ > (0:ℝ), ∀ᶠ T in atTop,
      frobSq (P.hat T (Z.Gz P T)) ≤ (κ + δ) * (Z.N T (2 * T) : ℝ)) :
    EpsLowerBound ((a_tr - a_N - κ) / scale) lower (fun T => (Z.N T (2 * T) : ℝ)) :=
  count_certificate_fn_gen a_tr a_N a_NII a_B scale κ ha_tr hscale
    (Eventually.of_forall fun _ => frobSq_nonneg _)
    h0 hB0 hBto hNII_o hNtop htrace hfrob

/-- H-RvM for any `ZeroConfig` ⇒ `Z.N 0 T → ∞` (via `N(0,T) ≥ N(T/2,T)`). -/
lemma tendsto_N_zero_atTop (Z : ZeroConfig) (hR : RiemannVonMangoldt Z) :
    Tendsto (fun T => (Z.N 0 T : ℝ)) atTop atTop := by
  have h1 : Tendsto (fun T : ℝ => (Z.N (T / 2) (2 * (T / 2)) : ℝ)) atTop atTop :=
    (tendsto_N_atTop Z hR).comp (tendsto_id.atTop_div_const two_pos)
  refine tendsto_atTop_mono' _ ?_ h1
  filter_upwards [eventually_ge_atTop (0:ℝ)] with T hT
  have hsplit := N_add Z (a := 0) (b := T / 2) (c := T) (by linarith) (by linarith)
  rw [show 2 * (T / 2) = T by ring]
  exact_mod_cast hsplit ▸ Nat.le_add_left _ _

/-- Generic dyadic-to-cumulative summation for an interval-additive count `f` against `Z.N`. -/
theorem cumulative_of_dyadic_zeroConfig (Z : ZeroConfig) (hR : RiemannVonMangoldt Z)
    {c : ℝ} {f : ℝ → ℝ → ℕ}
    (hf_add : ∀ a b d : ℝ, a ≤ b → b ≤ d → f a d = f a b + f b d)
    (h : DyadicLowerBound (c) (fun T => f T (2 * T)) (fun T => Z.N T (2 * T))) :
    DyadicLowerBound (c) (fun T => f 0 T) (fun T => Z.N 0 T) :=
  dyadic (f := fun a b => (f a b : ℝ)) (g := fun a b => (Z.N a b : ℝ)) (c := c)
    (fun a b d hab hbd => by exact_mod_cast hf_add a b d hab hbd)
    (fun a b d hab hbd => by exact_mod_cast N_add Z hab hbd)
    (fun _ _ => Nat.cast_nonneg _) (fun _ _ => Nat.cast_nonneg _)
    (tendsto_N_zero_atTop Z hR) h

end Assembly
end Zeta23
