/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import Zeta23.ThmD.AssemblyD
import Zeta23.ThmD.ParamsD

noncomputable section

open Filter Asymptotics Topology Real
open RHLinalg

namespace Zeta23
namespace ThmD

open Assembly

/-- Common `o(N)` package for Theorem D moment endgames (shared by ζ and L(s,χ), c = 2 and c = 3). -/
lemma thmD_moment_o (Z : ZeroConfig) (P : Params) (hP : P.Valid) (hlam : P.lam < 1)
    {aT cT θ₀ : ℝ → ℝ} {C₁ C₂ c : ℝ} (hC₁ : 0 < C₁) (hc0 : 0 < c)
    (hc : Tendsto cT atTop (𝓝 c)) (ha : ∀ᶠ T in atTop, 1 / 2 ≤ aT T ∧ aT T ≤ 1)
    (hθnn : ∀ᶠ T in atTop, 0 ≤ θ₀ T)
    (hθ₀ : ∃ C : ℝ, ∀ᶠ T in atTop, θ₀ T ≤ C * l T * T ^ (P.lam / 2 - 1))
    (hNII : ∃ C : ℝ, ∀ᶠ T in atTop, (NII Z T : ℝ) ≤ C * Real.sqrt T * l T)
    (hoTl : ∀ f : ℝ → ℝ, f =o[atTop] (fun T => T * l T) → f =o[atTop] (fun T => (Z.N T (2 * T) : ℝ)))
    (hcalE : Tendsto P.calE atTop (𝓝 0)) :
    let N : ℝ → ℝ := fun T => (Z.N T (2 * T) : ℝ)
    let cinv : ℝ → ℝ := fun T => (cT T)⁻¹
    let R₁ : ℝ → ℝ := fun T => C₁ * Real.sqrt (P.X T) / aT T
    let R₂ : ℝ → ℝ := fun T => C₂ * P.calE T * (cinv T * N T)
    let B : ℝ → ℝ := fun T => θ₀ T / (aT T * P.L T)
    R₁ =o[atTop] N ∧ R₂ =o[atTop] N ∧ (fun T => (NII Z T : ℝ)) =o[atTop] N ∧
      Tendsto B atTop (𝓝 0) ∧ (∀ᶠ T in atTop, 0 ≤ cinv T ∧ cinv T ≤ 2 * c⁻¹) ∧
      (fun T => |cinv T - c⁻¹| * N T) =o[atTop] N := by
  have hlam0 := hP.lam_pos
  have hlam1 : P.lam ≤ 1 := hlam.le
  obtain ⟨Cθ, hθ⟩ := hθ₀
  obtain ⟨CII, hII⟩ := hNII
  set N : ℝ → ℝ := fun T => (Z.N T (2 * T) : ℝ)
  set cinv : ℝ → ℝ := fun T => (cT T)⁻¹
  set R₁ : ℝ → ℝ := fun T => C₁ * Real.sqrt (P.X T) / aT T
  set R₂ : ℝ → ℝ := fun T => C₂ * P.calE T * (cinv T * N T)
  set B : ℝ → ℝ := fun T => θ₀ T / (aT T * P.L T)
  have hcinv_to : Tendsto cinv atTop (𝓝 c⁻¹) := hc.inv₀ hc0.ne'
  have o1 : R₁ =o[atTop] N :=
    isLittleO_sqrtX_div_a P hP hlam1 hC₁ (ha.mono fun _ h => h.1) (fun hf => hoTl _ hf)
  have hcinv_bd : ∀ᶠ T in atTop, 0 ≤ cinv T ∧ cinv T ≤ 2 * c⁻¹ := by
    have hcpos : (0:ℝ) < c⁻¹ := inv_pos.mpr hc0
    filter_upwards [hcinv_to.eventually (eventually_ge_nhds hcpos),
      hcinv_to.eventually (eventually_le_nhds (show c⁻¹ < 2 * c⁻¹ by linarith))] with T h1 h2
    exact ⟨h1, h2⟩
  have hcinvO : cinv =O[atTop] (fun _ => (1:ℝ)) := by
    refine isBigO_one_of_abs_le (C := 2 * c⁻¹) ?_
    filter_upwards [hcinv_bd] with T h
    rw [abs_of_nonneg h.1]; exact h.2
  have o2 : R₂ =o[atTop] N := by
    have hcE0 : Tendsto (fun T => C₂ * P.calE T) atTop (𝓝 0) := by simpa using hcalE.const_mul C₂
    have i1 : (fun T => cinv T * N T) =O[atTop] N := by simpa using hcinvO.mul (isBigO_refl N atTop)
    exact ((((isLittleO_one_iff ℝ).2 hcE0).mul_isBigO i1).congr_left fun _ => rfl).congr_right
      fun _ => by simp
  have o3 : (fun T => (NII Z T : ℝ)) =o[atTop] N :=
    isLittleO_NII_of Z ⟨CII, hII⟩ hoTl
  have o4 : Tendsto B atTop (𝓝 0) :=
    tendsto_theta_div_aL P hP hlam1 (ha.mono fun _ h => h.1) hθnn ⟨Cθ, hθ⟩
  have o6 : (fun T => |cinv T - c⁻¹| * N T) =o[atTop] N :=
    isLittleO_of_tendsto_zero_mul (by simpa using (hcinv_to.sub_const c⁻¹).abs)
  exact ⟨o1, o2, o3, o4, hcinv_bd, o6⟩

/-- Unified `c`-parameterized moment endgame (covers both `c = 2` with `(4, 2, 3, 4, 1)` and `c = 3`
with `(6, 3, 5, 6, 2)`, for both `ζ` and `L(s, χ)`). -/
theorem thmD_moment_core (a_tr a_N a_NII a_B scale : ℝ) (ha_tr : 0 ≤ a_tr) (hscale : 0 < scale)
    (Z : ZeroConfig) (P : Params) (hP : P.Valid) (hlam : P.lam < 1)
    {aT cT trG trG2 θ₀ lower : ℝ → ℝ}
    (hTr1 : EvBound (fun T => trG T - aT T * P.L T * (Z.N T (2 * T) : ℝ))
      (fun T => P.L T * Real.sqrt (P.X T)))
    (hFr2 : EvBound (fun T => max (trG2 T / (aT T * P.L T) ^ 2 - (cT T)⁻¹ * (Z.N T (2 * T) : ℝ)) 0)
      (fun T => P.calE T * ((cT T)⁻¹ * (Z.N T (2 * T) : ℝ))))
    {c : ℝ} (hc0 : 0 < c) (hc : Tendsto cT atTop (𝓝 c))
    (ha : ∀ᶠ T in atTop, 1 / 2 ≤ aT T ∧ aT T ≤ 1)
    (hθnn : ∀ᶠ T in atTop, 0 ≤ θ₀ T)
    (hθ₀ : ∃ C : ℝ, ∀ᶠ T in atTop, θ₀ T ≤ C * l T * T ^ (P.lam / 2 - 1))
    (hNII : ∃ C : ℝ, ∀ᶠ T in atTop, (NII Z T : ℝ) ≤ C * Real.sqrt T * l T)
    (hNtop : Tendsto (fun T => (Z.N T (2 * T) : ℝ)) atTop atTop)
    (hoTl : ∀ f : ℝ → ℝ, f =o[atTop] (fun T => T * l T) → f =o[atTop] (fun T => (Z.N T (2 * T) : ℝ)))
    (hcalE : Tendsto P.calE atTop (𝓝 0))
    (hSeam : ∀ᶠ T in atTop,
      a_tr * ((aT T * P.L T)⁻¹ * trG T) - ((aT T * P.L T)⁻¹) ^ 2 * trG2 T
        - a_N * (Z.N T (2 * T) : ℝ) - a_NII * (NII Z T : ℝ)
        - (θ₀ T / (aT T * P.L T))
            * (a_B + 2 * Real.sqrt (((aT T * P.L T)⁻¹) ^ 2 * trG2 T) + θ₀ T / (aT T * P.L T))
        ≤ scale * lower T) :
    EpsLowerBound ((a_tr - a_N - c⁻¹) / scale) lower (fun T => (Z.N T (2 * T) : ℝ)) := by
  intro ε hε
  have hlam0 := hP.lam_pos
  obtain ⟨C₁, hC₁, T₁, htr1⟩ := hTr1
  obtain ⟨C₂, _, T₂, hfr2⟩ := hFr2
  set N : ℝ → ℝ := fun T => (Z.N T (2 * T) : ℝ)
  set cinv : ℝ → ℝ := fun T => (cT T)⁻¹
  set R₁ : ℝ → ℝ := fun T => C₁ * Real.sqrt (P.X T) / aT T
  set R₂ : ℝ → ℝ := fun T => C₂ * P.calE T * (cinv T * N T)
  set B : ℝ → ℝ := fun T => θ₀ T / (aT T * P.L T)
  set err : ℝ → ℝ := fun T => (a_tr * R₁ T + R₂ T + a_NII * (NII Z T : ℝ)
      + B T * (a_B + 2 * Real.sqrt (cinv T * N T + R₂ T) + B T)) + |cinv T - c⁻¹| * N T
  obtain ⟨o1, o2, o3, o4, hcinv_bd, o6⟩ :=
    thmD_moment_o Z P hP hlam (C₂ := C₂) hC₁ hc0 hc ha hθnn hθ₀ hNII hoTl hcalE
  have hmain : ∀ᶠ T in atTop, (a_tr - a_N - c⁻¹) * N T - err T ≤ scale * lower T := by
    filter_upwards [hSeam, hθnn, ha, eventually_ge_atTop T₁, eventually_ge_atTop T₂, eventually_l_pos]
      with T hA hθ0 ha2 hT₁ hT₂ hl
    have hapos' : 0 < aT T := by linarith [ha2.1]
    have hLpos : 0 < P.L T := by simp only [Params.L]; positivity
    have htr : |(aT T * P.L T)⁻¹ * trG T - N T| ≤ R₁ T :=
      trGhat_sub_N_le hapos' hLpos (htr1 T hT₁)
    have hfrb : ((aT T * P.L T)⁻¹) ^ 2 * trG2 T ≤ cinv T * N T + R₂ T := by
      have h := hfr2 T hT₂; simp only at h; rw [← mul_assoc] at h
      have h1 := le_trans (le_trans (le_max_left _ 0) (le_abs_self _)) h
      have e : ((aT T * P.L T)⁻¹) ^ 2 * trG2 T = trG2 T / (aT T * P.L T) ^ 2 := by
        rw [inv_pow, div_eq_inv_mul]
      rw [e]; linarith
    have h := count_lower_moment_gen (R₁ := R₁ T) ha_tr (div_nonneg hθ0 (mul_pos hapos' hLpos).le) hA
      (by linarith [(abs_le.mp htr).1]) hfrb
    have hcd : (a_tr - a_N - c⁻¹) * N T - |cinv T - c⁻¹| * N T ≤ (a_tr - a_N - cinv T) * N T := by
      have := mul_le_mul_of_nonneg_right (le_abs_self (cinv T - c⁻¹)) (Nat.cast_nonneg (Z.N T (2 * T)))
      linarith
    linarith
  have o5 := err_isLittleO hNtop o1 o2 o3 o4 hcinv_bd
  have oB : B =o[atTop] N := by
    refine ((isLittleO_one_iff ℝ).2 o4).trans_isBigO (IsBigO.of_bound 1 ?_)
    filter_upwards [hNtop.eventually_ge_atTop 1] with T h1
    rw [norm_one, Real.norm_eq_abs, abs_of_nonneg (by linarith), one_mul]; exact h1
  have o5' : (fun T => a_tr * R₁ T + R₂ T + a_NII * (NII Z T : ℝ)
      + B T * (a_B + 2 * Real.sqrt (cinv T * N T + R₂ T) + B T)) =o[atTop] N :=
    (o5.add (((o1.const_mul_left (a_tr - 4)).add (o3.const_mul_left (a_NII - 3))).add
      (oB.const_mul_left (a_B - 4)))).congr_left fun _ => by ring
  obtain ⟨T₀, hT₀⟩ := eps_form_of_isLittleO hmain (Eventually.of_forall fun _ => Nat.cast_nonneg _)
    (o5'.add o6) (ε * scale) (mul_pos hε hscale)
  refine ⟨T₀, fun T hT => ?_⟩
  have h1 : (a_tr - a_N - c⁻¹ - ε * scale) * N T ≤ scale * lower T := hT₀ T hT
  have hmul : scale * (((a_tr - a_N - c⁻¹) / scale - ε) * N T)
      = (a_tr - a_N - c⁻¹ - ε * scale) * N T := by field_simp
  exact le_of_mul_le_mul_left (hmul.symm ▸ h1) hscale

/-- Shared Seam-A transfer on `P.atD T` (reused by `thmD_abstract`, `thmDChi_abstract`,
`ThmD/Mult`, and `ThmDE/Mult`). -/
theorem eventually_atD_of_seam (Z : ZeroConfig) (P : Params) (hP : P.Valid)
    {aT trG trG2 θ₀ : ℝ → ℝ}
    (ha : ∀ᶠ T in atTop, 1 / 2 ≤ aT T ∧ aT T ≤ 1)
    (hrt : ∀ᶠ T in atTop, rtrace ((P.atD T).hat T (Z.Gz (P.atD T) T)) = (aT T * P.L T)⁻¹ * trG T)
    (hfr : ∀ᶠ T in atTop, frobSq ((P.atD T).hat T (Z.Gz (P.atD T) T)) = ((aT T * P.L T)⁻¹) ^ 2 * trG2 T)
    (hida : ∀ᶠ T in atTop, (P.atD T).a T = aT T)
    {c kN kNII : ℝ} {rhs : ℝ → ℝ}
    (hseam : ∀ᶠ T in atTop, 0 ≤ T → 0 < (P.atD T).a T → 0 < (P.atD T).L T →
      c * rtrace ((P.atD T).hat T (Z.Gz (P.atD T) T)) - frobSq ((P.atD T).hat T (Z.Gz (P.atD T) T))
        - kN * (Z.N T (2 * T) : ℝ) - kNII * (NII Z T : ℝ)
        - θ₀ T / ((P.atD T).a T * (P.atD T).L T) *
            (c + 2 * Real.sqrt (frobSq ((P.atD T).hat T (Z.Gz (P.atD T) T)))
              + θ₀ T / ((P.atD T).a T * (P.atD T).L T))
        ≤ rhs T) :
    ∀ᶠ T in atTop,
      c * ((aT T * P.L T)⁻¹ * trG T) - ((aT T * P.L T)⁻¹) ^ 2 * trG2 T
        - kN * (Z.N T (2 * T) : ℝ) - kNII * (NII Z T : ℝ)
        - θ₀ T / (aT T * P.L T) *
            (c + 2 * Real.sqrt (((aT T * P.L T)⁻¹) ^ 2 * trG2 T) + θ₀ T / (aT T * P.L T))
        ≤ rhs T := by
  filter_upwards [hseam, hrt, hfr, hida, ha, eventually_ge_atTop (0:ℝ), eventually_l_pos]
    with T hA hrtT hfrT hidaT ha2 hT0 hl
  have hlam0 := hP.lam_pos
  have hA' := hA hT0 (by rw [hidaT]; linarith [ha2.1]) (by simp only [Params.L]; positivity)
  have haL : (P.atD T).a T * (P.atD T).L T = aT T * P.L T := by rw [hidaT]; rfl
  rwa [hrtT, hfrT, haL] at hA'

/-- Shared Seam-A transfer on `P.atD T` for `N₀*` (reused by `thmD_abstract` and `thmDChi_abstract`). -/
lemma eventually_seamA_atD (Z : ZeroConfig) (P : Params) (hP : P.Valid)
    {aT trG trG2 θ₀ : ℝ → ℝ}
    (ha : ∀ᶠ T in atTop, 1 / 2 ≤ aT T ∧ aT T ≤ 1)
    (hBlock : ∀ᶠ T in atTop, BlockInputs Z (P.atD T) T)
    (hTail : ∀ᶠ T in atTop, TailInputs Z (P.atD T) T (θ₀ T))
    (hrt : ∀ᶠ T in atTop, rtrace ((P.atD T).hat T (Z.Gz (P.atD T) T)) = (aT T * P.L T)⁻¹ * trG T)
    (hfr : ∀ᶠ T in atTop, frobSq ((P.atD T).hat T (Z.Gz (P.atD T) T)) = ((aT T * P.L T)⁻¹) ^ 2 * trG2 T)
    (hida : ∀ᶠ T in atTop, (P.atD T).a T = aT T) :
    ∀ᶠ T in atTop,
      4 * ((aT T * P.L T)⁻¹ * trG T) - ((aT T * P.L T)⁻¹) ^ 2 * trG2 T
        - 2 * (Z.N T (2 * T) : ℝ) - 3 * (NII Z T : ℝ)
        - (θ₀ T / (aT T * P.L T))
            * (4 + 2 * Real.sqrt (((aT T * P.L T)⁻¹) ^ 2 * trG2 T) + θ₀ T / (aT T * P.L T))
        ≤ 1 * (Z.N0star T (2 * T) : ℝ) :=
  eventually_atD_of_seam Z P hP ha hrt hfr hida
    (hBlock.and hTail |>.mono fun _ ⟨hBl, hTl⟩ hT0 ha' hL' => by
      simpa only [one_mul] using seamA hT0 hBl hTl ha' hL')

section Star

/-- Shared concrete-D inputs consumed by both the ζ (`ThmD`) and Dirichlet (`ThmDE`) endgames. -/
structure ConcreteDSetupG (Z : ZeroConfig) (P : Params) (lam1f aT bT JT trG trG2 : ℝ → ℝ) :
    Prop where
  hTr : TracesBoundsDG P lam1f aT bT JT trG trG2 (fun T => (Z.N T (2 * T) : ℝ))
  hc : Tendsto (fun T => cRatio (lam1f T) (aT T) (bT T) (JT T)) atTop (𝓝 (cStar P.lam))
  hc0 : 0 < cStar P.lam
  ha : ∀ᶠ T in atTop, 1 / 2 ≤ aT T ∧ aT T ≤ 1
  hBlock : ∀ᶠ T in atTop, BlockInputs Z (P.atD T) T
  hTailPack : ∃ θ₀ : ℝ → ℝ,
    (∀ᶠ T in atTop, TailInputs Z (P.atD T) T (θ₀ T)) ∧
      ∃ C : ℝ, ∀ᶠ T in atTop, θ₀ T ≤ C * l T * T ^ (P.lam / 2 - 1)
  hNII : ∃ C : ℝ, ∀ᶠ T in atTop, (NII Z T : ℝ) ≤ C * Real.sqrt T * l T
  hrt : ∀ᶠ T in atTop,
    rtrace ((P.atD T).hat T (Z.Gz (P.atD T) T)) = (aT T * P.L T)⁻¹ * trG T
  hfr : ∀ᶠ T in atTop,
    frobSq ((P.atD T).hat T (Z.Gz (P.atD T) T)) = ((aT T * P.L T)⁻¹) ^ 2 * trG2 T
  hida : ∀ᶠ T in atTop, (P.atD T).a T = aT T
  hcalE : Tendsto P.calE atTop (𝓝 0)

/-- Generic `N₀*` Theorem-D endgame from `ConcreteDSetupG`, shared by `ζ` and `L(s, χ)`. -/
theorem ConcreteDSetupG.thmD_lam {Z : ZeroConfig} {P : Params} {lam1f aT bT JT trG trG2 : ℝ → ℝ}
    (S : ConcreteDSetupG Z P lam1f aT bT JT trG trG2) (hP : P.Valid) (hlam : P.lam < 1)
    (hNtop : Tendsto (fun T => (Z.N T (2 * T) : ℝ)) atTop atTop)
    (hoTl : ∀ f : ℝ → ℝ, f =o[atTop] (fun T => T * l T) →
      f =o[atTop] (fun T => (Z.N T (2 * T) : ℝ))) :
    DyadicLowerBound (2 - (cStar P.lam)⁻¹)
      (fun T => Z.N0star T (2 * T)) (fun T => Z.N T (2 * T)) := by
  obtain ⟨θ₀, hTail, hθ₀⟩ := S.hTailPack
  have h := thmD_moment_core 4 2 3 4 1 (by norm_num) (by norm_num) Z P hP hlam S.hTr.tr1
    S.hTr.frhat S.hc0 S.hc S.ha (hTail.mono fun _ h => h.theta_nonneg) hθ₀ S.hNII hNtop hoTl
    S.hcalE (eventually_seamA_atD Z P hP S.ha S.hBlock hTail S.hrt S.hfr S.hida)
  simpa only [show (4 - 2 - (cStar P.lam)⁻¹) / 1 = 2 - (cStar P.lam)⁻¹ by ring] using h

end Star

end ThmD
end Zeta23

end
