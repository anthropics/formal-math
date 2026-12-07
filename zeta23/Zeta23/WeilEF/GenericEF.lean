/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/-
Zeta23/WeilEF/GenericEF.lean — Shared contour & full-line engine for explicit formulas.

Unifies:
  * `Zeta23/WeilEF/{Contour,Horizontal,FullLine,FullLineAssembly}.lean` (ζ, poles `{0, 1}`),
  * `Zeta23/ThmE/{ContourChi,HorizontalChi,FullLineChiProof,FullLineChiFold,FullLineChiAssembly}.lean`
    (primitive χ, poles `∅`, dual character on left vertical),
  * `Zeta23/XiPrime/ExplicitFormula/{Contour,FullLine}.lean` (entire `f`, poles `∅`).
-/
import Zeta23.WeilEF.VerticalLine
import Zeta23.RvM.CountByIntegral

noncomputable section

namespace Zeta23
namespace WeilEF

open Complex Topology Filter Set MeasureTheory

/-! ## §1. Hfn majorants and generic integrability -/

/-- `H(σ+it)` as a paper Fourier transform at `t + i(1/2 − σ)`. -/
theorem Hfn_apply (k : ℝ → ℂ) (σ t : ℝ) :
    Hfn k ((σ : ℂ) + t * I) = paperFT k ((t : ℂ) + ((1 / 2 - σ : ℝ) : ℂ) * I) := by
  unfold Hfn; congr 1; apply Complex.ext <;> simp

/-- **Uniform decay of H on the strip `−1 ≤ re ≤ 2`**: `‖H(σ+it)‖ ≤ C_k/(1+t²)`. -/
theorem norm_Hfn_le {k : ℝ → ℂ} (hk : ContDiff ℝ 2 k) (hkc : HasCompactSupport k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ σ t : ℝ, -1 ≤ σ → σ ≤ 2 → ‖Hfn k ((σ : ℂ) + t * I)‖ ≤ C / (1 + t ^ 2) := by
  obtain ⟨Λ₁, hΛ₁⟩ := Zeta23.EF.exists_abs_le_of_hasCompactSupport hkc
  set B : ℝ := max Λ₁ 0
  have hsupp : ∀ u, k u ≠ 0 → |u| ≤ B := fun u hu => (hΛ₁ u hu).trans (le_max_left _ _)
  have hI1 : 0 ≤ ∫ u, ‖k u‖ := integral_nonneg fun _ => norm_nonneg _
  have hI2 : 0 ≤ ∫ u, ‖deriv (deriv k) u‖ := integral_nonneg fun _ => norm_nonneg _
  set A : ℝ := Real.exp (3 / 2 * B) * ((∫ u, ‖k u‖) + ∫ u, ‖deriv (deriv k) u‖)
  refine ⟨2 * A, by positivity, fun σ t hσ1 hσ2 => ?_⟩
  rw [Hfn_apply]
  set z : ℂ := (t : ℂ) + ((1 / 2 - σ : ℝ) : ℂ) * I
  have hexp : Real.exp (|z.im| * B) ≤ Real.exp (3 / 2 * B) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (by simp only [z, add_im, ofReal_im, mul_im, ofReal_re, I_re, I_im, mul_zero, mul_one,
        zero_add, add_zero, abs_le]; constructor <;> linarith) (le_max_right _ _))
  have hzn : |t| ≤ ‖z‖ := by simpa [z] using Complex.abs_re_le_norm z
  by_cases ht : |t| ≤ 1
  · calc ‖paperFT k z‖ ≤ Real.exp (|z.im| * B) * ∫ u, ‖k u‖ :=
          Zeta23.norm_paperFT_le (hk.continuous.integrable_of_hasCompactSupport hkc) hsupp z
      _ ≤ Real.exp (3 / 2 * B) * ∫ u, ‖k u‖ := by gcongr
      _ ≤ A := by dsimp [A]; nlinarith [Real.exp_pos (3 / 2 * B)]
      _ ≤ 2 * A / (1 + t ^ 2) := by
          rw [le_div_iff₀ (by positivity)]
          nlinarith [show t ^ 2 ≤ 1 by rw [← sq_abs]; nlinarith [abs_nonneg t], show 0 ≤ A by positivity]
  · push Not at ht
    have hzsq : t ^ 2 ≤ ‖z‖ ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hzn 2
    have ht1 : 1 ≤ t ^ 2 := by rw [← sq_abs]; nlinarith
    calc ‖paperFT k z‖ ≤ Real.exp (|z.im| * B) * (∫ u, ‖deriv (deriv k) u‖) / ‖z‖ ^ 2 :=
          Zeta23.norm_paperFT_le_div hk hsupp (fun h => by rw [h, norm_zero] at hzn; linarith)
      _ ≤ Real.exp (3 / 2 * B) * (∫ u, ‖deriv (deriv k) u‖) / t ^ 2 := by gcongr
      _ ≤ A / t ^ 2 := by gcongr; dsimp [A]; nlinarith [Real.exp_pos (3 / 2 * B)]
      _ ≤ 2 * A / (1 + t ^ 2) := by rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [show 0 ≤ A by positivity]

/-- `H` is continuous along vertical lines. -/
theorem continuous_Hfn_line {k : ℝ → ℂ} (hk : ContDiff ℝ 2 k) (hkc : HasCompactSupport k) (σ : ℝ) :
    Continuous (fun t : ℝ => Hfn k ((σ : ℂ) + t * I)) :=
  (differentiable_Hfn hk hkc).continuous.comp (by fun_prop)

theorem one_sub_cast (c t : ℝ) : (1 : ℂ) - c - t * I = ((1 - c : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * I := by
  push_cast; ring

/-- Continuity of the reflected weight `t ↦ H(1 − c − it)`. -/
theorem continuous_Hfn_reflect {k : ℝ → ℂ} (hk : ContDiff ℝ 2 k) (hkc : HasCompactSupport k) (c : ℝ) :
    Continuous (fun t : ℝ => Hfn k (1 - c - t * I)) := by
  convert (continuous_Hfn_line hk hkc (1 - c)).comp continuous_neg using 1
  funext t; simp [one_sub_cast]

/-- Elementary: `log(2+x) ≤ 5 (1+x²)^{1/4}` for `x ≥ 0`. -/
theorem log_two_add_le {x : ℝ} (hx : 0 ≤ x) : Real.log (2 + x) ≤ 5 * (1 + x ^ 2) ^ (1 / 4 : ℝ) := by
  have h1 : Real.log (2 + x) ≤ 2 * (2 + x) ^ (1 / 2 : ℝ) := by
    have := Real.log_le_rpow_div (show (0:ℝ) ≤ 2 + x by linarith) (show (0:ℝ) < 1 / 2 by norm_num); linarith
  have h2 : (2 + x) ^ (1 / 2 : ℝ) ≤ (5 / 2) * (1 + x ^ 2) ^ (1 / 4 : ℝ) := by
    have h4 : (2 + x) ^ 2 ≤ (5 / 2) ^ 4 * (1 + x ^ 2) := by nlinarith [sq_nonneg (x - 1), sq_nonneg x]
    have h := Real.rpow_le_rpow (by positivity) h4 (show (0:ℝ) ≤ 1 / 4 by norm_num)
    rw [← Real.rpow_natCast (2 + x) 2, ← Real.rpow_mul (by linarith), Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_natCast (5 / 2 : ℝ) 4, ← Real.rpow_mul (by norm_num)] at h
    norm_num [Real.rpow_one] at h; exact h
  linarith

/-- Generic integrability: `(continuous, ≤ C/(1+t²)) × (continuous, ≤ M)` is integrable on ℝ. -/
theorem integrable_decay_mul_bdd {φ ψ : ℝ → ℂ} (hφc : Continuous φ) (hψc : Continuous ψ)
    {C : ℝ} (hφ : ∀ t, ‖φ t‖ ≤ C / (1 + t ^ 2)) {M : ℝ} (hψ : ∀ t, ‖ψ t‖ ≤ M) :
    Integrable (fun t => φ t * ψ t) := by
  have hC0 : 0 ≤ C := by simpa using (norm_nonneg (φ 0)).trans (hφ 0)
  refine Integrable.mono' (integrable_inv_one_add_sq.const_mul (C * M))
    (hφc.mul hψc).aestronglyMeasurable (Eventually.of_forall fun t => ?_)
  rw [norm_mul, show C * M * (1 + t ^ 2)⁻¹ = (C / (1 + t ^ 2)) * M by ring]
  exact mul_le_mul (hφ t) (hψ t) (norm_nonneg _) (by positivity)

/-- Generic integrability: `(continuous, ≤ C/(1+t²)) × (continuous, ≤ M log(2+|t|))` is integrable. -/
theorem integrable_decay_mul_log {φ ψ : ℝ → ℂ} (hφc : Continuous φ) (hψc : Continuous ψ)
    {C : ℝ} (hC0 : 0 ≤ C) (hφ : ∀ t, ‖φ t‖ ≤ C / (1 + t ^ 2))
    {M : ℝ} (hM0 : 0 ≤ M) (hψ : ∀ t, ‖ψ t‖ ≤ M * Real.log (2 + |t|)) :
    Integrable (fun t => φ t * ψ t) := by
  refine Integrable.mono' ((integrable_rpow_neg_one_add_norm_sq (E := ℝ) (μ := volume) (r := 3 / 2)
      (by rw [Module.finrank_self]; norm_num)).const_mul (C * (5 * M)))
    (hφc.mul hψc).aestronglyMeasurable (Eventually.of_forall fun t => ?_)
  have hlog : Real.log (2 + |t|) ≤ 5 * (1 + t ^ 2) ^ (1 / 4 : ℝ) := by
    simpa [sq_abs] using log_two_add_le (abs_nonneg t)
  rw [norm_mul, Real.norm_eq_abs, sq_abs, show (-(3 / 2 : ℝ) / 2) = (1 / 4 : ℝ) - 1 by norm_num,
    Real.rpow_sub (by positivity), Real.rpow_one,
    show C * (5 * M) * ((1 + t ^ 2) ^ (1 / 4 : ℝ) / (1 + t ^ 2))
      = (C / (1 + t ^ 2)) * (M * (5 * (1 + t ^ 2) ^ (1 / 4 : ℝ))) by ring]
  exact mul_le_mul (hφ t) ((hψ t).trans (mul_le_mul_of_nonneg_left hlog hM0)) (norm_nonneg _) (by positivity)

/-! ## §2. Generic rectangle identity (with optional poles) -/

/-- **Generic rectangle identity with optional poles `P`**:
`(1/2πi) ∮_{[1−c, c] × [−R, R]} g · f'/f = ∑_{ρ ∈ Z} ord_ρ(f)·g(ρ) − ∑_{p ∈ P} m(p)·g(p)`. -/
theorem rectangle_identity_of {f g : ℂ → ℂ} {c R : ℝ} (hc : 1 - c < c) (hR : 0 ≤ R)
    {Zset : Set ℂ} {P : Finset ℂ} (m : ℂ → ℕ)
    (hPint : ∀ p ∈ P, 1 - c < p.re ∧ p.re < c ∧ -R < p.im ∧ p.im < R)
    (hPnotZ : ∀ p ∈ P, p ∉ Zset)
    (hfin : {ρ : ℂ | ρ ∈ Zset ∧ -R < ρ.im ∧ ρ.im ≤ R}.Finite)
    (hf : AnalyticOnNhd ℂ f (Rectangle (((1 - c : ℝ) : ℂ) - R * I) ((c : ℝ) + R * I) \ (P : Set ℂ)))
    (hg : Differentiable ℂ g)
    (hZ : ∀ s, s ∉ P → (f s = 0 ↔ s ∈ Zset))
    (hstrip : ∀ ρ ∈ Zset, 1 - c < ρ.re ∧ ρ.re < c)
    (hgood : ∀ s : ℂ, (s.im = R ∨ s.im = -R) → 1 - c ≤ s.re → s.re ≤ c → f s ≠ 0)
    (hpole : ∀ p ∈ P, ∃ cp : ℂ, cp ≠ 0 ∧
      Tendsto (fun s => (s - p) ^ m p * f s) (𝓝[≠] p) (𝓝 cp)) :
    ∃ Z : Finset ℂ,
      ((Z : Set ℂ) = {ρ : ℂ | ρ ∈ Zset ∧ -R < ρ.im ∧ ρ.im < R}) ∧
      RectangleIntegral' (fun s => g s * logDeriv f s)
          (((1 - c : ℝ) : ℂ) - R * I) ((c : ℝ) + R * I)
        = (∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℂ) * g ρ)
          - ∑ p ∈ P, (m p : ℂ) * g p := by
  classical
  obtain ⟨z, w, hz, hw, hzre, hzim, hwre, hwim, hre, him, hmem⟩ := rectSetup c R hc.le (by linarith)
  set Z : Finset ℂ := hfin.toFinset with hZdef
  have hZmem : ∀ ρ : ℂ, ρ ∈ Z ↔ ρ ∈ Zset ∧ -R < ρ.im ∧ ρ.im ≤ R := fun ρ => by rw [hZdef, Set.Finite.mem_toFinset]; rfl
  refine ⟨Z, ?_, ?_⟩
  · ext ρ; rw [Finset.mem_coe, hZmem]; simp only [Set.mem_ofPred_eq]
    refine ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, h2, lt_of_le_of_ne h3 fun h =>
      hgood ρ (Or.inl h) (hstrip ρ h1).1.le (hstrip ρ h1).2.le ((hZ ρ (fun hp => hPnotZ ρ hp h1)).mpr h1)⟩,
      fun ⟨h1, h2, h3⟩ => ⟨h1, h2, h3.le⟩⟩
  · rw [← hz, ← hw]
    refine Zeta23.Analytic.rectangleIntegral'_mul_logDeriv_of_poles hre him Z P
      (Finset.disjoint_left.mpr fun ρ hρ hρP => hPnotZ ρ hρP ((hZmem ρ).mp hρ).1)
      (fun p hp => by
        rw [rectangle_mem_nhds_iff, Complex.mem_reProdIm, Set.uIoo_of_le hre, Set.uIoo_of_le him, hzre, hzim, hwre, hwim]
        obtain ⟨h1, h2, h3, h4⟩ := hPint p hp; exact ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩)
      (by rwa [hz, hw]) (fun s _ => hg.analyticAt s) ?_ ?_ ?_ m hpole
    · intro s hs h0
      obtain ⟨⟨hr1, hr2⟩, ⟨_, _⟩⟩ := (hmem s).mp (rectangleBorder_subset_rectangle z w hs)
      simp only [RectangleBorder, Set.mem_union, Complex.mem_reProdIm, Set.mem_singleton_iff,
        hzre, hzim, hwre, hwim] at hs
      have hsP : s ∉ P := fun hp => by
        obtain ⟨h1, h2, h3, h4⟩ := hPint s hp
        rcases hs with ((⟨_, h'⟩ | ⟨h', _⟩) | ⟨_, h'⟩) | ⟨h', _⟩ <;> linarith
      rcases hs with ((⟨_, h'⟩ | ⟨h', _⟩) | ⟨_, h'⟩) | ⟨h', _⟩
      · exact hgood s (Or.inr h') hr1 hr2 h0
      · linarith [(hstrip s ((hZ s hsP).mp h0)).1]
      · exact hgood s (Or.inl h') hr1 hr2 h0
      · linarith [(hstrip s ((hZ s hsP).mp h0)).2]
    · rintro s ⟨hsrect, hsP⟩
      have hsP' : s ∉ P := by simpa using hsP
      obtain ⟨⟨hr1, hr2⟩, ⟨hi1, hi2⟩⟩ := (hmem s).mp hsrect
      rw [hZmem]
      exact ⟨fun h0 => ⟨(hZ s hsP').mp h0, lt_of_le_of_ne hi1 fun h => hgood s (Or.inr h.symm) hr1 hr2 h0, hi2⟩,
        fun ⟨h1, _, _⟩ => (hZ s hsP').mpr h1⟩
    · intro ρ hρ
      obtain ⟨h1, h2, h3⟩ := (hZmem ρ).mp (Finset.mem_coe.mp hρ)
      exact (hmem ρ).mpr ⟨⟨(hstrip ρ h1).1.le, (hstrip ρ h1).2.le⟩, h2.le, h3⟩

/-- **Pole-free rectangle identity for entire `f`**: derives finiteness of zeros in the rectangle
automatically from `finite_zeros_rectangle`. -/
theorem rectangle_identity_entire {f g : ℂ → ℂ} (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    {c R : ℝ} (hc : 1 - c < c) (hR : 0 ≤ R) {Zset : Set ℂ} (hZ : ∀ s, f s = 0 ↔ s ∈ Zset)
    (hstrip : ∀ ρ ∈ Zset, 1 - c < ρ.re ∧ ρ.re < c)
    (hgood : ∀ s : ℂ, (s.im = R ∨ s.im = -R) → 1 - c ≤ s.re → s.re ≤ c → f s ≠ 0) :
    ∃ Z : Finset ℂ,
      ((Z : Set ℂ) = {ρ : ℂ | ρ ∈ Zset ∧ -R < ρ.im ∧ ρ.im < R}) ∧
      RectangleIntegral' (fun s => g s * logDeriv f s)
          (((1 - c : ℝ) : ℂ) - R * I) ((c : ℝ) + R * I)
        = ∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℂ) * g ρ := by
  obtain ⟨z, w, _, _, hzre, _, _, _, _, _, hmem⟩ := rectSetup c R hc.le (by linarith)
  have hfin : {ρ : ℂ | ρ ∈ Zset ∧ -R < ρ.im ∧ ρ.im ≤ R}.Finite :=
    (Zeta23.Analytic.finite_zeros_rectangle (fun s _ => hf.analyticAt s)
      (rectangleBorder_subset_rectangle z w (Or.inl (Or.inl (Or.inl ⟨Set.left_mem_uIcc, rfl⟩))))
      (fun h0 => by linarith [(hstrip z ((hZ z).mp h0)).1])).subset fun ρ ⟨h1, h2, h3⟩ =>
        ⟨(hmem ρ).mpr ⟨⟨(hstrip ρ h1).1.le, (hstrip ρ h1).2.le⟩, h2.le, h3⟩, (hZ ρ).mpr h1⟩
  obtain ⟨Z, hZcoe, hrect⟩ := rectangle_identity_of (P := ∅) (m := fun _ => 0) hc hR
    (by simp) (by simp) hfin (fun s _ => hf.analyticAt s) hg (fun s _ => hZ s) hstrip hgood (by simp)
  exact ⟨Z, hZcoe, by simpa using hrect⟩

/-! ## §3. Generic horizontal-side vanishing, vertical fold, and full-line limit -/

/-- **Generic horizontal-side vanishing**: if `‖logDeriv f s‖ ≤ K · log²(A · (j + j₀ + 3))` on
`Im s = ±R j, 1−c ≤ Re s ≤ c` with `1 ≤ A`, `1 ≤ j₀`, `j + j₀ ≤ R j`, and `1−c ≤ c ≤ 2`, then
both horizontal integrals vanish as `j → ∞`. -/
theorem horizontal_vanish_of_log_sq {f : ℂ → ℂ} {k : ℝ → ℂ} (hk : ContDiff ℝ 2 k)
    (hkc : HasCompactSupport k) {c : ℝ} (hc : 1 - c ≤ c) (hc2 : c ≤ 2)
    {K A : ℝ} (hK : 0 ≤ K) (hA : 1 ≤ A) {j₀ : ℕ} (hj₀ : 1 ≤ j₀) {R : ℕ → ℝ}
    (hR : ∀ j : ℕ, (j : ℝ) + j₀ ≤ R j ∧
      ∀ s : ℂ, (s.im = R j ∨ s.im = -R j) → 1 - c ≤ s.re → s.re ≤ c →
        ‖logDeriv f s‖ ≤ K * (Real.log (A * ((j : ℝ) + j₀ + 3))) ^ 2) :
    Tendsto (fun j : ℕ => HIntegral (fun s => Hfn k s * logDeriv f s) (1 - c) c (R j))
        atTop (𝓝 0)
    ∧ Tendsto (fun j : ℕ => HIntegral (fun s => Hfn k s * logDeriv f s) (1 - c) c (-(R j)))
        atTop (𝓝 0) := by
  obtain ⟨CH, hCH0, hH⟩ := norm_Hfn_le hk hkc
  set n : ℕ → ℝ := fun j => (j : ℝ) + j₀
  have hn1 : ∀ j, 1 ≤ n j := fun j => by
    have : (1 : ℝ) ≤ j₀ := by exact_mod_cast hj₀
    dsimp [n]; linarith [Nat.cast_nonneg (α := ℝ) j]
  set Lg : ℕ → ℝ := fun j => Real.log (A * (n j + 3))
  set b : ℕ → ℝ := fun j => CH / (1 + (R j) ^ 2) * (K * Lg j ^ 2) * |c - (1 - c)|
  have hint : ∀ (j : ℕ) (y : ℝ), (y = R j ∨ y = -R j) →
      ‖HIntegral (fun s => Hfn k s * logDeriv f s) (1 - c) c y‖ ≤ b j := fun j y hy =>
    intervalIntegral.norm_integral_le_of_norm_le_const fun x hx => by
      rw [Set.uIoc_of_le hc] at hx
      rw [norm_mul, show (R j) ^ 2 = y ^ 2 by rcases hy with rfl | rfl <;> ring]
      exact mul_le_mul (hH x y (by linarith [hx.1]) (by linarith [hx.2]))
        ((hR j).2 ((x : ℂ) + y * I) (by rcases hy with h | h <;> simp [h])
          (by simpa using hx.1.le) (by simpa using hx.2)) (norm_nonneg _) (by positivity)
  have hntop : Tendsto n atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hb : Tendsto b atTop (𝓝 0) := squeeze_zero
    (g := fun j => (2 * CH * K * |c - (1 - c)|) *
      ((Real.log A) ^ 2 / n j + (Real.log (n j + 3)) ^ 2 / (1 * (n j + 3) + (-3))))
    (fun j => by dsimp [b]; positivity) (fun j => by
    have hn0 : 0 < n j := by linarith [hn1 j]
    have hLg : Lg j ^ 2 ≤ 2 * (Real.log A) ^ 2 + 2 * (Real.log (n j + 3)) ^ 2 := by
      rw [show Lg j = Real.log A + Real.log (n j + 3) from Real.log_mul (by linarith) (by linarith [hn1 j])]
      nlinarith [sq_nonneg (Real.log A - Real.log (n j + 3))]
    have h1 : Lg j ^ 2 / (1 + R j ^ 2) ≤ (2 * (Real.log A) ^ 2 + 2 * (Real.log (n j + 3)) ^ 2) / n j :=
      (div_le_div_of_nonneg_left (sq_nonneg _) hn0 (by nlinarith [(hR j).1, hn1 j])).trans
        (div_le_div_of_nonneg_right hLg hn0.le)
    rw [show (1 : ℝ) * (n j + 3) + (-3) = n j by ring, ← add_div,
      show b j = CH * K * |c - (1 - c)| * (Lg j ^ 2 / (1 + R j ^ 2)) by dsimp [b]; ring]
    exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq (by ring))
    (by
      have hlim := ((hntop.const_div_atTop ((Real.log A) ^ 2)).add
        ((Real.tendsto_pow_log_div_mul_add_atTop 1 (-3) 2 one_ne_zero).comp
          (tendsto_atTop_add_const_right _ (3 : ℝ) hntop))).const_mul (2 * CH * K * |c - (1 - c)|)
      simp only [add_zero, mul_zero] at hlim
      exact hlim)
  exact ⟨squeeze_zero_norm (fun j => hint j (R j) (Or.inl rfl)) hb,
    squeeze_zero_norm (fun j => hint j (-(R j)) (Or.inr rfl)) hb⟩

/-- Generic vertical-side fold: if `L((1-c)+iy) = -L'(c-iy)` and both `L`, `L'` are continuous on
`Re s = c`, then `V_{H·L}(c; -R, R) - V_{H·L}(1-c; -R, R) = I • ∫_{-R}^{R} (H(c+it)·L(c+it) + H(1-c-it)·L'(c+it))`. -/
theorem verticals_fold_of {k : ℝ → ℂ} (hk : ContDiff ℝ 2 k) (hkc : HasCompactSupport k) {c : ℝ}
    {L L' : ℂ → ℂ} (hLc : Continuous (fun t : ℝ => L ((c : ℂ) + t * I)))
    (hL'c : Continuous (fun t : ℝ => L' ((c : ℂ) + t * I)))
    (hLfold : ∀ y : ℝ, L (((1 - c : ℝ) : ℂ) + y * I) = -L' ((c : ℂ) + ((-y : ℝ) : ℂ) * I))
    (R : ℝ) :
    VIntegral (fun s => Hfn k s * L s) c (-R) R - VIntegral (fun s => Hfn k s * L s) (1 - c) (-R) R
      = I • ∫ t in (-R)..R, (Hfn k ((c : ℂ) + t * I) * L ((c : ℂ) + t * I)
          + Hfn k (1 - c - t * I) * L' ((c : ℂ) + t * I)) := by
  have hfold : (∫ y in (-R)..R, Hfn k (((1 - c : ℝ) : ℂ) + y * I) * L (((1 - c : ℝ) : ℂ) + y * I))
      = -∫ t in (-R)..R, Hfn k (1 - c - t * I) * L' ((c : ℂ) + t * I) := by
    simp_rw [fun y : ℝ => show Hfn k (((1 - c : ℝ) : ℂ) + y * I) * L (((1 - c : ℝ) : ℂ) + y * I)
        = -(Hfn k (1 - c - ((-y : ℝ) : ℂ) * I) * L' ((c : ℂ) + ((-y : ℝ) : ℂ) * I)) by
      rw [hLfold y, show Hfn k (((1 - c : ℝ) : ℂ) + y * I) = Hfn k (1 - c - ((-y : ℝ) : ℂ) * I) by congr 1; push_cast; ring]; ring]
    rw [intervalIntegral.integral_neg]
    simpa only [neg_neg] using congrArg Neg.neg (intervalIntegral.integral_comp_neg (a := -R) (b := R)
      (fun t : ℝ => Hfn k (1 - c - t * I) * L' ((c : ℂ) + t * I)))
  dsimp only [VIntegral]
  rw [hfold, ← smul_sub, sub_neg_eq_add]
  exact congrArg (I • ·) (intervalIntegral.integral_add
    ((continuous_Hfn_line hk hkc c).mul hLc |>.intervalIntegrable (-R) R)
    ((continuous_Hfn_reflect hk hkc c).mul hL'c |>.intervalIntegrable (-R) R)).symm

/-- Corners of the rectangle: real and imaginary parts. -/
theorem corner_re_im (c R : ℝ) :
    ((((1 - c : ℝ) : ℂ) - R * I).re = 1 - c) ∧ ((((1 - c : ℝ) : ℂ) - R * I).im = -R) ∧
    ((((c : ℝ) : ℂ) + R * I).re = c) ∧ ((((c : ℝ) : ℂ) + R * I).im = R) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp

/-- `(1/(2πi))·(i·X) = (1/2π)·X`. -/
theorem inv_two_pi_I_mul_I (X : ℂ) :
    (1 / (2 * Real.pi * I) : ℂ) * (I * X) = (1 / (2 * Real.pi) : ℂ) * X := by
  have : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_pos.ne'
  field_simp [I_ne_zero]

/-- Generic rectangle-to-full-line limit: given rectangle integrals `RectangleIntegral' f`
equaling `rhs j → L_rhs`, vanishing horizontals, folded verticals `= I • ∫_{-R j}^{R j} F`,
and `∫_{-R j}^{R j} F → ∫ F`, concludes `(1 / 2π) ∫ F = L_rhs`. -/
theorem full_line_limit_of {f : ℂ → ℂ} {F : ℝ → ℂ} {c : ℝ} {R : ℕ → ℝ} {rhs : ℕ → ℂ} {L_rhs : ℂ}
    (hE : ∀ j, RectangleIntegral' f (((1 - c : ℝ) : ℂ) - R j * I) ((c : ℝ) + R j * I) = rhs j)
    (hVfold : ∀ j, VIntegral f c (-R j) (R j) - VIntegral f (1 - c) (-R j) (R j)
      = I • ∫ t in (-R j)..R j, F t)
    (hHtop : Tendsto (fun j => HIntegral f (1 - c) c (R j)) atTop (𝓝 0))
    (hHbot : Tendsto (fun j => HIntegral f (1 - c) c (-(R j))) atTop (𝓝 0))
    (hV : Tendsto (fun j => ∫ t in (-R j)..R j, F t) atTop (𝓝 (∫ t, F t)))
    (hRlim : Tendsto rhs atTop (𝓝 L_rhs)) :
    (1 / (2 * Real.pi) : ℂ) * ∫ t, F t = L_rhs := by
  have h := ((hHbot.sub hHtop).const_mul (1 / (2 * Real.pi * I) : ℂ)).add (hV.const_mul (1 / (2 * Real.pi) : ℂ))
  simp only [sub_zero, mul_zero, zero_add] at h
  refine tendsto_nhds_unique (h.congr fun j => ?_) hRlim
  obtain ⟨e1, e2, e3, e4⟩ := corner_re_im c (R j)
  rw [← hE j, RectangleIntegral', RectangleIntegral, smul_eq_mul, e1, e2, e3, e4,
    show ∀ A B V₁ V₂ : ℂ, A - B + V₁ - V₂ = (A - B) + (V₁ - V₂) from fun _ _ _ _ => by ring,
    hVfold j, smul_eq_mul, mul_add, inv_two_pi_I_mul_I]

/-- Truncated integrals of an integrable `F` converge to `∫ F` along any `R_j ≥ j`. -/
theorem tendsto_intervalIntegral_of_integrable {F : ℝ → ℂ} (hF : Integrable F) {R : ℕ → ℝ}
    (hR : ∀ j : ℕ, (j : ℝ) ≤ R j) :
    Tendsto (fun j : ℕ => ∫ t in (-R j)..R j, F t) atTop (𝓝 (∫ t, F t)) :=
  intervalIntegral_tendsto_integral hF (tendsto_neg_atTop_atBot.comp (tendsto_atTop_mono hR tendsto_natCast_atTop_atTop))
    (tendsto_atTop_mono hR tendsto_natCast_atTop_atTop)

/-- Re-index a good-heights existence theorem `∀ j ≥ j₀, ∃ R ∈ [j, j+1], ...` into a height
sequence `R : ℕ → ℝ` with `R j ∈ [j + m, j + m + 1]`. -/
theorem exists_heights_reindex {P : ℝ → ℝ → Prop} {j₀ m : ℕ} (hm : j₀ ≤ m)
    (hGH : ∀ j : ℕ, j₀ ≤ j → ∃ R : ℝ, (j : ℝ) ≤ R ∧ R ≤ (j : ℝ) + 1 ∧ P ((j : ℝ) + 3) R) :
    ∃ R : ℕ → ℝ, ∀ j : ℕ, (j : ℝ) + m ≤ R j ∧ R j ≤ (j : ℝ) + m + 1 ∧
      P ((j : ℝ) + m + 3) (R j) :=
  ⟨fun j => (hGH (j + m) (by omega)).choose, fun j => by
    simpa [Nat.cast_add, add_assoc] using (hGH (j + m) (by omega)).choose_spec⟩

/-- Monotonicity of a sequence `R j ∈ [j + m, j + m + 1]`. -/
theorem monotone_of_unit_intervals {R : ℕ → ℝ} {m : ℝ}
    (hR : ∀ j : ℕ, (j : ℝ) + m ≤ R j ∧ R j ≤ (j : ℝ) + m + 1) : Monotone R := fun i j hij => by
  rcases hij.eq_or_lt with rfl | h
  · exact le_rfl
  · have : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
    linarith [(hR i).2, (hR j).1]

end WeilEF
end Zeta23
