/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/-
Zeta23/XiPrime/Window.lean — the window functional c_λ(v; D) and its limits.

[XF′] Thm 8.1/8.2, Remark 7.2.  Objects (Zeta23/XiPrime/Defs.lean §4):
  vConv v r   = (v⋆v)(r) = ∫_{-1/2}^{1/2−r} v(s)v(s+r) ds,
  jWin D λ v  = 𝒥_D(λ;v) = 2∫₀¹ D(λr)(v⋆v)(r) dr,
  cWin D λ v  = c_λ(v;D) = λ(∫v)²/(∫v² + λ·𝒥_D(λ;v)),      kappaXi λ v = 1/c_λ(v;D₁).
This file is the ξ′ analogue of Zeta23/ThmD/{Limit,Window}.lean (there D(s) = s, v = v*):
 (W1) algebra/positivity: ThmD.cRatio λ (∫v) (∫v²) (𝒥/λ) = c_λ(v;D); c > 0;
 (W2) the abstract T → ∞ limit the prime side consumes (CoeffMoments):
      λ₁(T) → λ, a_T → ∫v, b_T → ∫v², J_T → 𝒥_D(λ;v)/λ  ⟹  cRatio(λ₁(T); a_T, b_T, J_T) → c_λ(v;D),
      and J_T → 𝒥/λ from a POINTWISE autocorrelation comparison |g_T(y) − L·(v⋆v)(y/L)| ≤ C·w on [0,L]
      (J_T := (2/L³)·l·∫₀ᴸ D(y/l)·g_T(y) dy, the prime-side definition verbatim; since L = λ·l EXACTLY,
      D(y/l) = D(λ·y/L) and no continuity of D in λ is needed for this step);
 (W3) the FLAT window end to end: a_T, b_T → 1 and J_T → 𝒥_D(λ;1)/λ for the tree's own taper P.phi;
 (W4) continuity of λ ↦ c_λ(v;D), κ₁(λ,v) on (0,1] ([XF′ Remark 7.2]: "c_λ(v) is continuous in λ ∈ (0,1]
      (a ratio of integrals of the continuous D₁ against v⊗v)") and the λ → 1⁻ devices: from a STRICT
      inequality at λ = 1 to some λ ∈ [1/2,1) (for the ε-free CertFlat/CertQuartic), and the ε-step
      (for the limit form);
 (W5) WindowProfile vFlat / vQuartic (Statement.lean §4).
-/
import Zeta23.XiPrime.Statement
import Zeta23.XiPrime.Certificate.Poly
import Zeta23.ThmD.Limit

open Set Filter Topology intervalIntegral MeasureTheory

noncomputable section

namespace Zeta23
namespace XiPrime

/-! ## (W1) algebra and positivity -/

section Algebra
variable {D v : ℝ → ℝ} {lam : ℝ}

/-- (v⋆v) ≥ 0 on [0,1] when v ≥ 0 on the window. -/
theorem vConv_nonneg (hv : ∀ s ∈ Icc (-(1:ℝ)/2) (1/2), 0 ≤ v s) {r : ℝ} (hr : r ∈ Icc (0:ℝ) 1) :
    0 ≤ vConv v r :=
  intervalIntegral.integral_nonneg (by linarith [hr.2]) fun s hs =>
    mul_nonneg (hv s ⟨hs.1, by linarith [hs.2, hr.1]⟩)
      (hv (s + r) ⟨by linarith [hs.1, hr.1], by linarith [hs.2]⟩)

/-- 𝒥_D(λ;v) ≥ 0 for 0 ≤ λ ≤ 1, D ≥ 0 on [0,1], v ≥ 0 on the window. -/
theorem jWin_nonneg (hD : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ D x) (hv : ∀ s ∈ Icc (-(1:ℝ)/2) (1/2), 0 ≤ v s)
    (h0 : 0 ≤ lam) (h1 : lam ≤ 1) : 0 ≤ jWin D lam v :=
  mul_nonneg zero_le_two <| intervalIntegral.integral_nonneg zero_le_one fun r hr =>
    mul_nonneg (hD _ ⟨mul_nonneg h0 hr.1, by nlinarith [hr.1, hr.2]⟩) (vConv_nonneg hv hr)

/-- c_λ(v;D) > 0 for 0 < λ ≤ 1 when ∫v ≠ 0, ∫v² > 0, 𝒥 ≥ 0. -/
theorem cWin_pos (ha : (∫ s in (-(1:ℝ)/2)..(1/2), v s) ≠ 0)
    (hb : 0 < ∫ s in (-(1:ℝ)/2)..(1/2), v s ^ 2) (hJ : 0 ≤ jWin D lam v) (h0 : 0 < lam) :
    0 < cWin D lam v :=
  div_pos (mul_pos h0 (by positivity)) (by nlinarith)

theorem cWin_denom_pos (hb : 0 < ∫ s in (-(1:ℝ)/2)..(1/2), v s ^ 2) (hJ : 0 ≤ jWin D lam v)
    (h0 : 0 ≤ lam) : 0 < (∫ s in (-(1:ℝ)/2)..(1/2), v s ^ 2) + lam * jWin D lam v := by
  nlinarith

end Algebra

/-! ## (W2) the abstract T → ∞ limit -/

section Limit
variable {D v : ℝ → ℝ}

/-- generic ratio limit (mirror of ThmD.Limit.tendsto_cRatio_of): any λ₁-like sequence → λ and any data
→ (∫v, ∫v², 𝒥_D(λ;v)/λ) give cRatio → c_λ(v;D). -/
theorem tendsto_cRatio_cWin {lam : ℝ} (h0 : 0 < lam) {lam1f aT bT JT : ℝ → ℝ}
    (hl1 : Tendsto lam1f atTop (𝓝 lam))
    (ha : Tendsto aT atTop (𝓝 (∫ s in (-(1:ℝ)/2)..(1/2), v s)))
    (hb : Tendsto bT atTop (𝓝 (∫ s in (-(1:ℝ)/2)..(1/2), v s ^ 2)))
    (hJ : Tendsto JT atTop (𝓝 (jWin D lam v / lam)))
    (hden : 0 < (∫ s in (-(1:ℝ)/2)..(1/2), v s ^ 2) + lam * jWin D lam v) :
    Tendsto (fun T => ThmD.cRatio (lam1f T) (aT T) (bT T) (JT T)) atTop (𝓝 (cWin D lam v)) := by
  have hdenT := hb.add ((hl1.pow 2).mul hJ)
  rw [show (∫ s in (-(1:ℝ)/2)..(1/2), v s ^ 2) + lam ^ 2 * (jWin D lam v / lam)
      = (∫ s in (-(1:ℝ)/2)..(1/2), v s ^ 2) + lam * jWin D lam v by congr 1; field_simp] at hdenT
  exact (hl1.mul (ha.pow 2)).div hdenT hden.ne'

/-- (v⋆v) is continuous when v is (parametric interval integral with moving endpoint). -/
theorem continuous_vConv (hv : Continuous v) : Continuous (vConv v) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    ((hv.comp continuous_snd).mul (hv.comp (continuous_snd.add continuous_fst))) (by fun_prop)

/-- **J_T → 𝒥_D(λ;v)/λ** from a pointwise autocorrelation comparison, where
J_T := (2/L³)·l·∫₀ᴸ D(y/l)·g_T(y) dy.  Hypotheses: D continuous on [0,1]; v continuous; eventually g_T is
continuous and |g_T(y) − L·(v⋆v)(y/L)| ≤ C·w for y ∈ [0, L]. -/
theorem tendsto_JT_of_autocorr_close {P : Params} (hP : P.Valid) (hD : ContinuousOn D (Icc 0 1))
    (hv : Continuous v) {g : ℝ → ℝ → ℝ} {C : ℝ}
    (hgc : ∀ᶠ T in atTop, Continuous (g T))
    (hg : ∀ᶠ T in atTop, ∀ y ∈ Icc (0:ℝ) (P.L T), |g T y - P.L T * vConv v (y / P.L T)| ≤ C * P.w) :
    Tendsto (fun T => 2 / P.L T ^ 3 * l T * ∫ y in (0:ℝ)..P.L T, (D (y / l T) * g T y))
      atTop (𝓝 (jWin D P.lam v / P.lam)) := by
  have hlam := hP.lam_pos
  have hlam1 := hP.lam_le_one
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hD
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 ⟨le_rfl, zero_le_one⟩)
  have hDl : ContinuousOn (fun r : ℝ => D (P.lam * r)) (Icc 0 1) :=
    hD.comp (by fun_prop) fun r hr => ⟨mul_nonneg hlam.le hr.1, by nlinarith [hr.1, hr.2]⟩
  refine ThmD.tendsto_of_close hlam (C := 2 * M * |C| / P.lam) ?_
  filter_upwards [Assembly.eventually_l_pos, hgc, hg] with T hl hgcT hgT
  have hL : 0 < P.L T := mul_pos hlam hl
  have hsub : ∫ y in (0:ℝ)..P.L T, (D (y / l T) * g T y)
      = P.L T * ∫ r in (0:ℝ)..1, (D (P.lam * r) * g T (P.L T * r)) := by
    have hc := intervalIntegral.integral_comp_mul_left (fun y => D (y / l T) * g T y) hL.ne' (a := 0) (b := 1)
    simp only [mul_zero, mul_one, smul_eq_mul] at hc
    rw [show (fun r => D (P.L T * r / l T) * g T (P.L T * r)) = fun r => D (P.lam * r) * g T (P.L T * r) by
      ext r; rw [show P.L T * r / l T = P.lam * r by unfold Params.L; field_simp]] at hc
    rw [hc]; field_simp
  have htar : jWin D P.lam v / P.lam
      = 2 / (P.lam * P.L T) * ∫ r in (0:ℝ)..1, (D (P.lam * r) * (P.L T * vConv v r)) := by
    rw [jWin, show (fun r => D (P.lam * r) * (P.L T * vConv v r)) = fun r => P.L T * (D (P.lam * r) * vConv v r) by
      ext r; ring, intervalIntegral.integral_const_mul]
    field_simp
  have hJT : 2 / P.L T ^ 3 * l T * ∫ y in (0:ℝ)..P.L T, (D (y / l T) * g T y)
      = 2 / (P.lam * P.L T) * ∫ r in (0:ℝ)..1, (D (P.lam * r) * g T (P.L T * r)) := by
    rw [hsub, show l T = P.L T / P.lam by unfold Params.L; field_simp]; field_simp
  have hI1 : IntervalIntegrable (fun r => D (P.lam * r) * g T (P.L T * r)) volume 0 1 :=
    (hDl.mul (by fun_prop)).intervalIntegrable_of_Icc zero_le_one
  have hI2 : IntervalIntegrable (fun r => D (P.lam * r) * (P.L T * vConv v r)) volume 0 1 :=
    (hDl.mul (continuous_const.mul (continuous_vConv hv)).continuousOn).intervalIntegrable_of_Icc zero_le_one
  rw [hJT, htar, ← mul_sub, ← intervalIntegral.integral_sub hI1 hI2]
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0:ℝ)) (b := 1)
    (f := fun r => D (P.lam * r) * g T (P.L T * r) - D (P.lam * r) * (P.L T * vConv v r))
    (C := M * (|C| * P.w)) fun r hr => by
      rw [uIoc_of_le zero_le_one] at hr
      rw [← mul_sub, norm_mul]
      have hg1 := hgT (P.L T * r) ⟨mul_nonneg hL.le hr.1.le, by nlinarith [hr.2]⟩
      rw [mul_div_cancel_left₀ r hL.ne'] at hg1
      exact mul_le_mul (hM _ ⟨mul_nonneg hlam.le hr.1.le, by nlinarith [hr.1, hr.2]⟩)
        (hg1.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (Params.w_pos hP).le)) (norm_nonneg _) hM0
  rw [Real.norm_eq_abs, sub_zero, abs_one, mul_one] at hint
  rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2 / (P.lam * P.L T))]
  calc 2 / (P.lam * P.L T) * |∫ r in (0:ℝ)..1,
        (D (P.lam * r) * g T (P.L T * r) - D (P.lam * r) * (P.L T * vConv v r))|
      ≤ 2 / (P.lam * P.L T) * (M * (|C| * P.w)) := mul_le_mul_of_nonneg_left hint (by positivity)
    _ = 2 * M * |C| / P.lam * P.w / P.L T := by field_simp

end Limit

/-! ## (W3) the flat window, concretely (the tree's taper P.phi; v = vFlat) -/

section Flat
variable {P : Params}

theorem eventually_w8 (hP : P.Valid) : ∀ᶠ T in atTop, 8 * P.w ≤ P.L T :=
  (Assembly.tendsto_L_atTop P hP.lam_pos).eventually_ge_atTop _

private lemma tendsto_one_of_flat_sandwich (hP : P.Valid) {f : ℝ → ℝ}
    (hf : ∀ T, 8 * P.w ≤ P.L T → P.b T ≤ f T ∧ f T ≤ P.a T) :
    Tendsto f atTop (𝓝 1) := by
  apply ThmD.tendsto_of_close hP.lam_pos (C := 2)
  filter_upwards [eventually_w8 hP] with T hT
  have ⟨hlo, hhi⟩ := hf T hT
  have h1 := Params.a_le_one hP hT
  have h2 := Params.one_sub_le_b hP hT
  rw [abs_sub_comm, abs_of_nonneg (by linarith)]
  linarith

/-- a_T → 1 = ∫ vFlat for the flat taper. -/
theorem tendsto_a_flat (hP : P.Valid) :
    Tendsto (fun T => P.a T) atTop (𝓝 (∫ s in (-(1:ℝ)/2)..(1/2), vFlat s)) := by
  rw [integral_vFlat]
  exact tendsto_one_of_flat_sandwich hP fun _ hT => ⟨Params.b_le_a hP hT, le_rfl⟩

/-- b_T → 1 = ∫ vFlat² for the flat taper. -/
theorem tendsto_b_flat (hP : P.Valid) :
    Tendsto (fun T => P.b T) atTop (𝓝 (∫ s in (-(1:ℝ)/2)..(1/2), vFlat s ^ 2)) := by
  rw [integral_vFlat_sq]
  exact tendsto_one_of_flat_sandwich hP fun _ hT => ⟨le_rfl, Params.b_le_a hP hT⟩

/-- the flat autocorrelation is within 2w of the sharp one: |g(y) − (L − y)| ≤ 2w on [0, L]. -/
theorem g_flat_close (hP : P.Valid) {T : ℝ} (hT : 8 * P.w ≤ P.L T) {y : ℝ} (hy : y ∈ Icc (0:ℝ) (P.L T)) :
    |P.g T y - P.L T * vConv vFlat (y / P.L T)| ≤ 2 * P.w := by
  have hL : 0 < P.L T := by linarith [hP.one_le_w]
  rw [vConv_vFlat, show P.L T * (1 - y / P.L T) = P.L T - y by field_simp]
  have hlo := Params.g_ge hP hT y
  have hhi := (Params.g_le_Aphi hP hT y).trans (Params.Aphi_le hP hT y)
  rw [abs_of_nonneg hy.1] at hlo hhi
  rw [max_eq_left (by linarith [hy.2])] at hhi
  rw [abs_le]; constructor <;> linarith [le_max_left (P.L T - 2 * P.w - y) 0]

/-- **J_T → 𝒥_D(λ; flat)/λ** for the flat taper. -/
theorem tendsto_JT_flat (hP : P.Valid) {D : ℝ → ℝ} (hD : ContinuousOn D (Icc 0 1)) :
    Tendsto (fun T => 2 / P.L T ^ 3 * l T * ∫ y in (0:ℝ)..P.L T, (D (y / l T) * P.g T y))
      atTop (𝓝 (jWin D P.lam vFlat / P.lam)) :=
  tendsto_JT_of_autocorr_close (g := fun T => P.g T) (C := 2) hP hD continuous_const
    ((eventually_w8 hP).mono fun _ hT => Params.g_continuous hP hT)
    ((eventually_w8 hP).mono fun _ hT _ hy => g_flat_close hP hT hy)

/-- **the flat-window ratio limit**, packaged for CoeffMoments:
cRatio(λ₁(T); a_T, b_T, J_T) → c_λ(1; D) for the tree's taper, any continuous D ≥ 0 on [0,1]. -/
theorem tendsto_cRatio_flat (hP : P.Valid) {D : ℝ → ℝ} (hD : ContinuousOn D (Icc 0 1))
    (hD0 : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ D x) :
    Tendsto (fun T => ThmD.cRatio (P.lam1 T) (P.a T) (P.b T)
      (2 / P.L T ^ 3 * l T * ∫ y in (0:ℝ)..P.L T, (D (y / l T) * P.g T y))) atTop
      (𝓝 (cWin D P.lam vFlat)) :=
  tendsto_cRatio_cWin hP.lam_pos (ThmD.tendsto_lam1 hP.lam_pos) (tendsto_a_flat hP)
    (tendsto_b_flat hP) (tendsto_JT_flat hP hD) (by
      rw [integral_vFlat_sq]
      have := jWin_nonneg (v := vFlat) hD0 (fun _ _ => zero_le_one) hP.lam_pos.le hP.lam_le_one
      nlinarith [hP.lam_pos])

theorem cWin_vFlat_pos {D : ℝ → ℝ} (hD0 : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ D x) {lam : ℝ} (h0 : 0 < lam)
    (h1 : lam ≤ 1) : 0 < cWin D lam vFlat :=
  cWin_pos (by rw [integral_vFlat]; norm_num) (by rw [integral_vFlat_sq]; norm_num)
    (jWin_nonneg hD0 (fun _ _ => zero_le_one) h0.le h1) h0

end Flat

/-! ## (W4) continuity in λ and the λ → 1⁻ devices -/

section Continuity
variable {D v : ℝ → ℝ}

/-- λ ↦ 𝒥_D(λ;v) is continuous (D, v continuous). -/
theorem continuous_jWin (hD : Continuous D) (hv : Continuous v) :
    Continuous fun lam => jWin D lam v :=
  continuous_const.mul <| intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    ((hD.comp (continuous_fst.mul continuous_snd)).mul ((continuous_vConv hv).comp continuous_snd)) 0 1

/-- λ ↦ c_λ(v;D) is continuous on [0,1] (D ≥ 0 on [0,1], v continuous and ≥ 0 on the window, ∫v² > 0). -/
theorem continuousOn_cWin (hD : Continuous D) (hD0 : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ D x) (hv : Continuous v)
    (hv0 : ∀ s ∈ Icc (-(1:ℝ)/2) (1/2), 0 ≤ v s) (hb : 0 < ∫ s in (-(1:ℝ)/2)..(1/2), v s ^ 2) :
    ContinuousOn (fun lam => cWin D lam v) (Icc 0 1) :=
  ContinuousOn.div (by fun_prop)
    (continuousOn_const.add (continuousOn_id.mul (continuous_jWin hD hv).continuousOn))
    fun _ hlam => (cWin_denom_pos hb (jWin_nonneg hD0 hv0 hlam.1 hlam.2) hlam.1).ne'

/-- λ ↦ κ(λ) := 1/c_λ(v;D) is continuous on (0,1]. -/
theorem continuousOn_inv_cWin (hD : Continuous D) (hD0 : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ D x)
    (hv : Continuous v) (hv0 : ∀ s ∈ Icc (-(1:ℝ)/2) (1/2), 0 ≤ v s)
    (ha : (∫ s in (-(1:ℝ)/2)..(1/2), v s) ≠ 0) (hb : 0 < ∫ s in (-(1:ℝ)/2)..(1/2), v s ^ 2) :
    ContinuousOn (fun lam => 1 / cWin D lam v) (Ioc 0 1) :=
  ContinuousOn.div continuousOn_const
    ((continuousOn_cWin hD hD0 hv hv0 hb).mono Ioc_subset_Icc_self)
    fun _ hlam => (cWin_pos ha hb (jWin_nonneg hD0 hv0 hlam.1.le hlam.2) hlam.1).ne'

/-- **κ₁(·, v) is continuous on (0,1]** for any continuous v ≥ 0 on the window with ∫v ≠ 0. -/
theorem continuousOn_kappaXi (hv : Continuous v) (hv0 : ∀ s ∈ Icc (-(1:ℝ)/2) (1/2), 0 ≤ v s)
    (ha : (∫ s in (-(1:ℝ)/2)..(1/2), v s) ≠ 0) (hb : 0 < ∫ s in (-(1:ℝ)/2)..(1/2), v s ^ 2) :
    ContinuousOn (fun lam => kappaXi lam v) (Ioc 0 1) :=
  continuousOn_inv_cWin continuous_D1 (fun _ hx => D1_nonneg hx.1) hv hv0 ha hb

/-- from a strict inequality at λ = 1 to one at some λ ∈ [1/2, 1): if f is continuous on [1/2,1]
and 0 < f 1 then 0 < f λ for some λ ∈ [1/2,1). -/
theorem exists_lt_one_pos {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (1/2) 1)) (h1 : 0 < f 1) :
    ∃ lam : ℝ, 1 / 2 ≤ lam ∧ lam < 1 ∧ 0 < f lam := by
  obtain ⟨δ, hδ, hδf⟩ := Metric.continuousWithinAt_iff.mp (hf 1 ⟨by norm_num, le_rfl⟩) (f 1) h1
  set lam := max (1/2 : ℝ) (1 - δ/2)
  have hmem : lam ∈ Icc (1/2 : ℝ) 1 := ⟨le_max_left _ _, max_le (by norm_num) (by linarith)⟩
  have h := hδf hmem (by
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith [hmem.2])]
    linarith [le_max_right (1/2 : ℝ) (1 - δ/2)])
  rw [Real.dist_eq] at h
  exact ⟨lam, hmem.1, max_lt (by norm_num) (by linarith), by linarith [abs_lt.mp h]⟩

end Continuity

/-! ## (W5) the two profiles are admissible WindowProfiles -/

theorem windowProfile_vQuartic : WindowProfile vQuartic where
  even := vQuartic_even
  contDiff := by unfold vQuartic; fun_prop
  pos := fun _ hs => vQuartic_pos hs
  le_one := vQuartic_le_one

/-- κ₁(·, vFlat) and κ₁(·, vQuartic) are continuous on (0,1]. -/
theorem continuousOn_kappaXi_vFlat : ContinuousOn (fun lam => kappaXi lam vFlat) (Ioc 0 1) :=
  continuousOn_kappaXi continuous_const (fun _ _ => by simp [vFlat])
    (by rw [integral_vFlat]; norm_num) (by rw [integral_vFlat_sq]; norm_num)

theorem continuousOn_kappaXi_vQuartic : ContinuousOn (fun lam => kappaXi lam vQuartic) (Ioc 0 1) :=
  continuousOn_kappaXi continuous_vQuartic (fun _ hs => vQuartic_nonneg_on hs)
    (by rw [integral_vQuartic]; norm_num) (by rw [integral_vQuartic_sq]; norm_num)

theorem cWin_D1_vFlat_pos {lam : ℝ} (h0 : 0 < lam) (h1 : lam ≤ 1) : 0 < cWin D1 lam vFlat :=
  cWin_vFlat_pos (fun _ hx => D1_nonneg hx.1) h0 h1

theorem cWin_D1_vQuartic_pos {lam : ℝ} (h0 : 0 < lam) (h1 : lam ≤ 1) : 0 < cWin D1 lam vQuartic :=
  cWin_pos (by rw [integral_vQuartic]; norm_num) (by rw [integral_vQuartic_sq]; norm_num)
    (jWin_nonneg (fun _ hx => D1_nonneg hx.1) (fun _ hs => vQuartic_nonneg_on hs) h0.le h1) h0

end XiPrime
end Zeta23
