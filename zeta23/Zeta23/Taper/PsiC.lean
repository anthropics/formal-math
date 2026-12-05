/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib

noncomputable section

open Complex MeasureTheory Real Set Filter Topology

namespace Zeta23
namespace PsiC

variable {c L w : ℝ}

/-- `ψ_c(r) := min(L, 2/|r|, c/(w r²))` (value `L` at `r = 0`), i.e. `psiA c p` with
`(p.L, p.w) = (L, w)`. -/
def psiC (c L w : ℝ) (r : ℝ) : ℝ :=
  if r = 0 then L else min L (min (2 / |r|) (c / (w * r ^ 2)))

theorem psi_nonneg (hc : 4 ≤ c) (hw : 1 ≤ w) (hwL : 2 * w ≤ L) (r : ℝ) :
    0 ≤ psiC c L w r := by
  have hL : 0 ≤ L := by linarith
  have hc0 : 0 ≤ c := le_trans (by norm_num) hc
  unfold psiC
  split_ifs with hr
  · exact hL
  · exact le_min hL (le_min (by positivity) (by positivity))

theorem psi_even (r : ℝ) : psiC c L w (-r) = psiC c L w r := by
  simp [psiC]

theorem psi_le_L (_hc : 4 ≤ c) (_hw : 1 ≤ w) (_hwL : 2 * w ≤ L) (r : ℝ) :
    psiC c L w r ≤ L := by
  unfold psiC; split_ifs; exacts [le_rfl, min_le_left _ _]

theorem psi_mul_abs_le (_hc : 4 ≤ c) (_hw : 1 ≤ w) (_hwL : 2 * w ≤ L) (r : ℝ) :
    psiC c L w r * |r| ≤ 2 := by
  unfold psiC
  split_ifs with hr
  · simp [hr]
  · rw [← le_div_iff₀ (abs_pos.mpr hr)]
    exact (min_le_right _ _).trans (min_le_left _ _)

theorem psi_mul_sq_le (hc : 4 ≤ c) (hw : 1 ≤ w) (_hwL : 2 * w ≤ L) (r : ℝ) :
    psiC c L w r * r ^ 2 ≤ c / w := by
  have hw0 : 0 < w := by linarith
  have hc0 : 0 ≤ c := le_trans (by norm_num) hc
  unfold psiC
  split_ifs with hr
  · simp [hr]; positivity
  · have hr2 : 0 < r ^ 2 := by positivity
    rw [← le_div_iff₀ hr2, div_div, mul_comm]
    exact (min_le_right _ _).trans (min_le_right _ _)

/-! #### Measurability and unified `rpowMaj` majorant -/

theorem psi_abs (r : ℝ) : psiC c L w |r| = psiC c L w r := by
  unfold psiC; simp only [abs_eq_zero, abs_abs, sq_abs]

theorem psi_measurable : Measurable (psiC c L w) := by
  have h1 : Measurable (fun r : ℝ => min L (min (2 / |r|) (c / (w * r ^ 2)))) :=
    measurable_const.min ((measurable_const.div continuous_abs.measurable).min
      (measurable_const.div (measurable_const.mul (measurable_id.pow_const 2))))
  have : psiC c L w = Set.piecewise {(0 : ℝ)} (fun _ => L)
      (fun r => min L (min (2 / |r|) (c / (w * r ^ 2)))) := by
    funext r; unfold psiC
    by_cases hr : r = 0
    · rw [if_pos hr, Set.piecewise_eq_of_mem _ _ _ (by simp [hr])]
    · rw [if_neg hr, Set.piecewise_eq_of_notMem _ _ _ (by simp [hr])]
  rw [this]
  exact Measurable.piecewise (measurableSet_singleton 0) measurable_const h1

/-- For r > 0: ψ(r) ≤ (c/w) · r^{−2} (rpow form). -/
theorem psi_le_rpow_neg_two (hc : 4 ≤ c) (hw : 1 ≤ w) (hwL : 2 * w ≤ L) {r : ℝ}
    (hr : 0 < r) : psiC c L w r ≤ c / w * r ^ (-2 : ℝ) := by
  have h := psi_mul_sq_le hc hw hwL r
  rw [Real.rpow_neg hr.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
    ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  exact h

/-- Shared integrable majorant: `a` on `[−1, 1]` and `b · |r|^{-2}` outside. -/
noncomputable def rpowMaj (a b : ℝ) (r : ℝ) : ℝ :=
  (Icc (-1 : ℝ) 1).indicator (fun _ => a) r
    + b * ((Ioi (1 : ℝ)).indicator (fun x => x ^ (-2 : ℝ)) r
      + (Ioi (1 : ℝ)).indicator (fun x => x ^ (-2 : ℝ)) (-r))

theorem rpowMaj_integrable (a b : ℝ) : Integrable (rpowMaj a b) := by
  have h1 : Integrable ((Icc (-1 : ℝ) 1).indicator (fun _ => a)) :=
    (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const (by simp))
  have h2 : Integrable ((Ioi (1 : ℝ)).indicator (fun x : ℝ => x ^ (-2 : ℝ))) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num) one_pos).integrable_indicator measurableSet_Ioi
  exact h1.add ((h2.add h2.comp_neg).const_mul b)

theorem integral_rpowMaj (a b : ℝ) : ∫ r, rpowMaj a b r = 2 * a + 2 * b := by
  have h1 : Integrable ((Icc (-1 : ℝ) 1).indicator (fun _ => a)) :=
    (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const (by simp))
  have h2 : Integrable ((Ioi (1 : ℝ)).indicator (fun x : ℝ => x ^ (-2 : ℝ))) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num) one_pos).integrable_indicator measurableSet_Ioi
  have e1 : ∫ r, (Icc (-1 : ℝ) 1).indicator (fun _ => a) r = 2 * a := by
    rw [integral_indicator measurableSet_Icc, setIntegral_const, measureReal_def,
      Real.volume_Icc, ENNReal.toReal_ofReal (by norm_num), smul_eq_mul]; ring
  have e2 : ∫ r, (Ioi (1 : ℝ)).indicator (fun x : ℝ => x ^ (-2 : ℝ)) r = 1 := by
    rw [integral_indicator measurableSet_Ioi, integral_Ioi_rpow_of_lt (by norm_num) one_pos]
    norm_num
  have e3 : ∫ r, (Ioi (1 : ℝ)).indicator (fun x : ℝ => x ^ (-2 : ℝ)) (-r) = 1 := by
    rw [MeasureTheory.integral_neg_eq_self ((Ioi (1 : ℝ)).indicator (fun x : ℝ => x ^ (-2 : ℝ))) volume]
    exact e2
  have h23 : Integrable (fun r => (Ioi (1 : ℝ)).indicator (fun x : ℝ => x ^ (-2 : ℝ)) r
      + (Ioi (1 : ℝ)).indicator (fun x : ℝ => x ^ (-2 : ℝ)) (-r)) := h2.add h2.comp_neg
  unfold rpowMaj
  rw [integral_add h1 (h23.const_mul b), e1, integral_const_mul,
    integral_add h2 h2.comp_neg, e2, e3]
  ring

private lemma le_rpowMaj {f : ℝ → ℝ} {a b : ℝ} (hb : 0 ≤ b)
    (h1 : ∀ r ∈ Icc (-1 : ℝ) 1, f r ≤ a)
    (h2 : ∀ r, 1 < |r| → f r ≤ b * |r| ^ (-2 : ℝ)) (r : ℝ) : f r ≤ rpowMaj a b r := by
  have hind : ∀ s : ℝ, 0 ≤ (Ioi (1 : ℝ)).indicator (fun x : ℝ => x ^ (-2 : ℝ)) s := fun s =>
    Set.indicator_nonneg (fun x hx => Real.rpow_nonneg (le_trans zero_le_one hx.le) _) _
  unfold rpowMaj
  by_cases h : r ∈ Icc (-1 : ℝ) 1
  · rw [Set.indicator_of_mem h]
    nlinarith [h1 r h, hind r, hind (-r)]
  · rw [Set.indicator_of_notMem h, zero_add]
    rw [mem_Icc, not_and_or, not_le, not_le] at h
    rcases h with h | h
    · rw [Set.indicator_of_notMem (show r ∉ Ioi (1 : ℝ) by simp; linarith),
        Set.indicator_of_mem (show -r ∈ Ioi (1 : ℝ) by simp; linarith), zero_add]
      have habs : |r| = -r := abs_of_neg (by linarith)
      simpa [habs] using h2 r (by linarith)
    · rw [Set.indicator_of_mem (show r ∈ Ioi (1 : ℝ) from h),
        Set.indicator_of_notMem (show -r ∉ Ioi (1 : ℝ) by simp; linarith), add_zero]
      have habs : |r| = r := abs_of_pos (by linarith)
      simpa [habs] using h2 r (by linarith)

/-! ### [eq:psiints]: shared 3-region indicator split on `(0, ∞)` -/

theorem psiints_consts (hc : 4 ≤ c) (hw : 1 ≤ w) (hwL : 8 * w ≤ L) :
    0 < 2 / L ∧ 0 < c / (2 * w) ∧ 2 / L ≤ c / (2 * w) ∧
    (c / (2 * w)) / (2 / L) = c * L / (4 * w) := by
  have hL : 0 < L := by linarith
  have hw0 : 0 < w := by linarith
  refine ⟨by positivity, by positivity, ?_, ?_⟩
  · rw [div_le_div_iff₀ hL (by positivity)]; nlinarith
  · field_simp; ring

/-- Generic 3-region domination on `(0, ∞)` split at `0 < A ≤ B`. -/
theorem integral_psiC_Ioi_split {f g1 g2 g3 : ℝ → ℝ} {A B : ℝ}
    (hA : 0 < A) (hAB : A ≤ B)
    (hf0 : ∀ r, 0 < r → 0 ≤ f r)
    (hg1 : IntegrableOn g1 (Ioc 0 A)) (hg2 : IntegrableOn g2 (Ioc A B)) (hg3 : IntegrableOn g3 (Ioi B))
    (h1 : ∀ r, 0 < r → r ≤ A → f r ≤ g1 r)
    (h2 : ∀ r, A < r → r ≤ B → f r ≤ g2 r)
    (h3 : ∀ r, B < r → f r ≤ g3 r) :
    ∫ r in Ioi (0 : ℝ), f r
      ≤ (∫ r in Ioc 0 A, g1 r) + (∫ r in Ioc A B, g2 r) + ∫ r in Ioi B, g3 r := by
  have hB : 0 < B := lt_of_lt_of_le hA hAB
  have I1 := hg1.integrable_indicator measurableSet_Ioc
  have I2 := hg2.integrable_indicator measurableSet_Ioc
  have I3 := hg3.integrable_indicator measurableSet_Ioi
  have hpt : ∀ r, (Ioi (0 : ℝ)).indicator f r
      ≤ (Ioc 0 A).indicator g1 r + (Ioc A B).indicator g2 r + (Ioi B).indicator g3 r := by
    intro r
    by_cases hr : 0 < r
    · rw [indicator_of_mem (show r ∈ Ioi (0 : ℝ) from hr)]
      by_cases h1r : r ≤ A
      · rw [indicator_of_mem (show r ∈ Ioc 0 A from ⟨hr, h1r⟩),
          indicator_of_notMem (show r ∉ Ioc A B from fun h => not_lt.mpr h1r h.1),
          indicator_of_notMem (show r ∉ Ioi B from fun h => not_lt.mpr (h1r.trans hAB) h),
          add_zero, add_zero]
        exact h1 r hr h1r
      · have h1' : A < r := not_le.mp h1r
        by_cases h2r : r ≤ B
        · rw [indicator_of_notMem (show r ∉ Ioc 0 A from fun h => h1r h.2),
            indicator_of_mem (show r ∈ Ioc A B from ⟨h1', h2r⟩),
            indicator_of_notMem (show r ∉ Ioi B from fun h => not_lt.mpr h2r h),
            zero_add, add_zero]
          exact h2 r h1' h2r
        · rw [indicator_of_notMem (show r ∉ Ioc 0 A from fun h => h1r h.2),
            indicator_of_notMem (show r ∉ Ioc A B from fun h => h2r h.2),
            indicator_of_mem (show r ∈ Ioi B from not_le.mp h2r), zero_add, zero_add]
          exact h3 r (not_le.mp h2r)
    · rw [indicator_of_notMem (show r ∉ Ioi (0 : ℝ) from hr),
        indicator_of_notMem (show r ∉ Ioc 0 A from fun h => hr h.1),
        indicator_of_notMem (show r ∉ Ioc A B from fun h => hr (lt_trans hA h.1)),
        indicator_of_notMem (show r ∉ Ioi B from fun h => hr (lt_trans hB h)), add_zero, add_zero]
  have I12 : Integrable (fun r => (Ioc 0 A).indicator g1 r + (Ioc A B).indicator g2 r) := I1.add I2
  calc ∫ r in Ioi (0 : ℝ), f r
      = ∫ r, (Ioi (0 : ℝ)).indicator f r := (integral_indicator measurableSet_Ioi).symm
    _ ≤ ∫ r, ((Ioc 0 A).indicator g1 r + (Ioc A B).indicator g2 r + (Ioi B).indicator g3 r) :=
        integral_mono_of_nonneg (Eventually.of_forall fun r => Set.indicator_nonneg hf0 r)
          (I12.add I3) (Eventually.of_forall hpt)
    _ = (∫ r in Ioc 0 A, g1 r) + (∫ r in Ioc A B, g2 r) + ∫ r in Ioi B, g3 r := by
        rw [integral_add I12 I3, integral_add I1 I2,
          integral_indicator measurableSet_Ioc, integral_indicator measurableSet_Ioc,
          integral_indicator measurableSet_Ioi]

private lemma integrableOn_inv_mul_Ioc {a A B : ℝ} (hA : 0 < A) :
    IntegrableOn (fun x : ℝ => a * x⁻¹) (Ioc A B) :=
  (ContinuousOn.integrableOn_Icc (continuousOn_const.mul
    (continuousOn_inv₀.mono fun _ hx => ne_of_gt (lt_of_lt_of_le hA hx.1)))).mono_set
    Ioc_subset_Icc_self

private lemma integral_inv_mul_Ioc {a A B : ℝ} (hA : 0 < A) (hAB : A ≤ B) :
    ∫ x in Ioc A B, a * x⁻¹ = a * Real.log (B / A) := by
  rw [← intervalIntegral.integral_of_le hAB, intervalIntegral.integral_const_mul, integral_inv]
  exact fun h => by rcases Set.mem_uIcc.mp h with h | h <;> linarith [h.1, h.2]

/-- [eq:psiints]: Ψ₀ := ∫₀^∞ ψ(r) dr ≤ 4 + 2 log(c L/(4w)). -/
theorem integral_psi_Ioi_le (hc : 4 ≤ c) (hw : 1 ≤ w) (hwL : 8 * w ≤ L) :
    ∫ r in Ioi 0, psiC c L w r ≤ 4 + 2 * Real.log (c * L / (4 * w)) := by
  obtain ⟨hA, hB, hAB, hBA⟩ := psiints_consts hc hw hwL
  have hwL' : 2 * w ≤ L := by linarith
  have hL : 0 < L := by linarith
  have hw0 : 0 < w := by linarith
  have hc0 : 0 < c := by linarith
  set A := 2 / L with hAdef
  set B := c / (2 * w) with hBdef
  have hsplit := integral_psiC_Ioi_split hA hAB
    (fun r _ => psi_nonneg hc hw hwL' r)
    (integrableOn_const (by simp) : IntegrableOn (fun _ : ℝ => L) (Ioc 0 A))
    (integrableOn_inv_mul_Ioc hA)
    ((integrableOn_Ioi_rpow_of_lt (by norm_num) hB).const_mul (c / w))
    (fun r _ _ => psi_le_L hc hw hwL' r)
    (fun r h1 _ => by
      have hr : 0 < r := lt_trans hA h1
      have h := psi_mul_abs_le hc hw hwL' r
      rw [abs_of_pos hr] at h; rw [← div_eq_mul_inv, le_div_iff₀ hr]; exact h)
    (fun r h2 => psi_le_rpow_neg_two hc hw hwL' (lt_trans hB h2))
  have e1 : ∫ _ in Ioc 0 A, L = 2 := by
    rw [setIntegral_const, measureReal_def, Real.volume_Ioc,
      ENNReal.toReal_ofReal (by linarith), smul_eq_mul, sub_zero, hAdef]; field_simp
  have e3 : ∫ x in Ioi B, c / w * x ^ (-2 : ℝ) = 2 := by
    rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) hB]
    norm_num; rw [Real.rpow_neg_one, hBdef]; field_simp
  calc ∫ r in Ioi 0, psiC c L w r
      ≤ 2 + 2 * Real.log (B / A) + 2 := by rw [e1, integral_inv_mul_Ioc hA hAB, e3] at hsplit; exact hsplit
    _ = 4 + 2 * Real.log (c * L / (4 * w)) := by rw [hBA]; ring

/-- [eq:psiints]: ∫_ℝ ψ(r)²|r| dr ≤ 8 + 8 log(c L/(4w)). -/
theorem integral_psi_sq_mul_abs_le (hc : 4 ≤ c) (hw : 1 ≤ w) (hwL : 8 * w ≤ L) :
    ∫ r, psiC c L w r ^ 2 * |r| ≤ 8 + 8 * Real.log (c * L / (4 * w)) := by
  obtain ⟨hA, hB, hAB, hBA⟩ := psiints_consts hc hw hwL
  have hwL' : 2 * w ≤ L := by linarith
  have hL : 0 < L := by linarith
  have hw0 : 0 < w := by linarith
  have hc0 : 0 < c := by linarith
  set A := 2 / L with hAdef
  set B := c / (2 * w) with hBdef
  have hred : ∫ r, psiC c L w r ^ 2 * |r| = 2 * ∫ r in Ioi 0, psiC c L w r ^ 2 * r := by
    simpa only [psi_abs] using integral_comp_abs (f := fun x => psiC c L w x ^ 2 * x)
  rw [hred]
  have hsplit := integral_psiC_Ioi_split hA hAB
    (fun r hr => mul_nonneg (sq_nonneg _) hr.le)
    ((ContinuousOn.integrableOn_Icc (continuousOn_const.mul continuousOn_id)).mono_set Ioc_subset_Icc_self :
      IntegrableOn (fun x : ℝ => L ^ 2 * x) (Ioc 0 A))
    (integrableOn_inv_mul_Ioc hA)
    ((integrableOn_Ioi_rpow_of_lt (a := (-3 : ℝ)) (by norm_num) hB).const_mul ((c / w) ^ 2))
    (fun r hr _ => mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (psi_nonneg hc hw hwL' r) (psi_le_L hc hw hwL' r) 2) hr.le)
    (fun r h1 _ => by
      have hr : 0 < r := lt_trans hA h1
      have h := psi_mul_abs_le hc hw hwL' r; rw [abs_of_pos hr] at h
      have h3 : psiC c L w r ≤ 2 * r⁻¹ := by rw [← div_eq_mul_inv, le_div_iff₀ hr]; exact h
      calc psiC c L w r ^ 2 * r = (psiC c L w r * r) * psiC c L w r := by ring
        _ ≤ 2 * (2 * r⁻¹) := mul_le_mul h h3 (psi_nonneg hc hw hwL' r) (by norm_num)
        _ = 4 * r⁻¹ := by ring)
    (fun r h2 => by
      have hr : 0 < r := lt_trans hB h2
      calc psiC c L w r ^ 2 * r
          ≤ (c / w * r ^ (-2 : ℝ)) ^ 2 * r := mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ (psi_nonneg hc hw hwL' r) (psi_le_rpow_neg_two hc hw hwL' hr) 2) hr.le
        _ = (c / w) ^ 2 * r ^ (-3 : ℝ) := by
              rw [mul_pow, ← Real.rpow_natCast (r ^ (-2 : ℝ)) 2, ← Real.rpow_mul hr.le]
              norm_num; field_simp)
  have e1 : ∫ x in Ioc 0 A, L ^ 2 * x = 2 := by
    rw [← intervalIntegral.integral_of_le hA.le, intervalIntegral.integral_const_mul, integral_id, hAdef]
    field_simp; ring
  have e3 : ∫ x in Ioi B, (c / w) ^ 2 * x ^ (-3 : ℝ) = 2 := by
    rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) hB]
    norm_num; rw [hBdef]; field_simp
  rw [e1, integral_inv_mul_Ioc hA hAB, e3] at hsplit
  linarith [hBA ▸ hsplit]

/-- [eq:psiints]: "∫_ℝ ψ² ≤ 8L". -/
theorem integral_psi_sq_le (hc : 4 ≤ c) (hw : 1 ≤ w) (hwL : 8 * w ≤ L) :
    ∫ r, psiC c L w r ^ 2 ≤ 8 * L := by
  obtain ⟨hA, -, -, -⟩ := psiints_consts hc hw hwL
  have hwL' : 2 * w ≤ L := by linarith
  have hL : 0 < L := by linarith
  set A := 2 / L with hAdef
  have hred : ∫ r, psiC c L w r ^ 2 = 2 * ∫ r in Ioi 0, psiC c L w r ^ 2 := by
    simpa only [psi_abs] using integral_comp_abs (f := fun x => psiC c L w x ^ 2)
  rw [hred]
  have hsplit := integral_psiC_Ioi_split (B := A) hA le_rfl
    (fun r _ => sq_nonneg _)
    (integrableOn_const (by simp) : IntegrableOn (fun _ : ℝ => L ^ 2) (Ioc 0 A))
    (integrableOn_const (by simp) : IntegrableOn (fun _ : ℝ => (0 : ℝ)) (Ioc A A))
    ((integrableOn_Ioi_rpow_of_lt (a := (-2 : ℝ)) (by norm_num) hA).const_mul 4)
    (fun r _ _ => pow_le_pow_left₀ (psi_nonneg hc hw hwL' r) (psi_le_L hc hw hwL' r) 2)
    (fun r h1 h2 => absurd (h1.trans_le h2) (lt_irrefl _))
    (fun r h2 => by
      have hr : 0 < r := lt_trans hA h2
      have h := psi_mul_abs_le hc hw hwL' r; rw [abs_of_pos hr] at h
      have h' : psiC c L w r ≤ 2 * r⁻¹ := by rw [← div_eq_mul_inv, le_div_iff₀ hr]; exact h
      calc psiC c L w r ^ 2 ≤ (2 * r⁻¹) ^ 2 := pow_le_pow_left₀ (psi_nonneg hc hw hwL' r) h' 2
        _ = 4 * r ^ (-2 : ℝ) := by rw [Real.rpow_neg hr.le, Real.rpow_two]; ring)
  have e1 : ∫ _ in Ioc 0 A, L ^ 2 = 2 * L := by
    rw [setIntegral_const, measureReal_def, Real.volume_Ioc,
      ENNReal.toReal_ofReal (by linarith), smul_eq_mul, sub_zero, hAdef]; field_simp
  have e2 : ∫ _ in Ioc A A, (0 : ℝ) = 0 := by simp
  have e3 : ∫ x in Ioi A, 4 * x ^ (-2 : ℝ) = 2 * L := by
    rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) hA]
    norm_num; rw [Real.rpow_neg_one, hAdef]; field_simp; ring
  rw [e1, e2, e3] at hsplit
  linarith

theorem psi_integrable (hc : 4 ≤ c) (hw : 1 ≤ w) (hwL : 8 * w ≤ L) :
    Integrable (psiC c L w) := by
  have hwL' : 2 * w ≤ L := by linarith
  have hw0 : 0 < w := by linarith
  have hc0 : 0 ≤ c := by linarith
  refine (rpowMaj_integrable L (c / w)).mono' psi_measurable.aestronglyMeasurable
    (Eventually.of_forall fun r => ?_)
  rw [Real.norm_of_nonneg (psi_nonneg hc hw hwL' r)]
  exact le_rpowMaj (div_nonneg hc0 hw0.le) (fun x _ => psi_le_L hc hw hwL' x)
    (fun x hx => by rw [← psi_abs]; exact psi_le_rpow_neg_two hc hw hwL' (by linarith)) r

theorem psi_sq_integrable (hc : 4 ≤ c) (hw : 1 ≤ w) (hwL : 8 * w ≤ L) :
    Integrable (fun r => psiC c L w r ^ 2) := by
  have hwL' : 2 * w ≤ L := by linarith
  refine ((psi_integrable hc hw hwL).const_mul L).mono'
    (psi_measurable.pow_const 2).aestronglyMeasurable (Eventually.of_forall fun r => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  nlinarith [psi_nonneg hc hw hwL' r, psi_le_L hc hw hwL' r]

theorem psi_sq_mul_abs_integrable (hc : 4 ≤ c) (hw : 1 ≤ w) (hwL : 8 * w ≤ L) :
    Integrable (fun r => psiC c L w r ^ 2 * |r|) := by
  have hwL' : 2 * w ≤ L := by linarith
  refine ((psi_integrable hc hw hwL).const_mul 2).mono'
    ((psi_measurable.pow_const 2).mul continuous_abs.measurable).aestronglyMeasurable
    (Eventually.of_forall fun r => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  nlinarith [psi_nonneg hc hw hwL' r, psi_mul_abs_le hc hw hwL' r]

/-! #### Generic moment bounds from |F| ≤ ψ-type information -/

/-- If |F| ≤ ψ pointwise then ∫ F²|r| ≤ ∫ ψ²|r| ≤ 8 + 8 log(c L/4w). -/
theorem integral_sq_mul_abs_le_of_le_psi (hc : 4 ≤ c) (hw : 1 ≤ w)
    (hwL : 8 * w ≤ L) {F : ℝ → ℝ} (hF : ∀ r, |F r| ≤ psiC c L w r) :
    ∫ r, F r ^ 2 * |r| ≤ 8 + 8 * Real.log (c * L / (4 * w)) := by
  refine le_trans (integral_mono_of_nonneg (Eventually.of_forall fun _ => by positivity)
    (psi_sq_mul_abs_integrable hc hw hwL) (Eventually.of_forall fun r => ?_))
    (integral_psi_sq_mul_abs_le hc hw hwL)
  exact mul_le_mul_of_nonneg_right
    (by rw [← sq_abs (F r)]; exact pow_le_pow_left₀ (abs_nonneg _) (hF r) 2) (abs_nonneg r)

private lemma sq_mul_sq_le_rpowMaj {F : ℝ → ℝ} {C : ℝ}
    (h1 : ∀ r, |F r| * |r| ≤ 2) (h2 : ∀ r, |F r| * r ^ 2 ≤ C) (r : ℝ) :
    F r ^ 2 * r ^ 2 ≤ rpowMaj 4 (C ^ 2) r :=
  le_rpowMaj (sq_nonneg C)
    (fun x _ => by
      calc F x ^ 2 * x ^ 2 = (|F x| * |x|) ^ 2 := by rw [mul_pow, sq_abs, sq_abs]
        _ ≤ 2 ^ 2 := pow_le_pow_left₀ (by positivity) (h1 x) 2
        _ = 4 := by norm_num)
    (fun x hx => by
      have hx0 : 0 < |x| := by linarith
      have hx2 : 0 < x ^ 2 := by rw [← sq_abs]; positivity
      rw [Real.rpow_neg hx0.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
        sq_abs, ← div_eq_mul_inv, le_div_iff₀ hx2]
      calc F x ^ 2 * x ^ 2 * x ^ 2 = (|F x| * x ^ 2) ^ 2 := by rw [mul_pow, sq_abs]; ring
        _ ≤ C ^ 2 := pow_le_pow_left₀ (by positivity) (h2 x) 2) r

theorem integrable_sq_mul_sq_of_bounds {F : ℝ → ℝ} {C : ℝ} (hFc : Continuous F)
    (_hC : 0 ≤ C) (h1 : ∀ r, |F r| * |r| ≤ 2) (h2 : ∀ r, |F r| * r ^ 2 ≤ C) :
    Integrable (fun r => F r ^ 2 * r ^ 2) :=
  (rpowMaj_integrable 4 (C ^ 2)).mono' (by fun_prop) (Eventually.of_forall fun r => by
    rw [Real.norm_of_nonneg (by positivity)]; exact sq_mul_sq_le_rpowMaj h1 h2 r)

theorem integral_sq_mul_sq_le_of_bounds {F : ℝ → ℝ} {C : ℝ}
    (_hC : 0 ≤ C) (h1 : ∀ r, |F r| * |r| ≤ 2) (h2 : ∀ r, |F r| * r ^ 2 ≤ C) :
    ∫ r, F r ^ 2 * r ^ 2 ≤ 8 + 2 * C ^ 2 := by
  have h := integral_rpowMaj 4 (C ^ 2)
  rw [show 8 + 2 * C ^ 2 = ∫ r, rpowMaj 4 (C ^ 2) r by linarith]
  exact integral_mono_of_nonneg (Eventually.of_forall fun _ => by positivity)
    (rpowMaj_integrable 4 (C ^ 2)) (Eventually.of_forall fun r => sq_mul_sq_le_rpowMaj h1 h2 r)

end PsiC
end Zeta23

end
