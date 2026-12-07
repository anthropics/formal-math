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
  unfold psiC; split_ifs
  exacts [by linarith, le_min (by linarith) (le_min (by positivity) (div_nonneg (by linarith) (mul_nonneg (by linarith) (sq_nonneg r))))]

theorem psi_le_L (_hc : 4 ≤ c) (_hw : 1 ≤ w) (_hwL : 2 * w ≤ L) (r : ℝ) :
    psiC c L w r ≤ L := by
  unfold psiC; split_ifs; exacts [le_rfl, min_le_left _ _]

theorem psi_mul_abs_le (_hc : 4 ≤ c) (_hw : 1 ≤ w) (_hwL : 2 * w ≤ L) (r : ℝ) :
    psiC c L w r * |r| ≤ 2 := by
  unfold psiC; split_ifs with hr
  · simp [hr]
  · rw [← le_div_iff₀ (abs_pos.mpr hr)]; exact (min_le_right _ _).trans (min_le_left _ _)

theorem psi_mul_sq_le (hc : 4 ≤ c) (hw : 1 ≤ w) (_hwL : 2 * w ≤ L) (r : ℝ) :
    psiC c L w r * r ^ 2 ≤ c / w := by
  unfold psiC; split_ifs with hr
  · simp [hr]; exact div_nonneg (by linarith) (by linarith)
  · rw [← le_div_iff₀ (sq_pos_of_ne_zero hr), div_div, mul_comm]; exact (min_le_right _ _).trans (min_le_right _ _)

/-! #### Measurability and unified `rpowMaj` majorant -/

theorem psi_abs (r : ℝ) : psiC c L w |r| = psiC c L w r := by
  unfold psiC; simp only [abs_eq_zero, abs_abs, sq_abs]

theorem psi_measurable : Measurable (psiC c L w) :=
  (show psiC c L w = Set.piecewise {(0 : ℝ)} (fun _ => L)
      (fun r => min L (min (2 / |r|) (c / (w * r ^ 2)))) from
    funext fun r => by simp [psiC, Set.piecewise]) ▸
  Measurable.piecewise (measurableSet_singleton 0) measurable_const
    (measurable_const.min ((measurable_const.div continuous_abs.measurable).min
      (measurable_const.div (measurable_const.mul (measurable_id.pow_const 2)))))

/-- For r > 0: ψ(r) ≤ (c/w) · r^{−2} (rpow form). -/
theorem psi_le_rpow_neg_two (hc : 4 ≤ c) (hw : 1 ≤ w) (hwL : 2 * w ≤ L) {r : ℝ}
    (hr : 0 < r) : psiC c L w r ≤ c / w * r ^ (-2 : ℝ) := by
  rw [Real.rpow_neg hr.le, Real.rpow_two, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  exact psi_mul_sq_le hc hw hwL r

/-- Shared integrable majorant: `a` on `[−1, 1]` and `b · |r|^{-2}` outside. -/
noncomputable def rpowMaj (a b : ℝ) (r : ℝ) : ℝ :=
  (Icc (-1 : ℝ) 1).indicator (fun _ => a) r
    + b * ((Ioi (1 : ℝ)).indicator (fun x => x ^ (-2 : ℝ)) r
      + (Ioi (1 : ℝ)).indicator (fun x => x ^ (-2 : ℝ)) (-r))

private lemma integrable_Icc_const_ind (a : ℝ) :
    Integrable ((Icc (-1 : ℝ) 1).indicator (fun _ => a)) :=
  (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const (by simp))

private lemma integrable_Ioi_rpow_neg_two_ind :
    Integrable ((Ioi (1 : ℝ)).indicator (fun x : ℝ => x ^ (-2 : ℝ))) :=
  (integrableOn_Ioi_rpow_of_lt (by norm_num) one_pos).integrable_indicator measurableSet_Ioi

theorem rpowMaj_integrable (a b : ℝ) : Integrable (rpowMaj a b) :=
  (integrable_Icc_const_ind a).add
    ((integrable_Ioi_rpow_neg_two_ind.add integrable_Ioi_rpow_neg_two_ind.comp_neg).const_mul b)

theorem integral_rpowMaj (a b : ℝ) : ∫ r, rpowMaj a b r = 2 * a + 2 * b := by
  have h2 := integrable_Ioi_rpow_neg_two_ind
  have h2' : Integrable (fun r => (Ioi (1 : ℝ)).indicator (fun x : ℝ => x ^ (-2 : ℝ)) r
      + (Ioi (1 : ℝ)).indicator (fun x : ℝ => x ^ (-2 : ℝ)) (-r)) := h2.add h2.comp_neg
  unfold rpowMaj
  rw [integral_add (integrable_Icc_const_ind a) (h2'.const_mul b),
    integral_indicator measurableSet_Icc, setIntegral_const, measureReal_def, Real.volume_Icc,
    ENNReal.toReal_ofReal (by norm_num), smul_eq_mul, integral_const_mul, integral_add h2 h2.comp_neg,
    MeasureTheory.integral_neg_eq_self ((Ioi (1 : ℝ)).indicator (fun x : ℝ => x ^ (-2 : ℝ))) volume,
    integral_indicator measurableSet_Ioi, integral_Ioi_rpow_of_lt (by norm_num) one_pos]
  norm_num; ring

private lemma le_rpowMaj {f : ℝ → ℝ} {a b : ℝ} (hb : 0 ≤ b)
    (h1 : ∀ r ∈ Icc (-1 : ℝ) 1, f r ≤ a)
    (h2 : ∀ r, 1 < |r| → f r ≤ b * |r| ^ (-2 : ℝ)) (r : ℝ) : f r ≤ rpowMaj a b r := by
  have hind : ∀ s : ℝ, 0 ≤ (Ioi (1 : ℝ)).indicator (fun x : ℝ => x ^ (-2 : ℝ)) s := fun s =>
    Set.indicator_nonneg (fun x hx => Real.rpow_nonneg (le_trans zero_le_one hx.le) _) _
  unfold rpowMaj
  by_cases h : r ∈ Icc (-1 : ℝ) 1
  · rw [Set.indicator_of_mem h]; nlinarith [h1 r h, hind r, hind (-r)]
  · rw [Set.indicator_of_notMem h, zero_add]
    simp only [mem_Icc, not_and_or, not_le] at h
    rcases h with h | h
    · rw [Set.indicator_of_notMem (by simp; linarith), Set.indicator_of_mem (by simp; linarith), zero_add]
      simpa [abs_of_neg (by linarith : r < 0)] using h2 r (by rw [abs_of_neg (by linarith)]; linarith)
    · rw [Set.indicator_of_mem (mem_Ioi.mpr h), Set.indicator_of_notMem (by simp; linarith), add_zero]
      simpa [abs_of_pos (by linarith : 0 < r)] using h2 r (by rw [abs_of_pos (by linarith)]; linarith)

/-! ### [eq:psiints]: shared 3-region indicator split on `(0, ∞)` -/

theorem psiints_consts (hc : 4 ≤ c) (hw : 1 ≤ w) (hwL : 8 * w ≤ L) :
    0 < 2 / L ∧ 0 < c / (2 * w) ∧ 2 / L ≤ c / (2 * w) ∧
    (c / (2 * w)) / (2 / L) = c * L / (4 * w) := by
  have hL : 0 < L := by linarith
  have hw0 : 0 < w := by linarith
  exact ⟨by positivity, by positivity, (div_le_div_iff₀ hL (by positivity)).mpr (by nlinarith), by field_simp; ring⟩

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
  have I1 := hg1.integrable_indicator measurableSet_Ioc
  have I2 := hg2.integrable_indicator measurableSet_Ioc
  have I3 := hg3.integrable_indicator measurableSet_Ioi
  have I12 : Integrable (fun r => (Ioc 0 A).indicator g1 r + (Ioc A B).indicator g2 r) := I1.add I2
  have I123 : Integrable (fun r => (Ioc 0 A).indicator g1 r + (Ioc A B).indicator g2 r + (Ioi B).indicator g3 r) :=
    I12.add I3
  have hpt : ∀ r, (Ioi (0 : ℝ)).indicator f r
      ≤ (Ioc 0 A).indicator g1 r + (Ioc A B).indicator g2 r + (Ioi B).indicator g3 r := fun r => by
    simp only [Set.indicator, mem_Ioi, mem_Ioc]
    by_cases hr : 0 < r
    · by_cases h1r : r ≤ A
      · simp [hr, h1r, not_lt.mpr h1r, not_lt.mpr (h1r.trans hAB), h1 r hr h1r]
      · by_cases h2r : r ≤ B
        · simp [hr, h1r, not_le.mp h1r, h2r, not_lt.mpr h2r, h2 r (not_le.mp h1r) h2r]
        · simp [hr, h1r, h2r, not_le.mp h2r, h3 r (not_le.mp h2r)]
    · simp [hr, show ¬A < r by linarith, show ¬B < r by linarith]
  rw [← integral_indicator measurableSet_Ioi]
  exact (integral_mono_of_nonneg (Eventually.of_forall fun r => Set.indicator_nonneg hf0 r)
    I123 (Eventually.of_forall hpt)).trans_eq (by
      rw [integral_add I12 I3, integral_add I1 I2, integral_indicator measurableSet_Ioc,
        integral_indicator measurableSet_Ioc, integral_indicator measurableSet_Ioi])

private lemma integrableOn_inv_mul_Ioc {a A B : ℝ} (hA : 0 < A) :
    IntegrableOn (fun x : ℝ => a * x⁻¹) (Ioc A B) :=
  (ContinuousOn.integrableOn_Icc (continuousOn_const.mul
    (continuousOn_inv₀.mono fun _ hx => ne_of_gt (lt_of_lt_of_le hA hx.1)))).mono_set Ioc_subset_Icc_self

private lemma integral_inv_mul_Ioc {a A B : ℝ} (hA : 0 < A) (hAB : A ≤ B) :
    ∫ x in Ioc A B, a * x⁻¹ = a * Real.log (B / A) := by
  rw [← intervalIntegral.integral_of_le hAB, intervalIntegral.integral_const_mul,
    integral_inv fun h => by rcases Set.mem_uIcc.mp h with h | h <;> linarith [h.1, h.2]]

private lemma psi_le_two_mul_inv (hc : 4 ≤ c) (hw : 1 ≤ w) (hwL : 2 * w ≤ L) {r : ℝ}
    (hr : 0 < r) : psiC c L w r ≤ 2 * r⁻¹ := by
  have h := psi_mul_abs_le hc hw hwL r; rw [abs_of_pos hr] at h; rwa [← div_eq_mul_inv, le_div_iff₀ hr]

private lemma integral_const_Ioc_zero {A C : ℝ} (hA : 0 < A) : ∫ _ in Ioc 0 A, C = A * C := by
  rw [setIntegral_const, measureReal_def, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal hA.le, smul_eq_mul]

private lemma integral_const_mul_rpow_neg_two_Ioi {a B : ℝ} (hB : 0 < B) :
    ∫ x in Ioi B, a * x ^ (-2 : ℝ) = a / B := by
  rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) hB]; norm_num; rw [Real.rpow_neg_one]; field_simp

/-- [eq:psiints]: Ψ₀ := ∫₀^∞ ψ(r) dr ≤ 4 + 2 log(c L/(4w)). -/
theorem integral_psi_Ioi_le (hc : 4 ≤ c) (hw : 1 ≤ w) (hwL : 8 * w ≤ L) :
    ∫ r in Ioi 0, psiC c L w r ≤ 4 + 2 * Real.log (c * L / (4 * w)) := by
  obtain ⟨hA, hB, hAB, hBA⟩ := psiints_consts hc hw hwL
  have hwL' : 2 * w ≤ L := by linarith
  have hsplit := integral_psiC_Ioi_split hA hAB (fun r _ => psi_nonneg hc hw hwL' r)
    (integrableOn_const (by simp) : IntegrableOn (fun _ : ℝ => L) (Ioc 0 (2 / L)))
    (integrableOn_inv_mul_Ioc hA) ((integrableOn_Ioi_rpow_of_lt (by norm_num) hB).const_mul (c / w))
    (fun r _ _ => psi_le_L hc hw hwL' r) (fun r h1 _ => psi_le_two_mul_inv hc hw hwL' (lt_trans hA h1))
    (fun r h2 => psi_le_rpow_neg_two hc hw hwL' (lt_trans hB h2))
  rw [integral_const_Ioc_zero hA, integral_inv_mul_Ioc hA hAB, integral_const_mul_rpow_neg_two_Ioi hB, hBA,
    show 2 / L * L = 2 by field_simp [(by linarith : L ≠ 0)],
    show (c / w) / (c / (2 * w)) = 2 by field_simp [(by linarith : c ≠ 0), (by linarith : w ≠ 0)]] at hsplit
  linarith

/-- [eq:psiints]: ∫_ℝ ψ(r)²|r| dr ≤ 8 + 8 log(c L/(4w)). -/
theorem integral_psi_sq_mul_abs_le (hc : 4 ≤ c) (hw : 1 ≤ w) (hwL : 8 * w ≤ L) :
    ∫ r, psiC c L w r ^ 2 * |r| ≤ 8 + 8 * Real.log (c * L / (4 * w)) := by
  obtain ⟨hA, hB, hAB, hBA⟩ := psiints_consts hc hw hwL
  have hwL' : 2 * w ≤ L := by linarith
  set A := 2 / L with hAdef
  set B := c / (2 * w) with hBdef
  rw [show ∫ r, psiC c L w r ^ 2 * |r| = 2 * ∫ r in Ioi 0, psiC c L w r ^ 2 * r by
    simpa only [psi_abs] using integral_comp_abs (f := fun x => psiC c L w x ^ 2 * x)]
  have hsplit := integral_psiC_Ioi_split hA hAB (fun r hr => mul_nonneg (sq_nonneg _) hr.le)
    ((ContinuousOn.integrableOn_Icc (continuousOn_const.mul continuousOn_id)).mono_set Ioc_subset_Icc_self :
      IntegrableOn (fun x : ℝ => L ^ 2 * x) (Ioc 0 A))
    (integrableOn_inv_mul_Ioc (a := 4) hA)
    ((integrableOn_Ioi_rpow_of_lt (a := (-3 : ℝ)) (by norm_num) hB).const_mul ((c / w) ^ 2))
    (fun r hr _ => mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (psi_nonneg hc hw hwL' r) (psi_le_L hc hw hwL' r) 2) hr.le)
    (fun r h1 _ => by
      have hr : 0 < r := lt_trans hA h1
      have h := psi_mul_abs_le hc hw hwL' r; rw [abs_of_pos hr] at h
      rw [show psiC c L w r ^ 2 * r = (psiC c L w r * r) * psiC c L w r by ring]
      exact (mul_le_mul h (psi_le_two_mul_inv hc hw hwL' hr) (psi_nonneg hc hw hwL' r) (by norm_num)).trans_eq (by ring))
    (fun r h2 => (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (psi_nonneg hc hw hwL' r) (psi_le_rpow_neg_two hc hw hwL' (lt_trans hB h2)) 2)
        (lt_trans hB h2).le).trans_eq (by
          rw [mul_pow, ← Real.rpow_natCast (r ^ (-2 : ℝ)) 2, ← Real.rpow_mul (lt_trans hB h2).le]
          norm_num; field_simp [(by linarith : w ≠ 0)]))
  rw [show ∫ x in Ioc 0 A, L ^ 2 * x = 2 by
        rw [← intervalIntegral.integral_of_le hA.le, intervalIntegral.integral_const_mul, integral_id, hAdef]
        field_simp [(by linarith : L ≠ 0)]; ring,
      integral_inv_mul_Ioc hA hAB,
      show ∫ x in Ioi B, (c / w) ^ 2 * x ^ (-3 : ℝ) = 2 by
        rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) hB]
        norm_num; rw [hBdef]; field_simp [(by linarith : c ≠ 0), (by linarith : w ≠ 0)], hBA] at hsplit
  linarith

/-- [eq:psiints]: "∫_ℝ ψ² ≤ 8L". -/
theorem integral_psi_sq_le (hc : 4 ≤ c) (hw : 1 ≤ w) (hwL : 8 * w ≤ L) :
    ∫ r, psiC c L w r ^ 2 ≤ 8 * L := by
  obtain ⟨hA, -, -, -⟩ := psiints_consts hc hw hwL
  have hwL' : 2 * w ≤ L := by linarith
  rw [show ∫ r, psiC c L w r ^ 2 = 2 * ∫ r in Ioi 0, psiC c L w r ^ 2 by
    simpa only [psi_abs] using integral_comp_abs (f := fun x => psiC c L w x ^ 2)]
  have hsplit := integral_psiC_Ioi_split (B := 2 / L) hA le_rfl (fun r _ => sq_nonneg _)
    (integrableOn_const (by simp) : IntegrableOn (fun _ : ℝ => L ^ 2) (Ioc 0 (2 / L)))
    (integrableOn_const (by simp) : IntegrableOn (fun _ : ℝ => (0 : ℝ)) (Ioc (2 / L) (2 / L)))
    ((integrableOn_Ioi_rpow_of_lt (a := (-2 : ℝ)) (by norm_num) hA).const_mul 4)
    (fun r _ _ => pow_le_pow_left₀ (psi_nonneg hc hw hwL' r) (psi_le_L hc hw hwL' r) 2)
    (fun _ h1 h2 => absurd (h1.trans_le h2) (lt_irrefl _))
    (fun r h2 => (pow_le_pow_left₀ (psi_nonneg hc hw hwL' r) (psi_le_two_mul_inv hc hw hwL' (lt_trans hA h2)) 2).trans_eq
      (by rw [Real.rpow_neg (lt_trans hA h2).le, Real.rpow_two]; ring))
  rw [integral_const_Ioc_zero hA, integral_const_mul_rpow_neg_two_Ioi hA,
    show ∫ _ in Ioc (2 / L) (2 / L), (0 : ℝ) = 0 by simp,
    show 2 / L * L ^ 2 = 2 * L by field_simp [(by linarith : L ≠ 0)],
    show 4 / (2 / L) = 2 * L by field_simp [(by linarith : L ≠ 0)]; ring] at hsplit; linarith

theorem psi_integrable (hc : 4 ≤ c) (hw : 1 ≤ w) (hwL : 8 * w ≤ L) :
    Integrable (psiC c L w) := by
  have hwL' : 2 * w ≤ L := by linarith
  exact (rpowMaj_integrable L (c / w)).mono' psi_measurable.aestronglyMeasurable
    (Eventually.of_forall fun r => by
      rw [Real.norm_of_nonneg (psi_nonneg hc hw hwL' r)]
      exact le_rpowMaj (div_nonneg (by linarith) (by linarith)) (fun x _ => psi_le_L hc hw hwL' x)
        (fun x hx => by rw [← psi_abs]; exact psi_le_rpow_neg_two hc hw hwL' (by linarith)) r)

theorem psi_sq_integrable (hc : 4 ≤ c) (hw : 1 ≤ w) (hwL : 8 * w ≤ L) :
    Integrable (fun r => psiC c L w r ^ 2) := by
  have hwL' : 2 * w ≤ L := by linarith
  exact ((psi_integrable hc hw hwL).const_mul L).mono'
    (psi_measurable.pow_const 2).aestronglyMeasurable (Eventually.of_forall fun r => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; nlinarith [psi_nonneg hc hw hwL' r, psi_le_L hc hw hwL' r])

theorem psi_sq_mul_abs_integrable (hc : 4 ≤ c) (hw : 1 ≤ w) (hwL : 8 * w ≤ L) :
    Integrable (fun r => psiC c L w r ^ 2 * |r|) := by
  have hwL' : 2 * w ≤ L := by linarith
  exact ((psi_integrable hc hw hwL).const_mul 2).mono'
    ((psi_measurable.pow_const 2).mul continuous_abs.measurable).aestronglyMeasurable
    (Eventually.of_forall fun r => by
      rw [Real.norm_of_nonneg (by positivity)]; nlinarith [psi_nonneg hc hw hwL' r, psi_mul_abs_le hc hw hwL' r])

/-! #### Generic moment bounds from |F| ≤ ψ-type information -/

/-- If |F| ≤ ψ pointwise then ∫ F²|r| ≤ ∫ ψ²|r| ≤ 8 + 8 log(c L/4w). -/
theorem integral_sq_mul_abs_le_of_le_psi (hc : 4 ≤ c) (hw : 1 ≤ w)
    (hwL : 8 * w ≤ L) {F : ℝ → ℝ} (hF : ∀ r, |F r| ≤ psiC c L w r) :
    ∫ r, F r ^ 2 * |r| ≤ 8 + 8 * Real.log (c * L / (4 * w)) :=
  (integral_mono_of_nonneg (Eventually.of_forall fun _ => by positivity)
    (psi_sq_mul_abs_integrable hc hw hwL) (Eventually.of_forall fun r =>
      mul_le_mul_of_nonneg_right
        (sq_abs (F r) ▸ pow_le_pow_left₀ (abs_nonneg _) (hF r) 2) (abs_nonneg r))).trans
    (integral_psi_sq_mul_abs_le hc hw hwL)

private lemma sq_mul_sq_le_rpowMaj {F : ℝ → ℝ} {C : ℝ}
    (h1 : ∀ r, |F r| * |r| ≤ 2) (h2 : ∀ r, |F r| * r ^ 2 ≤ C) (r : ℝ) :
    F r ^ 2 * r ^ 2 ≤ rpowMaj 4 (C ^ 2) r :=
  le_rpowMaj (f := fun x => F x ^ 2 * x ^ 2) (a := 4) (sq_nonneg C)
    (fun x _ => by
      rw [show F x ^ 2 * x ^ 2 = (|F x| * |x|) ^ 2 by rw [mul_pow, sq_abs, sq_abs]]
      exact (pow_le_pow_left₀ (by positivity) (h1 x) 2).trans_eq (by norm_num))
    (fun x hx => by
      rw [Real.rpow_neg (by linarith : 0 < |x|).le, Real.rpow_two, sq_abs, ← div_eq_mul_inv,
        le_div_iff₀ (by rw [← sq_abs]; nlinarith : 0 < x ^ 2),
        show F x ^ 2 * x ^ 2 * x ^ 2 = (|F x| * x ^ 2) ^ 2 by rw [mul_pow, sq_abs]; ring]
      exact pow_le_pow_left₀ (by positivity) (h2 x) 2) r

theorem integrable_sq_mul_sq_of_bounds {F : ℝ → ℝ} {C : ℝ} (hFc : Continuous F)
    (_hC : 0 ≤ C) (h1 : ∀ r, |F r| * |r| ≤ 2) (h2 : ∀ r, |F r| * r ^ 2 ≤ C) :
    Integrable (fun r => F r ^ 2 * r ^ 2) :=
  (rpowMaj_integrable 4 (C ^ 2)).mono' (by fun_prop) (Eventually.of_forall fun r => by
    rw [Real.norm_of_nonneg (by positivity)]; exact sq_mul_sq_le_rpowMaj h1 h2 r)

theorem integral_sq_mul_sq_le_of_bounds {F : ℝ → ℝ} {C : ℝ}
    (_hC : 0 ≤ C) (h1 : ∀ r, |F r| * |r| ≤ 2) (h2 : ∀ r, |F r| * r ^ 2 ≤ C) :
    ∫ r, F r ^ 2 * r ^ 2 ≤ 8 + 2 * C ^ 2 :=
  (integral_mono_of_nonneg (Eventually.of_forall fun _ => by positivity)
    (rpowMaj_integrable 4 (C ^ 2)) (Eventually.of_forall fun r => sq_mul_sq_le_rpowMaj h1 h2 r)).trans_eq
    (by rw [integral_rpowMaj]; ring)

end PsiC
end Zeta23

end
