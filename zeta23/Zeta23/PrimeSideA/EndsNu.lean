/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/-
Zeta23 — [lem:ends], the two one-dimensional ν-weighted ψ estimates feeding the 𝓔₂ bound
(§5.3 of the paper).  Consumed by Zeta23/PrimeSideA/EndsE2.lean.

* N1 `nu_weight_bound` (§5.3: "In the second factor, the range |τ'−τ_k| ≤ 2T has |τ'| ≤ 4T and
  contributes at most 2Ψ₀B; on |τ'−τ_k| =: r > 2T we have |τ'| ≤ 2r, |ν_X(τ')| ≤ B + log(r/T) and
  ψ(r) ≤ c_ϱ r⁻², contributing ≪ B/T. So the second factor is ≤ 3Ψ₀B uniformly in k."):
      ∫_ℝ ψ(τ−a) |ν_X(τ)| dτ ≤ (2Ψ + 5c_ϱ)·B   for a ∈ I = [T,2T],  Ψ := 4 + 2 log(c_ϱL/4w) ≥ Ψ₀.
  Route (constants only differ): |ν_X(τ)| ≤ B + log⁺(|τ|/4T) ≤ B + 2√(|τ|/4T) ≤ B + 2 + 2√(|τ−a|/4T)
  for |a| ≤ 2T, so the integral is ≤ (B+2)∫ψ + T^{-1/2}∫ψ(r)√|r| dr ≤ (B+2)·2Ψ + 2L + 4c_ϱ/w.
* N2 `nu_grid_bound` (§5.3: "The sum over k of the first factor equals ∫_{τ∉I}|ν_X(τ)|σ(τ)dτ with
  σ(τ) := Σ_{k<d} ψ(τ−τ_k) … Hence ∫_{τ∉I}|ν_X|σ ≪ BLl"):
      ∫_{ℝ∖I} |ν_X(τ)| σ(τ) dτ ≤ CN2(c_ϱ)·B·L·l.
Here ψ = `psiA cϱ p` [eq:psidef], B = `B` = l + 4√X and `NuBound p` = [eq:Bdef]
(discharged by nuX_abs_le), all from Zeta23/PrimeSideA/EndsCore.lean.
-/
import Zeta23.PrimeSideA.EndsWeighted

noncomputable section

set_option backward.isDefEq.respectTransparency false

open MeasureTheory Real Set

namespace Zeta23
namespace PrimeSide

variable {cϱ : ℝ} {p : Setting} {F : LocalFun} {ν : ℝ → ℝ} {B : ℝ}

/-- The constant of N2 (depends on c_ϱ only; explicit, value immaterial). -/
def CN2 (cϱ : ℝ) : ℝ := 100 * (1 + |Real.log cϱ| + |cϱ|)

lemma CN2_nonneg (cϱ : ℝ) : 0 ≤ CN2 cϱ := by unfold CN2; positivity

lemma CN2_def (cϱ : ℝ) : CN2 cϱ = 100 * (1 + |Real.log cϱ| + |cϱ|) := rfl

private lemma log_cϱL_div_4w_le (hF : LocalHypsCoreW cϱ p F) :
    Real.log (cϱ * p.L / (4 * p.w)) ≤ cϱ * p.L / 4 - 1 := by
  have hL := hF.L_pos; have hw1 := hF.one_le_w; have hc : (0 : ℝ) < cϱ := by linarith [hF.four_le_cϱ]
  linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < cϱ * p.L / (4 * p.w)),
    div_le_div_of_nonneg_left (by positivity : 0 ≤ cϱ * p.L) (by norm_num : (0 : ℝ) < 4) (by linarith : 4 ≤ 4 * p.w)]

/-- ∫_ℝ ψ(r)√|r| dr ≤ 2L + 4c_ϱ/w  (ψ ≤ L on |r| ≤ 1, ψ(r)√r ≤ (c_ϱ/w) r^{−3/2} on r > 1). -/
theorem integral_psiA_mul_sqrt_le (hF : LocalHypsCoreW cϱ p F) :
    ∫ r, psiA cϱ p r * Real.sqrt |r| ≤ 2 * p.L + 4 * (cϱ / p.w) := by
  have hL := hF.L_pos; have hw : 0 < p.w := by linarith [hF.one_le_w]
  set f : ℝ → ℝ := fun s => psiA cϱ p s * Real.sqrt s with hf
  rw [show (fun r => psiA cϱ p r * Real.sqrt |r|) = fun r => f |r| by
    funext r; simp only [hf, psiA_abs], integral_comp_abs]
  have hint0 : IntegrableOn f (Ioi 0) :=
    ((integrable_psiA_mul_sqrt hF).integrableOn (s := Ioi 0)).congr_fun
      (fun s hs => by simp only [hf, abs_of_pos (Set.mem_Ioi.mp hs)]) measurableSet_Ioi
  have hsplit : ∫ s in Ioi 0, f s = (∫ s in Ioc 0 1, f s) + ∫ s in Ioi 1, f s := by
    rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
    exact setIntegral_union (Set.disjoint_left.mpr fun _ hx hx' => not_lt.mpr hx.2 hx')
      measurableSet_Ioi (hint0.mono_set Ioc_subset_Ioi_self) (hint0.mono_set (Ioi_subset_Ioi zero_le_one))
  have hb1 : ∫ s in Ioc 0 1, f s ≤ p.L :=
    (setIntegral_mono_on (hint0.mono_set Ioc_subset_Ioi_self)
      (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top) :
        IntegrableOn (fun _ : ℝ => p.L) (Ioc 0 1))
      measurableSet_Ioc fun s hs => by
        rw [hf]
        exact (mul_le_mul (psiA_le_L (cϱ := cϱ) s) (Real.sqrt_one ▸ Real.sqrt_le_sqrt hs.2)
          (Real.sqrt_nonneg _) hL.le).trans_eq (mul_one _)).trans_eq (by rw [setIntegral_const]; simp [Measure.real, Real.volume_Ioc])
  have hb2 : ∫ s in Ioi 1, f s ≤ cϱ / p.w * 2 :=
    (setIntegral_mono_on (hint0.mono_set (Ioi_subset_Ioi zero_le_one))
      ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-(3 / 2) : ℝ) < -1) one_pos).const_mul (cϱ / p.w))
      measurableSet_Ioi fun r hr => by
        have hr0 : (0 : ℝ) < r := lt_trans zero_lt_one hr
        exact (mul_le_mul_of_nonneg_right (psiA_le_div_sq hr0.ne') (Real.sqrt_nonneg _)).trans_eq <| by
          rw [Real.sqrt_eq_rpow, show (-(3 / 2) : ℝ) = 1 / 2 - 2 by norm_num, Real.rpow_sub hr0, Real.rpow_two]
          field_simp).trans_eq <| by
      rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num : (-(3 / 2) : ℝ) < -1) one_pos, Real.one_rpow]
      norm_num
  linarith

/-- **N1, master form** (§5.3, "the second factor is ≤ 3Ψ₀B uniformly in k"): for a ∈ [T,2T] and any level
`B` with `L ≤ 2B`, `4 ≤ B`,   ∫_ℝ ψ(τ−a)|ν(τ)| dτ ≤ (2(4 + 2 log(c_ϱL/4w)) + 7c_ϱ)·B.
(The two paper regimes are the corollaries `nu_weight_bound` (B ≥ l ≥ L/2) and `nu_weight_bound_L` (B ≥ L).) -/
theorem nu_weight_bound_of_L_le_two_B (hνc : Continuous ν) (hF : LocalHypsCoreW cϱ p F) (hν : NuBound p B ν)
    (hL2B : p.L ≤ 2 * B) (hB4 : 4 ≤ B)
    (hT : 1 ≤ p.T) {a : ℝ} (ha : a ∈ Icc p.T (2 * p.T)) :
    ∫ τ : ℝ, psiA cϱ p (τ - a) * |ν τ|
      ≤ (2 * (4 + 2 * Real.log (cϱ * p.L / (4 * p.w))) + 7 * cϱ) * B := by
  have hT0 : 0 < p.T := by linarith
  have hL := hF.L_pos; have hw1 := hF.one_le_w; have hc4 := hF.four_le_cϱ
  have hw : 0 < p.w := by linarith
  have hc : (0 : ℝ) ≤ cϱ := by linarith
  have hI2 : Integrable (fun τ => psiA cϱ p (τ - a) * (B + 2)) := (psiA_shift_integrable hF a).mul_const _
  have hI3 : Integrable (fun τ => psiA cϱ p (τ - a) * Real.sqrt |τ - a| / Real.sqrt p.T) :=
    ((integrable_psiA_mul_sqrt hF).comp_sub_right a).div_const _
  have hmain : ∫ τ : ℝ, psiA cϱ p (τ - a) * |ν τ|
      ≤ (B + 2) * (2 * (4 + 2 * Real.log (cϱ * p.L / (4 * p.w))))
        + (2 * p.L + 4 * (cϱ / p.w)) / Real.sqrt p.T := by
    refine (integral_mono (integrable_psiA_shift_mul_nu hνc hF hν (by linarith) hT ha)
      (hI2.add hI3) (psiA_shift_mul_nu_le hF hν hT0 ha)).trans ?_
    simp only [Pi.add_apply]
    rw [integral_add hI2 hI3, integral_mul_const, integral_div, integral_psiA_shift,
      mul_comm, integral_sub_right_eq_self (fun r => psiA cϱ p r * Real.sqrt |r|) a]
    exact add_le_add (mul_le_mul_of_nonneg_left (integral_psiA_le hF) (by linarith))
      (div_le_div_of_nonneg_right (integral_psiA_mul_sqrt_le hF) (Real.sqrt_nonneg _))
  have htail : (2 * p.L + 4 * (cϱ / p.w)) / Real.sqrt p.T ≤ 2 * p.L + 4 * cϱ :=
    (div_le_self (by positivity) (by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hT)).trans
      (by linarith [div_le_self hc hw1])
  nlinarith [hmain, htail, log_cϱL_div_4w_le hF, show cϱ * p.L ≤ 2 * (cϱ * B) by nlinarith,
    show 2 * p.L ≤ cϱ * B by nlinarith, show 8 + 4 * cϱ ≤ 2 * (cϱ * B) by nlinarith]

/-- **N1** (§5.3, "the second factor is ≤ 3Ψ₀B uniformly in k"): for a ∈ [T,2T],
  ∫_ℝ ψ(τ−a)|ν_X(τ)| dτ ≤ (2(4 + 2 log(c_ϱL/4w)) + 7c_ϱ)·B   (paper regime B ≥ l, L ≤ 2l). -/
theorem nu_weight_bound (hνc : Continuous ν) (hF : LocalHypsCoreW cϱ p F) (hν : NuBound p B ν)
    (hBl : p.l ≤ B) (hL2l : p.L ≤ 2 * p.l)
    (hT : 1 ≤ p.T) {a : ℝ} (ha : a ∈ Icc p.T (2 * p.T)) :
    ∫ τ : ℝ, psiA cϱ p (τ - a) * |ν τ|
      ≤ (2 * (4 + 2 * Real.log (cϱ * p.L / (4 * p.w))) + 7 * cϱ) * B :=
  nu_weight_bound_of_L_le_two_B hνc hF hν (by linarith) (by linarith [hF.eight_le_L]) hT ha

/-! ### N2: reduction to the half-line and the majorant -/

/-- change of variables Δ = T − τ on (−∞, T). -/
lemma setIntegral_Iio_comp_sub_left (f : ℝ → ℝ) (T : ℝ) :
    ∫ τ in Iio T, f (T - τ) = ∫ Δ in Ioi 0, f Δ := by
  rw [← integral_indicator measurableSet_Iio, ← integral_indicator measurableSet_Ioi]
  convert integral_sub_left_eq_self ((Ioi (0 : ℝ)).indicator f) volume T using 1
  congr 1; funext τ; by_cases h : τ < T <;> simp [Set.indicator, Set.mem_Iio, Set.mem_Ioi, sub_pos, h]

/-- change of variables Δ = τ − c on (c, ∞). -/
lemma setIntegral_Ioi_comp_sub_right (f : ℝ → ℝ) (c : ℝ) :
    ∫ τ in Ioi c, f (τ - c) = ∫ Δ in Ioi 0, f Δ := by
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
    ← integral_sub_right_eq_self ((Ioi (0 : ℝ)).indicator f) c]
  congr 1; funext τ; by_cases h : c < τ <;> simp [Set.indicator, Set.mem_Ioi, sub_pos, h]

/-- σ reduced to the half-line: S(Δ) := Σ_{j<d} ψ(Δ + jh)  (§5.3). -/
def Sgrid (cϱ : ℝ) (p : Setting) (Δ : ℝ) : ℝ :=
  ∑ j ∈ Finset.range p.d, psiA cϱ p (Δ + j * p.h)

lemma Setting.h_pos (hL : 0 < p.L) : 0 < p.h := by unfold Setting.h; positivity

lemma Setting.h_inv (_hL : 0 < p.L) : (p.h)⁻¹ = p.L / (2 * π) := by unfold Setting.h; rw [inv_div]

/-- near range (§5.3): S(Δ) ≤ ψ(Δ) + h⁻¹∫_Δ^∞ ψ. -/
lemma Sgrid_le_near (hF : LocalHypsCoreW cϱ p F) {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    Sgrid cϱ p Δ ≤ psiA cϱ p Δ + p.L / (2 * π) * ∫ r in Ioi Δ, psiA cϱ p r := by
  simpa [Sgrid, Setting.h_inv hF.L_pos] using sum_psiA_grid_le hF hΔ (Setting.h_pos hF.L_pos) p.d

/-- far range (§5.3): S(Δ) ≤ d ψ(Δ)  (ψ antitone). -/
lemma Sgrid_le_far (hF : LocalHypsCoreW cϱ p F) {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    Sgrid cϱ p Δ ≤ p.d * psiA cϱ p Δ := by
  have hh := Setting.h_pos (p := p) hF.L_pos
  exact (Finset.sum_le_sum fun j _ =>
    psiA_antitoneOn hF.L_pos.le (by linarith [hF.four_le_cϱ]) (by linarith [hF.one_le_w])
      (Set.mem_Ici.mpr hΔ) (Set.mem_Ici.mpr (by positivity))
      (by nlinarith [Nat.cast_nonneg (α := ℝ) j])).trans_eq
    (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul])

lemma Sgrid_nonneg (hF : LocalHypsCoreW cϱ p F) (Δ : ℝ) : 0 ≤ Sgrid cϱ p Δ :=
  Finset.sum_nonneg fun _ _ => psiA_nonneg_of hF _

/-- σ(τ) = S(T−τ) for τ ≤ T;  σ(τ) ≤ S(τ−2T) for τ ≥ 2T. -/
lemma sigma_eq_left (τ : ℝ) :
    ∑ k ∈ Finset.range p.d, psiA cϱ p (τ - p.tau k) = Sgrid cϱ p (p.T - τ) := by
  simp only [Sgrid, Setting.tau_natCast]; exact sum_psiA_shift_left p.T p.h τ p.d

lemma sigma_le_right (hF : LocalHypsCoreW cϱ p F) (hT : 0 ≤ p.T) {τ : ℝ} (hτ : 2 * p.T ≤ τ) :
    ∑ k ∈ Finset.range p.d, psiA cϱ p (τ - p.tau k) ≤ Sgrid cϱ p (τ - 2 * p.T) := by
  simp only [Sgrid, Setting.tau_natCast]
  refine sum_psiA_shift_right hF.L_pos.le (by linarith [hF.four_le_cϱ]) (by linarith [hF.one_le_w])
    (Setting.h_pos hF.L_pos) hτ fun k hk => ?_
  simpa [Setting.tau_natCast] using (p.tau_mem hF.L_pos hT (Finset.mem_range.mpr hk)).2

/-- The half-line majorants (§5.3).  Near: Δ ≤ 2T, |ν| ≤ B and
S(Δ) ≤ ψ(Δ) + (L/2π)min(Ψ', c/(wΔ));  far: Δ > 2T, |ν| ≤ B + 2√(Δ/T) and S(Δ) ≤ d c/(wΔ²). -/
def Mnear (cϱ : ℝ) (p : Setting) (B : ℝ) (Δ : ℝ) : ℝ :=
  B * (psiA cϱ p Δ + p.L / (2 * π) * min (∫ r in Ioi 0, psiA cϱ p r) (cϱ / (p.w * Δ)))

def Mfar (cϱ : ℝ) (p : Setting) (B : ℝ) (Δ : ℝ) : ℝ :=
  p.d * (cϱ / (p.w * Δ ^ 2)) * (B + 2 * Real.sqrt (Δ / p.T))

def Mtot (cϱ : ℝ) (p : Setting) (B : ℝ) (Δ : ℝ) : ℝ :=
  (Ioc 0 (2 * p.T)).indicator (Mnear cϱ p B) Δ + (Ioi (2 * p.T)).indicator (Mfar cϱ p B) Δ

/-- the product S(Δ)·(ν-bound) against the majorant, near range. -/
lemma Sgrid_mul_le_Mnear (hF : LocalHypsCoreW cϱ p F) {Δ : ℝ} (hΔ : 0 < Δ) {v : ℝ} (hv0 : 0 ≤ v)
    (hv : v ≤ B) : Sgrid cϱ p Δ * v ≤ Mnear cϱ p B Δ := by
  have hL := hF.L_pos
  have htail : ∫ r in Ioi Δ, psiA cϱ p r ≤ min (∫ r in Ioi 0, psiA cϱ p r) (cϱ / (p.w * Δ)) :=
    le_min (setIntegral_psiA_Ioi_mono hF hΔ.le) (setIntegral_psiA_Ioi_le_div hF hΔ)
  have hS' : Sgrid cϱ p Δ ≤ psiA cϱ p Δ + p.L / (2 * π) *
      min (∫ r in Ioi 0, psiA cϱ p r) (cϱ / (p.w * Δ)) := (Sgrid_le_near hF hΔ.le).trans (by gcongr)
  rw [Mnear, mul_comm B]
  exact mul_le_mul hS' hv hv0 (le_trans (Sgrid_nonneg hF Δ) hS')

/-- the product S(Δ)·(ν-bound) against the majorant, far range. -/
lemma Sgrid_mul_le_Mfar (hF : LocalHypsCoreW cϱ p F) {Δ : ℝ} (hΔ : 0 < Δ) {v : ℝ} (hv0 : 0 ≤ v)
    (hv : v ≤ B + 2 * Real.sqrt (Δ / p.T)) : Sgrid cϱ p Δ * v ≤ Mfar cϱ p B Δ := by
  have hS' : Sgrid cϱ p Δ ≤ p.d * (cϱ / (p.w * Δ ^ 2)) :=
    (Sgrid_le_far hF hΔ.le).trans (mul_le_mul_of_nonneg_left (psiA_le_div_sq hΔ.ne') (Nat.cast_nonneg _))
  exact mul_le_mul hS' hv hv0 (le_trans (Sgrid_nonneg hF Δ) hS')

private lemma Sgrid_mul_abs_nu_le_Mtot (hF : LocalHypsCoreW cϱ p F) (hν : NuBound p B ν)
    (hT : 0 < p.T) {Δ τ : ℝ} (hΔ : 0 < Δ)
    (hnear : Δ ≤ 2 * p.T → |τ| ≤ 4 * p.T) (hfar : 2 * p.T < Δ → |τ| ≤ 2 * Δ) :
    Sgrid cϱ p Δ * |ν τ| ≤ Mtot cϱ p B Δ := by
  unfold Mtot
  rcases le_or_gt Δ (2 * p.T) with h | h
  · rw [indicator_of_mem (show Δ ∈ Ioc 0 (2 * p.T) from ⟨hΔ, h⟩),
      indicator_of_notMem (show Δ ∉ Ioi (2 * p.T) from not_lt.mpr h), add_zero]
    exact Sgrid_mul_le_Mnear hF hΔ (abs_nonneg _) (abs_nuX_le_B hν hT (hnear h))
  · rw [indicator_of_notMem (show Δ ∉ Ioc 0 (2 * p.T) from fun hh => not_lt.mpr hh.2 h),
      indicator_of_mem (show Δ ∈ Ioi (2 * p.T) from h), zero_add]
    refine Sgrid_mul_le_Mfar hF hΔ (abs_nonneg _) ((abs_nuX_le_B_add_sqrt hν hT τ).trans ?_)
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by norm_num : (0:ℝ) ≤ 2))
    rw [div_le_div_iff₀ (by positivity) hT]
    nlinarith [hfar h, abs_nonneg τ]

/-- pointwise domination, left of I:  σ(τ)|ν(τ)| ≤ M(T−τ) for τ < T. -/
lemma dom_left (hF : LocalHypsCoreW cϱ p F) (hν : NuBound p B ν) (hT : 0 < p.T) {τ : ℝ} (hτ : τ < p.T) :
    (∑ k ∈ Finset.range p.d, psiA cϱ p (τ - p.tau k)) * |ν τ| ≤ Mtot cϱ p B (p.T - τ) :=
  (sigma_eq_left τ).symm ▸ Sgrid_mul_abs_nu_le_Mtot hF hν hT (by linarith)
    (fun h => abs_le.2 ⟨by linarith, by linarith⟩) (fun h => abs_le.2 ⟨by linarith, by linarith⟩)

/-- pointwise domination, right of I:  σ(τ)|ν(τ)| ≤ M(τ−2T) for τ > 2T. -/
lemma dom_right (hF : LocalHypsCoreW cϱ p F) (hν : NuBound p B ν) (hT : 0 < p.T) {τ : ℝ} (hτ : 2 * p.T < τ) :
    (∑ k ∈ Finset.range p.d, psiA cϱ p (τ - p.tau k)) * |ν τ| ≤ Mtot cϱ p B (τ - 2 * p.T) :=
  (mul_le_mul_of_nonneg_right (sigma_le_right hF hT.le hτ.le) (abs_nonneg _)).trans <|
    Sgrid_mul_abs_nu_le_Mtot hF hν hT (by linarith)
      (fun h => abs_le.2 ⟨by linarith, by linarith⟩) (fun h => abs_le.2 ⟨by linarith, by linarith⟩)

/-! ### N2: integrating the majorant -/

private lemma integrableOn_min_div_Ioc (hF : LocalHypsCoreW cϱ p F) {a b : ℝ} (ha : 0 ≤ a) :
    IntegrableOn (fun Δ : ℝ => min (∫ r in Ioi 0, psiA cϱ p r) (cϱ / (p.w * Δ))) (Ioc a b) := by
  have hΨ0 : 0 ≤ ∫ r in Ioi 0, psiA cϱ p r := setIntegral_nonneg measurableSet_Ioi fun r _ => psiA_nonneg_of hF r
  have hc : (0 : ℝ) ≤ cϱ := by linarith [hF.four_le_cϱ]
  have hw : 0 < p.w := by linarith [hF.one_le_w]
  refine Integrable.mono' (g := fun _ => ∫ r in Ioi 0, psiA cϱ p r)
    (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))
    (measurable_const.min (measurable_const.div (measurable_const.mul measurable_id))).aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_Ioc fun Δ hΔ => ?_)
  have hΔ0 : 0 < Δ := lt_of_le_of_lt ha hΔ.1
  rw [Real.norm_eq_abs, abs_of_nonneg (le_min hΨ0 (by positivity))]; exact min_le_left _ _

lemma Mnear_integrableOn (hF : LocalHypsCoreW cϱ p F) (_hT : 0 < p.T) :
    IntegrableOn (Mnear cϱ p B) (Ioc 0 (2 * p.T)) :=
  (hF.psi_integrable.integrableOn.add ((integrableOn_min_div_Ioc hF le_rfl).const_mul _)).const_mul _

/-- rpow form of the far majorant on Δ > 0. -/
lemma Mfar_eq_rpow (hT : 0 < p.T) {Δ : ℝ} (hΔ : 0 < Δ) :
    Mfar cϱ p B Δ = p.d * (cϱ / p.w) * (B * Δ ^ (-2 : ℝ) + (2 / Real.sqrt p.T) * Δ ^ (-(3 / 2) : ℝ)) := by
  unfold Mfar
  rw [Real.rpow_neg hΔ.le, Real.rpow_two, show (-(3 / 2) : ℝ) = 1 / 2 - 2 by norm_num,
    Real.rpow_sub hΔ, Real.rpow_two, Real.sqrt_div hΔ.le, Real.sqrt_eq_rpow]
  have : Real.sqrt p.T ≠ 0 := (Real.sqrt_pos.mpr hT).ne'; field_simp

lemma Mfar_integrableOn (_hF : LocalHypsCoreW cϱ p F) (hT : 0 < p.T) :
    IntegrableOn (Mfar cϱ p B) (Ioi (2 * p.T)) := by
  have h2T : 0 < 2 * p.T := by linarith
  exact IntegrableOn.congr_fun
    ((((integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) h2T).const_mul B).add
      ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-(3 / 2) : ℝ) < -1) h2T).const_mul
        (2 / Real.sqrt p.T))).const_mul (p.d * (cϱ / p.w)))
    (fun Δ hΔ => by dsimp only [Pi.add_apply]; exact (Mfar_eq_rpow hT (lt_trans h2T hΔ)).symm) measurableSet_Ioi

lemma Mtot_integrable (hF : LocalHypsCoreW cϱ p F) (hT : 0 < p.T) : Integrable (Mtot cϱ p B) :=
  ((integrable_indicator_iff measurableSet_Ioc).mpr (Mnear_integrableOn hF hT)).add
    ((integrable_indicator_iff measurableSet_Ioi).mpr (Mfar_integrableOn hF hT))

lemma integral_Mtot_eq (hF : LocalHypsCoreW cϱ p F) (hT : 0 < p.T) :
    ∫ Δ in Ioi 0, Mtot cϱ p B Δ
      = (∫ Δ in Ioc 0 (2 * p.T), Mnear cϱ p B Δ) + ∫ Δ in Ioi (2 * p.T), Mfar cϱ p B Δ := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun Δ hΔ => by
      have hΔ' : Δ ≤ 0 := not_lt.mp hΔ
      simp [Mtot, indicator_of_notMem (fun h : Δ ∈ Ioc 0 (2 * p.T) => not_lt.mpr hΔ' h.1),
        indicator_of_notMem (fun h : Δ ∈ Ioi (2 * p.T) => not_lt.mpr hΔ' (lt_trans (by linarith) h))])]
  unfold Mtot
  rw [integral_add ((integrable_indicator_iff measurableSet_Ioc).mpr (Mnear_integrableOn hF hT))
      ((integrable_indicator_iff measurableSet_Ioi).mpr (Mfar_integrableOn hF hT)),
    integral_indicator measurableSet_Ioc, integral_indicator measurableSet_Ioi]

/-- near integral (§5.3): ∫_0^{2T} Mnear ≤ B[Ψ' + (L/2π)(Ψ' + (c/w) log 2T)],  Ψ' = ∫_0^∞ ψ. -/
lemma integral_Mnear_le (hF : LocalHypsCoreW cϱ p F) (hB : 0 ≤ B) (hT : 1 ≤ p.T) :
    ∫ Δ in Ioc 0 (2 * p.T), Mnear cϱ p B Δ
      ≤ B * ((∫ r in Ioi 0, psiA cϱ p r)
        + p.L / (2 * π) * ((∫ r in Ioi 0, psiA cϱ p r) + cϱ / p.w * Real.log (2 * p.T))) := by
  set Ψ' := ∫ r in Ioi 0, psiA cϱ p r
  have hL := hF.L_pos; have h12 : (1 : ℝ) ≤ 2 * p.T := by linarith
  have h1 : ∫ Δ in Ioc 0 (2 * p.T), psiA cϱ p Δ ≤ Ψ' :=
    setIntegral_mono_set hF.psi_integrable.integrableOn
      (Filter.Eventually.of_forall fun r => psiA_nonneg_of hF r)
      (Filter.Eventually.of_forall Ioc_subset_Ioi_self)
  have h2 : ∫ Δ in Ioc 0 (2 * p.T), min Ψ' (cϱ / (p.w * Δ)) ≤ Ψ' + cϱ / p.w * Real.log (2 * p.T) := by
    rw [← Set.Ioc_union_Ioc_eq_Ioc zero_le_one h12,
      setIntegral_union (Set.disjoint_left.mpr fun _ hx hx' => not_lt.mpr hx.2 hx'.1)
        measurableSet_Ioc (integrableOn_min_div_Ioc hF le_rfl) (integrableOn_min_div_Ioc hF zero_le_one)]
    have ha : ∫ Δ in Ioc 0 1, min Ψ' (cϱ / (p.w * Δ)) ≤ Ψ' :=
      (setIntegral_mono_on (integrableOn_min_div_Ioc hF le_rfl)
        (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))
        measurableSet_Ioc fun _ _ => min_le_left _ _).trans_eq
        (by rw [setIntegral_const]; simp [Measure.real, Real.volume_Ioc]; rfl)
    have hcont : ContinuousOn (fun Δ : ℝ => cϱ / p.w * Δ⁻¹) (Icc 1 (2 * p.T)) :=
      continuousOn_const.mul (continuousOn_inv₀.mono fun x hx => (lt_of_lt_of_le one_pos hx.1).ne')
    have hb : ∫ Δ in Ioc 1 (2 * p.T), min Ψ' (cϱ / (p.w * Δ)) ≤ cϱ / p.w * Real.log (2 * p.T) :=
      (setIntegral_mono_on (integrableOn_min_div_Ioc hF zero_le_one)
        (hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self) measurableSet_Ioc fun Δ _ => by
          rw [← div_eq_mul_inv, ← div_mul_eq_div_div]; exact min_le_right _ _).trans_eq <| by
        rw [integral_const_mul, ← intervalIntegral.integral_of_le h12, integral_inv_of_pos one_pos (by linarith), div_one]
    linarith
  unfold Mnear
  rw [integral_const_mul, integral_add hF.psi_integrable.integrableOn
    ((integrableOn_min_div_Ioc hF le_rfl).const_mul _), integral_const_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add h1 (mul_le_mul_of_nonneg_left h2 (by positivity))) hB

/-- far integral (§5.3): ∫_{2T}^∞ Mfar ≤ (d/T)(c/w)(B/2 + 4). -/
lemma integral_Mfar_le (hF : LocalHypsCoreW cϱ p F) (hB : 0 ≤ B) (hT : 1 ≤ p.T) :
    ∫ Δ in Ioi (2 * p.T), Mfar cϱ p B Δ ≤ p.d / p.T * (cϱ / p.w) * (B / 2 + 4) := by
  have hT0 : 0 < p.T := by linarith
  have h2T : 0 < 2 * p.T := by linarith
  have hc : (0 : ℝ) ≤ cϱ := by linarith [hF.four_le_cϱ]
  have hw : 0 < p.w := by linarith [hF.one_le_w]
  have e : ∫ Δ in Ioi (2 * p.T), Mfar cϱ p B Δ = p.d * (cϱ / p.w) *
      (B * (1 / (2 * p.T)) + 2 / Real.sqrt p.T * (2 * (2 * p.T) ^ (-(1 / 2) : ℝ))) := by
    rw [setIntegral_congr_fun measurableSet_Ioi
        (fun Δ hΔ => Mfar_eq_rpow (cϱ := cϱ) hT0 (lt_trans h2T hΔ)),
      integral_const_mul, integral_add
        ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) h2T).const_mul _)
        ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-(3 / 2) : ℝ) < -1) h2T).const_mul _),
      integral_const_mul, integral_const_mul,
      integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) h2T,
      integral_Ioi_rpow_of_lt (by norm_num : (-(3 / 2) : ℝ) < -1) h2T]
    congr 1; congr 1
    · rw [show (-2 : ℝ) + 1 = -1 by norm_num, Real.rpow_neg_one]; field_simp
    · rw [show (-(3 / 2) : ℝ) + 1 = -(1 / 2) by norm_num]; field_simp
  rw [e]
  have hsq : (2 * p.T) ^ (-(1 / 2) : ℝ) ≤ 1 / Real.sqrt p.T := by
    rw [Real.rpow_neg h2T.le, ← Real.sqrt_eq_rpow, one_div]
    exact inv_anti₀ (Real.sqrt_pos.mpr hT0) (Real.sqrt_le_sqrt (by linarith))
  have key : B * (1 / (2 * p.T)) + 2 / Real.sqrt p.T * (2 * (2 * p.T) ^ (-(1 / 2) : ℝ))
      ≤ 1 / p.T * (B / 2 + 4) := by
    have h1 : 2 / Real.sqrt p.T * (2 * (2 * p.T) ^ (-(1 / 2) : ℝ)) ≤ 4 / p.T :=
      (by gcongr : _ ≤ 2 / Real.sqrt p.T * (2 * (1 / Real.sqrt p.T))).trans_eq <| by
        rw [show 2 / Real.sqrt p.T * (2 * (1 / Real.sqrt p.T)) = 4 / (Real.sqrt p.T * Real.sqrt p.T) by ring,
          Real.mul_self_sqrt hT0.le]
    have h2 : B * (1 / (2 * p.T)) + 4 / p.T = 1 / p.T * (B / 2 + 4) := by field_simp
    linarith
  exact (mul_le_mul_of_nonneg_left key (by positivity)).trans_eq (by field_simp)

private lemma I_compl_eq (p : Setting) : (p.I)ᶜ = Iio p.T ∪ Ioi (2 * p.T) := by
  ext x; simp only [Setting.I, Zeta23.Iwin, Set.mem_compl_iff, Set.mem_Icc, Set.mem_union,
    Set.mem_Iio, Set.mem_Ioi, not_and_or, not_le]

/-- integrability of N2's integrand on ℝ ∖ I. -/
theorem integrableOn_sigma_mul_abs_nuX (hνc : Continuous ν) (hF : LocalHypsCoreW cϱ p F)
    (hν : NuBound p B ν) (hT : 1 ≤ p.T) :
    IntegrableOn (fun τ : ℝ =>
      (∑ k ∈ Finset.range p.d, psiA cϱ p (τ - p.tau k)) * |ν τ|) (p.I)ᶜ := by
  have hT0 : 0 < p.T := by linarith
  have hmeas : AEStronglyMeasurable (fun τ : ℝ =>
      (∑ k ∈ Finset.range p.d, psiA cϱ p (τ - p.tau k)) * |ν τ|) volume :=
    (Finset.aestronglyMeasurable_fun_sum (Finset.range p.d) fun k _ =>
      (psiA_shift_integrable hF (p.tau k)).aestronglyMeasurable).mul hνc.abs.aestronglyMeasurable
  have hnn : ∀ τ, 0 ≤ (∑ k ∈ Finset.range p.d, psiA cϱ p (τ - p.tau k)) * |ν τ| :=
    fun τ => mul_nonneg (Finset.sum_nonneg fun k _ => psiA_nonneg_of hF _) (abs_nonneg _)
  rw [I_compl_eq]
  refine IntegrableOn.union
    (Integrable.mono' ((Mtot_integrable (B := B) hF hT0).comp_sub_left p.T).integrableOn
      hmeas.restrict (ae_restrict_of_forall_mem measurableSet_Iio fun τ hτ => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hnn τ)]; exact dom_left hF hν hT0 hτ))
    (Integrable.mono' ((Mtot_integrable (B := B) hF hT0).comp_sub_right (2 * p.T)).integrableOn
      hmeas.restrict (ae_restrict_of_forall_mem measurableSet_Ioi fun τ hτ => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hnn τ)]; exact dom_right hF hν hT0 hτ))

/-- log(2T) = log(4π) + l ≤ l + 12. -/
lemma log_two_mul_T_le (hT : 0 < p.T) : Real.log (2 * p.T) ≤ p.l + 12 := by
  have h4π : 0 < 4 * π := by positivity
  have h2 : Real.log (2 * p.T) = Real.log (4 * π) + p.l := by
    rw [show 2 * p.T = (4 * π) * (p.T / (2 * π)) by field_simp; ring,
      Real.log_mul h4π.ne' (by positivity)]; rfl
  linarith [Real.log_le_sub_one_of_pos h4π, Real.pi_lt_d2]

/-- **N2, raw form** (§5.3): the common core of `nu_grid_bound` / `nu_grid_bound_L` — the majorant
integrated on both half-lines, before the polynomial endgame:
  ∫_{τ∉I}|ν|σ ≤ 2·(B·(2 + 2L + (25/2)c_ϱL + c_ϱL²/2 + c_ϱLl) + L·c_ϱ·B),   any level B ≥ 8. -/
theorem nu_grid_bound_raw (hνc : Continuous ν) (hF : LocalHypsCoreW cϱ p F) (hν : NuBound p B ν)
    (hB8 : 8 ≤ B) (hT : 2 * π * Real.exp 8 ≤ p.T) :
    ∫ τ in (p.I)ᶜ, (∑ k ∈ Finset.range p.d, psiA cϱ p (τ - p.tau k)) * |ν τ|
      ≤ 2 * (B * (2 + 2 * p.L + 25 / 2 * cϱ * p.L + cϱ * p.L ^ 2 / 2 + cϱ * p.L * p.l)
          + p.L * cϱ * B) := by
  have hT1 : 1 ≤ p.T := Setting.one_le_T (by norm_num) hT
  have hT0 : 0 < p.T := by linarith
  have hL := hF.L_pos; have hc : (0 : ℝ) ≤ cϱ := by linarith [hF.four_le_cϱ]
  have hw : 0 < p.w := by linarith [hF.one_le_w]
  have hB : 0 ≤ B := by linarith
  have hint := integrableOn_sigma_mul_abs_nuX hνc hF hν hT1
  rw [I_compl_eq] at hint ⊢
  rw [setIntegral_union (Set.disjoint_left.mpr fun _ hx hx' => by simp only [Set.mem_Iio, Set.mem_Ioi] at hx hx'; linarith)
    measurableSet_Ioi (hint.mono_set Set.subset_union_left) (hint.mono_set Set.subset_union_right)]
  have hleft : ∫ τ in Iio p.T, (∑ k ∈ Finset.range p.d, psiA cϱ p (τ - p.tau k)) * |ν τ| ≤ ∫ Δ in Ioi 0, Mtot cϱ p B Δ :=
    (setIntegral_mono_on (hint.mono_set Set.subset_union_left)
      ((Mtot_integrable (B := B) hF hT0).comp_sub_left p.T).integrableOn measurableSet_Iio
      fun _ hτ => dom_left hF hν hT0 hτ).trans_eq (setIntegral_Iio_comp_sub_left _ _)
  have hright : ∫ τ in Ioi (2 * p.T), (∑ k ∈ Finset.range p.d, psiA cϱ p (τ - p.tau k)) * |ν τ| ≤ ∫ Δ in Ioi 0, Mtot cϱ p B Δ :=
    (setIntegral_mono_on (hint.mono_set Set.subset_union_right)
      ((Mtot_integrable (B := B) hF hT0).comp_sub_right (2 * p.T)).integrableOn measurableSet_Ioi
      fun _ hτ => dom_right hF hν hT0 hτ).trans_eq (setIntegral_Ioi_comp_sub_right _ _)
  set Ψ' := ∫ r in Ioi 0, psiA cϱ p r
  have hΨ0 : 0 ≤ Ψ' := setIntegral_nonneg measurableSet_Ioi fun r _ => psiA_nonneg_of hF r
  have hΨ1 : Ψ' ≤ 2 + cϱ * p.L / 2 := by linarith [hF.integral_psi_Ioi_le, log_cϱL_div_4w_le hF]
  have hcw : cϱ / p.w ≤ cϱ := div_le_self hc hF.one_le_w
  have hdT : p.d / p.T ≤ p.L := (div_le_iff₀ hT0).mpr <|
    (p.d_le (by positivity)).trans (div_le_self (by positivity) (by linarith [Real.pi_gt_three]))
  have h2π : p.L / (2 * π) ≤ p.L := div_le_self hL.le (by linarith [Real.pi_gt_three])
  have hlog0 : 0 ≤ Real.log (2 * p.T) := Real.log_nonneg (by linarith)
  have hinner : Ψ' + cϱ / p.w * Real.log (2 * p.T) ≤ (2 + cϱ * p.L / 2) + cϱ * (p.l + 12) := by
    linarith [mul_le_mul hcw (log_two_mul_T_le (p := p) hT0) hlog0 hc]
  have hnear : B * (Ψ' + p.L / (2 * π) * (Ψ' + cϱ / p.w * Real.log (2 * p.T)))
      ≤ B * ((2 + cϱ * p.L / 2) + p.L * ((2 + cϱ * p.L / 2) + cϱ * (p.l + 12))) :=
    mul_le_mul_of_nonneg_left (add_le_add hΨ1 (mul_le_mul h2π hinner (by positivity) hL.le)) hB
  have hfar : p.d / p.T * (cϱ / p.w) * (B / 2 + 4) ≤ p.L * cϱ * B :=
    mul_le_mul (mul_le_mul hdT hcw (by positivity) hL.le) (by linarith) (by positivity) (by positivity)
  have hside : ∫ Δ in Ioi 0, Mtot cϱ p B Δ
      ≤ B * (2 + 2 * p.L + 25 / 2 * cϱ * p.L + cϱ * p.L ^ 2 / 2 + cϱ * p.L * p.l) + p.L * cϱ * B := by
    rw [integral_Mtot_eq hF hT0]
    exact (add_le_add (integral_Mnear_le hF hB hT1) (integral_Mfar_le hF hB hT1)).trans
      (add_le_add (hnear.trans_eq (by ring)) hfar)
  linarith

/-- **N2** (§5.3, "∫_{τ∉I}|ν_X|σ ≪ BLl", σ(τ) := Σ_{k<d} ψ(τ−τ_k))  (paper regime B ≥ l, L ≤ 2l). -/
theorem nu_grid_bound (hνc : Continuous ν) (hF : LocalHypsCoreW cϱ p F) (hν : NuBound p B ν)
    (hBl : p.l ≤ B) (hL2l : p.L ≤ 2 * p.l)
    (hT : 2 * π * Real.exp 8 ≤ p.T) :
    ∫ τ in (p.I)ᶜ, (∑ k ∈ Finset.range p.d, psiA cϱ p (τ - p.tau k)) * |ν τ|
      ≤ CN2 cϱ * (B * (p.L * p.l)) := by
  have hl8 : 8 ≤ p.l := Setting.le_l_of_T hT; have hL8 : 8 ≤ p.L := hF.eight_le_L
  have hc : (0 : ℝ) ≤ cϱ := by linarith [hF.four_le_cϱ]
  have hB : 0 ≤ B := by linarith
  have inner : 4 + 4 * p.L + 27 * cϱ * p.L + cϱ * p.L ^ 2 + 2 * cϱ * p.L * p.l
      ≤ 100 * (1 + cϱ) * (p.L * p.l) := by
    nlinarith [mul_nonneg hc (show 0 ≤ p.L * p.l - p.L by nlinarith),
      mul_nonneg hc (show 0 ≤ 2 * (p.L * p.l) - p.L ^ 2 by nlinarith),
      mul_nonneg hc (show (0 : ℝ) ≤ p.L * p.l by nlinarith)]
  have hCN2 : 100 * (1 + cϱ) ≤ CN2 cϱ := by
    rw [CN2_def, abs_of_nonneg hc]; linarith [abs_nonneg (Real.log cϱ)]
  exact (nu_grid_bound_raw hνc hF hν (by linarith) hT).trans <|
    (by linarith [mul_le_mul_of_nonneg_left inner hB] :
      _ ≤ 100 * (1 + cϱ) * (B * (p.L * p.l))).trans
    (mul_le_mul_of_nonneg_right hCN2 (mul_nonneg hB (by nlinarith)))

end PrimeSide
end Zeta23
