/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/

import Mathlib

/-!
# MV step 0 — spacing lemmas for admissible weights

For an injective `freq : ι → ℝ` on a finite index type with ADMISSIBLE weights `δ`
(`0 < δ r` and `δ r ≤ |freq r − freq s|` for all `s ≠ r` — the shape of Zeta23.MVHilbert),
the open intervals `I_t = (freq t − δ t/2, freq t + δ t/2)` are pairwise disjoint, giving
by comparison with `∫ |u − freq s|^{−σ} du`:

* `spacing_sq`   (σ = 2):  Σ_{t≠s} δ t/(freq s − freq t)²  ≤  9/δ s
* `spacing_four` (σ = 4):  Σ_{t≠s} δ t/(freq s − freq t)⁴  ≤  27/(δ s)³
* `two_point`:  Σ_{k≠ℓ,m} δ k/((freq k − freq ℓ)²(freq k − freq m)²)
                  ≤ 36(δ ℓ + δ m)/(δ ℓ · δ m · (freq ℓ − freq m)²)

These replace [Preissmann 1984, Lemmes 1 & 6] (cited without proof in arXiv:2203.14950)
with elementary arguments at worse constants — sufficient for the ∃C form.
-/

noncomputable section
open MeasureTheory Real Set Finset
open scoped BigOperators

namespace Zeta23
namespace MV

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Admissibility of weights (matches Zeta23.MVHilbert's hypotheses). -/
structure Adm (freq δ : ι → ℝ) : Prop where
  inj : Function.Injective freq
  pos : ∀ r, 0 < δ r
  le : ∀ r s, r ≠ s → δ r ≤ |freq r - freq s|

namespace Adm

variable {freq δ : ι → ℝ} (h : Adm freq δ)

/-- The interval `I_t`. -/
def itv (t : ι) : Set ℝ := Set.Ioo (freq t - δ t / 2) (freq t + δ t / 2)

omit [Fintype ι] [DecidableEq ι] in
/-- Centers are far apart: `(δ t + δ t')/2 ≤ |freq t − freq t'|` for `t ≠ t'`. -/
lemma centers_far (h : Adm freq δ) {t t' : ι} (htt : t ≠ t') :
    (δ t + δ t') / 2 ≤ |freq t - freq t'| := by
  have h1 := h.le t t' htt
  have h2 := h.le t' t htt.symm
  rw [abs_sub_comm] at h2
  rcases le_total (δ t) (δ t') with hd | hd <;> linarith

omit [Fintype ι] [DecidableEq ι] in
/-- The intervals are pairwise disjoint. -/
lemma itv_disjoint (h : Adm freq δ) :
    Set.univ.PairwiseDisjoint (fun t : ι => Adm.itv (freq := freq) (δ := δ) t) := by
  intro t _ t' _ htt
  have hfar := h.centers_far htt
  rw [Function.onFun, Set.disjoint_left]
  intro u hu hu'
  simp only [Adm.itv, Set.mem_Ioo] at hu hu'
  rcases abs_cases (freq t - freq t') with ⟨he, _⟩ | ⟨he, _⟩ <;> rw [he] at hfar <;>
    linarith [hu.1, hu.2, hu'.1, hu'.2]

omit [Fintype ι] [DecidableEq ι] in
/-- For `u ∈ I_t`, `t ≠ s`: `|freq s − u| ≤ (3/2)|freq s − freq t|` and `δ s/2 ≤ |u − freq s|`. -/
lemma abs_le_of_mem_itv (h : Adm freq δ) {s t : ι} (hts : t ≠ s) {u : ℝ}
    (hu : u ∈ Adm.itv (freq := freq) (δ := δ) t) :
    |freq s - u| ≤ 3 / 2 * |freq s - freq t| ∧ δ s / 2 ≤ |u - freq s| := by
  simp only [Adm.itv, Set.mem_Ioo] at hu
  have hut : |u - freq t| ≤ δ t / 2 := by rw [abs_le]; constructor <;> linarith
  have hst : δ t ≤ |freq s - freq t| := by rw [abs_sub_comm]; exact h.le t s hts
  have hss : δ s ≤ |freq s - freq t| := h.le s t (Ne.symm hts)
  constructor
  · calc |freq s - u| = |(freq s - freq t) + (freq t - u)| := by ring_nf
      _ ≤ |freq s - freq t| + |freq t - u| := abs_add_le _ _
      _ = |freq s - freq t| + |u - freq t| := by rw [abs_sub_comm (freq t) u]
      _ ≤ |freq s - freq t| + δ t / 2 := by linarith
      _ ≤ 3 / 2 * |freq s - freq t| := by linarith
  · have key : |freq s - freq t| ≤ |freq s - u| + |u - freq t| := by
      calc |freq s - freq t| = |(freq s - u) + (u - freq t)| := by ring_nf
        _ ≤ |freq s - u| + |u - freq t| := abs_add_le _ _
    rw [abs_sub_comm u (freq s)]
    linarith

/-- Closed-form tail integral: `∫_{Icc a b} (u−c)^{-2m} du = ((a−c)^{-(2m-1)} − (b−c)^{-(2m-1)})/(2m-1)`
for `m ≥ 1` and `c ∉ [a,b]`. -/
lemma integral_inv_even_pow_Icc {a b c : ℝ} (hab : a ≤ b) (hc : c < a ∨ b < c) {m : ℕ} (hm : 0 < m) :
    ∫ u in Set.Icc a b, ((u - c) ^ (2 * m))⁻¹
      = ((a - c) ^ (2 * m - 1))⁻¹ / (2 * m - 1 : ℝ) - ((b - c) ^ (2 * m - 1))⁻¹ / (2 * m - 1 : ℝ) := by
  have h0 : (0 : ℝ) ∉ Set.uIcc (a - c) (b - c) := by
    rw [Set.mem_uIcc]; rcases hc with hc | hc <;> (push Not; constructor <;> intro <;> linarith)
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
  have e1 : ∀ u : ℝ, ((u - c) ^ (2 * m))⁻¹ = (u - c) ^ (-(2 * m : ℤ)) := fun u => by
    rw [zpow_neg]; norm_cast
  simp_rw [e1]
  have hne : (-(2 * m : ℤ)) ≠ -1 := by omega
  rw [intervalIntegral.integral_comp_sub_right (fun x => x ^ (-(2 * m : ℤ))) c,
    integral_zpow (Or.inr ⟨hne, h0⟩)]
  have hexp : (-(2 * m : ℤ) + 1) = -((2 * m - 1 : ℕ) : ℤ) := by omega
  rw [hexp, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast,
    show (((-(2 * (m : ℤ)) : ℤ) : ℝ) + 1) = -(2 * (m : ℝ) - 1) by push_cast; ring,
    div_neg]
  ring

section MainSpacing
variable (h : Adm freq δ) (s : ι)

/-- The two-sided tail window around `freq s`, radius `R`. -/
private def window (freq δ : ι → ℝ) (s : ι) (R : ℝ) : Set ℝ :=
  Set.Icc (freq s - R) (freq s - δ s / 2) ∪ Set.Icc (freq s + δ s / 2) (freq s + R)

omit [Fintype ι] [DecidableEq ι] in
private lemma mem_window (h : Adm freq δ) {s t : ι} (hts : t ≠ s) {R : ℝ}
    (hR : 3 / 2 * |freq s - freq t| ≤ R) {u : ℝ}
    (hu : u ∈ Adm.itv (freq := freq) (δ := δ) t) : u ∈ window freq δ s R := by
  have hb := h.abs_le_of_mem_itv hts hu
  have h1 : |u - freq s| ≤ R := by rw [abs_sub_comm]; exact hb.1.trans hR
  rcases le_total u (freq s) with hle | hle
  · left
    rw [abs_of_nonpos (by linarith : u - freq s ≤ 0)] at h1 hb
    exact ⟨by linarith, by linarith [hb.2]⟩
  · right
    rw [abs_of_nonneg (by linarith : 0 ≤ u - freq s)] at h1 hb
    exact ⟨by linarith [hb.2], by linarith⟩

omit [Fintype ι] [DecidableEq ι] in
private lemma window_integrable {s : ι} {R : ℝ} (hδs : 0 < δ s) {k : ℕ} :
    MeasureTheory.IntegrableOn (fun u => ((u - freq s) ^ k)⁻¹) (window freq δ s R) := by
  refine ContinuousOn.integrableOn_compact (isCompact_Icc.union isCompact_Icc)
    (((continuous_sub_right (freq s)).pow k).continuousOn.inv₀ fun u hu => pow_ne_zero k ?_)
  rcases hu with hu | hu <;> (simp only [Set.mem_Icc] at hu; intro hh; linarith)

/-- **Unified even-power spacing lemma** (`σ = 2m`, `m ≥ 1`):
`Σ_{t≠s} δ t / (freq s − freq t)^{2m} ≤ 3^{2m} / ((2m − 1) · (δ s)^{2m − 1})`. -/
theorem spacing_even_pow (h : Adm freq δ) (s : ι) (m : ℕ) (hm : 0 < m) :
    ∑ t ∈ Finset.univ.erase s, δ t / (freq s - freq t) ^ (2 * m)
      ≤ 3 ^ (2 * m) / ((2 * m - 1 : ℝ) * δ s ^ (2 * m - 1)) := by
  classical
  have hδs := h.pos s
  have hm1 : (0 : ℝ) < 2 * m - 1 := by
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  rcases Finset.eq_empty_or_nonempty (Finset.univ.erase s) with he | ⟨t₀, ht₀⟩
  · rw [he, Finset.sum_empty]; positivity
  set g : ℝ → ℝ := fun u => ((u - freq s) ^ (2 * m))⁻¹
  set M : ℝ := Finset.univ.sup' ⟨s, Finset.mem_univ s⟩ (fun t => |freq s - freq t|)
  set R : ℝ := 3 / 2 * M + 1 with hR
  have hMle : ∀ t : ι, |freq s - freq t| ≤ M := fun t =>
    Finset.le_sup' (fun r => |freq s - freq r|) (Finset.mem_univ t)
  have hδM : δ s ≤ M := (h.le s t₀ (Finset.ne_of_mem_erase ht₀).symm).trans (hMle t₀)
  have hRδ : δ s / 2 ≤ R := by linarith
  have hintW : MeasureTheory.IntegrableOn g (window freq δ s R) :=
    window_integrable (freq := freq) (δ := δ) hδs
  have hsub : ∀ t ∈ Finset.univ.erase s, Adm.itv (freq := freq) (δ := δ) t ⊆ window freq δ s R :=
    fun t ht _ hu => mem_window h (Finset.ne_of_mem_erase ht) (by linarith [hMle t]) hu
  have heven : ∀ x : ℝ, x ^ (2 * m) = |x| ^ (2 * m) := fun x => by
    rw [pow_mul, pow_mul, sq_abs]
  have hper : ∀ t ∈ Finset.univ.erase s, δ t / (freq s - freq t) ^ (2 * m)
      ≤ (3 / 2 : ℝ) ^ (2 * m) * ∫ u in Adm.itv (freq := freq) (δ := δ) t, g u := by
    intro t ht
    have hts : t ≠ s := Finset.ne_of_mem_erase ht
    have hfst : 0 < |freq s - freq t| := abs_pos.2 (sub_ne_zero.2 fun hh => hts (h.inj hh.symm))
    have hδt := h.pos t
    have hlow : ∀ u ∈ Adm.itv (freq := freq) (δ := δ) t,
        ((3 / 2 : ℝ) ^ (2 * m) * (freq s - freq t) ^ (2 * m))⁻¹ ≤ g u := by
      intro u hu
      have hb := h.abs_le_of_mem_itv hts hu
      have hu0 : 0 < |u - freq s| := lt_of_lt_of_le (by linarith) hb.2
      have hpow : (u - freq s) ^ (2 * m) ≤ (3 / 2 : ℝ) ^ (2 * m) * (freq s - freq t) ^ (2 * m) := by
        rw [heven (u - freq s), heven (freq s - freq t), ← mul_pow, abs_sub_comm u]
        exact pow_le_pow_left₀ (abs_nonneg _) hb.1 (2 * m)
      exact (inv_le_inv₀ (mul_pos (by positivity) (by rw [heven]; positivity))
        (by rw [heven]; positivity)).2 hpow
    have h1 := MeasureTheory.setIntegral_mono_on
      (MeasureTheory.integrableOn_const (by simp [Adm.itv]))
      (hintW.mono_set (hsub t ht)) measurableSet_Ioo hlow
    have hvol : (volume (Adm.itv (freq := freq) (δ := δ) t)).toReal = δ t := by
      rw [Adm.itv, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith)]; ring
    rw [MeasureTheory.setIntegral_const, smul_eq_mul, MeasureTheory.measureReal_def, hvol] at h1
    calc δ t / (freq s - freq t) ^ (2 * m)
        = (3 / 2 : ℝ) ^ (2 * m) * (δ t * ((3 / 2 : ℝ) ^ (2 * m) * (freq s - freq t) ^ (2 * m))⁻¹) := by
          field_simp
      _ ≤ (3 / 2 : ℝ) ^ (2 * m) * ∫ u in Adm.itv (freq := freq) (δ := δ) t, g u := by gcongr
  have hsum : ∑ t ∈ Finset.univ.erase s, ∫ u in Adm.itv (freq := freq) (δ := δ) t, g u
      = ∫ u in ⋃ t ∈ Finset.univ.erase s, Adm.itv (freq := freq) (δ := δ) t, g u :=
    (MeasureTheory.integral_biUnion_finset (Finset.univ.erase s) (fun _ _ => measurableSet_Ioo)
      (h.itv_disjoint.subset (Set.subset_univ _)) (fun t ht => hintW.mono_set (hsub t ht))).symm
  have hUmono : ∫ u in ⋃ t ∈ Finset.univ.erase s, Adm.itv (freq := freq) (δ := δ) t, g u
      ≤ ∫ u in window freq δ s R, g u :=
    MeasureTheory.setIntegral_mono_set hintW
      (Filter.Eventually.of_forall fun u => by simp only [g]; rw [heven]; positivity)
      (Filter.Eventually.of_forall (Set.iUnion₂_subset hsub))
  have hwindow : ∫ u in window freq δ s R, g u
      ≤ 2 * ((δ s / 2) ^ (2 * m - 1))⁻¹ / (2 * m - 1 : ℝ) := by
    have hd : Disjoint (Set.Icc (freq s - R) (freq s - δ s / 2))
        (Set.Icc (freq s + δ s / 2) (freq s + R)) := by
      rw [Set.disjoint_left]; intro u hu hu'; simp only [Set.mem_Icc] at hu hu'; linarith
    rw [window, MeasureTheory.setIntegral_union hd measurableSet_Icc
      (hintW.mono_set Set.subset_union_left) (hintW.mono_set Set.subset_union_right)]
    have hodd : Odd (2 * m - 1) := ⟨m - 1, by omega⟩
    have hleft : ∫ u in Set.Icc (freq s - R) (freq s - δ s / 2), g u
        = ((δ s / 2) ^ (2 * m - 1))⁻¹ / (2 * m - 1 : ℝ) - (R ^ (2 * m - 1))⁻¹ / (2 * m - 1 : ℝ) := by
      rw [integral_inv_even_pow_Icc (by linarith) (Or.inr (by linarith)) hm,
        show freq s - R - freq s = -R by ring, show freq s - δ s / 2 - freq s = -(δ s / 2) by ring,
        hodd.neg_pow, hodd.neg_pow, inv_neg, inv_neg]
      ring
    have hright : ∫ u in Set.Icc (freq s + δ s / 2) (freq s + R), g u
        = ((δ s / 2) ^ (2 * m - 1))⁻¹ / (2 * m - 1 : ℝ) - (R ^ (2 * m - 1))⁻¹ / (2 * m - 1 : ℝ) := by
      rw [integral_inv_even_pow_Icc (by linarith) (Or.inl (by linarith)) hm,
        show freq s + δ s / 2 - freq s = δ s / 2 by ring, show freq s + R - freq s = R by ring]
    rw [hleft, hright]
    have hR0 : 0 < R := by linarith
    have : 0 < (R ^ (2 * m - 1))⁻¹ / (2 * m - 1 : ℝ) := by positivity
    linarith [show 2 * ((δ s / 2) ^ (2 * m - 1))⁻¹ / (2 * m - 1 : ℝ)
      = ((δ s / 2) ^ (2 * m - 1))⁻¹ / (2 * m - 1 : ℝ) + ((δ s / 2) ^ (2 * m - 1))⁻¹ / (2 * m - 1 : ℝ) by ring]
  calc ∑ t ∈ Finset.univ.erase s, δ t / (freq s - freq t) ^ (2 * m)
      ≤ (3 / 2 : ℝ) ^ (2 * m) * ∑ t ∈ Finset.univ.erase s, ∫ u in Adm.itv (freq := freq) (δ := δ) t, g u := by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum hper
    _ ≤ (3 / 2 : ℝ) ^ (2 * m) * (2 * ((δ s / 2) ^ (2 * m - 1))⁻¹ / (2 * m - 1 : ℝ)) := by
        rw [hsum]; exact mul_le_mul_of_nonneg_left (hUmono.trans hwindow) (by positivity)
    _ = 3 ^ (2 * m) / ((2 * m - 1 : ℝ) * δ s ^ (2 * m - 1)) := by
        have h2p : (2 : ℝ) ^ (2 * m) = 2 * 2 ^ (2 * m - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel (by omega)]
        rw [div_pow, div_pow, inv_div, h2p]
        field_simp

/-- **Spacing lemma, σ = 2**: `Σ_{t≠s} δ t/(freq s − freq t)² ≤ 9/δ s`. -/
theorem spacing_sq (h : Adm freq δ) (s : ι) :
    ∑ t ∈ Finset.univ.erase s, δ t / (freq s - freq t) ^ 2 ≤ 9 / δ s :=
  (h.spacing_even_pow s 1 one_pos).trans_eq (by norm_num)

/-- **Spacing lemma, σ = 4**: `Σ_{t≠s} δ t/(freq s − freq t)⁴ ≤ 27/(δ s)³`. -/
theorem spacing_four (h : Adm freq δ) (s : ι) :
    ∑ t ∈ Finset.univ.erase s, δ t / (freq s - freq t) ^ 4 ≤ 27 / δ s ^ 3 :=
  (h.spacing_even_pow s 2 (by norm_num)).trans_eq (by norm_num; ring)

end MainSpacing

/-- **Two-point lemma** (replaces Preissmann Lemme 6 at constant 36). -/
theorem two_point (h : Adm freq δ) {l m : ι} (hlm : l ≠ m) :
    ∑ k ∈ (Finset.univ.erase l).erase m,
        δ k / ((freq k - freq l) ^ 2 * (freq k - freq m) ^ 2)
      ≤ 36 * (δ l + δ m) / (δ l * δ m * (freq l - freq m) ^ 2) := by
  classical
  have hδl := h.pos l
  have hδm := h.pos m
  have hflm : (freq l - freq m) ≠ 0 := sub_ne_zero.2 fun hh => hlm (h.inj hh)
  have hC : 0 < (freq l - freq m) ^ 2 := pow_two_pos_of_ne_zero hflm
  have esq : ∀ x y : ℝ, (x - y) ^ 2 = (y - x) ^ 2 := fun x y => by ring
  have hsplit : ∀ k ∈ (Finset.univ.erase l).erase m,
      δ k / ((freq k - freq l) ^ 2 * (freq k - freq m) ^ 2)
        ≤ δ k / (freq l - freq k) ^ 2 * (4 / (freq l - freq m) ^ 2)
          + δ k / (freq m - freq k) ^ 2 * (4 / (freq l - freq m) ^ 2) := by
    intro k hk
    have hkm : k ≠ m := Finset.ne_of_mem_erase hk
    have hkl : k ≠ l := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)
    have hkl' : (freq k - freq l) ≠ 0 := sub_ne_zero.2 fun hh => hkl (h.inj hh)
    have hkm' : (freq k - freq m) ≠ 0 := sub_ne_zero.2 fun hh => hkm (h.inj hh)
    have hA : 0 < (freq k - freq l) ^ 2 := pow_two_pos_of_ne_zero hkl'
    have hB : 0 < (freq k - freq m) ^ 2 := pow_two_pos_of_ne_zero hkm'
    have hδk := h.pos k
    have htri : |freq l - freq m| ≤ |freq k - freq l| + |freq k - freq m| := by
      calc |freq l - freq m| = |(freq l - freq k) + (freq k - freq m)| := by ring_nf
        _ ≤ |freq l - freq k| + |freq k - freq m| := abs_add_le _ _
        _ = |freq k - freq l| + |freq k - freq m| := by rw [abs_sub_comm (freq l) (freq k)]
    have habs : 0 ≤ |freq l - freq m| := abs_nonneg _
    rcases le_total (|freq l - freq m| / 2) (|freq k - freq m|) with hP | hP
    · -- k far from m: keep the l-factor, crush the m-factor
      have hBC : (freq l - freq m) ^ 2 / 4 ≤ (freq k - freq m) ^ 2 := by
        have := pow_le_pow_left₀ (by positivity) hP 2
        rw [div_pow, sq_abs, sq_abs] at this
        linarith
      have key : δ k / ((freq k - freq l) ^ 2 * (freq k - freq m) ^ 2)
          ≤ δ k / (freq l - freq k) ^ 2 * (4 / (freq l - freq m) ^ 2) := by
        have h1 : (1:ℝ) / (freq k - freq m) ^ 2 ≤ 4 / (freq l - freq m) ^ 2 := by
          rw [div_le_div_iff₀ hB hC]
          linarith
        have e : δ k / ((freq k - freq l) ^ 2 * (freq k - freq m) ^ 2)
            = (δ k / (freq l - freq k) ^ 2) * (1 / (freq k - freq m) ^ 2) := by
          rw [esq (freq k) (freq l), div_mul_eq_div_div, div_eq_mul_one_div]
        rw [e]
        exact mul_le_mul_of_nonneg_left h1 (by positivity)
      have hnn2 : 0 ≤ δ k / (freq m - freq k) ^ 2 * (4 / (freq l - freq m) ^ 2) := by positivity
      linarith
    · -- k far from l
      have hAC : (freq l - freq m) ^ 2 / 4 ≤ (freq k - freq l) ^ 2 := by
        have h2 : |freq l - freq m| / 2 ≤ |freq k - freq l| := by linarith
        have := pow_le_pow_left₀ (by positivity) h2 2
        rw [div_pow, sq_abs, sq_abs] at this
        linarith
      have key : δ k / ((freq k - freq l) ^ 2 * (freq k - freq m) ^ 2)
          ≤ δ k / (freq m - freq k) ^ 2 * (4 / (freq l - freq m) ^ 2) := by
        have h1 : (1:ℝ) / (freq k - freq l) ^ 2 ≤ 4 / (freq l - freq m) ^ 2 := by
          rw [div_le_div_iff₀ hA hC]
          linarith
        have e : δ k / ((freq k - freq l) ^ 2 * (freq k - freq m) ^ 2)
            = (δ k / (freq m - freq k) ^ 2) * (1 / (freq k - freq l) ^ 2) := by
          rw [mul_comm ((freq k - freq l) ^ 2) ((freq k - freq m) ^ 2),
            esq (freq k) (freq m), div_mul_eq_div_div, div_eq_mul_one_div]
        rw [e]
        exact mul_le_mul_of_nonneg_left h1 (by positivity)
      have hnn2 : 0 ≤ δ k / (freq l - freq k) ^ 2 * (4 / (freq l - freq m) ^ 2) := by positivity
      linarith
  calc ∑ k ∈ (Finset.univ.erase l).erase m,
        δ k / ((freq k - freq l) ^ 2 * (freq k - freq m) ^ 2)
      ≤ ∑ k ∈ (Finset.univ.erase l).erase m,
          (δ k / (freq l - freq k) ^ 2 * (4 / (freq l - freq m) ^ 2)
            + δ k / (freq m - freq k) ^ 2 * (4 / (freq l - freq m) ^ 2)) :=
        Finset.sum_le_sum hsplit
    _ = (∑ k ∈ (Finset.univ.erase l).erase m, δ k / (freq l - freq k) ^ 2)
          * (4 / (freq l - freq m) ^ 2)
        + (∑ k ∈ (Finset.univ.erase l).erase m, δ k / (freq m - freq k) ^ 2)
          * (4 / (freq l - freq m) ^ 2) := by
        rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
    _ ≤ (9 / δ l) * (4 / (freq l - freq m) ^ 2) + (9 / δ m) * (4 / (freq l - freq m) ^ 2) := by
        have hsl : ∑ k ∈ (Finset.univ.erase l).erase m, δ k / (freq l - freq k) ^ 2
            ≤ 9 / δ l := by
          refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg
            (fun k hk => Finset.mem_of_mem_erase hk) ?_) (h.spacing_sq l)
          exact fun k _ _ => div_nonneg (h.pos k).le (sq_nonneg _)
        have hsm : ∑ k ∈ (Finset.univ.erase l).erase m, δ k / (freq m - freq k) ^ 2
            ≤ 9 / δ m := by
          refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg
            (fun k hk => Finset.mem_erase.2 ⟨Finset.ne_of_mem_erase hk, Finset.mem_univ k⟩) ?_)
            (h.spacing_sq m)
          exact fun k _ _ => div_nonneg (h.pos k).le (sq_nonneg _)
        gcongr
    _ = 36 * (δ l + δ m) / (δ l * δ m * (freq l - freq m) ^ 2) := by
        field_simp
        ring

end Adm
end MV
end Zeta23
