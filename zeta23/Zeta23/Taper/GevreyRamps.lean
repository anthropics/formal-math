/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/-
Zeta23/Taper/GevreyRamps.lean — Gevrey ramp lemma:
for a Gevrey-s profile ϱ (`Taper.GevreyProfile s A B ϱ`), the concrete taper
φ(u) = ϱ((L/2 − |u|)/w) is C^∞ and ‖φ^{(k)}‖_{L¹} ≤ 2B·w·(A/w)^k·k^{sk} for every k ≥ 1.
Route: the product form φ = f₊·f₋ with f_±(u) = ϱ((L/2 ∓ u)/w) (Taper.phi_eq_mul, needs 2w ≤ L);
ϱ^{(i)} (i ≥ 1) vanishes off (0,1) (closure argument at the two endpoints), so in the Leibniz
expansion only i = 0 and i = k survive and |φ^{(k)}| ≤ |f₊^{(k)}| + |f₋^{(k)}|; each is
w^{−k}|ϱ^{(k)}| ∘ (affine), bounded by w^{−k}BA^k k^{sk} on a ramp of length w and 0 elsewhere.
Produces the interface `Params.GevreyPhiBound` (Zeta23/Taper/GevreyPhi.lean).
-/
import Zeta23.Taper.Gevrey
import Zeta23.Taper.GevreyPhi
import Zeta23.Taper

noncomputable section

open Real Set MeasureTheory Filter Topology

namespace Zeta23
namespace Taper

variable {s A B : ℝ} {ϱ : ℝ → ℝ}

/-- For `i ≥ 1`, if `iteratedDeriv i ϱ` is continuous for a taper profile `ϱ`,
then it vanishes off the open unit interval `(0, 1)`. -/
lemma iteratedDeriv_eq_zero_of_taper (hϱ : TaperProfile ϱ) {i : ℕ} (hi : 1 ≤ i)
    (hcont : Continuous (iteratedDeriv i ϱ)) {x : ℝ} (hx : x ∉ Set.Ioo (0:ℝ) 1) :
    iteratedDeriv i ϱ x = 0 := by
  have hi0 : i ≠ 0 := by omega
  have hcl : IsClosed {y : ℝ | iteratedDeriv i ϱ y = 0} := isClosed_eq hcont continuous_const
  -- zero on the open pieces
  have h1 : Set.Iio (0:ℝ) ⊆ {y | iteratedDeriv i ϱ y = 0} := by
    intro y hy
    have hev : ϱ =ᶠ[𝓝 y] (fun _ => (0:ℝ)) :=
      Filter.eventually_of_mem (Iio_mem_nhds hy) (fun z hz => hϱ.eq_zero z (le_of_lt hz))
    show iteratedDeriv i ϱ y = 0
    rw [hev.iteratedDeriv_eq i, iteratedDeriv_const, if_neg hi0]
  have h2 : Set.Ioi (1:ℝ) ⊆ {y | iteratedDeriv i ϱ y = 0} := by
    intro y hy
    have hev : ϱ =ᶠ[𝓝 y] (fun _ => (1:ℝ)) :=
      Filter.eventually_of_mem (Ioi_mem_nhds hy) (fun z hz => hϱ.eq_one z (le_of_lt hz))
    show iteratedDeriv i ϱ y = 0
    rw [hev.iteratedDeriv_eq i, iteratedDeriv_const, if_neg hi0]
  -- hence on their closures
  have h1' : Set.Iic (0:ℝ) ⊆ {y | iteratedDeriv i ϱ y = 0} := by
    rw [← closure_Iio]; exact hcl.closure_subset_iff.mpr h1
  have h2' : Set.Ici (1:ℝ) ⊆ {y | iteratedDeriv i ϱ y = 0} := by
    rw [← closure_Ioi]; exact hcl.closure_subset_iff.mpr h2
  simp only [Set.mem_Ioo, not_and_or, not_lt] at hx
  rcases hx with hx | hx
  · exact h1' hx
  · exact h2' hx

section Ramps
variable {L w : ℝ}

/-- the two one-sided ramps `f_±(u) = ϱ((L/2 ∓ u)/w)`. -/
def fP (ϱ : ℝ → ℝ) (L w : ℝ) (u : ℝ) : ℝ := ϱ ((L / 2 - u) / w)
def fM (ϱ : ℝ → ℝ) (L w : ℝ) (u : ℝ) : ℝ := ϱ ((L / 2 + u) / w)

lemma fP_eq (ϱ : ℝ → ℝ) (L w : ℝ) :
    fP ϱ L w = fun u => (fun x => ϱ (w⁻¹ * x)) (L / 2 - u) := by
  funext u; simp only [fP, div_eq_inv_mul]

lemma fM_eq (ϱ : ℝ → ℝ) (L w : ℝ) :
    fM ϱ L w = fun u => (fun x => ϱ (w⁻¹ * x)) (u + L / 2) := by
  funext u; simp only [fM, div_eq_inv_mul, add_comm u]

lemma iteratedDeriv_fP_of_contDiff {i : ℕ} (hcd : ContDiff ℝ (i : WithTop ℕ∞) ϱ) (u : ℝ) :
    iteratedDeriv i (fP ϱ L w) u = (-1 : ℝ) ^ i * ((w⁻¹) ^ i * iteratedDeriv i ϱ ((L / 2 - u) / w)) := by
  have hg := iteratedDeriv_comp_const_mul (n := i) hcd w⁻¹
  rw [fP_eq]
  refine (congrFun (iteratedDeriv_comp_const_sub i (fun x => ϱ (w⁻¹ * x)) (L / 2)) u).trans ?_
  simp only [smul_eq_mul, hg, div_eq_inv_mul]

lemma iteratedDeriv_fM_of_contDiff {i : ℕ} (hcd : ContDiff ℝ (i : WithTop ℕ∞) ϱ) (u : ℝ) :
    iteratedDeriv i (fM ϱ L w) u = (w⁻¹) ^ i * iteratedDeriv i ϱ ((L / 2 + u) / w) := by
  have hg := iteratedDeriv_comp_const_mul (n := i) hcd w⁻¹
  rw [fM_eq]
  refine (congrFun (iteratedDeriv_comp_add_const i (fun x => ϱ (w⁻¹ * x)) (L / 2)) u).trans ?_
  simp only [hg, div_eq_inv_mul, add_comm u]

/-- Pointwise ramp majorant for `f₊^{(k)}` given any `C^k` taper profile with `|ϱ^{(k)}| ≤ M`. -/
lemma abs_iteratedDeriv_fP_le_of_bound (hϱ : TaperProfile ϱ) {k : ℕ} (hk : 1 ≤ k)
    (hcd : ContDiff ℝ (k : WithTop ℕ∞) ϱ) {M : ℝ} (hM : ∀ x : ℝ, |iteratedDeriv k ϱ x| ≤ M)
    (hw : 0 < w) (u : ℝ) :
    |iteratedDeriv k (fP ϱ L w) u|
      ≤ (Set.Ioo (L / 2 - w) (L / 2)).indicator (fun _ => (w⁻¹) ^ k * M) u := by
  rw [iteratedDeriv_fP_of_contDiff hcd, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ (w⁻¹) ^ k)]
  by_cases hu : u ∈ Set.Ioo (L / 2 - w) (L / 2)
  · rw [Set.indicator_of_mem hu]
    exact mul_le_mul_of_nonneg_left (hM _) (by positivity)
  · rw [Set.indicator_of_notMem hu]
    have hx : (L / 2 - u) / w ∉ Set.Ioo (0:ℝ) 1 := by
      intro h; apply hu
      simp only [Set.mem_Ioo, div_pos_iff_of_pos_right hw, div_lt_one hw] at h
      constructor <;> linarith [h.1, h.2]
    rw [iteratedDeriv_eq_zero_of_taper hϱ hk (hcd.continuous_iteratedDeriv k le_rfl) hx,
      abs_zero, mul_zero]

/-- Pointwise ramp majorant for `f₋^{(k)}` given any `C^k` taper profile with `|ϱ^{(k)}| ≤ M`. -/
lemma abs_iteratedDeriv_fM_le_of_bound (hϱ : TaperProfile ϱ) {k : ℕ} (hk : 1 ≤ k)
    (hcd : ContDiff ℝ (k : WithTop ℕ∞) ϱ) {M : ℝ} (hM : ∀ x : ℝ, |iteratedDeriv k ϱ x| ≤ M)
    (hw : 0 < w) (u : ℝ) :
    |iteratedDeriv k (fM ϱ L w) u|
      ≤ (Set.Ioo (-(L / 2)) (w - L / 2)).indicator (fun _ => (w⁻¹) ^ k * M) u := by
  rw [iteratedDeriv_fM_of_contDiff hcd, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ (w⁻¹) ^ k)]
  by_cases hu : u ∈ Set.Ioo (-(L / 2)) (w - L / 2)
  · rw [Set.indicator_of_mem hu]
    exact mul_le_mul_of_nonneg_left (hM _) (by positivity)
  · rw [Set.indicator_of_notMem hu]
    have hx : (L / 2 + u) / w ∉ Set.Ioo (0:ℝ) 1 := by
      intro h; apply hu
      simp only [Set.mem_Ioo, div_pos_iff_of_pos_right hw, div_lt_one hw] at h
      constructor <;> linarith [h.1, h.2]
    rw [iteratedDeriv_eq_zero_of_taper hϱ hk (hcd.continuous_iteratedDeriv k le_rfl) hx,
      abs_zero, mul_zero]

/-- Mixed Leibniz terms vanish: for `1 ≤ i`, `1 ≤ j` and `2w ≤ L`,
`f₊^{(i)}(u)·f₋^{(j)}(u) = 0` (the open ramps are disjoint). -/
lemma iteratedDeriv_fP_mul_fM_eq_zero_of_contDiff (hϱ : TaperProfile ϱ) (hw : 0 < w)
    (hwL : 2 * w ≤ L) {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j)
    (hci : ContDiff ℝ (i : WithTop ℕ∞) ϱ) (hcj : ContDiff ℝ (j : WithTop ℕ∞) ϱ) (u : ℝ) :
    iteratedDeriv i (fP ϱ L w) u * iteratedDeriv j (fM ϱ L w) u = 0 := by
  by_cases hu : u ∈ Set.Ioo (L / 2 - w) (L / 2)
  · have hu' : (L / 2 + u) / w ∉ Set.Ioo (0:ℝ) 1 := by
      have h1 : 1 ≤ (L / 2 + u) / w := by rw [le_div_iff₀ hw]; linarith [hu.1]
      simp only [Set.mem_Ioo, not_and_or, not_lt]
      exact Or.inr h1
    rw [iteratedDeriv_fM_of_contDiff hcj,
      iteratedDeriv_eq_zero_of_taper hϱ hj (hcj.continuous_iteratedDeriv j le_rfl) hu']; ring
  · have hu' : (L / 2 - u) / w ∉ Set.Ioo (0:ℝ) 1 := by
      intro h; apply hu
      simp only [Set.mem_Ioo, div_pos_iff_of_pos_right hw, div_lt_one hw] at h
      constructor <;> linarith [h.1, h.2]
    rw [iteratedDeriv_fP_of_contDiff hci,
      iteratedDeriv_eq_zero_of_taper hϱ hi (hci.continuous_iteratedDeriv i le_rfl) hu']; ring

/-- **|φ^{(k)}| ≤ |f₊^{(k)}| + |f₋^{(k)}|** for any `C^k` taper profile (`k ≥ 1`, `2w ≤ L`). -/
lemma abs_iteratedDeriv_phi_le_of_contDiff (hϱ : TaperProfile ϱ) (hw : 0 < w) (hwL : 2 * w ≤ L)
    {k : ℕ} (hk : 1 ≤ k) (hcd : ContDiff ℝ (k : WithTop ℕ∞) ϱ) (u : ℝ) :
    |iteratedDeriv k (phi ϱ L w) u|
      ≤ |iteratedDeriv k (fP ϱ L w) u| + |iteratedDeriv k (fM ϱ L w) u| := by
  have hprod : phi ϱ L w = fP ϱ L w * fM ϱ L w := by
    funext u; exact phi_eq_mul hϱ hw hwL u
  have hPk : ContDiffAt ℝ k (fP ϱ L w) u :=
    (hcd.comp (by fun_prop : ContDiff ℝ (k : WithTop ℕ∞) fun u : ℝ => (L / 2 - u) / w)).contDiffAt
  have hMk : ContDiffAt ℝ k (fM ϱ L w) u :=
    (hcd.comp (by fun_prop : ContDiff ℝ (k : WithTop ℕ∞) fun u : ℝ => (L / 2 + u) / w)).contDiffAt
  rw [hprod, iteratedDeriv_mul hPk hMk]
  have hk0 : (0:ℕ) ≠ k := by omega
  rw [Finset.sum_eq_add 0 k hk0]
  · simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, iteratedDeriv_zero, Nat.sub_zero,
      Nat.choose_self, Nat.sub_self]
    have h0 : |fP ϱ L w u| ≤ 1 := by
      unfold fP; rw [abs_of_nonneg (hϱ.nonneg _)]; exact hϱ.le_one _
    have h1 : |fM ϱ L w u| ≤ 1 := by
      unfold fM; rw [abs_of_nonneg (hϱ.nonneg _)]; exact hϱ.le_one _
    calc |fP ϱ L w u * iteratedDeriv k (fM ϱ L w) u + iteratedDeriv k (fP ϱ L w) u * fM ϱ L w u|
        ≤ |fP ϱ L w u * iteratedDeriv k (fM ϱ L w) u| + |iteratedDeriv k (fP ϱ L w) u * fM ϱ L w u| :=
          abs_add_le _ _
      _ = |fP ϱ L w u| * |iteratedDeriv k (fM ϱ L w) u| + |iteratedDeriv k (fP ϱ L w) u| * |fM ϱ L w u| := by
          rw [abs_mul, abs_mul]
      _ ≤ 1 * |iteratedDeriv k (fM ϱ L w) u| + |iteratedDeriv k (fP ϱ L w) u| * 1 := by
          gcongr
      _ = _ := by ring
  · intro c hc hne
    have hc1 : 1 ≤ c := Nat.one_le_iff_ne_zero.mpr hne.1
    have hcr := Finset.mem_range.mp hc
    have hc2 : 1 ≤ k - c := by omega
    rw [mul_assoc, iteratedDeriv_fP_mul_fM_eq_zero_of_contDiff hϱ hw hwL hc1 hc2
      (hcd.of_le (by exact_mod_cast (show c ≤ k by omega)))
      (hcd.of_le (by exact_mod_cast (show k - c ≤ k by omega))), mul_zero]
  · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
  · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h

/-- **General ramp L¹ lemma**: `‖φ^{(k)}‖_{L¹} ≤ 2 · (w⁻¹)^k · M · w` for any `C^k` taper profile
with `|ϱ^{(k)}| ≤ M` (`k ≥ 1`, `2w ≤ L`). -/
theorem integral_abs_iteratedDeriv_phi_le_of_bound (hϱ : TaperProfile ϱ) (hw : 0 < w)
    (hwL : 2 * w ≤ L) {k : ℕ} (hk : 1 ≤ k) (hcd : ContDiff ℝ (k : WithTop ℕ∞) ϱ)
    {M : ℝ} (hM : ∀ x : ℝ, |iteratedDeriv k ϱ x| ≤ M) :
    ∫ u, |iteratedDeriv k (phi ϱ L w) u| ≤ 2 * ((w⁻¹) ^ k * M) * w := by
  set C : ℝ := (w⁻¹) ^ k * M with hC
  set Rp := Set.Ioo (L / 2 - w) (L / 2)
  set Rm := Set.Ioo (-(L / 2)) (w - L / 2)
  have hIp : Integrable (Rp.indicator fun _ => C) :=
    (integrable_indicator_iff measurableSet_Ioo).mpr (integrableOn_const (by simp))
  have hIm : Integrable (Rm.indicator fun _ => C) :=
    (integrable_indicator_iff measurableSet_Ioo).mpr (integrableOn_const (by simp))
  have hmaj : ∀ u, |iteratedDeriv k (phi ϱ L w) u|
      ≤ Rp.indicator (fun _ => C) u + Rm.indicator (fun _ => C) u := fun u =>
    (abs_iteratedDeriv_phi_le_of_contDiff hϱ hw hwL hk hcd u).trans
      (add_le_add (abs_iteratedDeriv_fP_le_of_bound hϱ hk hcd hM hw u)
        (abs_iteratedDeriv_fM_le_of_bound hϱ hk hcd hM hw u))
  have hvol : ∀ a b : ℝ, b - a = w → ∫ u, (Set.Ioo a b).indicator (fun _ => C) u = C * w := by
    intro a b hab
    rw [integral_indicator_const _ measurableSet_Ioo, measureReal_def, Real.volume_Ioo,
      ENNReal.toReal_ofReal (by linarith), smul_eq_mul, hab, mul_comm]
  calc ∫ u, |iteratedDeriv k (phi ϱ L w) u|
      ≤ ∫ u, (Rp.indicator (fun _ => C) u + Rm.indicator (fun _ => C) u) :=
        integral_mono_of_nonneg (Eventually.of_forall fun u => abs_nonneg _) (hIp.add hIm)
          (Eventually.of_forall hmaj)
    _ = C * w + C * w := by
        rw [integral_add hIp hIm, hvol _ _ (by ring), hvol _ _ (by ring)]
    _ = 2 * C * w := by ring

/-- **Gevrey ramp lemma**: `‖φ^{(k)}‖_{L¹} ≤ 2B·w·(A/w)^k·k^{sk}` (`k ≥ 1`, `2w ≤ L`). -/
theorem integral_abs_iteratedDeriv_phi_le (hϱ : GevreyProfile s A B ϱ) (hw : 0 < w)
    (hwL : 2 * w ≤ L) {k : ℕ} (hk : 1 ≤ k) :
    ∫ u, |iteratedDeriv k (phi ϱ L w) u| ≤ 2 * B * w * (A / w) ^ k * (k : ℝ) ^ (s * k) := by
  have h := integral_abs_iteratedDeriv_phi_le_of_bound (L := L) hϱ.taper hw hwL hk
    (hϱ.smooth.of_le (WithTop.coe_le_coe.mpr le_top)) (hϱ.bound k hk)
  refine h.trans_eq ?_
  rw [div_eq_mul_inv, mul_pow]; ring

end Ramps

end Taper

end Zeta23

end
