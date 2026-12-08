/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/-
Zeta23/ThmE/LGrowth.lean — growth of L(s,χ) in vertical strips (input to
H-RvM(χ): the local count, Backlund's bound and the contour count all consume it; analogue of
Zeta23/RvM/ZetaGrowth.lean).

For a nontrivial character χ mod q the partial sums S(t) := Σ_{1≤k≤t} χ(k) are bounded by q, so Abel
summation gives the representation
    L(s,χ) = s ∫_1^∞ S(t) t^{−s−1} dt        (Re s > 0)
(Mathlib: LSeries_eq_mul_integral for Re s > 1 + LFunction_eq_LSeries; extended to Re s > 0 by
analytic continuation — the right side is holomorphic there and L(·,χ) is entire). Consequences:
 • `norm_LFunction_le_of_re_pos` : ‖L(s,χ)‖ ≤ q·‖s‖ / Re s  (Re s > 0);
 • `LFunction_growth_right` : ∃ A C, ∀ s, 0.15 ≤ Re s → ‖L(s,χ)‖ ≤ C·(|Im s|+3)^A (C depends on q);
 • `norm_LFunction_sub_one_le` : ‖L(s,χ) − 1‖ ≤ π²/6 − 1 on Re s ≥ 2, hence 1/3 ≤ ‖L(2+it,χ)‖ ≤ π²/6.
The continuation to Re s > 0 uses that the
Abel integral is a Mellin transform (Mathlib's mellin_differentiableAt_of_isBigO_rpow) + the identity theorem.
[Dav00 §§ 4, 16; Tit86 §2.1 analogue]
-/
import Zeta23.ThmE.SeamL
import Mathlib.Analysis.MellinTransform
import Zeta23.RvM.ZetaGrowth
import Mathlib.NumberTheory.LSeries.SumCoeff

open Complex Set MeasureTheory Filter Topology DirichletCharacter

noncomputable section

namespace Zeta23
namespace ThmE

variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}

/-! ## Partial sums of a nontrivial character -/

/-- A full period of a nontrivial character sums to zero, from any starting point. -/
lemma sum_Ico_add_period_eq_zero (hχ1 : χ ≠ 1) (N : ℕ) :
    ∑ k ∈ Finset.Ico N (N + q), χ (k : ZMod q) = 0 := by
  rw [Finset.sum_Ico_eq_sum_range, add_tsub_cancel_left]
  have hinj : Set.InjOn (fun k : ℕ => ((N + k : ℕ) : ZMod q)) (Finset.range q) := fun a ha b hb hab => by
    have h := Nat.ModEq.add_left_cancel' N ((ZMod.natCast_eq_natCast_iff' (N + a) (N + b) q).mp hab)
    rwa [Nat.ModEq, Nat.mod_eq_of_lt (Finset.mem_range.1 ha), Nat.mod_eq_of_lt (Finset.mem_range.1 hb)] at h
  have himage : (Finset.range q).image (fun k : ℕ => ((N + k : ℕ) : ZMod q)) = Finset.univ :=
    Finset.eq_univ_of_card _ (by rw [Finset.card_image_of_injOn hinj, Finset.card_range, ZMod.card])
  rw [← Finset.sum_image (fun a ha b hb h => hinj ha hb h), himage]
  exact MulChar.sum_eq_zero_of_ne_one hχ1

lemma sum_range_add_period (hχ1 : χ ≠ 1) (N : ℕ) :
    ∑ k ∈ Finset.range (N + q), χ (k : ZMod q) = ∑ k ∈ Finset.range N, χ (k : ZMod q) := by
  rw [Finset.range_eq_Ico, ← Finset.sum_Ico_consecutive _ (Nat.zero_le N) (Nat.le_add_right N q),
    sum_Ico_add_period_eq_zero hχ1 N, add_zero, ← Finset.range_eq_Ico]

lemma sum_range_add_mul_period (hχ1 : χ ≠ 1) (N m : ℕ) :
    ∑ k ∈ Finset.range (N + q * m), χ (k : ZMod q) = ∑ k ∈ Finset.range N, χ (k : ZMod q) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.mul_succ, ← add_assoc, sum_range_add_period hχ1, ih]

lemma norm_sum_range_le (hχ1 : χ ≠ 1) (n : ℕ) :
    ‖∑ k ∈ Finset.range n, χ (k : ZMod q)‖ ≤ (q : ℝ) - 1 := by
  rw [← Nat.mod_add_div n q, sum_range_add_mul_period hχ1]
  have hlt : ((n % q : ℕ) : ℝ) + 1 ≤ q := by exact_mod_cast Nat.mod_lt n (NeZero.pos q)
  exact ((norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => χ.norm_le_one _)).trans (by simp; linarith)

/-- Partial sums of a nontrivial character are bounded by the modulus:
‖Σ_{k=1}^{n} χ(k)‖ ≤ q. -/
theorem norm_sum_Icc_le (hχ1 : χ ≠ 1) (n : ℕ) :
    ‖∑ k ∈ Finset.Icc 1 n, χ (k : ZMod q)‖ ≤ q := by
  have h1 := norm_sum_range_le hχ1 (n + 1)
  rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos n)] at h1
  change ‖χ ((0 : ℕ) : ZMod q) + ∑ k ∈ Finset.Icc 1 n, χ (k : ZMod q)‖ ≤ (q : ℝ) - 1 at h1
  have htri := norm_sub_le (χ ((0 : ℕ) : ZMod q) + ∑ k ∈ Finset.Icc 1 n, χ (k : ZMod q)) (χ ((0 : ℕ) : ZMod q))
  rw [add_sub_cancel_left] at htri
  linarith [χ.norm_le_one ((0 : ℕ) : ZMod q)]

/-! ## The Abel integral as a Mellin transform; continuation to Re s > 0 -/

/-- The Abel kernel: t ↦ 1_{t>1}·Σ_{1≤k≤t} χ(k). -/
def abelKernel (χ : DirichletCharacter ℂ q) : ℝ → ℂ :=
  (Set.Ioi (1 : ℝ)).indicator fun t => ∑ k ∈ Finset.Icc 1 ⌊t⌋₊, χ (k : ZMod q)

lemma norm_abelKernel_le (hχ1 : χ ≠ 1) (t : ℝ) : ‖abelKernel χ t‖ ≤ q := by
  by_cases ht : t ∈ Set.Ioi (1 : ℝ)
  · simp only [abelKernel, Set.indicator_of_mem ht]; exact norm_sum_Icc_le hχ1 _
  · simp only [abelKernel, Set.indicator_of_notMem ht, norm_zero]; positivity

omit [NeZero q] in
lemma measurable_abelKernel : Measurable (abelKernel χ) :=
  ((measurable_from_nat (f := fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, χ (k : ZMod q))).comp
    Nat.measurable_floor).indicator measurableSet_Ioi

lemma locallyIntegrable_abelKernel (hχ1 : χ ≠ 1) : LocallyIntegrable (abelKernel χ) :=
  MeasureTheory.locallyIntegrable_iff.2 fun _ hK => Measure.integrableOn_of_bounded (M := (q : ℝ))
    hK.measure_lt_top.ne measurable_abelKernel.aestronglyMeasurable (Eventually.of_forall (norm_abelKernel_le hχ1))

omit [NeZero q] in
lemma mellin_abelKernel (s : ℂ) :
    mellin (abelKernel χ) (-s)
      = ∫ t in Set.Ioi (1 : ℝ), (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, χ (k : ZMod q)) * (t : ℂ) ^ (-(s + 1)) := by
  unfold mellin
  have hpt : ∀ t : ℝ, (t : ℂ) ^ (-s - 1) • abelKernel χ t
      = (Set.Ioi (1 : ℝ)).indicator (fun t : ℝ => (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, χ (k : ZMod q)) * (t : ℂ) ^ (-(s + 1))) t := fun t => by
    by_cases ht : t ∈ Set.Ioi (1 : ℝ)
    · simp only [abelKernel, Set.indicator_of_mem ht, smul_eq_mul, mul_comm]; congr 2; ring
    · simp only [abelKernel, Set.indicator_of_notMem ht, smul_zero]
  simp_rw [hpt]; rw [setIntegral_indicator measurableSet_Ioi, Set.Ioi_inter_Ioi]; norm_num

lemma differentiableAt_mellin_abelKernel (hχ1 : χ ≠ 1) {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ (fun z : ℂ => mellin (abelKernel χ) (-z)) s := by
  have htop : abelKernel χ =O[atTop] (fun t : ℝ => t ^ (-(0 : ℝ))) :=
    Asymptotics.IsBigO.of_bound (q : ℝ) <| by
      filter_upwards [eventually_gt_atTop 0] with t _
      simpa using norm_abelKernel_le hχ1 t
  have hbot : abelKernel χ =O[𝓝[>] 0] (fun t : ℝ => t ^ (-(-(s.re + 1)))) :=
    (Asymptotics.isBigO_zero _ _).congr'
      (by filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one)] with t ht
          exact (Set.indicator_of_notMem (Set.notMem_Ioi.2 (le_of_lt ht)) _).symm) EventuallyEq.rfl
  exact (mellin_differentiableAt_of_isBigO_rpow (E := ℂ) (a := 0) (b := -(s.re + 1))
    ((locallyIntegrable_abelKernel hχ1).locallyIntegrableOn _) htop (by simpa using hs) hbot (by simp)).comp s
    differentiableAt_id.neg

/-- **Abel-summation representation on Re s > 0**:
L(s,χ) = s · ∫_1^∞ (Σ_{1≤k≤t} χ(k)) · t^{−(s+1)} dt. -/
theorem LFunction_eq_mul_integral (hχ1 : χ ≠ 1) {s : ℂ} (hs : 0 < s.re) :
    χ.LFunction s = s * ∫ t in Set.Ioi (1 : ℝ),
      (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, χ (k : ZMod q)) * (t : ℂ) ^ (-(s + 1)) := by
  set G : ℂ → ℂ := fun z => z * mellin (abelKernel χ) (-z) with hG
  have hG_an : AnalyticOnNhd ℂ G {z : ℂ | 0 < z.re} :=
    DifferentiableOn.analyticOnNhd (fun z hz =>
      (differentiableAt_id.mul (differentiableAt_mellin_abelKernel hχ1 hz)).differentiableWithinAt)
      (isOpen_lt continuous_const Complex.continuous_re)
  have hev : χ.LFunction =ᶠ[𝓝 2] G := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp : (1 : ℝ) < (2 : ℂ).re)] with z hz
    have hO : (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, ‖χ (k : ZMod q)‖) =O[atTop] fun n : ℕ => (n : ℝ) ^ (1 : ℝ) :=
      Asymptotics.IsBigO.of_bound 1 <| Eventually.of_forall fun n => by
        rw [Real.rpow_one, one_mul, Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _),
          Real.norm_of_nonneg (Nat.cast_nonneg n)]
        exact (Finset.sum_le_sum fun k _ => χ.norm_le_one _).trans (by simp)
    rw [LFunction_eq_LSeries χ hz, LSeries_eq_mul_integral' (fun n : ℕ => χ (n : ZMod q)) zero_le_one hz hO]
    simp only [hG, mellin_abelKernel]
  have hEq := ((LFunction_analyticOnNhd hχ1).mono (Set.subset_univ _)).eqOn_of_preconnected_of_eventuallyEq
    hG_an (convex_halfSpace_re_gt 0).isPreconnected (by simp : (2 : ℂ) ∈ {z : ℂ | 0 < z.re}) hev hs
  simpa only [hG, mellin_abelKernel] using hEq

/-! ## Growth bounds -/

/-- **Half-plane bound**: ‖L(s,χ)‖ ≤ q·‖s‖/Re s for Re s > 0. -/
theorem norm_LFunction_le_of_re_pos (hχ1 : χ ≠ 1) {s : ℂ} (hs : 0 < s.re) :
    ‖χ.LFunction s‖ ≤ q * ‖s‖ / s.re := by
  rw [LFunction_eq_mul_integral hχ1 hs, norm_mul]
  have hint : ‖∫ t in Set.Ioi (1 : ℝ), (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, χ (k : ZMod q)) * (t : ℂ) ^ (-(s + 1))‖ ≤ q / s.re := by
    calc _ ≤ ∫ t in Set.Ioi (1 : ℝ), (q : ℝ) * t ^ (-(s.re + 1)) := by
          refine norm_integral_le_of_norm_le ((integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one).const_mul _) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (lt_trans zero_lt_one ht),
            show (-(s + 1)).re = -(s.re + 1) by simp]
          exact mul_le_mul_of_nonneg_right (norm_sum_Icc_le hχ1 _) (Real.rpow_nonneg (lt_trans zero_lt_one ht).le _)
      _ = q * ∫ t in Set.Ioi (1 : ℝ), t ^ (-(s.re + 1)) := integral_const_mul _ _
      _ = q / s.re := by
          rw [integral_Ioi_rpow_of_lt (by linarith) zero_lt_one, Real.one_rpow,
            show -(s.re + 1) + 1 = -s.re by ring]; field_simp
  exact (mul_le_mul_of_nonneg_left hint (norm_nonneg _)).trans_eq (by ring)

/-- δ-form, linear: for Re s ≥ δ > 0, ‖L(s,χ)‖ ≤ q·(1 + δ⁻¹)·(|Im s| + 1). -/
theorem LFunction_linear_growth (hχ1 : χ ≠ 1) {δ : ℝ} (hδ : 0 < δ) {s : ℂ} (hσ : δ ≤ s.re) :
    ‖χ.LFunction s‖ ≤ q * (1 + δ⁻¹) * (|s.im| + 1) := by
  have hq : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  have h2 := RvM.norm_div_re_le hδ hσ
  calc ‖χ.LFunction s‖ ≤ q * (‖s‖ / s.re) := by simpa [mul_div_assoc] using norm_LFunction_le_of_re_pos hχ1 (lt_of_lt_of_le hδ hσ)
    _ ≤ q * (1 + δ⁻¹ * |s.im|) := by gcongr
    _ ≤ q * (1 + δ⁻¹) * (|s.im| + 1) := by nlinarith [abs_nonneg s.im, inv_nonneg.mpr hδ.le]

/-! ## Re s ≥ 2 -/

/-- On Re s ≥ 2: ‖L(s,χ) − 1‖ ≤ π²/6 − 1 (Dirichlet series, |χ| ≤ 1). -/
theorem norm_LFunction_sub_one_le {s : ℂ} (hs : 2 ≤ s.re) :
    ‖χ.LFunction s - 1‖ ≤ Real.pi ^ 2 / 6 - 1 := by
  have hs1 : 1 < s.re := by linarith
  have hsum : Summable (LSeries.term (fun n : ℕ => χ (n : ZMod q)) s) := LSeriesSummable_of_one_lt_re χ hs1
  rw [LFunction_eq_LSeries χ hs1, show LSeries (fun n : ℕ => χ (n : ZMod q)) s - 1
      = ∑' i : ℕ, χ ((i + 2 : ℕ) : ZMod q) / ((i + 2 : ℕ) : ℂ) ^ s by
    rw [LSeries, ← hsum.sum_add_tsum_nat_add 2,
      show ∑ i ∈ Finset.range 2, LSeries.term (fun n : ℕ => χ (n : ZMod q)) s i = 1 by simp [Finset.sum_range_succ, LSeries.term],
      add_sub_cancel_left]; rfl]
  exact RvM.norm_tsum_div_nat_add_two_le hs ((summable_nat_add_iff 2).mpr hsum) fun i => χ.norm_le_one _

/-- Lower bound at the Jensen disc centre: 1/3 ≤ ‖L(s,χ)‖ for Re s ≥ 2. -/
theorem LFunction_lower_bound_two {s : ℂ} (hs : 2 ≤ s.re) : (1 / 3 : ℝ) ≤ ‖χ.LFunction s‖ :=
  le_trans Zeta23.RvM.one_third_lt_two_sub_pi_sq_div_six.le
    (RvM.two_sub_pi_sq_div_six_le_norm (norm_LFunction_sub_one_le (χ := χ) hs))

theorem LFunction_ne_zero_of_two_le_re {s : ℂ} (hs : 2 ≤ s.re) : χ.LFunction s ≠ 0 := fun h => by
  have := LFunction_lower_bound_two (χ := χ) hs; rw [h, norm_zero] at this; norm_num at this

/-- **q-uniform growth, absolute constants** (for the hybrid range): for every nontrivial χ mod q and
Re s ≥ 0.15, ‖L(s,χ)‖ ≤ 8·q·(|Im s| + 3). -/
theorem LFunction_growth_right_uniform (hχ1 : χ ≠ 1) {s : ℂ} (hσ : (0.15 : ℝ) ≤ s.re) :
    ‖χ.LFunction s‖ ≤ 8 * q * (|s.im| + 3) := by
  have h := LFunction_linear_growth hχ1 (by norm_num : (0 : ℝ) < 0.15) hσ
  have hq : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  nlinarith [abs_nonneg s.im, show (1 + (0.15 : ℝ)⁻¹) ≤ 8 by norm_num]

end ThmE
end Zeta23
