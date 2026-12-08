/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/-
Zeta23/WeilEF/Landau.lean

Landau's lemma (Borel–Carathéodory + Jensen route; Mathlib: Analysis/Complex/BorelCaratheodory,
JensenFormula): zero counts and the partial-fraction expansion of f'/f on disks, specialized to ζ.
`zeta_local_zero_count` is consumed downstream as `RiemannVonMangoldt.local_count`.
-/
import Zeta23.RvM.ZetaGrowth
import Zeta23.FromPNTPlus.StrongPNTPrefix
import Zeta23.Statement

noncomputable section

namespace Zeta23
namespace WeilEF

open Complex Set


section UnitDisk

open Metric

variable {f : ℂ → ℂ}

private lemma prod_zeros_ne_zero {r : ℝ} (hr1 : r < 1) (hfin : (SetOfZeros 1 f).Finite)
    {z : ℂ} (hz : z ∉ SetOfZeros r f) :
    (∏ ρ ∈ (finiteSetOfZeros_mono hr1 hfin).toFinset, (z - ρ) ^ analyticOrderNatAt f ρ) ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _ hρ =>
    pow_ne_zero _ (sub_ne_zero.mpr fun h => hz (h ▸ (finiteSetOfZeros_mono hr1 hfin).mem_toFinset.mp hρ))

/-- Cf never vanishes on the closed ball over which the zeros were divided out. -/
lemma Cf_ne_zero (hfa : AnalyticOnNhd ℂ f (Metric.closedBall (0 : ℂ) 1))
    (hf0 : f 0 ≠ 0) {r : ℝ} (hr1 : r < 1) (hfin : (SetOfZeros 1 f).Finite)
    {z : ℂ} (hz : ‖z‖ ≤ r) : Cf r f z ≠ 0 := by
  have hfinr := finiteSetOfZeros_mono hr1 hfin
  by_cases hmem : z ∈ SetOfZeros r f
  · obtain ⟨_, _, hρ0, hZF, _⟩ := ZeroFactorization hr1 hfa hf0 hmem
    rw [Cf, dif_pos hfinr, dif_pos hmem, hZF]
    exact div_ne_zero hρ0 (Finset.prod_ne_zero_iff.mpr fun ρ hρ =>
      pow_ne_zero _ (sub_ne_zero.mpr fun h => (Finset.mem_sdiff.mp hρ).2 (Finset.mem_singleton.mpr h.symm)))
  · rw [Cf, dif_pos hfinr, dif_neg hmem]
    exact div_ne_zero (fun h => hmem ⟨hz, h⟩) (prod_zeros_ne_zero hr1 hfin hmem)

/-- Away from the zero set, `f = Π (z−ρ)^{m_ρ} · Cf`. -/
lemma f_eq_prod_mul_Cf {r : ℝ} (hr1 : r < 1) (hfin : (SetOfZeros 1 f).Finite)
    {z : ℂ} (hz : z ∉ SetOfZeros r f) :
    f z = (∏ ρ ∈ (finiteSetOfZeros_mono hr1 hfin).toFinset, (z - ρ) ^ analyticOrderNatAt f ρ)
      * Cf r f z := by
  rw [Cf, dif_pos (finiteSetOfZeros_mono hr1 hfin), dif_neg hz, mul_div_cancel₀ _ (prod_zeros_ne_zero hr1 hfin hz)]

/-- logDeriv of the finite zero product: `logDeriv (Π (·−ρ)^{m_ρ}) z = Σ m_ρ/(z−ρ)`
(Mathlib's `logDeriv_prod` + `logDeriv_fun_pow`). -/
lemma logDeriv_zero_prod {s : Finset ℂ} {m : ℂ → ℕ} {z : ℂ} (hz : ∀ ρ ∈ s, z ≠ ρ) :
    logDeriv (fun w => ∏ ρ ∈ s, (w - ρ) ^ m ρ) z = ∑ ρ ∈ s, (m ρ : ℂ) / (z - ρ) := by
  rw [logDeriv_prod (f := fun ρ w => (w - ρ) ^ m ρ)
    (fun ρ hρ => pow_ne_zero _ (sub_ne_zero.mpr (hz ρ hρ))) (fun ρ _ => by fun_prop)]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  have hd : HasDerivAt (fun w : ℂ => w - ρ) 1 z := (hasDerivAt_id z).sub_const ρ
  rw [logDeriv_fun_pow hd.differentiableAt, logDeriv_apply, hd.deriv]; ring

/-- logDeriv splits into the zero sum plus the regular part, at non-zeros inside the divided
ball. -/
lemma logDeriv_split (hfa : AnalyticOnNhd ℂ f (Metric.closedBall (0 : ℂ) 1))
    (hf0 : f 0 ≠ 0) {r : ℝ} (hr1 : r < 1) (hfin : (SetOfZeros 1 f).Finite)
    {z : ℂ} (hz : ‖z‖ < r) (hfz : f z ≠ 0) :
    logDeriv f z = (∑ ρ ∈ (finiteSetOfZeros_mono hr1 hfin).toFinset,
        (analyticOrderNatAt f ρ : ℂ) / (z - ρ)) + logDeriv (Cf r f) z := by
  have hfinr := finiteSetOfZeros_mono hr1 hfin
  set P0 : ℂ → ℂ := fun w => ∏ ρ ∈ hfinr.toFinset, (w - ρ) ^ analyticOrderNatAt f ρ with hP0
  have heq : f =ᶠ[nhds z] fun w => P0 w * Cf r f w := by
    filter_upwards [(Metric.isOpen_ball.sdiff hfinr.isClosed).mem_nhds
      ⟨mem_ball_zero_iff.mpr hz, fun h => hfz h.2⟩] with w hw
    exact f_eq_prod_mul_Cf hr1 hfin hw.2
  have hzne : ∀ ρ ∈ hfinr.toFinset, z ≠ ρ := fun ρ hρ h => hfz (h ▸ (hfinr.mem_toFinset.mp hρ).2)
  have hP0z : P0 z ≠ 0 := prod_zeros_ne_zero hr1 hfin fun h => hfz h.2
  have hdP0 : DifferentiableAt ℂ P0 z :=
    DifferentiableAt.fun_finsetProd fun ρ _ => ((differentiable_id.sub_const ρ).differentiableAt).pow _
  have hdCf : DifferentiableAt ℂ (Cf r f) z :=
    ((CfAnalytic (by linarith : r < (r + 1) / 2) (by linarith) hfa hf0) z (by
      rw [Metric.mem_closedBall, Complex.dist_eq, sub_zero]; linarith)).differentiableAt
  rw [show logDeriv f z = logDeriv (fun w => P0 w * Cf r f w) z by
        simp only [logDeriv, Pi.div_apply, heq.deriv_eq, heq.eq_of_nhds],
    logDeriv_mul z hP0z (Cf_ne_zero hfa hf0 hr1 hfin hz.le) hdP0 hdCf, hP0, logDeriv_zero_prod hzne]

section UnitBound
variable {B : ℝ} (hfa : AnalyticOnNhd ℂ f (Metric.closedBall (0 : ℂ) 1)) (hf0 : f 0 = 1)
  (hfin : (SetOfZeros 1 f).Finite) (hB2 : 2 ≤ B)
  (hfB : ∀ w : ℂ, ‖w‖ ≤ 24/25 → ‖f w‖ ≤ B) {z : ℂ} (hz : ‖z‖ ≤ 83/100)

include hfa hf0 hfin hB2 hfB hz in
/-- Borel–Carathéodory bound for the regular part: with zeros divided over ‖ρ‖ ≤ 22/25 and
‖f‖ ≤ B on ‖z‖ ≤ 24/25 (f(0) = 1, 2 ≤ B), `‖logDeriv (Cf (22/25) f) z‖ ≤ 44795000 log B` on
‖z‖ ≤ 83/100. -/
lemma norm_logDeriv_Cf_le :
    ‖logDeriv (Cf (22/25) f) z‖ ≤ 44795000 * Real.log B := by
  have hf0' : f 0 ≠ 0 := hf0 ▸ one_ne_zero
  have hfinr34 := finiteSetOfZeros_mono (by norm_num : (22/25 : ℝ) < 1) hfin
  have hlogB : 0 < Real.log B := Real.log_pos (by linarith)
  set K : ℕ := ∑ ρ ∈ hfinr34.toFinset, analyticOrderNatAt f ρ with hK
  have hcount : (K : ℝ) ≤ 1 / Real.log ((24/25) / (22/25)) * Real.log B := by
    exact_mod_cast ZerosBound (by norm_num) (by norm_num) (by norm_num : (22/25:ℝ) < 24/25) (by norm_num) hfa hf0 hfin hfB
  have hsphere : ∀ w : ℂ, ‖w‖ = 24/25 → ‖Cf (22/25) f w‖ ≤ B * (25/2 : ℝ) ^ K := fun w hw => by
    have hprod_lb : (2/25 : ℝ) ^ K ≤ ‖∏ ρ ∈ hfinr34.toFinset, (w - ρ) ^ analyticOrderNatAt f ρ‖ := by
      rw [norm_prod, hK, ← Finset.prod_pow_eq_pow_sum]
      exact Finset.prod_le_prod (fun _ _ => by positivity) fun ρ hρ => by
        rw [norm_pow]; exact pow_le_pow_left₀ (by norm_num) (by linarith [(hfinr34.mem_toFinset.mp hρ).1, norm_sub_norm_le w ρ]) _
    rw [Cf, dif_pos hfinr34, dif_neg (fun h => by linarith [h.1]), norm_div, div_le_iff₀ (lt_of_lt_of_le (by positivity) hprod_lb)]
    exact (hfB w hw.le).trans <| (show B = B * (25/2 : ℝ) ^ K * (2/25 : ℝ) ^ K by rw [mul_assoc, ← mul_pow]; norm_num).trans_le
      (mul_le_mul_of_nonneg_left hprod_lb (by positivity))
  have hball : ∀ w : ℂ, ‖w‖ ≤ 24/25 → ‖Cf (22/25) f w‖ ≤ B * (25/2 : ℝ) ^ K := fun w hw =>
    AnalyticOn.norm_le_of_norm_le_on_sphere le_rfl
      (((CfAnalytic (by norm_num : (22/25:ℝ) < 39/40) (by norm_num) hfa hf0').mono
        (Metric.closedBall_subset_closedBall (by norm_num : (24/25 : ℝ) ≤ 39/40))).analyticOn)
      (fun v hv => hsphere v (by rwa [mem_sphere_iff_norm, sub_zero] at hv))
      (by rwa [Metric.mem_closedBall, Complex.dist_eq, sub_zero])
  have hCf0 : (1:ℝ) ≤ ‖Cf (22/25) f 0‖ := by
    rw [Cf, dif_pos hfinr34, dif_neg (fun h => hf0' h.2), norm_div, hf0, norm_one,
      le_div_iff₀ (norm_pos_iff.mpr (prod_zeros_ne_zero (by norm_num : (22/25 : ℝ) < 1) hfin fun h => hf0' h.2)),
      one_mul, norm_prod]
    exact Finset.prod_le_one (fun _ _ => by positivity) fun ρ hρ => by
      rw [norm_pow, zero_sub, norm_neg]
      exact pow_le_one₀ (norm_nonneg _) (by linarith [(hfinr34.mem_toFinset.mp hρ).1])
  obtain ⟨J, hJa, hJ0, hJd, hJre⟩ := LogOfAnalyticFunction
    (by norm_num : (0:ℝ) < 17/20) (by norm_num : (17/20:ℝ) < 22/25)
    ((CfAnalytic (by norm_num : (22/25:ℝ) < 9/10) (by norm_num) hfa hf0').mono (Metric.closedBall_subset_closedBall (by norm_num)))
    (fun v hv => Cf_ne_zero hfa hf0' (by norm_num) hfin (by rwa [Metric.mem_closedBall, Complex.dist_eq, sub_zero] at hv))
  set M' : ℝ := (1 + Real.log (25/2) / Real.log ((24/25) / (22/25))) * Real.log B with hM'
  have hlog76 : (0:ℝ) < Real.log ((24/25) / (22/25)) := Real.log_pos (by norm_num)
  have hre : ∀ v ∈ Metric.closedBall (0:ℂ) (17/20), (J v).re ≤ M' := fun v hv => by
    rw [← hJre v (Metric.closedBall_subset_ball (by norm_num) hv)]
    have hv' : ‖v‖ ≤ 17/20 := by rwa [Metric.mem_closedBall, Complex.dist_eq, sub_zero] at hv
    have h1 : Real.log ‖Cf (22/25) f v‖ ≤ Real.log B + K * Real.log (25/2) := by
      rw [← Real.log_pow, ← Real.log_mul (by linarith) (by positivity)]
      exact Real.log_le_log (norm_pos_iff.mpr (Cf_ne_zero hfa hf0' (by norm_num) hfin (by linarith))) (hball v (by linarith))
    have h5 : Real.log B + (Real.log B / Real.log ((24/25)/(22/25))) * Real.log (25/2) = M' := by rw [hM']; field_simp
    linarith [Real.log_nonneg hCf0, mul_le_mul_of_nonneg_right (by rwa [div_eq_inv_mul, ← one_div] : (K : ℝ) ≤ Real.log B / Real.log ((24/25)/(22/25))) (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 25/2))]
  have hbc := BorelCaratheodoryDeriv (by rw [hM']; positivity) (by norm_num : (0:ℝ) < 83/100) (by norm_num : (83/100:ℝ) < 17/20)
    ((hJa.mono (Metric.ball_subset_ball (by norm_num))).analyticOn) hJ0
    (fun v hv => hre v (Metric.ball_subset_closedBall hv)) (by rwa [Metric.mem_closedBall, Complex.dist_eq, sub_zero])
  rw [show logDeriv (Cf (22/25) f) z = deriv J z by
    rw [hJd z (by rw [Metric.mem_closedBall, Complex.dist_eq, sub_zero]; linarith), logDeriv]; rfl]
  refine hbc.trans ?_
  have hM'le : M' ≤ 31 * Real.log B := by
    have h30 : Real.log (25/2) / Real.log ((24/25) / (22/25)) ≤ 30 := (div_le_iff₀ hlog76).mpr
      ((Real.log_le_log (by norm_num : (0 : ℝ) < 25/2) (show (25/2 : ℝ) ≤ ((24/25)/(22/25)) ^ (30:ℕ) by norm_num)).trans_eq
        (by rw [Real.log_pow]; push_cast; ring))
    rw [hM']; exact mul_le_mul_of_nonneg_right (by linarith) hlogB.le
  linarith [show 16 * M' * (17/20:ℝ) ^ 2 / ((17/20:ℝ) - 83/100) ^ 3 = 1445000 * M' by ring]

include hfa hf0 hB2 hfB hz in
/-- **Landau partial fraction, unit-disk form**: f analytic on the closed unit disk, f(0) = 1,
‖f‖ ≤ B on ‖z‖ ≤ 24/25 (2 ≤ B), finite zero set.  Then for ‖z‖ ≤ 83/100 with f(z) ≠ 0,
logDeriv f z is the sum of m_ρ/(z−ρ) over zeros with ‖ρ‖ ≤ 22/25, up to an error ≤ 44795000 log B. -/
theorem logDeriv_partial_fraction_unit (hfz : f z ≠ 0) :
    ‖logDeriv f z - ∑ ρ ∈ (finiteSetOfZeros_mono (by norm_num : (22/25:ℝ) < 1) hfin).toFinset,
        (analyticOrderNatAt f ρ : ℂ) / (z - ρ)‖ ≤ 44795000 * Real.log B := by
  rw [logDeriv_split hfa (hf0 ▸ one_ne_zero) (by norm_num : (22/25:ℝ) < 1) hfin (lt_of_le_of_lt hz (by norm_num)) hfz,
    add_sub_cancel_left]
  exact norm_logDeriv_Cf_le hfa hf0 hfin hB2 hfB hz

end UnitBound

/-- The zero set of an analytic function (nonvanishing at the centre) in the closed unit ball is
finite. -/
lemma finite_SetOfZeros
    (hfa : AnalyticOnNhd ℂ f (Metric.closedBall (0 : ℂ) 1)) (hf0 : f 0 ≠ 0) :
    (SetOfZeros 1 f).Finite := by
  have hcod : {z : ℂ | f z ≠ 0} ∈ Filter.codiscreteWithin (Metric.closedBall (0 : ℂ) 1) :=
    (hfa.eqOn_zero_or_eventually_ne_zero_of_preconnected Metric.isPreconnected_closedBall).resolve_left
      fun h => hf0 (h (by simp))
  rw [codiscreteWithin_iff_locallyFiniteComplementWithin] at hcod
  choose t ht htfin using fun z (hz : z ∈ Metric.closedBall (0:ℂ) 1) => hcod z hz
  obtain ⟨s, hs⟩ := (isCompact_closedBall (0:ℂ) 1).elim_nhds_subcover' t ht
  refine (s.finite_toSet.biUnion fun z _ => htfin z.1 z.2).subset fun ρ hρ => ?_
  have hρball : ρ ∈ Metric.closedBall (0:ℂ) 1 := by simpa [Metric.mem_closedBall, Complex.dist_eq] using hρ.1
  obtain ⟨z, hz, hρz⟩ := Set.mem_iUnion₂.mp (hs hρball)
  exact Set.mem_biUnion hz ⟨hρz, hρball, by simpa using hρ.2⟩

/-- **Landau partial fraction on a general disk** (affine rescaling of the unit version):
f analytic on a neighbourhood of closedBall s₀ R, f(s₀) ≠ 0, ‖f‖ ≤ B·‖f(s₀)‖ on the (24/25)R-ball,
2 ≤ B.  The zero set in the (22/25)R-ball is a finite set Z, and on the (83/100)R-ball (off zeros)
logDeriv f is Σ_{ρ ∈ Z} m_ρ/(s−ρ) up to 44795000·(log B)/R. -/
theorem logDeriv_partial_fraction_disk {s₀ : ℂ} {R B : ℝ}
    (hR : 0 < R) (hfa : AnalyticOnNhd ℂ f (Metric.closedBall s₀ R)) (hf0 : f s₀ ≠ 0)
    (hB2 : 2 ≤ B) (hfB : ∀ w ∈ Metric.closedBall s₀ (24/25 * R), ‖f w‖ ≤ B * ‖f s₀‖) :
    ∃ Z : Finset ℂ,
      (↑Z = {ρ ∈ Metric.closedBall s₀ (22/25 * R) | f ρ = 0}) ∧
      ((∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℝ)) ≤ 1 / Real.log ((24/25) / (22/25)) * Real.log B) ∧
      ∀ s ∈ Metric.closedBall s₀ (83/100 * R), f s ≠ 0 →
        ‖logDeriv f s - ∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℂ) / (s - ρ)‖
          ≤ 44795000 / R * Real.log B := by
  have hRC : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  set φ : ℂ → ℂ := fun w => s₀ + (R : ℂ) * w with hφ
  have hφmem : ∀ {w : ℂ} {r : ℝ}, ‖w‖ ≤ r → φ w ∈ Metric.closedBall s₀ (r * R) := fun {w r} hw => by
    rw [Metric.mem_closedBall, Complex.dist_eq, hφ, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hR, mul_comm r R]
    exact mul_le_mul_of_nonneg_left hw hR.le
  set c : ℂ := (f s₀)⁻¹ with hc
  have hcne : c ≠ 0 := inv_ne_zero hf0
  set g : ℂ → ℂ := fun w => c * f (φ w) with hg
  have hφa : ∀ w : ℂ, AnalyticAt ℂ φ w := fun _ => analyticAt_const.add (analyticAt_const.mul analyticAt_id)
  have hφd : ∀ w : ℂ, deriv φ w = (R : ℂ) := fun _ => by simp [hφ]
  have hφinj : Function.Injective φ := fun _ _ hab => mul_left_cancel₀ hRC (add_left_cancel hab)
  have hga : AnalyticOnNhd ℂ g (Metric.closedBall (0 : ℂ) 1) := fun w hw =>
    analyticAt_const.mul ((hfa (φ w) (one_mul R ▸ hφmem (r := 1) (mem_closedBall_zero_iff.mp hw))).comp (hφa w))
  have hg0 : g 0 = 1 := by simp [hg, hc, hφ, inv_mul_cancel₀ hf0]
  have hfin : (SetOfZeros 1 g).Finite := finite_SetOfZeros hga (by rw [hg0]; exact one_ne_zero)
  have hgB : ∀ w : ℂ, ‖w‖ ≤ 24/25 → ‖g w‖ ≤ B := fun w hw => by
    rw [hg, norm_mul, hc, norm_inv, inv_mul_le_iff₀ (norm_pos_iff.mpr hf0), mul_comm ‖f s₀‖]
    exact hfB (φ w) (hφmem hw)
  set Zg := (finiteSetOfZeros_mono (by norm_num : (22/25 : ℝ) < 1) hfin).toFinset with hZg
  have hZgmem : ∀ ρg : ℂ, ρg ∈ Zg ↔ (‖ρg‖ ≤ 22/25 ∧ f (φ ρg) = 0) := fun ρg => by
    rw [hZg, Set.Finite.mem_toFinset]; exact and_congr_right fun _ => by simp [hg, hcne]
  have hord : ∀ ρg : ℂ, ‖ρg‖ ≤ 1 → analyticOrderNatAt g ρg = analyticOrderNatAt f (φ ρg) := fun ρg hρg => by
    rw [analyticOrderNatAt, analyticOrderNatAt,
      show g = (fun _ : ℂ => c) • (f ∘ φ) from funext fun _ => by simp [hg],
      analyticOrderAt_smul analyticAt_const ((hfa (φ ρg) (by simpa using hφmem (r := 1) hρg)).comp (hφa ρg)),
      (analyticAt_const (v := c)).analyticOrderAt_eq_zero.mpr hcne, zero_add,
      analyticOrderAt_comp_of_deriv_ne_zero (hφa ρg) (by rw [hφd]; exact hRC)]
  have hφinv : ∀ x : ℂ, φ ((x - s₀) / (R : ℂ)) = x := fun x => by rw [hφ]; field_simp; ring
  have hdivn : ∀ {x : ℂ} {r : ℝ}, x ∈ Metric.closedBall s₀ (r * R) → ‖(x - s₀) / (R : ℂ)‖ ≤ r := fun {x r} hx => by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR, div_le_iff₀ hR]
    rw [Metric.mem_closedBall, Complex.dist_eq] at hx; linarith
  refine ⟨Zg.image φ, ?_, ?_, ?_⟩
  · ext ρ
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Set.mem_ofPred_eq]
    exact ⟨fun ⟨ρg, hρg, h⟩ => h ▸ ⟨hφmem ((hZgmem ρg).mp hρg).1, ((hZgmem ρg).mp hρg).2⟩,
      fun ⟨h1, h2⟩ => ⟨(ρ - s₀) / (R : ℂ), (hZgmem _).mpr ⟨hdivn h1, (hφinv ρ).symm ▸ h2⟩, hφinv ρ⟩⟩
  · rw [Finset.sum_image (fun _ _ _ _ hab => hφinj hab),
      Finset.sum_congr rfl fun ρg hρg => congrArg (Nat.cast (R := ℝ)) (hord ρg (((hZgmem ρg).mp hρg).1.trans (by norm_num))).symm]
    exact_mod_cast ZerosBound (by norm_num) (by norm_num) (by norm_num : (22/25:ℝ) < 24/25) (by norm_num) hga hg0 hfin hgB
  · intro s hs hfs
    set w : ℂ := (s - s₀) / (R : ℂ) with hw
    have hφw : φ w = s := hφinv s
    have hunit := logDeriv_partial_fraction_unit (z := w) hga hg0 hfin hB2 hgB (hdivn hs) (by simp [hg, hφw, hcne, hfs])
    have hld : logDeriv g w = (R : ℂ) * logDeriv f s := by
      rw [show logDeriv g w = logDeriv (f ∘ φ) w from by rw [hg]; exact logDeriv_const_mul w c hcne,
        logDeriv_comp (hφw ▸ (hfa s (Metric.closedBall_subset_closedBall (by nlinarith) hs)).differentiableAt)
          (hφa w).differentiableAt, hφw, hφd, mul_comm]
    have hsum : ∑ ρ ∈ Zg.image φ, (analyticOrderNatAt f ρ : ℂ) / (s - ρ)
        = (R : ℂ)⁻¹ * ∑ ρg ∈ Zg, (analyticOrderNatAt g ρg : ℂ) / (w - ρg) := by
      rw [Finset.sum_image (fun _ _ _ _ hab => hφinj hab), Finset.mul_sum]
      exact Finset.sum_congr rfl fun ρg hρg => by
        rw [hord ρg (((hZgmem ρg).mp hρg).1.trans (by norm_num)),
          show s - φ ρg = (R : ℂ) * (w - ρg) by rw [← hφw, hφ]; ring, div_mul_eq_div_div_swap]; field_simp
    rw [hsum, show logDeriv f s = (R : ℂ)⁻¹ * logDeriv g w by rw [hld]; field_simp,
      ← mul_sub, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR, div_eq_inv_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left hunit (inv_nonneg.mpr hR.le)


end UnitDisk

/-- Bundled two-line analyticity, lower bound on `Re s = 2`, and polynomial growth on the
`(24/25)·(91/50)`-disk around `2 + i t` for `|t| ≥ t₀`, feeding Landau's partial fraction and
good-heights factories uniformly for `ζ`, `L(s, χ)`, `ξ'/Γℝ`, and `hardyW`. -/
structure TwoLineLandauData where
  f : ℂ → ℂ
  scale : ℝ
  t₀ : ℝ
  c₀ : ℝ
  C₀ : ℝ
  A : ℝ
  hscale : 1 ≤ scale
  hc₀ : 0 < c₀
  hC₀ : 0 < C₀
  hA : 0 ≤ A
  hfa : ∀ t : ℝ, t₀ ≤ |t| → AnalyticOnNhd ℂ f (Metric.closedBall (2 + t * I) (91 / 50))
  hlow : ∀ t : ℝ, t₀ ≤ |t| → c₀ ≤ ‖f (2 + t * I)‖
  hgrow : ∀ t : ℝ, t₀ ≤ |t| → ∀ w ∈ Metric.closedBall (2 + t * I) (24 / 25 * (91 / 50)),
    ‖f w‖ ≤ C₀ * (scale * (|t| + 3)) ^ A

/-- **Generic two-line Landau partial fraction**: from `TwoLineLandauData`, for `|t| ≥ D.t₀`,
`D.f (2 + i t) ≠ 0`, there is a finite set `Z` of zeros in the `(22/25)·(91/50)`-ball around
`2 + i t` with total multiplicity and partial-fraction remainder on the `3/2`-ball both
`≤ C · log (D.scale * (|t| + 3))`. -/
theorem TwoLineLandauData.logDeriv_partial_fraction_of (D : TwoLineLandauData) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, D.t₀ ≤ |t| →
    D.f (2 + t * I) ≠ 0 ∧
    ∃ Z : Finset ℂ,
      ((Z : Set ℂ) = {ρ ∈ Metric.closedBall (2 + t * I) (22/25 * (91/50)) | D.f ρ = 0}) ∧
      ((∑ ρ ∈ Z, (analyticOrderNatAt D.f ρ : ℝ)) ≤ C * Real.log (D.scale * (|t| + 3))) ∧
      ∀ s ∈ Metric.closedBall (2 + t * I) (3/2), D.f s ≠ 0 →
        ‖logDeriv D.f s - ∑ ρ ∈ Z, (analyticOrderNatAt D.f ρ : ℂ) / (s - ρ)‖
          ≤ C * Real.log (D.scale * (|t| + 3)) := by
  set M : ℝ := max (D.C₀ / D.c₀) 2
  have hlogM : 0 < Real.log M := Real.log_pos (by linarith [le_max_right (D.C₀ / D.c₀) 2])
  set C : ℝ := (44795000 * 50 / 91) * (Real.log M + D.A) with hC
  refine ⟨C, by rw [hC]; have := D.hA; positivity, fun t ht => ?_⟩
  set s₀ : ℂ := 2 + t * I
  have hlow : D.c₀ ≤ ‖D.f s₀‖ := D.hlow t ht
  have hne : D.f s₀ ≠ 0 := fun h => by rw [h, norm_zero] at hlow; linarith [D.hc₀]
  have hqt3 : (3 : ℝ) ≤ D.scale * (|t| + 3) := by nlinarith [D.hscale, abs_nonneg t]
  have hlog1 : (1 : ℝ) ≤ Real.log (D.scale * (|t| + 3)) :=
    (Real.le_log_iff_exp_le (by linarith)).mpr (by linarith [Real.exp_one_lt_d9])
  set B : ℝ := M * (D.scale * (|t| + 3)) ^ D.A with hB
  have hB2 : 2 ≤ B := by
    rw [hB]; nlinarith [le_max_right (D.C₀ / D.c₀) 2, Real.one_le_rpow (by linarith : (1 : ℝ) ≤ D.scale * (|t| + 3)) D.hA]
  have hfB : ∀ w ∈ Metric.closedBall s₀ (24/25 * (91/50)), ‖D.f w‖ ≤ B * ‖D.f s₀‖ := fun w hw =>
    (D.hgrow t ht w hw).trans <| by
      rw [show D.C₀ * (D.scale * (|t| + 3)) ^ D.A = (D.C₀ / D.c₀) * (D.scale * (|t| + 3)) ^ D.A * D.c₀ by
        have := D.hc₀.ne'; field_simp]
      exact mul_le_mul (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (by linarith) _)) hlow D.hc₀.le (by linarith)
  obtain ⟨Z, hZset, hZcount, hZpf⟩ := logDeriv_partial_fraction_disk (f := D.f)
    (by norm_num : (0:ℝ) < 91/50) (D.hfa t ht) hne hB2 hfB
  have hlogB : Real.log B ≤ (Real.log M + D.A) * Real.log (D.scale * (|t| + 3)) := by
    rw [hB, Real.log_mul (by linarith [le_max_right (D.C₀ / D.c₀) 2] : (0:ℝ) < M).ne' (Real.rpow_pos_of_pos (by linarith) _).ne',
      Real.log_rpow (by linarith)]
    nlinarith [mul_nonneg hlogM.le (by linarith : (0:ℝ) ≤ Real.log (D.scale * (|t| + 3)) - 1)]
  refine ⟨hne, Z, hZset, ?_, fun s hs hfs => (hZpf s (Metric.closedBall_subset_closedBall (by norm_num) hs) hfs).trans ?_⟩
  · have hlog1211 : (1:ℝ)/12 ≤ Real.log ((24/25)/(22/25)) := by
      have h := Real.log_le_sub_one_of_pos (show (0:ℝ) < 11/12 by norm_num)
      rw [show (11/12:ℝ) = ((24/25)/(22/25))⁻¹ by norm_num, Real.log_inv] at h; linarith
    have h12 : 1 / Real.log ((24/25)/(22/25)) * Real.log B ≤ 12 * Real.log B :=
      mul_le_mul_of_nonneg_right ((div_le_iff₀ (by linarith)).mpr (by linarith)) (Real.log_nonneg (by linarith))
    rw [hC]; nlinarith [D.hA, mul_nonneg (by linarith [D.hA] : (0:ℝ) ≤ Real.log M + D.A) (by linarith : (0:ℝ) ≤ Real.log (D.scale * (|t| + 3)))]
  · exact (mul_le_mul_of_nonneg_left hlogB (by norm_num : (0:ℝ) ≤ 44795000 / (91/50))).trans_eq (by rw [hC]; ring)

/-- **Partial fraction for ζ'/ζ at height t** (|t| ≥ 6): there is a finite set Z — exactly the
ζ-zeros within distance (22/25)·(91/50) of 2+it — such that on the ball of radius 3/2 around
2+it (covering 1/2 ≤ Re s ≤ 2 at height t), away from zeros,
ζ'/ζ(s) = Σ_{ρ ∈ Z} m_ρ/(s−ρ) + O(log(|t|+3)). -/
theorem zeta_logDeriv_partial_fraction : ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 6 ≤ |t| →
    ∃ Z : Finset ℂ,
      (↑Z = {ρ ∈ Metric.closedBall (2 + t * I) (22/25 * (91/50)) | riemannZeta ρ = 0}) ∧
      ((∑ ρ ∈ Z, (analyticOrderNatAt riemannZeta ρ : ℝ)) ≤ C * Real.log (|t| + 3)) ∧
      ∀ s ∈ Metric.closedBall (2 + t * I) (3/2), riemannZeta s ≠ 0 →
        ‖logDeriv riemannZeta s - ∑ ρ ∈ Z, (analyticOrderNatAt riemannZeta ρ : ℂ) / (s - ρ)‖
          ≤ C * Real.log (|t| + 3) := by
  obtain ⟨A, C₀, hC₀, hgrow⟩ := Zeta23.RvM.zeta_growth_quarter
  let D : TwoLineLandauData :=
    { f := riemannZeta, scale := 1, t₀ := 6, c₀ := 1 / 3, C₀ := C₀ + 2, A := max A 0
      hscale := le_rfl, hc₀ := by norm_num, hC₀ := by linarith, hA := le_max_right _ _
      hfa := fun t ht => Zeta23.RvM.analyticOnNhd_riemannZeta fun h => by
        rw [Metric.mem_closedBall, Complex.dist_eq] at h
        linarith [show |t| ≤ ‖(1 : ℂ) - (2 + t * I)‖ by simpa [Complex.sub_im] using Complex.abs_im_le_norm ((1 : ℂ) - (2 + t * I))]
      hlow := fun t _ => Zeta23.RvM.zeta_lower_bound_two t
      hgrow := fun t ht w hw => by
        rw [Metric.mem_closedBall, Complex.dist_eq] at hw
        have hwre : |w.re - 2| ≤ 24/25 * (91/50) := by have := Complex.abs_re_le_norm (w - (2 + t * I)); simp at this; linarith
        have hwim : |w.im - t| ≤ 24/25 * (91/50) := by have := Complex.abs_im_le_norm (w - (2 + t * I)); simp at this; linarith
        have hpow1 : (1 : ℝ) ≤ (1 * (|t| + 3)) ^ max A 0 := Real.one_le_rpow (by linarith [abs_nonneg t]) (le_max_right _ _)
        rcases le_or_gt w.re 2 with hre2 | hre2
        · have hwim1 : 1 ≤ |w.im| := by have := abs_sub_abs_le_abs_sub t w.im; rw [abs_sub_comm] at this; linarith
          have hwimt : |w.im| ≤ 1 * (|t| + 3) := by linarith [abs_sub_abs_le_abs_sub w.im t]
          have h1 := (hgrow w (by rw [abs_le] at hwre; linarith) hre2 hwim1).trans <|
            mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow_of_exponent_le hwim1 (le_max_left _ _)).trans
              (Real.rpow_le_rpow (by linarith) hwimt (le_max_right _ _))) hC₀.le
          nlinarith
        · exact (Zeta23.RvM.norm_riemannZeta_le_of_two_le_re (s := w) (by linarith)).trans
            (by nlinarith [Real.pi_lt_d2, Real.pi_gt_three]) }
  obtain ⟨C, hC, hpf⟩ := D.logDeriv_partial_fraction_of
  exact ⟨C, hC, fun t ht => by simpa [D, one_mul] using (hpf t ht).2⟩


end WeilEF
end Zeta23
