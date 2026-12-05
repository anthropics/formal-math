/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/-
Zeta23/XiPrime/ZeroCount/Generic.lean — the zero-counting templates with Y := ξ′/Γℝ abstracted to an
arbitrary f (the Hardy-W development instantiates f := hardyW).

INPUT DATA ("two-line data" for f about the line Re s = 2):
  hfa   : for |t| ≥ t₀, f is analytic on a neighbourhood of closedBall (2+it) (91/50);
  hgrow : ‖f s‖ ≤ Cf·|Im s|^k on 1/8 ≤ Re s ≤ 4, |Im s| ≥ 2;
  hlow' : ‖f(2+it)‖ ≥ 1 for |t| ≥ t₀.
OUTPUTS:
  logDeriv_partial_fraction_two_line — Landau: zero finset in the 22/25·91/50-ball, Σ ord ≤ C log(|t|+3), and
      f′/f = Σ ord/(s−ρ) + O(log(|t|+3)) on the 3/2-ball (|t| ≥ t₁ := max t₀ 4);
  horizontal_bound_two_line — |Im ∫_{1/2}^{2} f′/f(σ+iT)dσ| ≤ C log(|T|+3) whenever no right-half-plane zero of f
      has ordinate T;
  local_count_two_line — for a ZeroConfig Zc whose points with β ≥ 1/2 are zeros of f of the same order:
      N(t,t+1] ≤ A₀ log(|t|+3) for all t;
  good_heights_two_line — if moreover every right-half-plane zero of f with |Im| ≥ t₀ is in Zc: for j ≥ j₀ some
      R ∈ [j,j+1] has f ≠ 0, ‖f′/f‖ ≤ C log²(j+3) on Im s = ±R, 1/2 ≤ Re s ≤ 2.
(ZeroCount/{Landau,Sides,GoodHeights}.lean derive the f = Yfn := ξ′/Γℝ instances from these.)
-/
import Zeta23.XiPrime.ZeroCount.Basic
import Zeta23.XiPrime.ZeroCount.ArgBound
import Zeta23.WeilEF.GoodHeights

open Complex Set Filter Topology MeasureTheory intervalIntegral Metric
open scoped ComplexConjugate

noncomputable section

namespace Zeta23
namespace XiPrime
namespace ZeroCount
namespace Generic

/-- **Landau partial fraction about 2+it, generic.** -/
theorem logDeriv_partial_fraction_two_line {f : ℂ → ℂ} {Cf t₀ : ℝ} {k : ℕ}
    (hfa : ∀ t : ℝ, t₀ ≤ |t| → AnalyticOnNhd ℂ f (closedBall (2 + t * I) (91 / 50)))
    (hCf : 0 < Cf)
    (hgrow : ∀ s : ℂ, 1 / 8 ≤ s.re → s.re ≤ 4 → 2 ≤ |s.im| → ‖f s‖ ≤ Cf * |s.im| ^ k)
    (hlow' : ∀ t : ℝ, t₀ ≤ |t| → 1 ≤ ‖f (2 + t * I)‖) :
    ∃ C t₁ : ℝ, 0 < C ∧ 4 ≤ t₁ ∧ t₀ ≤ t₁ ∧ ∀ t : ℝ, t₁ ≤ |t| →
    f (2 + t * I) ≠ 0 ∧
    ∃ Z : Finset ℂ,
      (↑Z = {ρ ∈ closedBall (2 + t * I) (22 / 25 * (91 / 50)) | f ρ = 0}) ∧
      ((∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℝ)) ≤ C * Real.log (|t| + 3)) ∧
      ∀ s ∈ closedBall (2 + t * I) (3 / 2), f s ≠ 0 →
        ‖logDeriv f s - ∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℂ) / (s - ρ)‖
          ≤ C * Real.log (|t| + 3) := by
  let D : Zeta23.WeilEF.TwoLineLandauData :=
    { f := f
      scale := 1
      t₀ := max t₀ 4
      c₀ := 1
      C₀ := Cf
      A := (k : ℝ)
      hscale := le_rfl
      hc₀ := zero_lt_one
      hC₀ := hCf
      hA := Nat.cast_nonneg k
      hfa := fun t ht => hfa t (le_trans (le_max_left _ _) ht)
      hlow := fun t ht => hlow' t (le_trans (le_max_left _ _) ht)
      hgrow := fun t ht w hw => by
        have ht4 : 4 ≤ |t| := le_trans (le_max_right _ _) ht
        rw [mem_closedBall, Complex.dist_eq] at hw
        have hwre : |w.re - 2| ≤ 24 / 25 * (91 / 50) := by
          have := Complex.abs_re_le_norm (w - (2 + t * I)); simp at this; linarith
        have hwim : |w.im - t| ≤ 24 / 25 * (91 / 50) := by
          have := Complex.abs_im_le_norm (w - (2 + t * I)); simp at this; linarith
        rw [abs_le] at hwre hwim
        have h3 : 2 ≤ |w.im| := by
          rcases le_abs'.mp ht4 with h | h
          · rw [abs_of_neg (by linarith [hwim.2])]; linarith [hwim.2]
          · rw [abs_of_pos (by linarith [hwim.1])]; linarith [hwim.1]
        have h4 : |w.im| ≤ |t| + 3 := by
          have := abs_sub_abs_le_abs_sub w.im t
          have h5 : |w.im - t| ≤ 2 := abs_le.mpr ⟨by linarith [hwim.1], by linarith [hwim.2]⟩
          linarith
        rw [one_mul, Real.rpow_natCast]
        calc ‖f w‖ ≤ Cf * |w.im| ^ k := hgrow w (by linarith [hwre.1]) (by linarith [hwre.2]) h3
          _ ≤ Cf * (|t| + 3) ^ k := by gcongr }
  obtain ⟨C, hC, hpf⟩ := D.logDeriv_partial_fraction_of
  exact ⟨C, max t₀ 4, hC, le_max_right _ _, le_max_left _ _, fun t ht => by
    simpa [D, one_mul] using hpf t ht⟩


/-- **Horizontal sides, generic**: with the data of `logDeriv_partial_fraction_two_line`, for every T with
|T| ≥ t₁ such that no zero of f in the right half-plane has ordinate T,
|Im ∫_{1/2}^{2} f′/f(σ+iT) dσ| ≤ C·log(|T|+3). -/
theorem horizontal_bound_two_line {f : ℂ → ℂ} {Cf t₀ : ℝ} {k : ℕ}
    (hfa : ∀ t : ℝ, t₀ ≤ |t| → AnalyticOnNhd ℂ f (closedBall (2 + t * I) (91 / 50)))
    (hCf : 0 < Cf)
    (hgrow : ∀ s : ℂ, 1 / 8 ≤ s.re → s.re ≤ 4 → 2 ≤ |s.im| → ‖f s‖ ≤ Cf * |s.im| ^ k)
    (hlow' : ∀ t : ℝ, t₀ ≤ |t| → 1 ≤ ‖f (2 + t * I)‖) :
    ∃ C t₁ : ℝ, 0 < C ∧ 4 ≤ t₁ ∧ t₀ ≤ t₁ ∧ ∀ T : ℝ, t₁ ≤ |T| →
    (∀ ρ : ℂ, 0 < ρ.re → f ρ = 0 → ρ.im ≠ T) →
    |(∫ σ in (1 / 2 : ℝ)..2, logDeriv f (σ + T * I)).im| ≤ C * Real.log (|T| + 3) := by
  classical
  obtain ⟨C, t₁, hC, ht₁, ht₀, hpf⟩ := logDeriv_partial_fraction_two_line hfa hCf hgrow hlow'
  refine ⟨5 * C, t₁, by positivity, ht₁, ht₀, fun T hT hgood => ?_⟩
  obtain ⟨-, Z, hZset, hZcount, hZpf⟩ := hpf T hT
  have hfaT := hfa T (le_trans ht₀ hT)
  set s₀ : ℂ := 2 + T * I with hs₀
  have hL := Real.log_nonneg (by linarith [abs_nonneg T] : (1:ℝ) ≤ |T| + 3)
  -- facts at segment points
  have hseg : ∀ σ ∈ Icc (1 / 2 : ℝ) 2,
      ((σ : ℂ) + T * I) ∈ closedBall s₀ (3 / 2) ∧ 0 < ((σ : ℂ) + T * I).re ∧ f ((σ : ℂ) + T * I) ≠ 0 := by
    intro σ hσ
    have hre : ((σ : ℂ) + T * I).re = σ := by simp
    refine ⟨?_, by rw [hre]; linarith [hσ.1], ?_⟩
    · rw [mem_closedBall, Complex.dist_eq]
      have : (σ : ℂ) + T * I - s₀ = ((σ - 2 : ℝ) : ℂ) := by
        simp [hs₀]
      rw [this, Complex.norm_real, Real.norm_eq_abs, abs_le]
      constructor <;> linarith [hσ.1, hσ.2]
    · intro h0
      exact hgood _ (by rw [hre]; linarith [hσ.1]) h0 (by simp)
  -- zeros in Z are zeros of ξ′, hence off the line Im = T
  have hZoff : ∀ ρ ∈ Z, ∀ σ ∈ Icc (1 / 2 : ℝ) 2, (σ : ℂ) + T * I ≠ ρ := by
    intro ρ hρ σ _ hEq
    have hρ' : ρ ∈ (↑Z : Set ℂ) := hρ
    rw [hZset] at hρ'
    obtain ⟨hρball, hρ0⟩ := hρ'
    have hρre : 0 < ρ.re := by
      rw [mem_closedBall, Complex.dist_eq] at hρball
      have := Complex.abs_re_le_norm (ρ - s₀)
      have e : (ρ - s₀).re = ρ.re - 2 := by simp [hs₀]
      rw [e, abs_le] at this
      linarith [this.1]
    exact hgood ρ hρre hρ0 (by rw [← hEq]; simp)
  have hZoff' : ∀ ρ ∈ Z, ∀ σ ∈ uIcc (1 / 2 : ℝ) 2, (σ : ℂ) + T * I ≠ ρ := by
    rw [uIcc_of_le (by norm_num : (1/2:ℝ) ≤ 2)]; exact hZoff
  -- the partial-fraction sum along the segment and the remainder
  set PF : ℝ → ℂ := fun σ => ∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℂ) / ((σ : ℂ) + T * I - ρ) with hPF
  set E : ℝ → ℂ := fun σ => logDeriv f ((σ : ℂ) + T * I) - PF σ with hE
  have hEbound : ∀ σ ∈ Set.uIoc (1 / 2 : ℝ) 2, ‖E σ‖ ≤ C * Real.log (|T| + 3) := by
    intro σ hσ
    have hσ' : σ ∈ Icc (1 / 2 : ℝ) 2 := by
      rw [uIoc_of_le (by norm_num : (1/2:ℝ) ≤ 2)] at hσ
      exact ⟨hσ.1.le, hσ.2⟩
    obtain ⟨hball, _, hY⟩ := hseg σ hσ'
    exact hZpf _ hball hY
  -- continuity / integrability
  have hcontLD : ContinuousOn (fun σ : ℝ => logDeriv f ((σ : ℂ) + T * I)) (uIcc (1 / 2 : ℝ) 2) := by
    intro σ hσ
    rw [uIcc_of_le (by norm_num : (1/2:ℝ) ≤ 2)] at hσ
    obtain ⟨hball, hre, hY⟩ := hseg σ hσ
    have ha : AnalyticAt ℂ f ((σ : ℂ) + T * I) :=
      hfaT _ (closedBall_subset_closedBall (by norm_num) hball)
    have hc : ContinuousAt (logDeriv f) ((σ : ℂ) + T * I) := by
      have := (ha.deriv.continuousAt).div ha.continuousAt hY
      simpa only [logDeriv] using this
    exact (hc.comp (f := fun σ : ℝ => (σ : ℂ) + T * I) (by fun_prop)).continuousWithinAt
  have hintLD : IntervalIntegrable (fun σ : ℝ => logDeriv f ((σ : ℂ) + T * I)) volume (1 / 2) 2 :=
    hcontLD.intervalIntegrable
  have hintTerm : ∀ ρ ∈ Z, IntervalIntegrable
      (fun σ : ℝ => (analyticOrderNatAt f ρ : ℂ) / ((σ : ℂ) + T * I - ρ)) volume (1 / 2) 2 := by
    intro ρ hρ
    have := (intervalIntegrable_inv_sub (hZoff' ρ hρ)).const_mul (analyticOrderNatAt f ρ : ℂ)
    exact this.congr fun σ _ => by simp [div_eq_mul_inv]
  have hintPF : IntervalIntegrable PF volume (1 / 2) 2 := by
    have := IntervalIntegrable.sum Z hintTerm
    exact this.congr fun σ _ => by simp [hPF, Finset.sum_apply]
  have hintE : IntervalIntegrable E volume (1 / 2) 2 := hintLD.sub hintPF
  -- split the integral
  have hsplit : (∫ σ in (1 / 2 : ℝ)..2, logDeriv f ((σ : ℂ) + T * I))
      = (∫ σ in (1 / 2 : ℝ)..2, PF σ) + ∫ σ in (1 / 2 : ℝ)..2, E σ := by
    rw [← integral_add hintPF hintE]
    apply integral_congr
    intro σ _
    simp [hE]
  -- the partial-fraction part: Im = Σ m_ρ · Im ∫ (s−ρ)⁻¹, each |·| ≤ π
  have hPFint : (∫ σ in (1 / 2 : ℝ)..2, PF σ)
      = ∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℂ) * ∫ σ in (1 / 2 : ℝ)..2, ((σ : ℂ) + T * I - ρ)⁻¹ := by
    simp only [hPF]
    rw [intervalIntegral.integral_finsetSum hintTerm]
    refine Finset.sum_congr rfl (fun ρ _ => ?_)
    simp only [div_eq_mul_inv]
    exact intervalIntegral.integral_const_mul _ _
  have hPFim : |(∫ σ in (1 / 2 : ℝ)..2, PF σ).im| ≤ Real.pi * (C * Real.log (|T| + 3)) := by
    rw [hPFint, Complex.im_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hterm : ∀ ρ ∈ Z, |((analyticOrderNatAt f ρ : ℂ)
        * ∫ σ in (1 / 2 : ℝ)..2, ((σ : ℂ) + T * I - ρ)⁻¹).im|
        ≤ (analyticOrderNatAt f ρ : ℝ) * Real.pi := by
      intro ρ hρ
      have him : ((analyticOrderNatAt f ρ : ℂ) * ∫ σ in (1 / 2 : ℝ)..2, ((σ : ℂ) + T * I - ρ)⁻¹).im
          = (analyticOrderNatAt f ρ : ℝ) * (∫ σ in (1 / 2 : ℝ)..2, ((σ : ℂ) + T * I - ρ)⁻¹).im := by
        rw [Complex.mul_im]; simp
      rw [him, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      exact mul_le_mul_of_nonneg_left
        (abs_im_integral_inv_sub_le_pi (by norm_num) T ρ (hZoff ρ hρ)) (Nat.cast_nonneg _)
    calc ∑ ρ ∈ Z, |((analyticOrderNatAt f ρ : ℂ)
            * ∫ σ in (1 / 2 : ℝ)..2, ((σ : ℂ) + T * I - ρ)⁻¹).im|
        ≤ ∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℝ) * Real.pi := Finset.sum_le_sum hterm
      _ = Real.pi * ∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℝ) := by rw [Finset.mul_sum]; simp [mul_comm]
      _ ≤ Real.pi * (C * Real.log (|T| + 3)) := mul_le_mul_of_nonneg_left hZcount Real.pi_pos.le
  -- the remainder part
  have hEim : |(∫ σ in (1 / 2 : ℝ)..2, E σ).im| ≤ 3 / 2 * (C * Real.log (|T| + 3)) := by
    refine (Complex.abs_im_le_norm _).trans ?_
    have := intervalIntegral.norm_integral_le_of_norm_le_const hEbound
    calc ‖∫ σ in (1 / 2 : ℝ)..2, E σ‖ ≤ C * Real.log (|T| + 3) * |2 - 1 / 2| := this
      _ = 3 / 2 * (C * Real.log (|T| + 3)) := by norm_num; ring
  rw [hsplit, Complex.add_im]
  calc |(∫ σ in (1 / 2 : ℝ)..2, PF σ).im + (∫ σ in (1 / 2 : ℝ)..2, E σ).im|
      ≤ |(∫ σ in (1 / 2 : ℝ)..2, PF σ).im| + |(∫ σ in (1 / 2 : ℝ)..2, E σ).im| := abs_add_le _ _
    _ ≤ Real.pi * (C * Real.log (|T| + 3)) + 3 / 2 * (C * Real.log (|T| + 3)) := add_le_add hPFim hEim
    _ ≤ 5 * C * Real.log (|T| + 3) := by
        have h0 : 0 ≤ C * Real.log (|T| + 3) := by positivity
        have hπ : Real.pi ≤ 3.5 := by linarith [Real.pi_lt_d2]
        nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ 3.5 - Real.pi) h0]


/-! ### local count -/

/-- the β ≥ 1/2 half of the window (t, t+1] counted with multiplicity is ≪ log(|t|+3), for |t + 1/2| ≥ t₁. -/
theorem half_count_large_two_line {f : ℂ → ℂ} {Cf t₀ : ℝ} {k : ℕ}
    (hfa : ∀ t : ℝ, t₀ ≤ |t| → AnalyticOnNhd ℂ f (closedBall (2 + t * I) (91 / 50)))
    (hCf : 0 < Cf)
    (hgrow : ∀ s : ℂ, 1 / 8 ≤ s.re → s.re ≤ 4 → 2 ≤ |s.im| → ‖f s‖ ≤ Cf * |s.im| ^ k)
    (hlow' : ∀ t : ℝ, t₀ ≤ |t| → 1 ≤ ‖f (2 + t * I)‖)
    (Zc : ZeroConfig)
    (hlink : ∀ ρ ∈ Zc.carrier, 1 / 2 ≤ ρ.re → f ρ = 0 ∧ analyticOrderNatAt f ρ = Zc.mult ρ) :
    ∃ A₁ t₁ : ℝ, 0 < A₁ ∧ ∀ t : ℝ, t₁ ≤ |t + 1 / 2| →
    (∑ᶠ ρ ∈ Zc.window t (t + 1) ∩ {ρ | 1 / 2 ≤ ρ.re}, (Zc.mult ρ : ℝ)) ≤ A₁ * Real.log (|t| + 3) := by
  classical
  obtain ⟨C, t₁, hC, ht₁4, -, hpf⟩ := logDeriv_partial_fraction_two_line hfa hCf hgrow hlow'
  refine ⟨2 * C, t₁, by positivity, fun t ht => ?_⟩
  obtain ⟨-, Z, hZset, hZcount, -⟩ := hpf (t + 1 / 2) ht
  set W : Set ℂ := Zc.window t (t + 1) ∩ {ρ | 1 / 2 ≤ ρ.re} with hW
  have hWfin : W.Finite := (Zc.window_finite t (t + 1)).subset inter_subset_left
  -- every ρ ∈ W is a zero of Y within 22/25·91/50 of the centre, with the same multiplicity
  have hmem : ∀ ρ ∈ W, ρ ∈ Z := by
    rintro ρ ⟨⟨hρ0, hρ1, hρ2⟩, hρre⟩
    have hstrip := Zc.strip ρ hρ0
    have hre : (1 / 2 : ℝ) ≤ ρ.re := hρre
    rw [← Finset.mem_coe, hZset]
    refine ⟨?_, (hlink ρ hρ0 hre).1⟩
    rw [mem_closedBall, Complex.dist_eq]
    have hre' : (ρ - (2 + ((t + 1 / 2 : ℝ) : ℂ) * I)).re = ρ.re - 2 := by simp
    have him' : (ρ - (2 + ((t + 1 / 2 : ℝ) : ℂ) * I)).im = ρ.im - (t + 1 / 2) := by simp
    have hsq : ‖ρ - (2 + ((t + 1 / 2 : ℝ) : ℂ) * I)‖ ^ 2 ≤ (5 / 2 : ℝ) := by
      rw [Complex.sq_norm, Complex.normSq_apply, hre', him']
      nlinarith [hstrip.2]
    nlinarith [norm_nonneg (ρ - (2 + ((t + 1 / 2 : ℝ) : ℂ) * I))]
  have hmult : ∀ ρ ∈ W, (Zc.mult ρ : ℝ) = (analyticOrderNatAt f ρ : ℝ) := by
    rintro ρ ⟨⟨hρ0, -, -⟩, hρre⟩
    rw [(hlink ρ hρ0 hρre).2]
  have hsum : (∑ᶠ ρ ∈ W, (Zc.mult ρ : ℝ))
      ≤ ∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℝ) := by
    rw [finsum_mem_eq_finite_toFinset_sum _ hWfin,
      Finset.sum_congr rfl (fun ρ hρ => hmult ρ (hWfin.mem_toFinset.mp hρ))]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro ρ hρ
      exact hmem ρ (hWfin.mem_toFinset.mp hρ)
    · intros; positivity
  have hlog : Real.log (|t + 1 / 2| + 3) ≤ 2 * Real.log (|t| + 3) := by
    have h1 : |t + 1 / 2| + 3 ≤ (|t| + 3) ^ 2 := by
      have := abs_add_le t (1 / 2)
      rw [abs_of_pos (by norm_num : (0:ℝ) < 1 / 2)] at this
      nlinarith [abs_nonneg t]
    calc Real.log (|t + 1 / 2| + 3) ≤ Real.log ((|t| + 3) ^ 2) :=
          Real.log_le_log (by positivity) h1
      _ = 2 * Real.log (|t| + 3) := by rw [Real.log_pow]; push_cast; ring
  calc (∑ᶠ ρ ∈ W, (Zc.mult ρ : ℝ)) ≤ _ := hsum
    _ ≤ C * Real.log (|t + 1 / 2| + 3) := hZcount
    _ ≤ C * (2 * Real.log (|t| + 3)) := by gcongr
    _ = 2 * C * Real.log (|t| + 3) := by ring

/-- **Local count, generic**: N(t,t+1] ≤ A₀ log(|t|+3) for every real t, for a ZeroConfig linked to f. -/
theorem local_count_two_line {f : ℂ → ℂ} {Cf t₀ : ℝ} {k : ℕ}
    (hfa : ∀ t : ℝ, t₀ ≤ |t| → AnalyticOnNhd ℂ f (closedBall (2 + t * I) (91 / 50)))
    (hCf : 0 < Cf)
    (hgrow : ∀ s : ℂ, 1 / 8 ≤ s.re → s.re ≤ 4 → 2 ≤ |s.im| → ‖f s‖ ≤ Cf * |s.im| ^ k)
    (hlow' : ∀ t : ℝ, t₀ ≤ |t| → 1 ≤ ‖f (2 + t * I)‖)
    (Zc : ZeroConfig)
    (hlink : ∀ ρ ∈ Zc.carrier, 1 / 2 ≤ ρ.re → f ρ = 0 ∧ analyticOrderNatAt f ρ = Zc.mult ρ) :
    ∃ A₀ : ℝ, 1 ≤ A₀ ∧ ∀ t : ℝ,
    (Zc.N t (t + 1) : ℝ) ≤ A₀ * Real.log (|t| + 3) := by
  obtain ⟨A₁, t₁, hA₁, hlarge⟩ := half_count_large_two_line hfa hCf hgrow hlow' Zc hlink
  -- the finite constant for small |t|
  set K : ℝ := (Zc.N (-(|t₁| + 2)) (|t₁| + 2) : ℝ) with hK
  have hK0 : 0 ≤ K := by positivity
  refine ⟨max 1 (max (2 * A₁) K), le_max_left _ _, fun t => ?_⟩
  have hlog3 := one_le_log_add_three t
  rcases le_or_gt t₁ |t + 1 / 2| with ht | ht
  · have hhalf := Zc.N_le_two_mul_half t (t + 1)
    calc (Zc.N t (t + 1) : ℝ) ≤ 2 * (A₁ * Real.log (|t| + 3)) := by
          refine hhalf.trans ?_
          have := hlarge t ht
          linarith
      _ = (2 * A₁) * Real.log (|t| + 3) := by ring
      _ ≤ max 1 (max (2 * A₁) K) * Real.log (|t| + 3) := by
          apply mul_le_mul_of_nonneg_right _ (by linarith)
          exact le_trans (le_max_left _ _) (le_max_right _ _)
  · -- |t + 1/2| < t₁ ≤ |t₁|: the window sits inside (−(|t₁|+2), |t₁|+2]
    have ht' : |t + 1 / 2| < |t₁| := lt_of_lt_of_le ht (le_abs_self _)
    rw [abs_lt] at ht'
    have hsub : Zc.window t (t + 1) ⊆ Zc.window (-(|t₁| + 2)) (|t₁| + 2) := by
      rintro ρ ⟨hρ, ha, hb⟩
      exact ⟨hρ, by linarith, by linarith⟩
    have hmono : Zc.N t (t + 1) ≤ Zc.N (-(|t₁| + 2)) (|t₁| + 2) :=
      Zc.finsum_mult_mono _ _ hsub subset_rfl
    calc (Zc.N t (t + 1) : ℝ) ≤ K := by rw [hK]; exact_mod_cast hmono
      _ ≤ K * Real.log (|t| + 3) := le_mul_of_one_le_right hK0 hlog3
      _ ≤ max 1 (max (2 * A₁) K) * Real.log (|t| + 3) := by
          apply mul_le_mul_of_nonneg_right _ (by linarith)
          exact le_trans (le_max_right _ _) (le_max_right _ _)


/-! ### good heights -/

/-- **Good heights, generic**: with the two-line data for f and a ZeroConfig Zc whose β ≥ 1/2 points are zeros
of f with the same order (hlink) and which contains every right-half-plane zero of f with |Im ρ| ≥ t₀ (hlink'):
for j ≥ j₀ there is R ∈ [j, j+1] with f ≠ 0 and ‖f′/f‖ ≤ C log²(j+3) on Im s = ±R, 1/2 ≤ Re s ≤ 2. -/
theorem good_heights_two_line {f : ℂ → ℂ} {Cf t₀ : ℝ} {k : ℕ}
    (hfa : ∀ t : ℝ, t₀ ≤ |t| → AnalyticOnNhd ℂ f (closedBall (2 + t * I) (91 / 50)))
    (hCf : 0 < Cf)
    (hgrow : ∀ s : ℂ, 1 / 8 ≤ s.re → s.re ≤ 4 → 2 ≤ |s.im| → ‖f s‖ ≤ Cf * |s.im| ^ k)
    (hlow' : ∀ t : ℝ, t₀ ≤ |t| → 1 ≤ ‖f (2 + t * I)‖)
    (Zc : ZeroConfig)
    (hlink : ∀ ρ ∈ Zc.carrier, 1 / 2 ≤ ρ.re → f ρ = 0 ∧ analyticOrderNatAt f ρ = Zc.mult ρ)
    (hlink' : ∀ ρ : ℂ, 0 < ρ.re → t₀ ≤ |ρ.im| → f ρ = 0 → ρ ∈ Zc.carrier) :
    ∃ C : ℝ, 0 < C ∧ ∃ j₀ : ℕ, ∀ j : ℕ, j₀ ≤ j →
    ∃ R : ℝ, (j : ℝ) ≤ R ∧ R ≤ (j : ℝ) + 1 ∧
    ∀ s : ℂ, (s.im = R ∨ s.im = -R) → 1 / 2 ≤ s.re → s.re ≤ 2 →
      f s ≠ 0 ∧ ‖logDeriv f s‖ ≤ C * (Real.log ((j : ℝ) + 3)) ^ 2 := by
  obtain ⟨C, t₁, hC, _, ht₀, hpf⟩ := logDeriv_partial_fraction_two_line hfa hCf hgrow hlow'
  obtain ⟨A₀, hA₀1, hloc⟩ := local_count_two_line hfa hCf hgrow hlow' Zc hlink
  let j₀ : ℕ := ⌈t₁⌉₊ + 4
  have hj₀_ge : t₁ + 4 ≤ (j₀ : ℝ) := by
    have : t₁ ≤ (⌈t₁⌉₊ : ℝ) := Nat.le_ceil t₁
    push_cast [j₀]; linarith
  obtain ⟨C', hC', hgh⟩ := Zeta23.WeilEF.good_heights_of_threshold Zc f 1 le_rfl
    (t₁ := t₁) (j₀ := j₀) (by omega) (by linarith) hC
    (fun t ht => by simpa [one_mul] using (hpf t ht).2) hA₀1 hloc
    (fun {t ρ} ht hρ hz => by
      have him := Zeta23.WeilEF.im_mem_of_mem_closedBall hρ
      rw [mem_closedBall, dist_eq_norm] at hρ
      have hρre : 0 < ρ.re := by
        have := Complex.abs_re_le_norm (ρ - (2 + t * I))
        simp at this; rw [abs_le] at this; linarith [this.1]
      have hρim : t₀ ≤ |ρ.im| := by
        have h2 := abs_sub_abs_le_abs_sub t ρ.im
        rw [abs_sub_comm] at h2; linarith
      exact hlink' ρ hρre hρim hz)
  exact ⟨C', hC', j₀, fun j hj => by simpa [one_mul] using hgh j hj⟩


end Generic
end ZeroCount
end XiPrime
end Zeta23
