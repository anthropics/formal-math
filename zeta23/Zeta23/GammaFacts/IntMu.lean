/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/-
Zeta23/GammaFacts/IntMu.lean — the [eq:muints] Γ-half integrals.
Paper: "∫_T^{2T} μ(τ)dτ = Tℓ₁/(2π) + O(1/T)", "∫_T^{2T} μ(τ)² dτ = (Tℓ₁²/4π²)(1 + O(l⁻²))",
via "(eq:muints) follows from (eq:mufacts) … and ∫_T^{2T} log²(τ/2π) dτ = T(ℓ₁² + 1 − 2log²2)".
Both theorems take the Stirling field as a hypothesis (hst); the Stirling asymptotic itself is
proved elsewhere in the repository, so GammaFacts assembles with no Γ-hypothesis beyond it.
-/
import Zeta23.GammaFacts.Mu

noncomputable section

namespace Zeta23
namespace MuInts

open MeasureTheory intervalIntegral

/-- The Stirling-field statement, as a standing hypothesis (same statement as
GammaFacts.stirling). -/
def StirlingHyp : Prop := ∃ C : ℝ, ∀ τ : ℝ, 1 ≤ |τ| →
  |Zeta23.mu τ - (1 / (2 * Real.pi)) * Real.log (|τ| / (2 * Real.pi))| ≤ C / τ ^ 2

/-- Shared FTC helper for `∫_T^{2T} f(log(τ/(2π))) dτ` via antiderivative `x * F(log(x/(2π)))`
when `F + F' = f`. -/
private lemma integral_comp_log_div_two_pi {T : ℝ} (hT : 0 < T)
    (F F' f : ℝ → ℝ) (hF : ∀ u, HasDerivAt F (F' u) u) (hFf : ∀ u, F u + F' u = f u)
    (hf : Continuous f) :
    ∫ τ in T..(2 * T), f (Real.log (τ / (2 * Real.pi)))
      = 2 * T * F (Real.log 2 + Real.log (T / (2 * Real.pi)))
        - T * F (Real.log (T / (2 * Real.pi))) := by
  have hπ : (0 : ℝ) < Real.pi := Real.pi_pos
  have hftc : ∀ τ ∈ Set.uIcc T (2 * T),
      HasDerivAt (fun x : ℝ => x * F (Real.log (x / (2 * Real.pi))))
        (f (Real.log (τ / (2 * Real.pi)))) τ := by
    intro τ hτ
    rw [Set.uIcc_of_le (by linarith)] at hτ
    have hτ0 : (0 : ℝ) < τ := lt_of_lt_of_le hT hτ.1
    have hlog : HasDerivAt (fun x : ℝ => Real.log (x / (2 * Real.pi))) (1 / τ) τ := by
      have h1 : HasDerivAt (fun x : ℝ => x / (2 * Real.pi)) (1 / (2 * Real.pi)) τ :=
        (hasDerivAt_id τ).div_const _
      have h3 := (Real.hasDerivAt_log (by positivity : τ / (2 * Real.pi) ≠ 0)).comp τ h1
      have heq : 1 / τ = (τ / (2 * Real.pi))⁻¹ * (1 / (2 * Real.pi)) := by
        rw [inv_div]
        field_simp
      rw [heq]
      exact h3
    have hcomp := (hF (Real.log (τ / (2 * Real.pi)))).comp τ hlog
    have hmul := (hasDerivAt_id τ).mul hcomp
    have hτne : τ ≠ 0 := hτ0.ne'
    have heq : f (Real.log (τ / (2 * Real.pi)))
        = 1 * F (Real.log (τ / (2 * Real.pi)))
          + τ * (F' (Real.log (τ / (2 * Real.pi))) * (1 / τ)) := by
      rw [← hFf (Real.log (τ / (2 * Real.pi)))]
      field_simp
    rw [heq]
    exact hmul
  have hcont : IntervalIntegrable
      (fun τ : ℝ => f (Real.log (τ / (2 * Real.pi)))) volume T (2 * T) := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le (by linarith)]
    intro τ hτ
    have hτ0 : (0 : ℝ) < τ := lt_of_lt_of_le hT hτ.1
    exact (hf.continuousAt.comp
      ((Real.continuousAt_log (by positivity)).comp
        (continuousAt_id.div_const _))).continuousWithinAt
  rw [integral_eq_sub_of_hasDerivAt hftc hcont]
  have h2T : Real.log (2 * T / (2 * Real.pi)) = Real.log 2 + Real.log (T / (2 * Real.pi)) := by
    rw [show 2 * T / (2 * Real.pi) = 2 * (T / (2 * Real.pi)) by ring,
      Real.log_mul (by norm_num) (by positivity)]
  rw [h2T]

/-- FTC anchor: ∫_T^{2T} (1/2π)·log(τ/2π) dτ = T·ℓ₁/(2π) for T > 0. -/
lemma integral_main_eq {T : ℝ} (hT : 0 < T) :
    ∫ τ in T..(2 * T), (1 / (2 * Real.pi)) * Real.log (τ / (2 * Real.pi))
      = T * ell1 T / (2 * Real.pi) := by
  rw [intervalIntegral.integral_const_mul,
    integral_comp_log_div_two_pi hT (fun u => u - 1) (fun _ => 1) (fun u => u)
      (fun u => (hasDerivAt_id u).sub_const 1) (fun u => by ring) continuous_id]
  unfold ell1 l
  field_simp
  ring

/-! ## Shared dyadic integral helpers -/

private lemma stirling_const_nonneg {g : ℝ → ℝ} {C : ℝ}
    (hC : ∀ τ : ℝ, 1 ≤ |τ| →
      |g τ - (1 / (2 * Real.pi)) * Real.log (|τ| / (2 * Real.pi))| ≤ C / τ ^ 2) :
    0 ≤ C := by
  have h := hC 1 (by norm_num)
  linarith [abs_nonneg (g 1 - 1 / (2 * Real.pi) * Real.log (|1| / (2 * Real.pi)))]

private lemma intervalIntegrable_log_div_two_pi_pow {T : ℝ} (hT : 0 < T) (k : ℕ) :
    IntervalIntegrable
      (fun τ : ℝ => ((1 / (2 * Real.pi)) * Real.log (τ / (2 * Real.pi))) ^ k)
      volume T (2 * T) := by
  apply ContinuousOn.intervalIntegrable
  rw [Set.uIcc_of_le (by linarith)]
  intro τ hτ
  have hτ0 : (0 : ℝ) < τ := lt_of_lt_of_le hT hτ.1
  exact ((continuousAt_const.mul ((Real.continuousAt_log (by positivity)).comp
    (continuousAt_id.div_const _))).pow k).continuousWithinAt

private lemma intervalIntegrable_div_sq {T : ℝ} (hT : 0 < T) (K : ℝ) :
    IntervalIntegrable (fun τ : ℝ => K / τ ^ 2) volume T (2 * T) := by
  apply ContinuousOn.intervalIntegrable
  rw [Set.uIcc_of_le (by linarith)]
  intro τ hτ
  have hτ0 : (0 : ℝ) < τ := lt_of_lt_of_le hT hτ.1
  exact (continuousAt_const.div (continuousAt_pow _ _) (by positivity)).continuousWithinAt

private lemma integral_inv_sq_dyadic {T : ℝ} (hT : 0 < T) (K : ℝ) :
    ∫ τ in T..(2 * T), K / τ ^ 2 = K / (2 * T) := by
  have hftc : ∀ τ ∈ Set.uIcc T (2 * T), HasDerivAt (fun x : ℝ => -K / x) (K / τ ^ 2) τ := by
    intro τ hτ
    rw [Set.uIcc_of_le (by linarith)] at hτ
    have hτ0 : (0 : ℝ) < τ := lt_of_lt_of_le hT hτ.1
    have h1 := ((hasDerivAt_id τ).inv hτ0.ne').const_mul (-K)
    simpa [div_eq_mul_inv, mul_neg, neg_neg] using h1
  rw [integral_eq_sub_of_hasDerivAt hftc (intervalIntegrable_div_sq hT K)]
  field_simp; ring

private lemma dyadic_err_integral_le {T : ℝ} (hT : 0 < T) {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume T (2 * T)) {K : ℝ}
    (hbound : ∀ τ ∈ Set.Icc T (2 * T), |f τ| ≤ K / τ ^ 2) :
    |∫ τ in T..(2 * T), f τ| ≤ K / (2 * T) :=
  calc |∫ τ in T..(2 * T), f τ|
      ≤ ∫ τ in T..(2 * T), |f τ| := intervalIntegral.abs_integral_le_integral_abs (by linarith)
    _ ≤ ∫ τ in T..(2 * T), K / τ ^ 2 :=
        intervalIntegral.integral_mono_on (by linarith) hf.abs (intervalIntegrable_div_sq hT K) hbound
    _ = K / (2 * T) := integral_inv_sq_dyadic hT K

/-! ## Generic continuous g with Stirling error -/

section Generic

variable {g : ℝ → ℝ}

/-- Explicit-constant form of `int_g_of_stirling` (constants depend only on the Stirling constant C). -/
theorem int_g_explicit (hcont : Continuous g) {C : ℝ}
    (hC : ∀ τ : ℝ, 1 ≤ |τ| →
      |g τ - (1 / (2 * Real.pi)) * Real.log (|τ| / (2 * Real.pi))| ≤ C / τ ^ 2)
    {T : ℝ} (hT : 1 ≤ T) :
    |(∫ τ in T..(2 * T), g τ) - T * ell1 T / (2 * Real.pi)| ≤ C / T := by
  have hC0 : 0 ≤ C := stirling_const_nonneg hC
  have hT0 : (0 : ℝ) < T := by linarith
  have hint_mu : IntervalIntegrable g volume T (2 * T) := hcont.intervalIntegrable _ _
  have hint_main : IntervalIntegrable
      (fun τ : ℝ => (1 / (2 * Real.pi)) * Real.log (τ / (2 * Real.pi))) volume T (2 * T) := by
    simpa only [pow_one] using intervalIntegrable_log_div_two_pi_pow hT0 1
  have hsplit : (∫ τ in T..(2 * T), g τ) - T * ell1 T / (2 * Real.pi)
      = ∫ τ in T..(2 * T), (g τ - (1 / (2 * Real.pi)) * Real.log (τ / (2 * Real.pi))) := by
    rw [← integral_main_eq hT0, ← intervalIntegral.integral_sub hint_mu hint_main]
  rw [hsplit]
  refine (dyadic_err_integral_le hT0 (hint_mu.sub hint_main) (K := C) fun τ hτ => ?_).trans ?_
  · have habs : |τ| = τ := abs_of_pos (by linarith [hτ.1])
    simpa [habs] using hC τ (by rw [habs]; linarith [hτ.1])
  · exact div_le_div_of_nonneg_left hC0 hT0 (by linarith)


/-- **[eq:muints].1 given Stirling**: ∫_T^{2T} g = Tℓ₁/(2π) + O(1/T)  (∃-form, from `int_g_explicit`). -/
theorem int_g_of_stirling (hcont : Continuous g)
    (hst : ∃ C : ℝ, ∀ τ : ℝ, 1 ≤ |τ| →
      |g τ - (1 / (2 * Real.pi)) * Real.log (|τ| / (2 * Real.pi))| ≤ C / τ ^ 2) :
    ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
      |(∫ τ in T..(2 * T), g τ) - T * ell1 T / (2 * Real.pi)| ≤ C / T := by
  obtain ⟨C, hC⟩ := hst
  exact ⟨C, 1, fun T hT => int_g_explicit hcont hC hT⟩

end Generic

/-- **[eq:muints].1 given Stirling**: ∫_T^{2T} μ = Tℓ₁/(2π) + O(1/T). -/
theorem int_mu_of_stirling (hst : StirlingHyp) :
    ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
      |(∫ τ in T..(2 * T), Zeta23.mu τ) - T * ell1 T / (2 * Real.pi)| ≤ C / T :=
  int_g_of_stirling Zeta23.mu_smooth.continuous hst

/-- FTC anchor: ∫_T^{2T} log²(τ/2π) dτ = T(ℓ₁² + 1 − 2log²2) for T > 0. -/
lemma integral_main_sq_eq {T : ℝ} (hT : 0 < T) :
    ∫ τ in T..(2 * T), Real.log (τ / (2 * Real.pi)) ^ 2
      = T * (ell1 T ^ 2 + 1 - 2 * Real.log 2 ^ 2) := by
  rw [integral_comp_log_div_two_pi hT
    (fun u => u ^ 2 - 2 * u + 2) (fun u => 2 * u - 2) (fun u => u ^ 2)
    (fun u => by
      have h := ((hasDerivAt_pow 2 u).sub ((hasDerivAt_id u).const_mul 2)).add_const 2
      simpa [Nat.cast_ofNat] using h)
    (fun u => by ring) (continuous_pow 2)]
  unfold ell1 l
  ring

section Generic

variable {g : ℝ → ℝ}

/-- Explicit-constant form of `int_g_sq_of_stirling` (constants depend only on the Stirling constant C). -/
theorem int_g_sq_explicit (hcont : Continuous g) {C : ℝ}
    (hC : ∀ τ : ℝ, 1 ≤ |τ| →
      |g τ - (1 / (2 * Real.pi)) * Real.log (|τ| / (2 * Real.pi))| ≤ C / τ ^ 2)
    {T : ℝ} (hT : max (2 * Real.pi * Real.exp 4) (32 * Real.pi ^ 2 * (C * (1 + C) + 1)) ≤ T) :
    |(∫ τ in T..(2 * T), g τ ^ 2) - T * ell1 T ^ 2 / (4 * Real.pi ^ 2)|
      ≤ (8 * (1 + 2 * Real.log 2 ^ 2) + 1) * (T * ell1 T ^ 2 / (4 * Real.pi ^ 2)) / l T ^ 2 := by
  have hC0 : 0 ≤ C := stirling_const_nonneg hC
  have hπ : (0 : ℝ) < Real.pi := Real.pi_pos
  set C₂ : ℝ := C * (1 + C) + 1
  set m : ℝ := Real.log 2
  set L : ℝ := l T
  have hm0 : (0 : ℝ) < m := Real.log_pos (by norm_num)
  have hm1 : m < 1 := by have := Real.log_two_lt_d9; linarith
  have hT1 : 2 * Real.pi * Real.exp 4 ≤ T := le_trans (le_max_left _ _) hT
  have hT2 : 32 * Real.pi ^ 2 * C₂ ≤ T := le_trans (le_max_right _ _) hT
  have hexp1 : (1 : ℝ) ≤ Real.exp 4 := by linarith [Real.add_one_le_exp (4 : ℝ)]
  have hT0 : (0 : ℝ) < T := by nlinarith [Real.exp_pos (4 : ℝ)]
  have hL4 : (4 : ℝ) ≤ L := by
    rw [show (4 : ℝ) = Real.log (Real.exp 4) from (Real.log_exp 4).symm]
    exact Real.log_le_log (Real.exp_pos 4) ((le_div_iff₀ (by positivity)).mpr (by linarith))
  have hL_le_T : L ≤ T := by
    have h1 := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < T / (2 * Real.pi))
    have h2 : T / (2 * Real.pi) ≤ T := (div_le_iff₀ (by positivity)).mpr (by nlinarith [Real.pi_gt_three])
    exact (h1.trans (by linarith)).trans le_rfl
  have hell2 : L ^ 2 / 4 ≤ ell1 T ^ 2 := by
    have : L / 2 ≤ ell1 T := by unfold ell1; linarith
    nlinarith
  set main : ℝ → ℝ := fun τ => (1 / (2 * Real.pi)) * Real.log (τ / (2 * Real.pi))
  set K : ℝ := C * (2 * ((L + m) / (2 * Real.pi)) + C)
  have herrI : |∫ τ in T..(2 * T), (g τ ^ 2 - main τ ^ 2)| ≤ K / (2 * T) := by
    refine dyadic_err_integral_le hT0
      (((hcont.pow 2).intervalIntegrable _ _).sub (intervalIntegrable_log_div_two_pi_pow hT0 2))
      fun τ hτ => ?_
    have hτ0 : (0 : ℝ) < τ := lt_of_lt_of_le hT0 hτ.1
    have hτ1 : (1 : ℝ) ≤ τ := by nlinarith [hτ.1, Real.pi_gt_three]
    have habs : |τ| = τ := abs_of_pos hτ0
    have herr : |g τ - main τ| ≤ C / τ ^ 2 := by simpa [main, habs] using hC τ (by rwa [habs])
    have hmb : |main τ| ≤ (L + m) / (2 * Real.pi) := by
      have hlog0 : 0 ≤ Real.log (τ / (2 * Real.pi)) :=
        Real.log_nonneg ((le_div_iff₀ (by positivity)).mpr (by nlinarith [hτ.1]))
      have hlog_le : Real.log (τ / (2 * Real.pi)) ≤ L + m := by
        have h1 := Real.log_le_log (by positivity : 0 < τ / (2 * Real.pi))
          (div_le_div_of_nonneg_right hτ.2 (by positivity : (0 : ℝ) ≤ 2 * Real.pi))
        have h2 : Real.log (2 * T / (2 * Real.pi)) = m + L := by
          rw [show 2 * T / (2 * Real.pi) = 2 * (T / (2 * Real.pi)) by ring,
            Real.log_mul (by norm_num) (by positivity)]; rfl
        linarith
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (2 * Real.pi)),
        abs_of_nonneg hlog0, one_div_mul_eq_div]
      exact div_le_div_of_nonneg_right hlog_le (by positivity)
    have hτ2 : (1 : ℝ) ≤ τ ^ 2 := by nlinarith
    have hCτ : C / τ ^ 2 ≤ C := (div_le_iff₀ (by positivity)).mpr (by nlinarith)
    have hsum : |g τ + main τ| ≤ 2 * ((L + m) / (2 * Real.pi)) + C := by
      have h4 := abs_sub_abs_le_abs_sub (g τ) (main τ)
      linarith [abs_add_le (g τ) (main τ)]
    change |g τ ^ 2 - main τ ^ 2| ≤ K / τ ^ 2
    rw [show g τ ^ 2 - main τ ^ 2 = (g τ - main τ) * (g τ + main τ) by ring, abs_mul,
      show K / τ ^ 2 = C / τ ^ 2 * (2 * ((L + m) / (2 * Real.pi)) + C) by dsimp only [K]; ring]
    exact mul_le_mul herr hsum (abs_nonneg _) (by positivity)
  have hmain2 : ∫ τ in T..(2 * T), main τ ^ 2
      = (1 / (4 * Real.pi ^ 2)) * (T * (ell1 T ^ 2 + 1 - 2 * m ^ 2)) := by
    rw [show (fun τ : ℝ => main τ ^ 2) = fun τ => (1 / (4 * Real.pi ^ 2)) * Real.log (τ / (2 * Real.pi)) ^ 2
      from funext fun τ => by simp only [main]; ring,
      intervalIntegral.integral_const_mul, integral_main_sq_eq hT0]
  have hsplit : (∫ τ in T..(2 * T), g τ ^ 2) - T * ell1 T ^ 2 / (4 * Real.pi ^ 2)
      = T * (1 - 2 * m ^ 2) / (4 * Real.pi ^ 2) + ∫ τ in T..(2 * T), (g τ ^ 2 - main τ ^ 2) := by
    have hsub : ∫ τ in T..(2 * T), (g τ ^ 2 - main τ ^ 2)
        = (∫ τ in T..(2 * T), g τ ^ 2) - ∫ τ in T..(2 * T), main τ ^ 2 :=
      intervalIntegral.integral_sub
        ((hcont.pow 2).intervalIntegrable _ _) (intervalIntegrable_log_div_two_pi_pow hT0 2)
    have hmain2' : (1 / (4 * Real.pi ^ 2)) * (T * (ell1 T ^ 2 + 1 - 2 * m ^ 2))
        = T * ell1 T ^ 2 / (4 * Real.pi ^ 2) + T * (1 - 2 * m ^ 2) / (4 * Real.pi ^ 2) := by ring
    linarith [hmain2, hmain2', hsub]
  set X : ℝ := T * ell1 T ^ 2 / (4 * Real.pi ^ 2) / L ^ 2
  have hX1 : T / (16 * Real.pi ^ 2) ≤ X := by
    dsimp only [X]
    rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [hell2, mul_pos hT0 (mul_pos hπ hπ)]
  have hX0 : (0 : ℝ) < X := lt_of_lt_of_le (by positivity) hX1
  have hmain_dev : |T * (1 - 2 * m ^ 2) / (4 * Real.pi ^ 2)| ≤ 8 * (1 + 2 * m ^ 2) * X := by
    rw [abs_div, abs_mul, abs_of_pos hT0, abs_of_pos (by positivity : (0 : ℝ) < 4 * Real.pi ^ 2)]
    have habs1 : |1 - 2 * m ^ 2| ≤ 1 + 2 * m ^ 2 := abs_le.mpr ⟨by nlinarith, by nlinarith⟩
    calc T * |1 - 2 * m ^ 2| / (4 * Real.pi ^ 2)
        ≤ T * (1 + 2 * m ^ 2) / (4 * Real.pi ^ 2) := by gcongr
      _ = 4 * (1 + 2 * m ^ 2) * (T / (16 * Real.pi ^ 2)) := by ring
      _ ≤ 4 * (1 + 2 * m ^ 2) * X := by gcongr
      _ ≤ 8 * (1 + 2 * m ^ 2) * X := by nlinarith
  have herr_final : K / (2 * T) ≤ X := by
    have hb1 : 2 * ((L + m) / (2 * Real.pi)) ≤ L := by
      have : (L + m) / (2 * Real.pi) ≤ (L + 1) / 6 :=
        (div_le_div_of_nonneg_right (by linarith) (by positivity)).trans
          (div_le_div_of_nonneg_left (by linarith) (by norm_num) (by linarith [Real.pi_gt_three]))
      linarith
    have hb2 : 2 * ((L + m) / (2 * Real.pi)) + C ≤ (1 + C) * L := by nlinarith
    have hC₂0 : 0 ≤ C₂ := by dsimp only [C₂]; positivity
    have hK_le : K ≤ C₂ * L := by
      dsimp only [K, C₂]
      nlinarith [mul_le_mul_of_nonneg_left hb2 hC0]
    have hb3 : K / (2 * T) ≤ C₂ * L / T :=
      (div_le_div_of_nonneg_right hK_le (by positivity)).trans
        (div_le_div_of_nonneg_left (mul_nonneg hC₂0 (by linarith)) hT0 (by linarith))
    have hb4 : C₂ * L / T ≤ C₂ := (div_le_iff₀ hT0).mpr (mul_le_mul_of_nonneg_left hL_le_T hC₂0)
    have hb5 : C₂ ≤ T / (16 * Real.pi ^ 2) :=
      (le_div_iff₀ (by positivity)).mpr (by linarith [hT2, mul_nonneg (by positivity : (0 : ℝ) ≤ 16 * Real.pi ^ 2) hC₂0])
    exact hb3.trans (hb4.trans (hb5.trans hX1))
  rw [hsplit]
  calc |T * (1 - 2 * m ^ 2) / (4 * Real.pi ^ 2) + ∫ τ in T..(2 * T), (g τ ^ 2 - main τ ^ 2)|
      ≤ |T * (1 - 2 * m ^ 2) / (4 * Real.pi ^ 2)| + |∫ τ in T..(2 * T), (g τ ^ 2 - main τ ^ 2)| :=
        abs_add_le _ _
    _ ≤ 8 * (1 + 2 * m ^ 2) * X + X := add_le_add hmain_dev (herrI.trans herr_final)
    _ = (8 * (1 + 2 * m ^ 2) + 1) * (T * ell1 T ^ 2 / (4 * Real.pi ^ 2)) / L ^ 2 := by ring


/-- **[eq:muints].2 given Stirling**: ∫_T^{2T} g² = (Tℓ₁²/4π²)(1 + O(ℓ⁻²))  (∃-form, from `int_g_sq_explicit`). -/
theorem int_g_sq_of_stirling (hcont : Continuous g)
    (hst : ∃ C : ℝ, ∀ τ : ℝ, 1 ≤ |τ| →
      |g τ - (1 / (2 * Real.pi)) * Real.log (|τ| / (2 * Real.pi))| ≤ C / τ ^ 2) :
    ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
      |(∫ τ in T..(2 * T), g τ ^ 2) - T * ell1 T ^ 2 / (4 * Real.pi ^ 2)|
        ≤ C * (T * ell1 T ^ 2 / (4 * Real.pi ^ 2)) / l T ^ 2 := by
  obtain ⟨C, hC⟩ := hst
  exact ⟨_, _, fun T hT => int_g_sq_explicit hcont hC hT⟩

end Generic

/-- **[eq:muints].2 given Stirling**: ∫_T^{2T} μ² = (Tℓ₁²/4π²)(1 + O(l⁻²)). -/
theorem int_mu_sq_of_stirling (hst : StirlingHyp) :
    ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
      |(∫ τ in T..(2 * T), Zeta23.mu τ ^ 2) - T * ell1 T ^ 2 / (4 * Real.pi ^ 2)|
        ≤ C * (T * ell1 T ^ 2 / (4 * Real.pi ^ 2)) / l T ^ 2 :=
  int_g_sq_of_stirling Zeta23.mu_smooth.continuous hst

end MuInts
end Zeta23
