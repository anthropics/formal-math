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
        (f (Real.log (τ / (2 * Real.pi)))) τ := fun τ hτ => by
    rw [Set.uIcc_of_le (by linarith)] at hτ
    have hτ0 : (0 : ℝ) < τ := lt_of_lt_of_le hT hτ.1
    have hlog : HasDerivAt (fun x : ℝ => Real.log (x / (2 * Real.pi))) (1 / τ) τ :=
      (((hasDerivAt_id' τ).div_const (2 * Real.pi)).log (by positivity)).congr_deriv (by field_simp)
    exact ((hasDerivAt_id' τ).mul ((hF (Real.log (τ / (2 * Real.pi)))).comp τ hlog)).congr_deriv
      (by dsimp only [Function.comp_apply]; rw [← hFf (Real.log (τ / (2 * Real.pi)))]; field_simp)
  have hcont : IntervalIntegrable
      (fun τ : ℝ => f (Real.log (τ / (2 * Real.pi)))) volume T (2 * T) :=
    ContinuousOn.intervalIntegrable fun τ hτ => by
      rw [Set.uIcc_of_le (by linarith)] at hτ
      have hτ0 : (0 : ℝ) < τ := lt_of_lt_of_le hT hτ.1
      exact (hf.continuousAt.comp
        ((Real.continuousAt_log (by positivity)).comp (continuousAt_id.div_const _))).continuousWithinAt
  rw [integral_eq_sub_of_hasDerivAt hftc hcont,
    show 2 * T / (2 * Real.pi) = 2 * (T / (2 * Real.pi)) by ring,
    Real.log_mul (by norm_num) (by positivity)]

/-- FTC anchor: ∫_T^{2T} (1/2π)·log(τ/2π) dτ = T·ℓ₁/(2π) for T > 0. -/
lemma integral_main_eq {T : ℝ} (hT : 0 < T) :
    ∫ τ in T..(2 * T), (1 / (2 * Real.pi)) * Real.log (τ / (2 * Real.pi))
      = T * ell1 T / (2 * Real.pi) := by
  rw [intervalIntegral.integral_const_mul,
    integral_comp_log_div_two_pi hT (fun u => u - 1) (fun _ => 1) (fun u => u)
      (fun u => (hasDerivAt_id u).sub_const 1) (fun u => by ring) continuous_id]
  unfold ell1 l; field_simp; ring

/-! ## Shared dyadic integral helpers -/

private lemma stirling_const_nonneg {g : ℝ → ℝ} {C : ℝ}
    (hC : ∀ τ : ℝ, 1 ≤ |τ| →
      |g τ - (1 / (2 * Real.pi)) * Real.log (|τ| / (2 * Real.pi))| ≤ C / τ ^ 2) :
    0 ≤ C := by
  linarith [hC 1 (by norm_num), abs_nonneg (g 1 - 1 / (2 * Real.pi) * Real.log (|1| / (2 * Real.pi)))]

private lemma intervalIntegrable_log_div_two_pi_pow {T : ℝ} (hT : 0 < T) (k : ℕ) :
    IntervalIntegrable
      (fun τ : ℝ => ((1 / (2 * Real.pi)) * Real.log (τ / (2 * Real.pi))) ^ k)
      volume T (2 * T) :=
  ContinuousOn.intervalIntegrable fun τ hτ => by
    rw [Set.uIcc_of_le (by linarith)] at hτ
    have hτ0 : (0 : ℝ) < τ := lt_of_lt_of_le hT hτ.1
    exact ((continuousAt_const.mul ((Real.continuousAt_log (by positivity)).comp
      (continuousAt_id.div_const _))).pow k).continuousWithinAt

private lemma intervalIntegrable_div_sq {T : ℝ} (hT : 0 < T) (K : ℝ) :
    IntervalIntegrable (fun τ : ℝ => K / τ ^ 2) volume T (2 * T) :=
  ContinuousOn.intervalIntegrable fun τ hτ => by
    rw [Set.uIcc_of_le (by linarith)] at hτ
    have hτ0 : (0 : ℝ) < τ := lt_of_lt_of_le hT hτ.1
    exact (continuousAt_const.div (continuousAt_pow _ _) (by positivity)).continuousWithinAt

private lemma integral_inv_sq_dyadic {T : ℝ} (hT : 0 < T) (K : ℝ) :
    ∫ τ in T..(2 * T), K / τ ^ 2 = K / (2 * T) := by
  have hftc : ∀ τ ∈ Set.uIcc T (2 * T), HasDerivAt (fun x : ℝ => -K / x) (K / τ ^ 2) τ := fun τ hτ => by
    rw [Set.uIcc_of_le (by linarith)] at hτ
    have hτ0 : (0 : ℝ) < τ := lt_of_lt_of_le hT hτ.1
    simpa [div_eq_mul_inv, mul_neg, neg_neg] using ((hasDerivAt_id τ).inv hτ0.ne').const_mul (-K)
  rw [integral_eq_sub_of_hasDerivAt hftc (intervalIntegrable_div_sq hT K)]; field_simp; ring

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
  have hT0 : (0 : ℝ) < T := by linarith
  have hint_mu : IntervalIntegrable g volume T (2 * T) := hcont.intervalIntegrable _ _
  have hint_main : IntervalIntegrable
      (fun τ : ℝ => (1 / (2 * Real.pi)) * Real.log (τ / (2 * Real.pi))) volume T (2 * T) := by
    simpa only [pow_one] using intervalIntegrable_log_div_two_pi_pow hT0 1
  rw [← integral_main_eq hT0, ← intervalIntegral.integral_sub hint_mu hint_main]
  refine (dyadic_err_integral_le hT0 (hint_mu.sub hint_main) (K := C) fun τ hτ => ?_).trans
    (div_le_div_of_nonneg_left (stirling_const_nonneg hC) hT0 (by linarith))
  have habs : |τ| = τ := abs_of_pos (by linarith [hτ.1])
  simpa [habs] using hC τ (by rw [habs]; linarith [hτ.1])


/-- **[eq:muints].1 given Stirling**: ∫_T^{2T} g = Tℓ₁/(2π) + O(1/T)  (∃-form, from `int_g_explicit`). -/
theorem int_g_of_stirling (hcont : Continuous g)
    (hst : ∃ C : ℝ, ∀ τ : ℝ, 1 ≤ |τ| →
      |g τ - (1 / (2 * Real.pi)) * Real.log (|τ| / (2 * Real.pi))| ≤ C / τ ^ 2) :
    ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
      |(∫ τ in T..(2 * T), g τ) - T * ell1 T / (2 * Real.pi)| ≤ C / T :=
  let ⟨C, hC⟩ := hst; ⟨C, 1, fun _ hT => int_g_explicit hcont hC hT⟩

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
  rw [integral_comp_log_div_two_pi hT (fun u => u ^ 2 - 2 * u + 2) (fun u => 2 * u - 2) (fun u => u ^ 2)
    (fun u => by simpa [Nat.cast_ofNat] using ((hasDerivAt_pow 2 u).sub ((hasDerivAt_id u).const_mul 2)).add_const 2)
    (fun u => by ring) (continuous_pow 2)]
  unfold ell1 l; ring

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
  have hm1 : m < 1 := by linarith [Real.log_two_lt_d9]
  have hT1 : 2 * Real.pi * Real.exp 4 ≤ T := le_trans (le_max_left _ _) hT
  have hT2 : 32 * Real.pi ^ 2 * C₂ ≤ T := le_trans (le_max_right _ _) hT
  have hexp1 : (1 : ℝ) ≤ Real.exp 4 := by linarith [Real.add_one_le_exp (4 : ℝ)]
  have hT0 : (0 : ℝ) < T := by nlinarith [Real.exp_pos (4 : ℝ)]
  have hL4 : (4 : ℝ) ≤ L :=
    (Real.le_log_iff_exp_le (by positivity : (0 : ℝ) < T / (2 * Real.pi))).mpr ((le_div_iff₀ (by positivity)).mpr (by linarith))
  have hL_le_T : L ≤ T :=
    (Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < T / (2 * Real.pi))).trans
      (by linarith [(div_le_iff₀ (by positivity)).mpr (by nlinarith [Real.pi_gt_three] : T ≤ T * (2 * Real.pi))])
  have hell2 : L ^ 2 / 4 ≤ ell1 T ^ 2 := by nlinarith [show L / 2 ≤ ell1 T by unfold ell1; linarith]
  set main : ℝ → ℝ := fun τ => (1 / (2 * Real.pi)) * Real.log (τ / (2 * Real.pi))
  set K : ℝ := C * (2 * ((L + m) / (2 * Real.pi)) + C)
  have herrI : |∫ τ in T..(2 * T), (g τ ^ 2 - main τ ^ 2)| ≤ K / (2 * T) := by
    refine dyadic_err_integral_le hT0
      (((hcont.pow 2).intervalIntegrable _ _).sub (intervalIntegrable_log_div_two_pi_pow hT0 2))
      fun τ hτ => ?_
    have hτ0 : (0 : ℝ) < τ := lt_of_lt_of_le hT0 hτ.1
    have habs : |τ| = τ := abs_of_pos hτ0
    have herr : |g τ - main τ| ≤ C / τ ^ 2 := by simpa [main, habs] using hC τ (by rw [habs]; nlinarith [hτ.1, Real.pi_gt_three])
    have hmb : |main τ| ≤ (L + m) / (2 * Real.pi) := by
      have hlog0 : 0 ≤ Real.log (τ / (2 * Real.pi)) :=
        Real.log_nonneg ((le_div_iff₀ (by positivity)).mpr (by nlinarith [hτ.1]))
      have hlog_le : Real.log (τ / (2 * Real.pi)) ≤ L + m :=
        (Real.log_le_log (by positivity : (0 : ℝ) < τ / (2 * Real.pi)) (div_le_div_of_nonneg_right hτ.2 (by positivity : (0 : ℝ) ≤ 2 * Real.pi))).trans_eq <| by
          rw [show 2 * T / (2 * Real.pi) = 2 * (T / (2 * Real.pi)) by ring,
            Real.log_mul (by norm_num) (by positivity), add_comm]; rfl
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (2 * Real.pi)),
        abs_of_nonneg hlog0, one_div_mul_eq_div]
      exact div_le_div_of_nonneg_right hlog_le (by positivity)
    have hsum : |g τ + main τ| ≤ 2 * ((L + m) / (2 * Real.pi)) + C := by
      linarith [abs_sub_abs_le_abs_sub (g τ) (main τ), abs_add_le (g τ) (main τ),
        div_le_self hC0 (by nlinarith [hτ.1, Real.pi_gt_three] : (1 : ℝ) ≤ τ ^ 2)]
    change |g τ ^ 2 - main τ ^ 2| ≤ K / τ ^ 2
    rw [show g τ ^ 2 - main τ ^ 2 = (g τ - main τ) * (g τ + main τ) by ring, abs_mul,
      show K / τ ^ 2 = C / τ ^ 2 * (2 * ((L + m) / (2 * Real.pi)) + C) by dsimp only [K]; ring]
    exact mul_le_mul herr hsum (abs_nonneg _) (by positivity)
  have hmain2 : ∫ τ in T..(2 * T), main τ ^ 2
      = T * ell1 T ^ 2 / (4 * Real.pi ^ 2) + T * (1 - 2 * m ^ 2) / (4 * Real.pi ^ 2) := by
    rw [show (fun τ : ℝ => main τ ^ 2) = fun τ => (1 / (4 * Real.pi ^ 2)) * Real.log (τ / (2 * Real.pi)) ^ 2
      from funext fun τ => by simp only [main]; ring,
      intervalIntegral.integral_const_mul, integral_main_sq_eq hT0]; ring
  have hsplit : (∫ τ in T..(2 * T), g τ ^ 2) - T * ell1 T ^ 2 / (4 * Real.pi ^ 2)
      = T * (1 - 2 * m ^ 2) / (4 * Real.pi ^ 2) + ∫ τ in T..(2 * T), (g τ ^ 2 - main τ ^ 2) := by
    rw [intervalIntegral.integral_sub
      (show IntervalIntegrable (fun τ => g τ ^ 2) volume T (2 * T) from (hcont.pow 2).intervalIntegrable _ _)
      (intervalIntegrable_log_div_two_pi_pow hT0 2 : IntervalIntegrable (fun τ => main τ ^ 2) volume T (2 * T)),
      hmain2]
    ring
  set X : ℝ := T * ell1 T ^ 2 / (4 * Real.pi ^ 2) / L ^ 2
  have hX1 : T / (16 * Real.pi ^ 2) ≤ X := by
    dsimp only [X]; rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [hell2, mul_pos hT0 (mul_pos hπ hπ)]
  have hmain_dev : |T * (1 - 2 * m ^ 2) / (4 * Real.pi ^ 2)| ≤ 8 * (1 + 2 * m ^ 2) * X := by
    rw [abs_div, abs_mul, abs_of_pos hT0, abs_of_pos (by positivity : (0 : ℝ) < 4 * Real.pi ^ 2)]
    have h1 : T * |1 - 2 * m ^ 2| / (4 * Real.pi ^ 2) ≤ 4 * (1 + 2 * m ^ 2) * (T / (16 * Real.pi ^ 2)) :=
      (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (show |1 - 2 * m ^ 2| ≤ 1 + 2 * m ^ 2 from abs_le.mpr ⟨by nlinarith, by nlinarith⟩) hT0.le)
        (by positivity : (0 : ℝ) ≤ 4 * Real.pi ^ 2)).trans_eq (by ring)
    nlinarith [mul_le_mul_of_nonneg_left hX1 (by positivity : (0 : ℝ) ≤ 4 * (1 + 2 * m ^ 2)),
      lt_of_lt_of_le (by positivity : (0 : ℝ) < T / (16 * Real.pi ^ 2)) hX1]
  have herr_final : K / (2 * T) ≤ X := by
    have hb1 : 2 * ((L + m) / (2 * Real.pi)) ≤ L := by
      linarith [(div_le_div_of_nonneg_right (by linarith : L + m ≤ L + 1) (by positivity : (0 : ℝ) ≤ 2 * Real.pi)).trans
        (div_le_div_of_nonneg_left (by linarith) (by norm_num : (0 : ℝ) < 6) (by linarith [Real.pi_gt_three]))]
    have hC₂0 : 0 ≤ C₂ := by dsimp only [C₂]; positivity
    have hK_le : K ≤ C₂ * L := by
      dsimp only [K, C₂]
      nlinarith [mul_le_mul_of_nonneg_left (by nlinarith : 2 * ((L + m) / (2 * Real.pi)) + C ≤ (1 + C) * L) hC0]
    have hb3 : K / (2 * T) ≤ C₂ := by
      rw [div_le_iff₀ (by positivity)]; nlinarith [mul_le_mul_of_nonneg_left hL_le_T hC₂0]
    exact hb3.trans (((le_div_iff₀ (by positivity)).mpr
      (by linarith [hT2, mul_nonneg (by positivity : (0 : ℝ) ≤ 16 * Real.pi ^ 2) hC₂0])).trans hX1)
  rw [hsplit]
  exact (abs_add_le _ _).trans <| (add_le_add hmain_dev (herrI.trans herr_final)).trans_eq (by ring)


/-- **[eq:muints].2 given Stirling**: ∫_T^{2T} g² = (Tℓ₁²/4π²)(1 + O(ℓ⁻²))  (∃-form, from `int_g_sq_explicit`). -/
theorem int_g_sq_of_stirling (hcont : Continuous g)
    (hst : ∃ C : ℝ, ∀ τ : ℝ, 1 ≤ |τ| →
      |g τ - (1 / (2 * Real.pi)) * Real.log (|τ| / (2 * Real.pi))| ≤ C / τ ^ 2) :
    ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
      |(∫ τ in T..(2 * T), g τ ^ 2) - T * ell1 T ^ 2 / (4 * Real.pi ^ 2)|
        ≤ C * (T * ell1 T ^ 2 / (4 * Real.pi ^ 2)) / l T ^ 2 :=
  let ⟨_, hC⟩ := hst; ⟨_, _, fun _ hT => int_g_sq_explicit hcont hC hT⟩

end Generic

/-- **[eq:muints].2 given Stirling**: ∫_T^{2T} μ² = (Tℓ₁²/4π²)(1 + O(l⁻²)). -/
theorem int_mu_sq_of_stirling (hst : StirlingHyp) :
    ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
      |(∫ τ in T..(2 * T), Zeta23.mu τ ^ 2) - T * ell1 T ^ 2 / (4 * Real.pi ^ 2)|
        ≤ C * (T * ell1 T ^ 2 / (4 * Real.pi ^ 2)) / l T ^ 2 :=
  int_g_sq_of_stirling Zeta23.mu_smooth.continuous hst

end MuInts
end Zeta23
