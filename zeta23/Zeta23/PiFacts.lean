/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/-
Zeta23/PiFacts.lean — [eq:PiPfacts], first clause: the pointwise bound for the
pole density Π_X of [eq:Pidef],

    "|Π_X(τ)| ≤ 3√X/(1+|τ|)"        (the paper, [eq:PiPfacts])

proved here for all X ≥ 1 (the paper applies it with X = e^L → ∞, so any
threshold suffices; no threshold is needed), together with continuity of
Π_X(·) (consumed for integrability).  Consumer: Zeta23/PrimeSideA.lean
(LocalHyps.PiX_bound).

Key inequalities: (1+|τ|)² ≤ 5(1/4+τ²) (so 1/|s| ≤ √5/(1+|τ|) for s = ½+iτ),
|X^s − 1| ≤ √X + 1 ≤ 2√X, and 5/(2π) + 2√5/π < 3.
-/
import Zeta23.Chebyshev
import Mathlib.Analysis.Real.Pi.Bounds

namespace Zeta23

open Real

theorem PiX_abs_le {X : ℝ} (hX : 1 ≤ X) (τ : ℝ) :
    |PiX X τ| ≤ 3 * Real.sqrt X / (1 + |τ|) := by
  have hX0 : (0 : ℝ) < X := lt_of_lt_of_le one_pos hX
  have hπ : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hu : (0 : ℝ) < 1 + |τ| := by positivity
  have hq : (1 + |τ|) ^ 2 ≤ 5 * (1 / 4 + τ ^ 2) := by
    nlinarith [sq_nonneg (2 * |τ| - 1 / 2), sq_abs τ, abs_nonneg τ]
  have hsX : (1 : ℝ) ≤ Real.sqrt X := by simpa using Real.sqrt_le_sqrt hX
  have hsqrt5 : Real.sqrt 5 ≤ 9 / 4 := (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
  set s : ℂ := 1 / 2 + Complex.I * (τ : ℂ)
  have hnormsq : ‖s‖ ^ 2 = 1 / 4 + τ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp [s]; ring
  have hspos : (0 : ℝ) < ‖s‖ := by nlinarith [norm_nonneg s, hnormsq]
  have hW : ‖(X : ℂ) ^ s - 1‖ ≤ 2 * Real.sqrt X := by
    have hcpow : ‖(X : ℂ) ^ s‖ = Real.sqrt X := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hX0, show s.re = 1 / 2 by simp [s], Real.sqrt_eq_rpow]
    calc ‖(X : ℂ) ^ s - 1‖ ≤ ‖(X : ℂ) ^ s‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ ≤ 2 * Real.sqrt X := by rw [hcpow, norm_one]; linarith
  have husqrt : 1 + |τ| ≤ Real.sqrt 5 * ‖s‖ := by
    have hsq : (1 + |τ|) ^ 2 ≤ (Real.sqrt 5 * ‖s‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num), hnormsq]; exact hq
    nlinarith [mul_nonneg (Real.sqrt_nonneg 5) hspos.le]
  have hAu : |1 / (2 * Real.pi * (1 / 4 + τ ^ 2))| * (1 + |τ|) ≤ 5 / (2 * Real.pi) := by
    rw [abs_of_nonneg (by positivity), one_div_mul_eq_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : 1 + |τ| ≤ 5 * (1 / 4 + τ ^ 2) := by nlinarith [hq, abs_nonneg τ]
    nlinarith [Real.pi_pos]
  have hBu : |(1 / Real.pi) * (((X : ℂ) ^ s - 1) / s).re| * (1 + |τ|)
      ≤ 2 * Real.sqrt 5 * Real.sqrt X / Real.pi := by
    have hrew : |(((X : ℂ) ^ s - 1) / s).re| ≤ ‖(X : ℂ) ^ s - 1‖ / ‖s‖ :=
      (Complex.abs_re_le_norm _).trans_eq (norm_div _ _)
    have hcore : |(((X : ℂ) ^ s - 1) / s).re| * (1 + |τ|) ≤ 2 * Real.sqrt X * Real.sqrt 5 :=
      calc _ ≤ (‖(X : ℂ) ^ s - 1‖ / ‖s‖) * (Real.sqrt 5 * ‖s‖) :=
              mul_le_mul hrew husqrt hu.le (by positivity)
        _ = ‖(X : ℂ) ^ s - 1‖ * Real.sqrt 5 := by field_simp
        _ ≤ 2 * Real.sqrt X * Real.sqrt 5 := by gcongr
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / Real.pi), mul_assoc]
    calc _ ≤ 1 / Real.pi * (2 * Real.sqrt X * Real.sqrt 5) := by gcongr
      _ = 2 * Real.sqrt 5 * Real.sqrt X / Real.pi := by ring
  have hconst : 5 / (2 * Real.pi) + 2 * Real.sqrt 5 * Real.sqrt X / Real.pi ≤ 3 * Real.sqrt X := by
    rw [show 5 / (2 * Real.pi) + 2 * Real.sqrt 5 * Real.sqrt X / Real.pi
      = (5 + 4 * Real.sqrt 5 * Real.sqrt X) / (2 * Real.pi) by field_simp; ring,
      div_le_iff₀ (by positivity)]
    nlinarith
  rw [le_div_iff₀ hu, show PiX X τ = 1 / (2 * Real.pi * (1 / 4 + τ ^ 2))
    + (1 / Real.pi) * (((X : ℂ) ^ s - 1) / s).re from rfl]
  calc _ ≤ (|1 / (2 * Real.pi * (1 / 4 + τ ^ 2))|
        + |1 / Real.pi * (((X : ℂ) ^ s - 1) / s).re|) * (1 + |τ|) :=
        mul_le_mul_of_nonneg_right (abs_add_le _ _) hu.le
    _ ≤ 5 / (2 * Real.pi) + 2 * Real.sqrt 5 * Real.sqrt X / Real.pi := by linarith [add_le_add hAu hBu]
    _ ≤ 3 * Real.sqrt X := hconst

/-- The paper's [eq:PiPfacts] Π_X-bound in the ∃X₀ packaging used by the
prime side (X₀ = 1 works). -/
theorem PiX_bound :
    ∃ X₀ : ℝ, 1 ≤ X₀ ∧ ∀ X : ℝ, X₀ ≤ X → ∀ τ : ℝ, |PiX X τ| ≤ 3 * Real.sqrt X / (1 + |τ|) :=
  ⟨1, le_rfl, fun _ hX τ => PiX_abs_le hX τ⟩

/-- Continuity of τ ↦ Π_X(τ) for X > 0 (integrability input). -/
theorem PiX_continuous {X : ℝ} (hX : 0 < X) : Continuous (PiX X) := by
  have hXc0 : (X : ℂ) ≠ 0 := by
    exact_mod_cast hX.ne'
  have hscont : Continuous fun τ : ℝ => (1 / 2 + Complex.I * (τ : ℂ)) :=
    continuous_const.add (continuous_const.mul Complex.continuous_ofReal)
  have hsne : ∀ τ : ℝ, (1 / 2 + Complex.I * (τ : ℂ)) ≠ 0 := by
    intro τ h
    have hre := congrArg Complex.re h
    simp at hre
  unfold PiX
  simp only []
  refine Continuous.add ?_ ?_
  · refine Continuous.div continuous_const ?_ fun τ => ?_
    · exact continuous_const.mul (continuous_const.add (continuous_pow 2))
    · positivity
  · refine continuous_const.mul (Complex.continuous_re.comp ?_)
    refine Continuous.div ?_ hscont hsne
    exact (hscont.const_cpow (Or.inl hXc0)).sub continuous_const

/-! ### [eq:Bdef]: the pointwise bound |ν_X(τ)| ≤ B + log⁺(|τ|/4T), B = l + 4√X

Paper (after [eq:deltan]): "We shall use the following pointwise bound for ν_X.
By (eq:mufacts), (eq:PiPfacts) and (eq:cheb1), for T ≥ T₀,
  |ν_X(τ)| ≤ B + log⁺(|τ|/4T)  (τ ∈ ℝ),  |ν_X(τ)| ≤ B  (|τ| ≤ 4T),
  B := l + 4√X,  B² ≪ l² + X."                                        [eq:Bdef]

The μ-part consumes the H-Γ fields, so these lemmas take
hΓ : GammaFacts as a hypothesis — conditional on H-Γ exactly as the paper's §5.
The P_X-part uses the Chebyshev bound Zeta23.Cheb.chebyshevMertens.cheb1b
(paper's literal Σ_{n≤X} Λ(n)/√n ≤ 3√X for X ≥ x₀, absorbed into T₀), so no
Chebyshev hypothesis is needed. -/

section NuBound

open ArithmeticFunction in
/-- Triangle inequality for [eq:Pdef]: |P_X(τ)| ≤ (1/π)·Σ_{n≤X} Λ(n)/√n. -/
theorem PX_abs_le (X τ : ℝ) :
    |PX X τ| ≤ (1 / Real.pi) * ∑ n ∈ Finset.Ioc 0 ⌊X⌋₊, vonMangoldt n / Real.sqrt n := by
  unfold PX
  rw [neg_mul, abs_neg, abs_mul,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / Real.pi)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc |∑ n ∈ Finset.Ioc 0 ⌊X⌋₊, vonMangoldt n / Real.sqrt n * Real.cos (τ * Real.log n)|
      ≤ ∑ n ∈ Finset.Ioc 0 ⌊X⌋₊, |vonMangoldt n / Real.sqrt n * Real.cos (τ * Real.log n)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ n ∈ Finset.Ioc 0 ⌊X⌋₊, vonMangoldt n / Real.sqrt n := by
        refine Finset.sum_le_sum fun n _ => ?_
        rw [abs_mul, abs_of_nonneg (div_nonneg vonMangoldt_nonneg (Real.sqrt_nonneg _))]
        have h2 : |Real.cos (τ * Real.log n)| ≤ 1 := Real.abs_cos_le_one _
        have h3 : (0 : ℝ) ≤ vonMangoldt n / Real.sqrt n :=
          div_nonneg vonMangoldt_nonneg (Real.sqrt_nonneg _)
        nlinarith

/-- 0 ≤ B for T ≥ 2π. -/
theorem B_nonneg {T : ℝ} (hT : 2 * Real.pi ≤ T) (lam : ℝ) :
    0 ≤ l T + 4 * Real.sqrt (Real.exp (lam * l T)) := by
  have hl : 0 ≤ l T := by
    unfold l
    apply Real.log_nonneg
    rw [le_div_iff₀ (by positivity)]
    linarith
  positivity

private lemma mu_abs_le_of_stirling (hΓ : GammaFacts) {C₁ : ℝ}
    (hC₁ : ∀ τ : ℝ, 1 ≤ |τ| → |mu τ - 1 / (2 * Real.pi) * Real.log (|τ| / (2 * Real.pi))| ≤ C₁ / τ ^ 2)
    {T : ℝ} (hT : 2 * Real.pi ≤ T) (τ : ℝ) :
    |mu τ| ≤ 1 / (2 * Real.pi) * l T + (C₁ + 2) + max (Real.log (|τ| / (4 * T))) 0 := by
  have hπ := Real.pi_gt_three
  have hC₁0 : 0 ≤ C₁ := by
    have := hC₁ 1 (by norm_num); linarith [abs_nonneg (mu 1 - 1 / (2 * Real.pi) * Real.log (|1| / (2 * Real.pi)))]
  have hT0 : 0 < T := by linarith
  have hl0 : 0 ≤ l T := Real.log_nonneg ((le_div_iff₀ (by positivity)).mpr (by linarith))
  have hμle : mu τ ≤ 1 / (2 * Real.pi) * l T + (C₁ + 1) + max (Real.log (|τ| / (4 * T))) 0 := by
    rcases le_or_gt |τ| 1 with hτ1 | hτ1
    · have hμeven : mu τ = mu |τ| := by rcases abs_cases τ with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [h, hΓ.even]
      have hμ1 : mu 1 ≤ C₁ := by
        have habs := (abs_le.mp (hC₁ 1 (by norm_num))).2
        have hlogneg : Real.log (|(1 : ℝ)| / (2 * Real.pi)) ≤ 0 :=
          Real.log_nonpos (by positivity) (by rw [abs_one, div_le_one (by positivity)]; linarith)
        nlinarith [show (0 : ℝ) < 1 / (2 * Real.pi) by positivity]
      rw [hμeven]
      have hmono := (hΓ.monotoneOn (by simp [abs_nonneg]) (by norm_num) hτ1).trans hμ1
      linarith [le_max_right (Real.log (|τ| / (4 * T))) 0, show (0 : ℝ) ≤ 1 / (2 * Real.pi) * l T by positivity]
    · have hτ0 : 0 < |τ| := by linarith
      have hstep : mu τ ≤ 1 / (2 * Real.pi) * Real.log (|τ| / (2 * Real.pi)) + C₁ := by
        have hτsq1 : (1 : ℝ) ≤ τ ^ 2 := by nlinarith [sq_abs τ]
        have hτsq : C₁ / τ ^ 2 ≤ C₁ := (div_le_iff₀ (by linarith)).mpr (by nlinarith)
        linarith [(abs_le.mp (hC₁ τ hτ1.le)).2]
      have hlogsplit : Real.log (|τ| / (2 * Real.pi)) = Real.log (|τ| / (4 * T)) + Real.log (4 * T / (2 * Real.pi)) := by
        rw [← Real.log_mul (by positivity) (by positivity)]; congr 1; field_simp
      have hlog4T : Real.log (4 * T / (2 * Real.pi)) = l T + Real.log 4 := by
        unfold l; rw [show 4 * T / (2 * Real.pi) = 4 * (T / (2 * Real.pi)) by ring,
          Real.log_mul (by norm_num) (by positivity)]; ring
      have h2π1 : 1 / (2 * Real.pi) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
      have hb1 : 1 / (2 * Real.pi) * Real.log (|τ| / (4 * T)) ≤ max (Real.log (|τ| / (4 * T))) 0 := by
        rcases le_or_gt (Real.log (|τ| / (4 * T))) 0 with hneg | hpos
        · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) hneg).trans (le_max_right _ _)
        · exact (mul_le_of_le_one_left hpos.le h2π1).trans (le_max_left _ _)
      have hlog4 : Real.log 4 ≤ 2 := by
        have : Real.log 4 = 2 * Real.log 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
        linarith [Real.log_two_lt_d9]
      have hconst : 1 / (2 * Real.pi) * Real.log 4 ≤ 1 := by
        have h6 : 1 / (2 * Real.pi) ≤ 1 / 6 := one_div_le_one_div_of_le (by norm_num) (by linarith)
        nlinarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)]
      rw [hlogsplit, hlog4T] at hstep; linarith
  refine abs_le.mpr ⟨?_, by linarith⟩
  linarith [hΓ.mu_zero_le τ, hΓ.neg_one_lt_mu_zero,
    le_max_right (Real.log (|τ| / (4 * T))) 0, show (0 : ℝ) ≤ 1 / (2 * Real.pi) * l T by positivity]

/-- **[eq:Bdef]**: ∃T₀ ∀ T ≥ T₀ ∀ τ, |ν_X(τ)| ≤ B + log⁺(|τ|/(4T)), with
B := l + 4√X, X := e^{λl}.  Conditional on H-Γ (hΓ); the Chebyshev input is the
proved Zeta23.Cheb.chebyshevMertens. -/
theorem nuX_abs_le (hΓ : GammaFacts) {lam : ℝ} (hlam0 : 0 < lam) :
    ∃ T₀ : ℝ, 1 ≤ T₀ ∧ ∀ T, T₀ ≤ T → ∀ τ : ℝ,
      |nuX (Real.exp (lam * l T)) τ|
        ≤ (l T + 4 * Real.sqrt (Real.exp (lam * l T)))
          + max (Real.log (|τ| / (4 * T))) 0 := by
  obtain ⟨C₁, hC₁⟩ := hΓ.stirling
  obtain ⟨x₀, hx₀⟩ := Zeta23.Cheb.chebyshevMertens.cheb1b
  have hπ := Real.pi_gt_three
  set c₁ : ℝ := (C₁ + 2) / (1 - 1 / (2 * Real.pi))
  set c₂ : ℝ := Real.log (max x₀ 1) / lam
  refine ⟨max (max (2 * Real.pi * Real.exp c₁) (2 * Real.pi * Real.exp c₂))
    (max 1 (2 * Real.pi)), le_max_of_le_right (le_max_left _ _), fun T hT τ => ?_⟩
  have hT2π : 2 * Real.pi ≤ T := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hT
  have hlog_mono : ∀ c : ℝ, 2 * Real.pi * Real.exp c ≤ T → c ≤ l T := fun c hc => by
    rw [← Real.log_exp c]; exact Real.log_le_log (Real.exp_pos c) ((le_div_iff₀ (by positivity)).mpr (by linarith))
  have hlc₁ : c₁ ≤ l T := hlog_mono c₁ (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hT)
  have hlc₂ : c₂ ≤ l T := hlog_mono c₂ (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hT)
  have hl0 : 0 ≤ l T := Real.log_nonneg ((le_div_iff₀ (by positivity)).mpr (by linarith))
  set X : ℝ := Real.exp (lam * l T)
  have hX1 : (1 : ℝ) ≤ X := Real.one_le_exp (by positivity)
  have hXx₀ : x₀ ≤ X :=
    (le_max_left x₀ 1).trans ((Real.exp_log (by positivity)).symm.trans_le
      (Real.exp_le_exp.mpr ((mul_div_cancel₀ _ hlam0.ne').symm.trans_le (mul_le_mul_of_nonneg_left hlc₂ hlam0.le))))
  have hPiB : |PiX X τ| ≤ 3 * Real.sqrt X :=
    (PiX_abs_le hX1 τ).trans (div_le_self (by positivity) (by linarith [abs_nonneg τ]))
  have hP : |PX X τ| ≤ Real.sqrt X := by
    calc |PX X τ| ≤ (1 / Real.pi) * (3 * Real.sqrt X) :=
          (PX_abs_le X τ).trans (mul_le_mul_of_nonneg_left (hx₀ X hXx₀) (by positivity))
      _ ≤ Real.sqrt X := by rw [one_div_mul_eq_div, div_le_iff₀ (by linarith)]; nlinarith [Real.sqrt_nonneg X]
  have hslack : C₁ + 2 ≤ (1 - 1 / (2 * Real.pi)) * l T := by
    have hden : 0 < 1 - 1 / (2 * Real.pi) := by have : 1 / (2 * Real.pi) < 1 := (div_lt_one (by positivity)).mpr (by linarith); linarith
    exact (mul_div_cancel₀ _ hden.ne').symm.trans_le (mul_le_mul_of_nonneg_left hlc₁ hden.le)
  have htri : |nuX X τ| ≤ |mu τ| + |PiX X τ| + |PX X τ| := by
    unfold nuX; linarith [abs_add_le (mu τ + PiX X τ) (PX X τ), abs_add_le (mu τ) (PiX X τ)]
  linarith [htri, mu_abs_le_of_stirling hΓ hC₁ hT2π τ, hPiB, hP, hslack]

end NuBound

end Zeta23
