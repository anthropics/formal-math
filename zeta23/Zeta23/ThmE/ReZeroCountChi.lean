/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/-
Zeta23/ThmE/ReZeroCountChi.lean — the Jensen half of Backlund's bound for `L(s, χ)`:
`#{σ ∈ [1/2, 2] : Re L(σ+iT, χ) = 0} ≪ log(q(|T|+3))` uniformly in `q, χ, T`,
instantiated from `Zeta23.RvM.reZeroCount_of_strip_growth`.
-/
import Zeta23.ThmE.BacklundChi

open Complex Set Metric Zeta23.RvM

noncomputable section

namespace Zeta23
namespace ThmE

variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}

/-! ## The q-UNIFORM Jensen count and Backlund bound (absolute constants) -/

/-- **(J), q-uniform**: `#{σ ∈ [1/2, 2] : Re L(σ+iT, χ) = 0} ≤ C·log(q(|T|+3))` with an
absolute `C`, for every modulus `q`, every `χ ≠ 1 mod q`, and every real `T`. -/
theorem reZeroSetL_card_le_uniform : ∃ C : ℝ, ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
    χ ≠ 1 → ∀ T : ℝ,
      (reZeroSetL χ T).Finite ∧ ((reZeroSetL χ T).ncard : ℝ) ≤ C * Real.log (q * (|T| + 3)) := by
  refine ⟨1 / Real.log ((0.9 : ℝ) / 0.8) * (Real.log (max ((8 : ℝ) / (1 / 3)) 1) + 2 * 1),
    fun q _ χ hχ1 T => ?_⟩
  have hinv : χ⁻¹ ≠ 1 := fun h => hχ1 (inv_eq_one.mp h)
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hre2 : (1 / 3 : ℝ) ≤ (χ.LFunction (2 + T * I)).re := by
    have hsub := (Complex.abs_re_le_norm _).trans
      (norm_LFunction_sub_one_le (χ := χ) (s := 2 + T * I) (by simp))
    simp at hsub; linarith [(abs_le.mp hsub).1, one_third_lt_two_sub_pi_sq_div_six]
  exact reZeroCount_of_strip_growth (f₁ := χ.LFunction) (f₂ := χ⁻¹.LFunction)
    (scale := (q : ℝ)) (c₀ := 1 / 3) (C := 8) (A := 1) hq1 (by norm_num) (by norm_num) zero_le_one
    (fun _ _ => LFunction_analyticOnNhd hχ1 _ (mem_univ _))
    (fun _ _ => LFunction_analyticOnNhd hinv _ (mem_univ _))
    (fun σ _ => by
      have h := LFunction_conj hχ1 ((σ : ℂ) - T * I)
      rw [show (starRingEnd ℂ) ((σ : ℂ) - T * I) = (σ : ℂ) + T * I by simp] at h
      rw [h, Complex.conj_conj])
    hre2
    (fun s hre _ => by
      simpa [Real.rpow_one, mul_assoc] using LFunction_growth_right_uniform hχ1 hre)
    (fun s hre _ => by
      simpa [Real.rpow_one, mul_assoc] using LFunction_growth_right_uniform hinv hre)

/-- **Backlund's bound for L(s,χ), q-uniform** (absolute `C`; all `q`, all `χ ≠ 1`, all `T`). -/
theorem backlund_horizontalChi_uniform : ∃ C : ℝ, ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
    χ ≠ 1 → ∀ T : ℝ, (∀ ρ, IsNontrivialZeroL χ ρ → ρ.im ≠ T) →
      |(∫ σ in (1 / 2 : ℝ)..2, logDeriv χ.LFunction (σ + T * I)).im|
        ≤ C * Real.log (q * (|T| + 3)) := by
  obtain ⟨C, hC⟩ := reZeroSetL_card_le_uniform
  refine ⟨2 * Real.pi * (C + 1), fun q _ χ hχ1 T hord => ?_⟩
  obtain ⟨hfin, hcount⟩ := hC q χ hχ1 T
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hlog := one_le_log_scale_add_three hq1 T
  have h := im_integral_logDeriv_le hχ1 (LFunction_ne_zero_on_segment hχ1 hord) hfin
  refine h.trans ?_
  have hπ := Real.pi_pos
  nlinarith [hcount, hlog, mul_nonneg hπ.le (sub_nonneg.mpr hlog)]

/-! ## Per-χ forms -/

/-- **(J) the Jensen half of Backlund's bound for L(s,χ)**: `#{σ ∈ [1/2, 2] : Re L(σ+iT, χ) = 0} ≪_χ log |T|`. -/
theorem reZeroSetL_card_le (hχ1 : χ ≠ 1) : ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ |T| →
    (reZeroSetL χ T).Finite ∧ ((reZeroSetL χ T).ncard : ℝ) ≤ C * Real.log |T| := by
  obtain ⟨C, hC⟩ := reZeroSetL_card_le_uniform
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  refine ⟨2 * |C|, 2 * q + 6, fun T hT => ?_⟩
  obtain ⟨hfin, hcount⟩ := hC q χ hχ1 T
  refine ⟨hfin, hcount.trans ?_⟩
  have hqT : (q : ℝ) * (|T| + 3) ≤ |T| ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.2 hT) (by positivity : (0 : ℝ) ≤ |T| + 3)]
  have hlog : Real.log (q * (|T| + 3)) ≤ 2 * Real.log |T| :=
    (Real.log_le_log (by positivity) hqT).trans (by rw [Real.log_pow]; norm_num)
  have hlog0 : 0 ≤ Real.log (q * (|T| + 3)) := Real.log_nonneg (by nlinarith)
  calc C * Real.log (q * (|T| + 3)) ≤ |C| * Real.log (q * (|T| + 3)) :=
        mul_le_mul_of_nonneg_right (le_abs_self C) hlog0
    _ ≤ |C| * (2 * Real.log |T|) := mul_le_mul_of_nonneg_left hlog (abs_nonneg C)
    _ = 2 * |C| * Real.log |T| := by ring

end ThmE
end Zeta23
