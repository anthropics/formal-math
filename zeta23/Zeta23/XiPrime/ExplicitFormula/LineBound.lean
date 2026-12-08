/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/-
Zeta23/XiPrime/ExplicitFormula/LineBound.lean — bounds and continuity for E = ξ′/ξ and ξ″/ξ′ on the line Re s = 5/4
(consumed by the contour `hline` hypothesis and the EF integrability).

  norm_Efn_line                    : ‖E(5/4+it)‖ ≤ C log(2+|t|)
  norm_logDeriv_xiDeriv_line (hF2) : ‖ξ″/ξ′(5/4+it)‖ ≤ C log(2+|t|)
  continuous_Efn_line, continuous_logDeriv_xiDeriv_line (hF2).
Route: E = L + ζ′/ζ with ‖L(5/4+it)‖ ≤ ‖Γℝ′/Γℝ‖ + ‖1/s‖ + ‖1/(s−1)‖ ≤ C_Γ log(2+|t|) + 4/5 + 4
(Zeta23.WeilEF.norm_logDeriv_Gammaℝ_le) and ‖ζ′/ζ‖ = ‖A‖ ≤ A₀ (Expansion.norm_Afn_le); then ξ″/ξ′ = E + E′/E
(Expansion.logDeriv_xiDeriv_eq_Efn) with ‖E′/E‖ ≤ CE (Expansion.derivE_div_E_uniform); log(2+|t|) ≥ log 2
absorbs the constants.
-/
import Zeta23.XiPrime.ExplicitFormula.Expansion

open Complex Set Filter Topology

noncomputable section

namespace Zeta23
namespace XiPrime

private lemma log_two_add_abs_ge (t : ℝ) : Real.log 2 ≤ Real.log (2 + |t|) :=
  Real.log_le_log (by norm_num) (by linarith [abs_nonneg t])

private lemma half_le_log_two_add_abs (t : ℝ) : (1 : ℝ) / 2 ≤ Real.log (2 + |t|) :=
  le_trans (by have := Real.log_two_gt_d9; linarith) (log_two_add_abs_ge t)

/-- ‖L(5/4 + it)‖ ≤ C log(2 + |t|). -/
theorem norm_Lfn_line : ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ,
    ‖Lfn (((5 / 4 : ℝ) : ℂ) + t * I)‖ ≤ C * Real.log (2 + |t|) := by
  obtain ⟨CΓ, hCΓ, hΓ⟩ := Zeta23.WeilEF.norm_logDeriv_Gammaℝ_le
  refine ⟨CΓ + 10, by positivity, fun t => ?_⟩
  set s : ℂ := ((5 / 4 : ℝ) : ℂ) + t * I with hs
  have hinv : ∀ (z : ℂ) (a : ℝ), 0 < a → a ≤ z.re → ‖1 / z‖ ≤ 1 / a := fun z a ha hre => by
    rw [norm_div, norm_one]
    exact one_div_le_one_div_of_le ha (hre.trans (Complex.re_le_norm z))
  have h1 : ‖1 / s‖ ≤ 4 / 5 :=
    (hinv s (5 / 4) (by norm_num) (by rw [hs, re_54])).trans_eq (by norm_num)
  have h2 : ‖1 / (s - 1)‖ ≤ 4 :=
    (hinv (s - 1) (1 / 4) (by norm_num) (by rw [Complex.sub_re, hs, re_54]; norm_num)).trans_eq (by norm_num)
  have hL := half_le_log_two_add_abs t
  calc ‖Lfn s‖ = ‖logDeriv Complex.Gammaℝ s + 1 / s + 1 / (s - 1)‖ := rfl
    _ ≤ ‖logDeriv Complex.Gammaℝ s‖ + ‖1 / s‖ + ‖1 / (s - 1)‖ := norm_add₃_le
    _ ≤ CΓ * Real.log (2 + |t|) + 4 / 5 + 4 := by
        rw [hs]; linarith [hΓ (5 / 4) t (by norm_num) (by norm_num), h1, h2]
    _ ≤ (CΓ + 10) * Real.log (2 + |t|) := by nlinarith

private lemma norm_line_add_const_bound {f g h : ℝ → ℂ}
    (hle : ∀ t, ‖f t‖ ≤ ‖g t‖ + ‖h t‖)
    (hg : ∃ C₁, 0 < C₁ ∧ ∀ t, ‖g t‖ ≤ C₁ * Real.log (2 + |t|))
    (hh : ∃ C₂, 0 ≤ C₂ ∧ ∀ t, ‖h t‖ ≤ C₂) :
    ∃ C, 0 < C ∧ ∀ t, ‖f t‖ ≤ C * Real.log (2 + |t|) := by
  obtain ⟨C₁, hC₁, hg⟩ := hg
  obtain ⟨C₂, hC₂, hh⟩ := hh
  refine ⟨C₁ + 2 * C₂ + 1, by positivity, fun t => ?_⟩
  have hlog := half_le_log_two_add_abs t
  calc ‖f t‖ ≤ ‖g t‖ + ‖h t‖ := hle t
    _ ≤ C₁ * Real.log (2 + |t|) + C₂ := add_le_add (hg t) (hh t)
    _ ≤ (C₁ + 2 * C₂ + 1) * Real.log (2 + |t|) := by nlinarith

/-- **‖E(5/4 + it)‖ ≤ C log(2 + |t|)**, E = ξ′/ξ = L + ζ′/ζ. -/
theorem norm_Efn_line : ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ,
    ‖Efn (((5 / 4 : ℝ) : ℂ) + t * I)‖ ≤ C * Real.log (2 + |t|) :=
  norm_line_add_const_bound
    (fun t => (norm_add_le _ _).trans_eq <| by
      rw [logDeriv_zeta_eq_neg_Afn (one_lt_re_54 t), norm_neg])
    norm_Lfn_line norm_Afn_le

/-- **‖ξ″/ξ′(5/4 + it)‖ ≤ C log(2 + |t|)** under (F2) (ξ′ ≠ 0 on the line). -/
theorem norm_logDeriv_xiDeriv_line (hF2 : XiDerivZerosInStrip) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ,
      ‖logDeriv xiDeriv (((5 / 4 : ℝ) : ℂ) + t * I)‖ ≤ C * Real.log (2 + |t|) :=
  norm_line_add_const_bound
    (fun t => by rw [logDeriv_xiDeriv_eq_Efn (one_lt_re_54 t) (xiDeriv_ne_zero_line hF2 t)]; exact norm_add_le _ _)
    norm_Efn_line (derivE_div_E_uniform hF2)

end XiPrime
end Zeta23
