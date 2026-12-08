/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/-
Zeta23/ThmE/GammaFactsChiProof.lean — H-Γ(χ) as a theorem.
The nine fields of `ThmE.GammaFactsChi κ q` for
  μ_χ(τ) := (1/2π)[log(q/π) + Re ψ(1/4 + κ/2 + iτ/2)],   κ ≤ 1, q ≥ 1,
proved from the abscissa-parametrized digamma toolkit (Zeta23/GammaFacts/Mu.lean:
re_digamma_vertical / re_digamma_mono at any a ∈ (0,1)), the complex Stirling theorem for ψ
(Zeta23/GammaFacts/StirlingVert.lean), the trigamma series (Zeta23/Analytic/Stirling.lean) and the
FTC computations of Zeta23/GammaFacts/IntMu.lean re-run with log(qτ/2π) in place of log(τ/2π).
Key remark: in the Stirling field the conductor constant cancels:
  μ_χ(τ) − (1/2π)log(q|τ|/2π) = (1/2π)[Re ψ(a + iτ/2) − log(|τ|/2)],  a := 1/4 + κ/2 ∈ {1/4, 3/4},
so the ζ proof applies verbatim at abscissa a.
-/
import Zeta23.GammaFacts.Complete
import Zeta23.WeilEF.GammaRBracket
import Zeta23.ThmE.IntMuChi

noncomputable section

namespace Zeta23
namespace ThmE
namespace GammaChi

open Complex MeasureTheory intervalIntegral

variable {κ q : ℕ}

/-- the abscissa `a := 1/4 + κ/2`. -/
def absc (κ : ℕ) : ℝ := 1 / 4 + (κ : ℝ) / 2

theorem absc_pos (κ : ℕ) : 0 < absc κ := by unfold absc; positivity

theorem absc_lt_one (hκ : κ ≤ 1) : absc κ < 1 := by
  unfold absc
  have : (κ : ℝ) ≤ 1 := by exact_mod_cast hκ
  linarith

theorem quarter_le_absc (κ : ℕ) : 1 / 4 ≤ absc κ := by
  unfold absc; have : (0:ℝ) ≤ (κ : ℝ) / 2 := by positivity
  linarith

/-- `μ_χ(τ) = (1/2π)·Re ψ(a + i·τ/2) + (1/2π)·log(q/π)`. -/
theorem muq_eq (κ q : ℕ) (τ : ℝ) :
    muq κ q τ = (1 / (2 * Real.pi))
        * (Complex.digamma (((absc κ : ℝ) : ℂ) + Complex.I * ((τ / 2 : ℝ) : ℂ))).re
      + (1 / (2 * Real.pi)) * Real.log (q / Real.pi) := by
  unfold muq absc
  have e : (1 : ℂ) / 4 + (κ : ℂ) / 2 + Complex.I * τ / 2
      = (((1 / 4 + (κ : ℝ) / 2 : ℝ)) : ℂ) + Complex.I * ((τ / 2 : ℝ) : ℂ) := by
    push_cast; ring
  rw [e]; ring

/-- `muq κ q` as a `Zeta23.muLine`. -/
lemma muq_eq_muLine (κ q : ℕ) :
    muq κ q = Zeta23.muLine (absc κ) ((1 / (2 * Real.pi)) * Real.log (q / Real.pi)) := by
  funext τ; exact muq_eq κ q τ

theorem arg_mem (hκ : κ ≤ 1) (t : ℝ) :
    ((absc κ : ℝ) : ℂ) + Complex.I * (t : ℂ) ∈ Complex.integerComplement :=
  MuFields.abscissa_mem (absc_pos κ) (absc_lt_one hκ) t

/-! ### even, smooth, monotone, minimum at 0, μ_χ(0) > −1, derivative bound (via `muLine`) -/

theorem muq_even (_hκ : κ ≤ 1) (τ : ℝ) : muq κ q (-τ) = muq κ q τ := by
  rw [muq_eq_muLine]; exact Zeta23.muLine_even _ _ τ

theorem muq_monotoneOn (hκ : κ ≤ 1) : MonotoneOn (muq κ q) (Set.Ici (0 : ℝ)) := by
  rw [muq_eq_muLine]; exact MuFields.muLine_monotoneOn (absc_pos κ) (absc_lt_one hκ) _

theorem muq_zero_le (hκ : κ ≤ 1) (τ : ℝ) : muq κ q 0 ≤ muq κ q τ := by
  rw [muq_eq_muLine]; exact MuFields.muLine_zero_le (absc_pos κ) (absc_lt_one hκ) _ τ

/-! ### Stirling (the conductor constant cancels) -/

/-- Stirling for μ_χ with the explicit, conductor-free constant 20/(2π). -/
theorem muq_stirling_const (hκ : κ ≤ 1) (hq : 1 ≤ q) (τ : ℝ) (hτ : 1 ≤ |τ|) :
    |muq κ q τ - (1 / (2 * Real.pi)) * Real.log (q * |τ| / (2 * Real.pi))|
      ≤ (20 / (2 * Real.pi)) / τ ^ 2 := by
  have hπ := Real.pi_pos
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (lt_of_lt_of_le zero_lt_one hq)
  have ht : 1 / 2 ≤ |τ / 2| := by rw [abs_div, abs_two]; linarith
  have ha1 : absc κ ≤ 1 := (absc_lt_one hκ).le
  have h := Zeta23.StirlingVert.re_digamma_stirling' (a := absc κ) (absc_pos κ) ha1 ht
  have hτ0 : 0 < |τ| := by linarith
  set D : ℝ := (Complex.digamma (((absc κ : ℝ) : ℂ) + Complex.I * ((τ / 2 : ℝ) : ℂ))).re
    - Real.log |τ / 2| with hD
  have hD5 : |D| ≤ 5 / (τ / 2) ^ 2 := h
  have hlogs : Real.log (q * |τ| / (2 * Real.pi))
      = Real.log |τ / 2| + Real.log (q / Real.pi) := by
    rw [abs_div, abs_two, show (q : ℝ) * |τ| / (2 * Real.pi) = (|τ| / 2) * (q / Real.pi) by field_simp,
      Real.log_mul (by positivity) (by positivity)]
  have key : muq κ q τ - (1 / (2 * Real.pi)) * Real.log (q * |τ| / (2 * Real.pi))
      = (1 / (2 * Real.pi)) * D := by
    rw [muq_eq, hlogs, hD]; ring
  rw [key, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 1 / (2 * Real.pi))]
  calc 1 / (2 * Real.pi) * |D| ≤ 1 / (2 * Real.pi) * (5 / (τ / 2) ^ 2) := by gcongr
    _ = 20 / (2 * Real.pi) / τ ^ 2 := by field_simp; ring

theorem muq_stirling (hκ : κ ≤ 1) (hq : 1 ≤ q) : ∃ C : ℝ, ∀ τ : ℝ, 1 ≤ |τ| →
    |muq κ q τ - (1 / (2 * Real.pi)) * Real.log (q * |τ| / (2 * Real.pi))| ≤ C / τ ^ 2 :=
  ⟨20 / (2 * Real.pi), muq_stirling_const hκ hq⟩

theorem neg_one_lt_muq_zero (hκ : κ ≤ 1) (hq : 1 ≤ q) : (-1 : ℝ) < muq κ q 0 := by
  rw [muq_eq_muLine]
  refine MuFields.neg_one_lt_muLine_zero (quarter_le_absc κ) (absc_lt_one hκ) ?_
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (lt_of_lt_of_le zero_lt_one hq)
  have hlogq : -Real.log Real.pi ≤ Real.log (q / Real.pi) := by
    rw [Real.log_div hq0.ne' Real.pi_pos.ne']
    linarith [Real.log_nonneg (by exact_mod_cast hq : (1 : ℝ) ≤ q)]
  have h2π : 0 ≤ 1 / (2 * Real.pi) := by positivity
  have hmul := mul_le_mul_of_nonneg_left hlogq h2π
  linarith [show 1 / (2 * Real.pi) * (-Real.log Real.pi) = -(Real.log Real.pi / (2 * Real.pi)) by ring]

theorem muq_smooth (κ q : ℕ) : ContDiff ℝ ⊤ (muq κ q) := by
  rw [muq_eq_muLine]; exact Zeta23.muLine_smooth (absc_pos κ) _

theorem muq_deriv_bound_const (hκ : κ ≤ 1) (τ : ℝ) (hτ : 1 ≤ |τ|) :
    |deriv (muq κ q) τ| ≤ (24 / Real.pi) / |τ| := by
  rw [muq_eq_muLine]
  exact MuFields.muLine_deriv_bound_const (quarter_le_absc κ) (absc_lt_one hκ) _ τ hτ

theorem muq_deriv_bound (hκ : κ ≤ 1) : ∃ C : ℝ, ∀ τ : ℝ, 1 ≤ |τ| → |deriv (muq κ q) τ| ≤ C / |τ| :=
  ⟨24 / Real.pi, muq_deriv_bound_const hκ⟩

/-! ### The bundle -/

/-- H-Γ(χ) from the two integral fields (supplied by Zeta23/ThmE/IntMuChi.lean from
`muq_stirling` + continuity by the FTC computations with log(qτ/2π)). -/
theorem gammaFactsChi_of_int (hκ : κ ≤ 1) (hq : 1 ≤ q)
    (hint : ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
      |(∫ τ in T..(2 * T), muq κ q τ) - T * ell1q q T / (2 * Real.pi)| ≤ C / T)
    (hint2 : ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
      |(∫ τ in T..(2 * T), muq κ q τ ^ 2) - T * ell1q q T ^ 2 / (4 * Real.pi ^ 2)|
        ≤ C * (T * ell1q q T ^ 2 / (4 * Real.pi ^ 2)) / l T ^ 2) :
    GammaFactsChi κ q :=
  ⟨muq_even hκ, (muq_smooth κ q).of_le le_top, muq_monotoneOn hκ, muq_zero_le hκ, neg_one_lt_muq_zero hκ hq,
    muq_stirling hκ hq, muq_deriv_bound hκ, hint, hint2⟩

/-- **H-Γ(χ), unconditionally** (parity κ ≤ 1, modulus q ≥ 1): all nine fields are theorems
(the two ∫ fields via Zeta23/ThmE/IntMuChi.lean). -/
theorem gammaFactsChi (hκ : κ ≤ 1) (hq : 1 ≤ q) : GammaFactsChi κ q :=
  gammaFactsChi_of_int hκ hq
    (IntMuChi.int_muq_of_stirling hq (muq_smooth κ q).continuous (muq_stirling hκ hq))
    (IntMuChi.int_muq_sq_of_stirling hq (muq_smooth κ q).continuous (muq_stirling hκ hq))

/-- **H-Γ(χ) with one constant for all parities κ ≤ 1 and all moduli q ≥ 1**
(`GammaFactsChiBounded`; consumed by the q-uniform RvM(χ)): every constant and threshold
above is conductor-free (the Stirling constant 20/2π, the derivative constant 24/π, and
int_muq_uniform / int_muq_sq_uniform whose constants are explicit in the Stirling constant). -/
theorem gammaFactsChi_uniform :
    ∃ C : ℝ, ∀ (κ q : ℕ), κ ≤ 1 → 1 ≤ q → GammaFactsChiBounded κ q C := by
  set Cs : ℝ := 20 / (2 * Real.pi) with hCs
  set T₂ : ℝ := max (2 * Real.pi * Real.exp 4) (32 * Real.pi ^ 2 * (Cs * (1 + Cs) + 1)) with hT₂
  set K₂ : ℝ := 8 * (1 + 2 * Real.log 2 ^ 2) + 1 + 4 * Real.pi * |Cs| with hK₂
  set C : ℝ := max (max (max Cs (24 / Real.pi)) (max 1 T₂)) K₂ with hC
  have hCs_le : Cs ≤ C := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)
  have h24_le : 24 / Real.pi ≤ C := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)
  have h1_le : (1:ℝ) ≤ C := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)
  have hT₂_le : T₂ ≤ C := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _)
  have hK₂_le : K₂ ≤ C := le_max_right _ _
  refine ⟨C, fun κ q hκ hq => ?_⟩
  have hcont := (muq_smooth κ q).continuous
  have hst := muq_stirling_const (q := q) hκ hq
  refine ⟨muq_even hκ, muq_smooth κ q, muq_monotoneOn hκ, muq_zero_le hκ, neg_one_lt_muq_zero hκ hq,
    ?_, ?_, ?_, ?_⟩
  · intro τ hτ
    exact (hst τ hτ).trans (div_le_div_of_nonneg_right hCs_le (sq_nonneg _))
  · intro τ hτ
    exact (muq_deriv_bound_const hκ τ hτ).trans (div_le_div_of_nonneg_right h24_le (abs_nonneg _))
  · intro T hT
    have hT1 : (1:ℝ) ≤ T := h1_le.trans hT
    have hT0 : 0 < T := by linarith
    exact (IntMuChi.int_muq_uniform Cs κ q hq hcont hst T hT1).trans
      (div_le_div_of_nonneg_right hCs_le hT0.le)
  · intro T hT
    have hT' : T₂ ≤ T := hT₂_le.trans hT
    have hT0 : 0 ≤ T := le_trans (by linarith) hT
    have h := IntMuChi.int_muq_sq_uniform Cs κ q hq hcont hst T hT'
    refine h.trans ?_
    have hnn : 0 ≤ (T * ell1q q T ^ 2 / (4 * Real.pi ^ 2)) / l T ^ 2 := by positivity
    have hk : K₂ * (T * ell1q q T ^ 2 / (4 * Real.pi ^ 2)) / l T ^ 2
        = K₂ * ((T * ell1q q T ^ 2 / (4 * Real.pi ^ 2)) / l T ^ 2) := by ring
    have hc : C * (T * ell1q q T ^ 2 / (4 * Real.pi ^ 2)) / l T ^ 2
        = C * ((T * ell1q q T ^ 2 / (4 * Real.pi ^ 2)) / l T ^ 2) := by ring
    rw [hk, hc]
    exact mul_le_mul_of_nonneg_right hK₂_le hnn

end GammaChi
end ThmE
end Zeta23
