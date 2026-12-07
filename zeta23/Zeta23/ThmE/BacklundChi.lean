/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/-
Zeta23/ThmE/BacklundChi.lean — Backlund's bound (horizontal variation of arg L(s,χ)) and the trivial
vertical side σ = 2, for a nontrivial Dirichlet character.
The analogue of Zeta23/RvM/Backlund.lean with ζ ↦ L(·,χ): no pole, so every height is admissible
and the statements are two-sided in T.  The zero count (J) `reZeroSetL_card_le` is in
Zeta23/ThmE/ReZeroCountChi.lean; here: (V) the variation half, the σ = 2 side, and the
assembly `backlund_horizontalChi_of_count`.  Constants may depend on q and χ.
-/
import Zeta23.ThmE.LGrowth
import Zeta23.ThmE.RvMChiDefs
import Zeta23.RvM.Backlund
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

open Complex Set MeasureTheory Real intervalIntegral

noncomputable section

namespace Zeta23
namespace ThmE

variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}

/-- The zero set of `σ ↦ Re L(σ+iT, χ)` on `[1/2, 2]` (interface with the Jensen count). -/
def reZeroSetL (χ : DirichletCharacter ℂ q) (T : ℝ) : Set ℝ :=
  {σ | σ ∈ Set.Icc (1/2 : ℝ) 2 ∧ (χ.LFunction (σ + T * I)).re = 0}

/-! ## The horizontal side, calculus half: variation of the argument

Fix a height `T ≠ 0` with `ζ ≠ 0` on the segment `[1/2, 2] + iT`.  If `Re ζ(σ+iT)` has no zero on an
open subinterval `(u,v)`, it has constant sign `ε` there (IVT), `log(ε ζ(σ+iT))` is a primitive of
`ζ'/ζ(σ+iT)` on `[u,v]` (at the endpoints `ε ζ` is `≥ 0` in real part and `≠ 0`, so still in the
slit plane), hence `|Im ∫_u^v ζ'/ζ| ≤ 2π`.  Splitting `[1/2,2]` at the finitely many zeros of
`Re ζ(σ+iT)` (the set `reZeroSetL χ T`, counted by the Jensen bound `reZeroSet_card_le`) gives
`|Im ∫_{1/2}^{2} ζ'/ζ(σ+iT) dσ| ≤ 2π (#reZeroSetL χ T + 1)` — by induction on the number of zeros inside
the interval (no sorting needed). -/

section Variation

variable {T : ℝ}

/-- `σ ↦ L(σ+iT, χ)` has derivative `L'(σ+iT, χ)` in the real variable `σ`. -/
lemma hasDerivAt_LFunction_horizontal (hχ1 : χ ≠ 1) (σ : ℝ) :
    HasDerivAt (fun σ : ℝ => χ.LFunction (σ + T * I)) (deriv χ.LFunction (σ + T * I)) σ :=
  RvM.hasDerivAt_horizontal_of ((DirichletCharacter.differentiable_LFunction hχ1) _)

lemma continuous_LFunction_horizontal (hχ1 : χ ≠ 1) :
    Continuous (fun σ : ℝ => χ.LFunction (σ + T * I)) :=
  continuous_iff_continuousAt.mpr fun σ => (hasDerivAt_LFunction_horizontal hχ1 σ).continuousAt

lemma continuous_deriv_LFunction_horizontal (hχ1 : χ ≠ 1) :
    Continuous (fun σ : ℝ => deriv χ.LFunction (σ + T * I)) := by
  have hγ : Continuous (fun σ : ℝ => (σ : ℂ) + T * I) := by fun_prop
  have hA : AnalyticOnNhd ℂ χ.LFunction univ := LFunction_analyticOnNhd hχ1
  exact hA.deriv.continuousOn.comp_continuous hγ (fun _ => mem_univ _)

/-- `σ ↦ L'/L(σ+iT, χ)` is continuous on `[1/2,2]` when `L` has no zero on that segment. -/
lemma continuousOn_logDeriv_horizontal (hχ1 : χ ≠ 1)
    (hnz : ∀ σ ∈ Set.Icc (1/2 : ℝ) 2, χ.LFunction (σ + T * I) ≠ 0) :
    ContinuousOn (fun σ : ℝ => logDeriv χ.LFunction (σ + T * I)) (Set.Icc (1/2 : ℝ) 2) :=
  RvM.continuousOn_logDeriv_horizontal_of (continuous_LFunction_horizontal hχ1)
    (continuous_deriv_LFunction_horizontal hχ1) hnz

lemma intervalIntegrable_logDeriv_horizontal (hχ1 : χ ≠ 1)
    (hnz : ∀ σ ∈ Set.Icc (1/2 : ℝ) 2, χ.LFunction (σ + T * I) ≠ 0)
    {u v : ℝ} (hu : u ∈ Set.Icc (1/2 : ℝ) 2) (hv : v ∈ Set.Icc (1/2 : ℝ) 2) :
    IntervalIntegrable (fun σ : ℝ => logDeriv χ.LFunction (σ + T * I)) volume u v :=
  ((continuousOn_logDeriv_horizontal hχ1 hnz).mono
    (Set.uIcc_subset_Icc hu hv)).intervalIntegrable

/-- **Base case.** If `Re L(σ+iT, χ) ≠ 0` on `(u,v) ⊆ [1/2,2]` then `|Im ∫_u^v L'/L(σ+iT) dσ| ≤ 2π`. -/
lemma im_integral_le_two_pi (hχ1 : χ ≠ 1)
    (hnz : ∀ σ ∈ Set.Icc (1/2 : ℝ) 2, χ.LFunction (σ + T * I) ≠ 0)
    {u v : ℝ} (hu : 1/2 ≤ u) (huv : u < v) (hv : v ≤ 2)
    (hno : ∀ σ ∈ Set.Ioo u v, (χ.LFunction (σ + T * I)).re ≠ 0) :
    |(∫ σ in u..v, logDeriv χ.LFunction (σ + T * I)).im| ≤ 2 * Real.pi :=
  RvM.im_integral_le_two_pi_of (hasDerivAt_LFunction_horizontal hχ1)
    (fun hu hv => intervalIntegrable_logDeriv_horizontal hχ1 hnz hu hv) hnz hu huv hv hno

/-- **Induction.** With `P ⊇` the zeros of `Re L(σ+iT,χ)` in `[1/2,2]`:
`|Im ∫_u^v L'/L(σ+iT) dσ| ≤ 2π (#(P ∩ (u,v)) + 1)` for `1/2 ≤ u < v ≤ 2`. -/
lemma im_integral_logDeriv_le_aux (hχ1 : χ ≠ 1)
    (hnz : ∀ σ ∈ Set.Icc (1/2 : ℝ) 2, χ.LFunction (σ + T * I) ≠ 0)
    (P : Finset ℝ) (hP : ∀ σ ∈ Set.Icc (1/2 : ℝ) 2, (χ.LFunction (σ + T * I)).re = 0 → σ ∈ P) :
    ∀ n : ℕ, ∀ u v : ℝ, 1/2 ≤ u → u < v → v ≤ 2 →
      (P.filter (fun x => u < x ∧ x < v)).card ≤ n →
      |(∫ σ in u..v, logDeriv χ.LFunction (σ + T * I)).im|
        ≤ 2 * Real.pi * ((P.filter (fun x => u < x ∧ x < v)).card + 1) :=
  Analytic.im_integral_logDeriv_le_aux_of
    (fun u v hu huv hv hno => by simpa using im_integral_le_two_pi hχ1 hnz hu huv hv hno)
    (fun hu hv => intervalIntegrable_logDeriv_horizontal hχ1 hnz hu hv) P hP

/-- **(V) Variation of the argument along `[1/2,2] + iT`:** if `L ≠ 0` there and `Re L(σ+iT)` has
finitely many zeros, then `|Im ∫_{1/2}^{2} L'/L(σ+iT) dσ| ≤ 2π (#reZeroSetL χ T + 1)`. -/
theorem im_integral_logDeriv_le (hχ1 : χ ≠ 1)
    (hnz : ∀ σ ∈ Set.Icc (1/2 : ℝ) 2, χ.LFunction (σ + T * I) ≠ 0)
    (hfin : (reZeroSetL χ T).Finite) :
    |(∫ σ in (1 / 2 : ℝ)..2, logDeriv χ.LFunction (σ + T * I)).im|
      ≤ 2 * Real.pi * ((reZeroSetL χ T).ncard + 1) :=
  RvM.im_integral_logDeriv_le_of rfl (im_integral_logDeriv_le_aux hχ1 hnz) hfin

end Variation

/-! ## Assembly of Backlund's bound from (J) = `reZeroSet_card_le`  and (V) -/

/-- `L(·, χ)` has no zero on `[1/2,2] + iT` when `T` is not the ordinate of a nontrivial zero. -/
lemma LFunction_ne_zero_on_segment (hχ1 : χ ≠ 1) {T : ℝ} (hord : ∀ ρ, IsNontrivialZeroL χ ρ → ρ.im ≠ T) :
    ∀ σ ∈ Set.Icc (1/2 : ℝ) 2, χ.LFunction (σ + T * I) ≠ 0 := by
  intro σ hσ hz
  rcases lt_or_ge σ 1 with h | h
  · refine hord (σ + T * I) ⟨hz, ?_, ?_⟩ (by simp)
    · simp; linarith [hσ.1]
    · simpa using h
  · exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ1) (by simpa using h) hz

/-! ## The vertical side σ = 2 -/

/-- `Re L(2+it, χ) > 0` (indeed `≥ 2 − π²/6`), from `‖L(s, χ) − 1‖ ≤ π²/6 − 1 < 1` on `Re s ≥ 2`. -/
lemma re_LFunction_two_pos (t : ℝ) : 0 < (χ.LFunction (2 + t * I)).re := by
  have h := norm_LFunction_sub_one_le (χ := χ) (s := 2 + t * I) (by simp)
  have h2 : |(χ.LFunction (2 + t * I) - 1).re| ≤ ‖χ.LFunction (2 + t * I) - 1‖ :=
    Complex.abs_re_le_norm _
  rw [Complex.sub_re, Complex.one_re] at h2
  have h3 := (abs_le.mp (h2.trans h)).1
  linarith [Zeta23.RvM.pi_sq_div_six_sub_one_lt_one]

/-- `t ↦ log L(2+it, χ)` is a primitive of `t ↦ L'/L(2+it, χ)·i`. -/
lemma hasDerivAt_log_LFunction_two (hχ1 : χ ≠ 1) (t : ℝ) :
    HasDerivAt (fun t : ℝ => Complex.log (χ.LFunction (2 + t * I)))
      (logDeriv χ.LFunction (2 + t * I) * I) t :=
  RvM.hasDerivAt_log_two_of ((DirichletCharacter.differentiable_LFunction hχ1) _)
    (re_LFunction_two_pos t)

/-- Continuity of `t ↦ L'/L(2+it, χ)·i`. -/
lemma continuous_logDeriv_LFunction_two (hχ1 : χ ≠ 1) :
    Continuous (fun t : ℝ => logDeriv χ.LFunction (2 + t * I) * I) :=
  RvM.continuous_logDeriv_two_of (LFunction_analyticOnNhd hχ1) (fun _ => mem_univ _)
    (re_LFunction_two_pos (χ := χ))

/-- **Vertical side σ = 2**. `|Im (∫_{T₁}^{T₂} L'/L(2+it, χ)·i dt)| ≤ π` for all `T₁, T₂`:
`log L(2+it, χ)` is a primitive, and `|arg L(2+it, χ)| ≤ π/2` since `Re L(2+it, χ) > 0`.
(Only an absolute constant is needed downstream; the sharper bound `2 log 3` also holds
— |arg| ≤ arcsin(π²/6−1) — but is not worth the trigonometry.) -/
theorem vertical_twoChi (hχ1 : χ ≠ 1) : ∀ T₁ T₂ : ℝ,
    |(∫ t in T₁..T₂, logDeriv χ.LFunction (2 + t * I) * I).im| ≤ Real.pi :=
  RvM.vertical_two_of (re_LFunction_two_pos (χ := χ)) (hasDerivAt_log_LFunction_two hχ1)
    (continuous_logDeriv_LFunction_two hχ1)

end ThmE
end Zeta23

end
