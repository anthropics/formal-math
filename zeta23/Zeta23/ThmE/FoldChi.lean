/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/-
Zeta23/ThmE/FoldChi.lean — the symmetry fold for Λ_sym(s,χ) (χ-analogue of
Zeta23/RvM/Fold.lean), used in the assembly of the zero count for L(s,χ).

Global symmetries (primitive χ mod q > 1; everything is entire, so no side conditions):
  Λ(w,χ⁻¹) = conj Λ(w̄,χ)   (identity theorem from Λ = γ·L on Re > 0 + SeamL.LFunction_conj),
  Λ_sym(1−w,χ) = W(χ)·Λ_sym(w,χ⁻¹)  (CountByIntegralChi.completedLSym_one_sub), hence
  (Λ_sym'/Λ_sym)(1−s̄,χ) = −conj (Λ_sym'/Λ_sym)(s,χ)  for every s.
Folding the rectangle ∂([−1,2]×[T₁,T₂]) onto its right half exactly as for ζ:
  ∮ Λ_sym'/Λ_sym = 2i·Im(halfContour (Λ_sym'/Λ_sym) T₁ T₂),  so with CountByIntegralChi
  N_χ(T₁,T₂) = (1/π)·Im(halfContour (logDeriv (completedLSym χ)) T₁ T₂)
for good heights T₁ ≤ T₂ of any sign (Zeta23.RvM.halfContour reused verbatim).
-/
import Zeta23.ThmE.CountByIntegralChi
import Zeta23.RvM.Fold

open Complex MeasureTheory Set intervalIntegral DirichletCharacter
open scoped ComplexConjugate

noncomputable section

namespace Zeta23
namespace ThmE

variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}


/-! ## χ⁻¹ is primitive when χ is -/

omit [NeZero q] in
lemma factorsThrough_inv {d : ℕ} (h : FactorsThrough χ d) : FactorsThrough χ⁻¹ d := by
  obtain ⟨hd, χ₀, hχ⟩ := h
  exact ⟨hd, χ₀⁻¹, by rw [map_inv, ← hχ]⟩

omit [NeZero q] in
lemma conductor_inv : conductor χ⁻¹ = conductor χ := by
  unfold conductor
  congr 1
  ext d
  simp only [mem_conductorSet_iff]
  constructor
  · intro h; simpa using factorsThrough_inv h
  · exact factorsThrough_inv

omit [NeZero q] in
lemma isPrimitive_inv (hprim : χ.IsPrimitive) : χ⁻¹.IsPrimitive := by
  unfold IsPrimitive at *
  rw [conductor_inv]; exact hprim

/-! ## Conjugation: Λ(w,χ⁻¹) = conj Λ(w̄,χ), and the same for Λ_sym -/

omit [NeZero q] in
lemma gammaFactor_conj (s : ℂ) : gammaFactor χ (conj s) = conj (gammaFactor χ s) := by
  rcases χ.even_or_odd with he | ho
  · rw [he.gammaFactor_def, he.gammaFactor_def, Zeta23.RvM.Gammaℝ_conj]
  · rw [ho.gammaFactor_def, ho.gammaFactor_def, ← Zeta23.RvM.Gammaℝ_conj, map_add, map_one]

omit [NeZero q] in
/-- χ⁻¹ has the same parity, hence the same Γ-factor. -/
lemma gammaFactor_inv : gammaFactor χ⁻¹ = gammaFactor χ := by
  have hunit : IsUnit (-1 : ZMod q) := isUnit_one.neg
  have hsq : χ (-1) * χ (-1) = 1 := by rw [← map_mul]; simp
  have hinv : χ⁻¹ (-1) = χ (-1) := by
    have h1 : χ⁻¹ (-1) * χ (-1) = 1 := by
      rw [← MulChar.mul_apply, inv_mul_cancel, MulChar.one_apply hunit]
    calc χ⁻¹ (-1) = χ⁻¹ (-1) * (χ (-1) * χ (-1)) := by rw [hsq, mul_one]
      _ = (χ⁻¹ (-1) * χ (-1)) * χ (-1) := by ring
      _ = χ (-1) := by rw [h1, one_mul]
  funext s
  rcases χ.even_or_odd with he | ho
  · have he' : χ⁻¹.Even := by show χ⁻¹ (-1) = 1; rw [hinv]; exact he
    rw [he.gammaFactor_def, he'.gammaFactor_def]
  · have ho' : χ⁻¹.Odd := by show χ⁻¹ (-1) = -1; rw [hinv]; exact ho
    rw [ho.gammaFactor_def, ho'.gammaFactor_def]

/-- **Λ(w,χ⁻¹) = conj Λ(w̄,χ)** for all w (χ mod q > 1 nontrivial). -/
lemma completedLFunction_inv_eq_conj (hq : 1 < q) (hχ1 : χ ≠ 1) (w : ℂ) :
    completedLFunction χ⁻¹ w = conj (completedLFunction χ (conj w)) := by
  have hA : AnalyticOnNhd ℂ (completedLFunction χ⁻¹) univ := fun z _ =>
    (differentiable_completedLFunction (inv_ne_one hχ1)).analyticAt z
  have hB : AnalyticOnNhd ℂ (fun z => conj (completedLFunction χ (conj z))) univ := by
    refine DifferentiableOn.analyticOnNhd (fun z _ => ?_) isOpen_univ
    have hd : DifferentiableAt ℂ (completedLFunction χ) (conj z) :=
      (differentiable_completedLFunction hχ1) _
    have h3 := hd.conj_conj
    rw [Complex.conj_conj] at h3
    exact h3.differentiableWithinAt
  have hagree : completedLFunction χ⁻¹ =ᶠ[nhds (2 : ℂ)]
      (fun z => conj (completedLFunction χ (conj z))) := by
    have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hopen.mem_nhds (show (0 : ℝ) < (2 : ℂ).re by norm_num)] with z hz
    have hzc : 0 < (conj z).re := by simpa using hz
    rw [(completed_eq_gamma_mul_L (χ := χ⁻¹) hq hz).eq_of_nhds,
      (completed_eq_gamma_mul_L (χ := χ) hq hzc).eq_of_nhds]
    simp only [Pi.mul_apply, map_mul, gammaFactor_conj, Complex.conj_conj, gammaFactor_inv,
      LFunction_conj hχ1]
  have heq := hA.eqOn_of_preconnected_of_eventuallyEq hB isPreconnected_univ (mem_univ _) hagree
  exact heq (mem_univ w)

lemma completedLSym_inv_eq_conj (hq : 1 < q) (hχ1 : χ ≠ 1) (w : ℂ) :
    completedLSym χ⁻¹ w = conj (completedLSym χ (conj w)) := by
  unfold completedLSym
  rw [map_mul, completedLFunction_inv_eq_conj hq hχ1 w]
  congr 1
  have h := Zeta23.RvM.cpow_ofReal_conj (x := (q : ℝ)) (by exact_mod_cast NeZero.pos q) (conj w / 2)
  simp only [Complex.ofReal_natCast, map_div₀, Complex.conj_conj, map_ofNat] at h
  exact h

/-- logDeriv Λ_sym(s̄,χ⁻¹)… in the form we need: logDeriv (Λ_sym χ⁻¹) (conj s) = conj (logDeriv (Λ_sym χ) s). -/
lemma logDeriv_completedLSym_inv_conj (hq : 1 < q) (hχ1 : χ ≠ 1) (s : ℂ) :
    logDeriv (completedLSym χ⁻¹) (conj s) = conj (logDeriv (completedLSym χ) s) := by
  have hfun : completedLSym χ⁻¹ = fun z => conj (completedLSym χ (conj z)) :=
    funext (completedLSym_inv_eq_conj hq hχ1)
  rw [hfun, logDeriv_apply, logDeriv_apply, deriv_conj_conj', Complex.conj_conj, ← map_div₀]

/-- **The fold symmetry for Λ_sym**, valid at every point:
(Λ_sym'/Λ_sym)(1 − s̄, χ) = −conj((Λ_sym'/Λ_sym)(s, χ)). -/
theorem logDeriv_completedLSym_one_sub_conj (hq : 1 < q) (hprim : χ.IsPrimitive) (s : ℂ) :
    logDeriv (completedLSym χ) (1 - conj s) = -conj (logDeriv (completedLSym χ) s) := by
  have hχ1 := ne_one_of_primitive hq hprim
  -- from the functional equation, as an identity of functions of w
  have hcomp : (completedLSym χ) ∘ (fun u : ℂ => 1 - u) = fun w => rootNumber χ * completedLSym χ⁻¹ w := by
    funext w; exact completedLSym_one_sub hprim w
  have hd : DifferentiableAt ℂ (completedLSym χ) (1 - conj s) := differentiable_completedLSym hχ1 _
  have hg : DifferentiableAt ℂ (fun u : ℂ => 1 - u) (conj s) :=
    (differentiableAt_const _).sub differentiableAt_id
  have key := logDeriv_comp (x := conj s) hd hg
  rw [hcomp, logDeriv_const_mul _ _ (rootNumber_ne_zero hq hprim),
    logDeriv_completedLSym_inv_conj hq hχ1] at key
  have hderiv : deriv (fun u : ℂ => 1 - u) (conj s) = -1 := by
    rw [deriv_const_sub, deriv_id'']
  rw [hderiv] at key
  -- key : conj (logDeriv Λ_sym s) = logDeriv Λ_sym (1 - conj s) * (-1)
  linear_combination key

/-! ## Continuity of Λ_sym'/Λ_sym at good heights -/

lemma continuousAt_logDeriv_completedLSym (hq : 1 < q) (hprim : χ.IsPrimitive) {s : ℂ}
    (hgood : ∀ ρ, IsNontrivialZeroL χ ρ → ρ.im ≠ s.im) :
    ContinuousAt (logDeriv (completedLSym χ)) s := by
  have hχ1 := ne_one_of_primitive hq hprim
  have hΛ : AnalyticAt ℂ (completedLSym χ) s := (differentiable_completedLSym hχ1).analyticAt s
  have hne : completedLSym χ s ≠ 0 := fun h =>
    hgood s ((completedLSym_eq_zero_iff hq hprim).mp h) rfl
  exact hΛ.deriv.continuousAt.div hΛ.continuousAt hne

/-! ## The fold -/

private lemma continuous_logDeriv_completedLSym_horizontal (hq : 1 < q) (hprim : χ.IsPrimitive)
    {T : ℝ} (hgood : ∀ ρ, IsNontrivialZeroL χ ρ → ρ.im ≠ T) :
    Continuous fun σ : ℝ => logDeriv (completedLSym χ) (σ + T * I) :=
  continuous_iff_continuousAt.mpr fun σ =>
    ContinuousAt.comp (f := fun σ : ℝ => (σ : ℂ) + T * I)
      (continuousAt_logDeriv_completedLSym hq hprim (s := σ + T * I) (by simpa using hgood))
      (by fun_prop)

/-- Horizontal fold at a good height T:  ∫_{−1}^{2} F(σ+iT)dσ = 2i·Im ∫_{1/2}^{2} F(σ+iT)dσ. -/
lemma horizontal_foldChi (hq : 1 < q) (hprim : χ.IsPrimitive) {T : ℝ}
    (hgood : ∀ ρ, IsNontrivialZeroL χ ρ → ρ.im ≠ T) :
    ∫ σ in (-1 : ℝ)..2, logDeriv (completedLSym χ) (σ + T * I)
      = 2 * I * ((∫ σ in (1 / 2 : ℝ)..2, logDeriv (completedLSym χ) (σ + T * I)).im : ℂ) :=
  Zeta23.RvM.horizontal_fold_of T (continuous_logDeriv_completedLSym_horizontal hq hprim hgood)
    fun _ _ => logDeriv_completedLSym_one_sub_conj hq hprim _

/-- Vertical fold: ∫_{T₁}^{T₂} F(−1+it)dt = −conj ∫_{T₁}^{T₂} F(2+it)dt. -/
lemma vertical_foldChi (hq : 1 < q) (hprim : χ.IsPrimitive) (T₁ T₂ : ℝ) :
    ∫ t in T₁..T₂, logDeriv (completedLSym χ) (-1 + t * I)
      = -conj (∫ t in T₁..T₂, logDeriv (completedLSym χ) (2 + t * I)) :=
  Zeta23.RvM.vertical_fold_of fun _ _ => logDeriv_completedLSym_one_sub_conj hq hprim _

/-- **The fold** for Λ_sym(s,χ): for good heights T₁ ≤ T₂ (any sign),
∮_{∂([−1,2]×[T₁,T₂])} Λ_sym'/Λ_sym = 2i·Im(halfContour (Λ_sym'/Λ_sym) T₁ T₂). -/
theorem rectangleIntegral_logDeriv_completedLSym_eq_halfContour (hq : 1 < q)
    (hprim : χ.IsPrimitive) {T₁ T₂ : ℝ}
    (hg1 : ∀ ρ, IsNontrivialZeroL χ ρ → ρ.im ≠ T₁) (hg2 : ∀ ρ, IsNontrivialZeroL χ ρ → ρ.im ≠ T₂) :
    RectangleIntegral (logDeriv (completedLSym χ)) (-1 + T₁ * I) (2 + T₂ * I)
      = 2 * I * ((Zeta23.RvM.halfContour (logDeriv (completedLSym χ)) T₁ T₂).im : ℂ) :=
  Zeta23.RvM.rectangleIntegral_eq_halfContour_of_fold
    (continuous_logDeriv_completedLSym_horizontal hq hprim hg1)
    (continuous_logDeriv_completedLSym_horizontal hq hprim hg2)
    (fun _ _ => logDeriv_completedLSym_one_sub_conj hq hprim _)
    (fun _ _ => logDeriv_completedLSym_one_sub_conj hq hprim _)
    (fun _ _ => logDeriv_completedLSym_one_sub_conj hq hprim _)

/-- **N_χ(T₁,T₂) = (1/π)·Im ∫_L Λ_sym'/Λ_sym** for good heights T₁ ≤ T₂ of any sign. -/
theorem NcountL_eq_im_halfContour (hq : 1 < q) (hprim : χ.IsPrimitive) {T₁ T₂ : ℝ}
    (h12 : T₁ ≤ T₂)
    (hg1 : ∀ ρ, IsNontrivialZeroL χ ρ → ρ.im ≠ T₁) (hg2 : ∀ ρ, IsNontrivialZeroL χ ρ → ρ.im ≠ T₂) :
    (NcountL χ T₁ T₂ : ℝ)
      = (1 / Real.pi) * (Zeta23.RvM.halfContour (logDeriv (completedLSym χ)) T₁ T₂).im :=
  Zeta23.RvM.natCast_eq_im_halfContour
    (rectangleIntegral'_logDeriv_completedLSym_eq_NcountL hq hprim h12 hg1 hg2)
    (rectangleIntegral_logDeriv_completedLSym_eq_halfContour hq hprim hg1 hg2)

end ThmE
end Zeta23
