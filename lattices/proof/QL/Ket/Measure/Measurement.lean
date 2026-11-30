/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.Analysis.InnerProductSpace.Positive
public import QL.Prob.Pmf.Basic
import QL.Prob.Pmf.Tv

/-! # Arbitrary measurements (P01 Fact A.10(c))

A measurement on a complex inner product space is a family of positive operators with the sum `1`. -/

public section

namespace QL.Ket

open scoped InnerProductSpace ComplexOrder InnerProduct

variable {H H' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [NormedAddCommGroup H'] [InnerProductSpace ℂ H']
  {I : Type*} {Φ Ψ : H}

private theorem re_inner_comb {E : H →ₗ[ℂ] H} (hE : E.IsSymmetric) (a b : ℝ) (Φ Ψ : H) :
    (⟪E ((a : ℂ) • Φ + (b : ℂ) • Ψ), (a : ℂ) • Φ + (b : ℂ) • Ψ⟫_ℂ).re =
      a ^ 2 * (⟪E Φ, Φ⟫_ℂ).re + b ^ 2 * (⟪E Ψ, Ψ⟫_ℂ).re + 2 * a * b * (⟪E Φ, Ψ⟫_ℂ).re := by
  have : (⟪E Ψ, Φ⟫_ℂ).re = (⟪E Φ, Ψ⟫_ℂ).re := by rw [hE Ψ Φ]; exact inner_re_symm (𝕜 := ℂ) ..
  simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
    Complex.add_re, Complex.re_ofReal_mul, this]
  ring

/-- The probabilities of an event, given by an operator `0 ≤ E ≤ 1`, in two unit vectors. -/
theorem abs_re_inner_sub_le {E : H →ₗ[ℂ] H} (h0 : 0 ≤ E) (h1 : E ≤ 1) (hΦ : ‖Φ‖ = 1) (hΨ : ‖Ψ‖ = 1) :
    |(⟪E Φ, Φ⟫_ℂ).re - (⟪E Ψ, Ψ⟫_ℂ).re| ≤ √(1 - ‖⟪Φ, Ψ⟫_ℂ‖ ^ 2) := by
  rw [LinearMap.nonneg_iff_isPositive] at h0
  have le (x : H) : (⟪E x, x⟫_ℂ).re ≤ (⟪(1 : H →ₗ[ℂ] H) x, x⟫_ℂ).re := by
    simpa [inner_sub_left] using h1.re_inner_nonneg_left x
  have by_discriminant {Ψ : H} (hΨ : ‖Ψ‖ = 1) :
      ((⟪E Φ, Φ⟫_ℂ).re - (⟪E Ψ, Ψ⟫_ℂ).re) ^ 2 ≤ 1 - (⟪Φ, Ψ⟫_ℂ).re ^ 2 := by
    have quadratic_nonneg (t : ℝ) : 0 ≤ (2 + 2 * (⟪Φ, Ψ⟫_ℂ).re) * (t * t) +
        -4 * ((⟪E Φ, Φ⟫_ℂ).re - (⟪E Ψ, Ψ⟫_ℂ).re) * t + (2 - 2 * (⟪Φ, Ψ⟫_ℂ).re) := by
      have upper := le (((t + 1 : ℝ) : ℂ) • Φ + ((t - 1 : ℝ) : ℂ) • Ψ)
      have lower : 0 ≤ Complex.re _ := h0.re_inner_nonneg_left (((t - 1 : ℝ) : ℂ) • Φ + ((t + 1 : ℝ) : ℂ) • Ψ)
      rw [re_inner_comb h0.isSymmetric, re_inner_comb LinearMap.isPositive_one.isSymmetric] at upper
      rw [re_inner_comb h0.isSymmetric] at lower
      simp only [Module.End.one_apply, inner_self_eq_norm_sq_to_K, hΦ, hΨ] at upper
      norm_num at upper
      linarith
    have discriminant := discrim_le_zero quadratic_nonneg
    rw [discrim] at discriminant
    linarith
  obtain ⟨u, hu, real_inner⟩ := Complex.exists_norm_eq_mul_self ⟪Φ, Ψ⟫_ℂ
  have rotated := by_discriminant (Ψ := u • Ψ) (by rw [norm_smul, hu, hΨ, one_mul])
  rw [map_smul, inner_smul_left, inner_smul_right, inner_smul_right, ← mul_assoc, Complex.conj_mul', hu,
    ← real_inner] at rotated
  exact Real.abs_le_sqrt (by simpa using rotated)

/-- The second inequality in the proof of Fact A.10(c). -/
theorem sqrt_one_sub_le (Φ Ψ : H) : √(1 - ‖⟪Φ, Ψ⟫_ℂ‖ ^ 2) ≤ √(2 - 2 * (⟪Φ, Ψ⟫_ℂ).re) :=
  Real.sqrt_le_sqrt (by
    have := abs_le.1 (Complex.abs_re_le_norm ⟪Φ, Ψ⟫_ℂ)
    nlinarith [sq_nonneg (1 - ‖⟪Φ, Ψ⟫_ℂ‖)])

/-- The identity in the proof of Fact A.10(c). -/
theorem sqrt_two_sub_eq (hΦ : ‖Φ‖ = 1) (hΨ : ‖Ψ‖ = 1) : √(2 - 2 * (⟪Φ, Ψ⟫_ℂ).re) = ‖Φ - Ψ‖ := by
  rw [← Real.sqrt_sq (norm_nonneg (Φ - Ψ)), norm_sub_sq (𝕜 := ℂ), hΦ, hΨ]
  exact congrArg _ (by simp; ring)

/-- PAPER. P01 Fact A.10 (c), widened to one event of a measurement with any space of outcomes, which has an operator
`0 ≤ E ≤ 1`. The printed form is `close_outcomes`. -/
theorem abs_re_inner_sub_le_norm {E : H →ₗ[ℂ] H} (h0 : 0 ≤ E) (h1 : E ≤ 1) (hΦ : ‖Φ‖ = 1) (hΨ : ‖Ψ‖ = 1) :
    |(⟪E Φ, Φ⟫_ℂ).re - (⟪E Ψ, Ψ⟫_ℂ).re| ≤ ‖Φ - Ψ‖ :=
  (abs_re_inner_sub_le h0 h1 hΦ hΨ).trans ((sqrt_one_sub_le Φ Ψ).trans_eq (sqrt_two_sub_eq hΦ hΨ))

variable (H I) in
/-- A measurement with outcomes in `I`: positive operators whose sum, in the weak sense, is the identity. -/
structure Measurement where
  /-- the operator that belongs to an outcome -/
  effect : I → H →ₗ[ℂ] H
  pos : ∀ i, (effect i).IsPositive
  sum : ∀ x, HasSum (fun i => (⟪effect i x, x⟫_ℂ).re) (‖x‖ ^ 2)

namespace Measurement

variable (M : Measurement H I)

/-- The distribution of the outcome of the measurement on the unit vector `Ψ`. -/
@[expose] noncomputable def law (Ψ : H) (h : ‖Ψ‖ = 1) : PMF I :=
  .ofHasSum (fun i => (M.pos i).re_inner_nonneg_left Ψ) (by simpa [h] using M.sum Ψ)

theorem law_real (h : ‖Ψ‖ = 1) (i : I) : (M.law Ψ h).real i = (⟪M.effect i Ψ, Ψ⟫_ℂ).re := PMF.real_ofHasSum ..

/-- The first inequality in the proof of Fact A.10(c). -/
theorem tv_le_sqrt (hΦ : ‖Φ‖ = 1) (hΨ : ‖Ψ‖ = 1) :
    (M.law Φ hΦ).totalVariation (M.law Ψ hΨ) ≤ √(1 - ‖⟪Φ, Ψ⟫_ℂ‖ ^ 2) := by
  refine PMF.tv_le_of_finset fun F => ?_
  have pos := LinearMap.isPositive_sum F fun i _ => M.pos i
  have sum (x : H) : (⟪(∑ i ∈ F, M.effect i) x, x⟫_ℂ).re = ∑ i ∈ F, (⟪M.effect i x, x⟫_ℂ).re := by
    simp [sum_inner]
  have le_one : ∑ i ∈ F, M.effect i ≤ 1 := by
    refine ⟨LinearMap.isPositive_one.isSymmetric.sub pos.isSymmetric, fun x => ?_⟩
    have part_le := sum_le_hasSum F (fun i _ => (M.pos i).re_inner_nonneg_left x) (M.sum x)
    rw [LinearMap.sub_apply, inner_sub_left, map_sub, Module.End.one_apply, inner_self_eq_norm_sq]
    exact sub_nonneg.2 ((sum x).trans_le part_le)
  have event := abs_re_inner_sub_le (LinearMap.nonneg_iff_isPositive.2 pos) le_one hΦ hΨ
  simp only [sum, ← M.law_real hΦ, ← M.law_real hΨ, ← PMF.pr_finset] at event
  linarith [(abs_le.1 event).2]

/-- Fact A.10(c): if two unit vectors are within `ε` of each other, the outcome distributions of any measurement on them
are within `ε` in statistical distance. -/
theorem tv_le_norm (hΦ : ‖Φ‖ = 1) (hΨ : ‖Ψ‖ = 1) {ε : ℝ} (h : ‖Φ - Ψ‖ ≤ ε) :
    (M.law Φ hΦ).totalVariation (M.law Ψ hΨ) ≤ ε :=
  (M.tv_le_sqrt hΦ hΨ).trans ((sqrt_one_sub_le Φ Ψ).trans ((sqrt_two_sub_eq hΦ hΨ).trans_le h))

/-- Positive operators whose sum converges to the identity at every vector. -/
@[expose] def ofStrong (E : I → H →ₗ[ℂ] H) (pos : ∀ i, (E i).IsPositive) (sum : ∀ x, HasSum (fun i => E i x) x) :
    Measurement H I :=
  ⟨E, pos, fun x => by
    have := Complex.hasSum_re ((innerSL ℂ x).hasSum (sum x))
    simp only [innerSL_apply_apply, ← (pos _).isSymmetric x x] at this
    exact (inner_self_eq_norm_sq (𝕜 := ℂ) x) ▸ this⟩

/-- Measurement operators `K i` with `∑ (K i)† (K i) = 1`. -/
@[expose] noncomputable def ofKraus [CompleteSpace H] [CompleteSpace H'] (K : I → H →L[ℂ] H')
    (sum : ∀ x, HasSum (fun i => ‖K i x‖ ^ 2) (‖x‖ ^ 2)) : Measurement H I :=
  ⟨fun i => ((K i)† ∘L K i : H →L[ℂ] H), fun i => (ContinuousLinearMap.isPositive_adjoint_comp_self (K i)).toLinearMap,
    fun x => by simpa [ContinuousLinearMap.adjoint_inner_left, ← Complex.ofReal_pow] using sum x⟩

theorem law_ofKraus [CompleteSpace H] [CompleteSpace H'] (K : I → H →L[ℂ] H') (sum) (h : ‖Ψ‖ = 1) (i : I) :
    ((ofKraus K sum).law Ψ h).real i = ‖K i Ψ‖ ^ 2 := by
  simp [law_real, ofKraus, ContinuousLinearMap.adjoint_inner_left, ← Complex.ofReal_pow]

end Measurement

end QL.Ket
