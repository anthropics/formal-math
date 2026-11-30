/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.Analysis.Fourier.Poisson
import QL.Analysis.Matrix.OpNorm
public import QLStatement.Base.Tasks.Gram
public import QL.Analysis.Fourier.Gaussian
import QL.LinAlg.Euclid.Norm

/-! # Poisson summation for Gaussians on `ℤ^ι`, with a shift (for P01 Lemma A.2 (a))

It is the formula for Schwartz functions, for the lattice `B ℤ^ι` with `G = Bᵀ B`. -/

namespace QL

open scoped Real Matrix RealInnerProductSpace FourierTransform SchwartzMap

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
open SchwartzMap in
/-- The Gaussian `y ↦ exp(-π ‖y‖²)` is a Schwartz function and its own transform. -/
private theorem exists_schwartz : ∃ s : 𝓢(EuclideanSpace ℝ ι, ℂ),
    (∀ y, s y = Complex.exp (-π * (‖y‖ ^ 2 : ℝ))) ∧ ∀ ξ, 𝓕 s ξ = Complex.exp (-π * (‖ξ‖ ^ 2 : ℝ)) := by
  let s := postcompCLM (𝕜 := ℝ) Complex.ofRealCLM (gaussSchwartz (EuclideanSpace ℝ ι) Real.pi_pos)
  have value (y) : s y = Complex.exp (-π * (‖y‖ ^ 2 : ℝ)) := by simp [s]
  refine ⟨s, value, fun ξ => ?_⟩
  have transform := fourier_gaussian_innerProductSpace (b := π) (by simpa using Real.pi_pos) ξ
  rw [fourier_coe, funext value]
  simpa [Real.pi_ne_zero, sq (π : ℂ), mul_assoc, neg_div] using transform

open Matrix in
/-- For `G = Bᵀ B`, the map `A` of `B` and the inverse `A'` of its adjoint turn the norm into `G` and `G⁻¹`. -/
private theorem exists_equiv {G : Matrix ι ι ℝ} (hG : G.PosDef) :
    ∃ (A : EuclideanSpace ℝ ι ≃L[ℝ] EuclideanSpace ℝ ι) (A' : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι),
      (∀ ξ y, ⟪A' ξ, A y⟫ = ⟪ξ, y⟫) ∧ (∀ y, ‖A y‖ ^ 2 = quad G y) ∧ (∀ ξ, ‖A' ξ‖ ^ 2 = quad G⁻¹ ξ) ∧
        |LinearMap.det A.toLinearEquiv.toLinearMap| = √G.det := by
  obtain ⟨B, rfl⟩ := hG.posSemidef.exists_conjTranspose_mul
  rw [conjTranspose_eq_transpose_of_trivial] at hG ⊢
  have det : (Bᵀ * B).det = B.det ^ 2 := by simp [sq]
  have unit : IsUnit B.det := (pow_ne_zero_iff two_ne_zero).1 (det ▸ hG.det_pos.ne') |>.isUnit
  refine ⟨(LinearEquiv.ofBijective (lin B) ⟨lin_injective unit, lin_surjective unit⟩).toContinuousLinearEquiv,
    lin B⁻¹ᵀ, fun ξ y => ?_, norm_lin_sq B, fun ξ => ?_, ?_⟩
  · exact (inner_lin ..).trans (congrArg _ (lin_inv_lin y unit))
  · rw [norm_lin_sq, Matrix.mul_inv_rev, transpose_transpose, transpose_nonsing_inv]
  · rw [det, Real.sqrt_sq_eq_abs, ← LinearMap.det_toLpLin 2 B]
    rfl

public theorem summable_exp_quad {G : Matrix ι ι ℝ} (hG : G.PosDef) (c : ι → ℝ) :
    Summable fun z : ι → ℤ => Real.exp (-π * quad G fun i => (z i : ℝ) + c i) := by
  obtain ⟨A, -, -, norm, -⟩ := exists_equiv hG
  obtain ⟨s, value, -⟩ := exists_schwartz (ι := ι)
  simpa [value, Complex.norm_exp, ← map_add, norm, add_comm c, Pi.add_def, -Complex.ofReal_pow] using
    (summable_schwartz_map s A (A (.toLp 2 c))).norm

/-- Poisson summation for positive definite `G`, with a shift `c`. -/
public theorem poisson {G : Matrix ι ι ℝ} (hG : G.PosDef) (c : ι → ℝ) :
    ∑' z : ι → ℤ, Complex.exp (-π * quad G fun i => (z i : ℝ) + c i) = ((√G.det)⁻¹ : ℝ) * ∑' w : ι → ℤ,
      Complex.exp (-π * quad G⁻¹ (fun i => (w i : ℝ)) + 2 * π * Complex.I * ((fun i => (w i : ℝ)) ⬝ᵥ c : ℝ)) := by
  obtain ⟨A, A', adj, normA, normA', det⟩ := exists_equiv hG
  obtain ⟨s, value, transform⟩ := exists_schwartz (ι := ι)
  have formula := poisson_schwartz_map s A adj (A (.toLp 2 c))
  simp only [← map_add, value, transform, adj, normA, normA', det] at formula
  convert formula using 3 with z
  · rw [add_comm (WithLp.toLp 2 c)]
    rfl
  · funext w
    rw [Real.fourierChar_apply, ← Complex.exp_add, EuclideanSpace.inner_eq_dot]
    congr 2
    simp [mul_right_comm, dotProduct]

end QL
