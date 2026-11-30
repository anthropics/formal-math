/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.LinAlg.Positive.Frame
import QL.LinAlg.Matrix.Inverse

/-! # Simultaneous diagonalization of a definite and a Hermitian matrix -/

public section

namespace QL

open Matrix
open scoped ComplexOrder MatrixOrder

variable {ι κ 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [RCLike 𝕜] {A B : Matrix ι ι 𝕜}
  {P : Matrix ι κ 𝕜} {a : κ → ℝ}

/-- The columns of `P` are a basis that is orthonormal for `A` and in which `B` is diagonal: the numbers `a` are the
eigenvalues of `B` relative to `A`. -/
structure SimDiag (A B : Matrix ι ι 𝕜) (P : Matrix ι κ 𝕜) (a : κ → ℝ) : Prop extends IsFrame A P where
  diagonal : Pᴴ * B * P = diagonal (RCLike.ofReal ∘ a)

theorem exists_simDiag (hA : A.PosDef) (hB : B.IsHermitian) : ∃ (P : Matrix ι ι 𝕜) (a : ι → ℝ), SimDiag A B P a := by
  obtain ⟨P, frame⟩ := exists_isFrame hA
  have hS := isHermitian_conjTranspose_mul_mul P hB
  exact ⟨P * hS.eigenvectorUnitary.1, hS.eigenvalues, frame.mul (isFrame_one_iff.2 hS.eigenvectorUnitary.2),
    by simpa [mul_assoc, star_eq_conjTranspose] using hS.conjStarAlgAut_star_eigenvectorUnitary⟩

namespace SimDiag

variable (d : SimDiag A B P a)
include d

theorem eq_conj : B = (Pᴴ * A)ᴴ * .diagonal (RCLike.ofReal ∘ a) * (Pᴴ * A) := by rw [← d.diagonal, d.conj_conj]

private theorem conj_eq (c t : ℝ) : Pᴴ * (c • A - t • B) * P = .diagonal fun i => ((c - t * a i : ℝ) : 𝕜) := by
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
    d.orthonormal, d.diagonal]
  ext i j
  by_cases h : i = j <;> simp [h, one_apply, RCLike.real_smul_eq_coe_mul]

theorem posSemidef_iff (c t : ℝ) : (c • A - t • B).PosSemidef ↔ ∀ i, 0 ≤ c - t * a i := by
  simp only [← RCLike.ofReal_nonneg (K := 𝕜), ← posSemidef_diagonal_iff, ← d.conj_eq]
  exact ⟨(·.conjTranspose_mul_mul_same P), fun h => (d.conj_conj _).subst (h.conjTranspose_mul_mul_same _)⟩

theorem posDef_iff (c t : ℝ) : (c • A - t • B).PosDef ↔ ∀ i, 0 < c - t * a i := by
  simp only [← RCLike.ofReal_pos (K := 𝕜), ← posDef_diagonal_iff, ← d.conj_eq]
  exact ⟨(·.conjTranspose_mul_mul_same (mulVec_injective_of_mul_eq_one d.orthonormal)),
    fun h => (d.conj_conj _).subst (h.conjTranspose_mul_mul_same (mulVec_injective_of_mul_eq_one d.complete))⟩

@[sign] theorem nonneg (hB : B.PosSemidef) (i : κ) : 0 ≤ a i := by
  simpa using (d.posSemidef_iff 0 (-1)).1 (by simpa using hB) i

theorem le_smul_iff (α : ℝ) : B ≤ α • A ↔ ∀ i, a i ≤ α := by simpa [le_iff] using d.posSemidef_iff α 1

theorem posDef_sub_iff (t : ℝ) : (A - t • B).PosDef ↔ ∀ i, t * a i < 1 := by simpa using d.posDef_iff 1 t

theorem det_smul_sub (c t : ℝ) : (c • A - t • B).det = (∏ i, (c - t * a i)) • A.det := by
  have value := det_conj_of_mul_eq_one (N := A⁻¹ * (c • A - t • B)) d.orthonormal d.complete
  rw [Matrix.mul_assoc Pᴴ A, mul_nonsing_inv_cancel_left _ _ d.isUnit_det, d.conj_eq,
    det_diagonal, ← RCLike.ofReal_prod] at value
  rw [RCLike.real_smul_eq_coe_mul, value, mul_comm, ← det_mul, mul_nonsing_inv_cancel_left _ _ d.isUnit_det]

theorem det_right : B.det = (∏ i, a i) • A.det := by simpa using d.det_smul_sub 0 (-1)

theorem trace_inv_mul : (A⁻¹ * B).trace = ∑ i, (a i : 𝕜) := by
  rw [d.toIsFrame.trace_inv_mul, d.diagonal, trace_diagonal]
  rfl

end SimDiag

/-- If `Q ≤ u P`, then `det Q ≤ u^|ι| det P`. -/
theorem _root_.Matrix.re_det_le_pow_mul {P Q : Matrix ι ι 𝕜} (hP : P.PosDef) (hQ : Q.PosSemidef) {u : ℝ}
    (h : Q ≤ u • P) : RCLike.re Q.det ≤ u ^ Fintype.card ι * RCLike.re P.det := by
  obtain ⟨_, a, d⟩ := exists_simDiag hP hQ.1
  rw [d.det_right, RCLike.smul_re]
  exact mul_le_mul_of_nonneg_right
    ((Finset.prod_le_prod₀ (fun i _ => d.nonneg hQ i) fun i _ => (d.le_smul_iff u).1 h i).trans_eq (by simp))
    (RCLike.pos_iff.1 hP.det_pos).1.le

/-! ## Real matrices -/

variable {A A' B : Matrix ι ι ℝ} {P : Matrix ι κ ℝ}

theorem SimDiag.det_sub (d : SimDiag A B P a) (t : ℝ) : (A - t • B).det = A.det * ∏ i, (1 - t * a i) := by
  simpa [mul_comm] using d.det_smul_sub 1 t

theorem SimDiag.spectrum_inv_mul (d : SimDiag A B P a) : spectrum ℝ (A⁻¹ * B) = Set.range a := by
  ext c
  have factor : algebraMap ℝ _ c - A⁻¹ * B = A⁻¹ * (c • A - (1 : ℝ) • B) := by
    simp [Matrix.mul_sub, nonsing_inv_mul A d.isUnit_det, Algebra.algebraMap_eq_smul_one]
  simp [spectrum.mem_iff, isUnit_iff_isUnit_det, factor, d.det_smul_sub, d.isUnit_det.ne_zero, Finset.prod_eq_zero_iff,
    sub_eq_zero, eq_comm (a := c), -one_smul]

theorem _root_.Matrix.PosSemidef.det_mono (hA : A.PosSemidef) (h : A ≤ A') : A.det ≤ A'.det := by
  by_cases h0 : A.det = 0
  · exact h0 ▸ (hA.of_le h).det_nonneg
  simpa using re_det_le_pow_mul ((hA.posDef_of_det_ne_zero h0).of_le h) hA (u := 1) (by simpa)

theorem _root_.Matrix.PosDef.log_det_mono (hA : A.PosDef) (h : A ≤ A') : Real.log A.det ≤ Real.log A'.det :=
  Real.log_le_log hA.det_pos (hA.posSemidef.det_mono h)

end QL
