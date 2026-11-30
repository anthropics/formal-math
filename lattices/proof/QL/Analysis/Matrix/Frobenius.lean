/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Analysis.Matrix.Lin
import QL.LinAlg.Euclid.Norm

/-! # The Frobenius norm -/

public section

namespace Matrix

open QL WithLp
open scoped InnerProductSpace

variable {ι κ μ : Type*} {c : ℝ} [Fintype ι] [Fintype κ] [Fintype μ] (A B : Matrix ι κ ℝ)

omit [Fintype ι] [Fintype κ] in
@[simp] theorem _root_.QL.matVec_apply (X : Matrix ι κ ℝ) (p : ι × κ) : matVec X p = X p.1 p.2 := rfl

theorem frob_sq : frob A ^ 2 = ∑ i, ∑ j, A i j ^ 2 := (EuclideanSpace.real_norm_sq_eq _).trans (Fintype.sum_prod_type _)

theorem frob_eq_sqrt : frob A = √(∑ i, ∑ j, A i j ^ 2) := by rw [← frob_sq, Real.sqrt_sq (norm_nonneg _)]

theorem inner_matVec : ⟪matVec A, matVec B⟫_ℝ = (Aᵀ * B).trace := by
  simp only [EuclideanSpace.inner_eq_dot, dotProduct, Fintype.sum_prod_type, trace, diag_apply, mul_apply,
    transpose_apply]
  exact Finset.sum_comm

theorem frob_sq_eq_trace : frob A ^ 2 = (Aᵀ * A).trace := by rw [← inner_matVec, real_inner_self_eq_norm_sq]

theorem frob_eq_sqrt_trace : frob A = √(Aᵀ * A).trace := by rw [← frob_sq_eq_trace, Real.sqrt_sq (norm_nonneg _)]

theorem frob_sq_eq_col : frob A ^ 2 = ∑ j, ‖toLp 2 (A.col j)‖ ^ 2 := by
  rw [frob_sq, Finset.sum_comm]; simp [EuclideanSpace.real_norm_sq_eq]

@[simp] theorem frob_transpose : frob Aᵀ = frob A := by rw [frob_eq_sqrt, frob_eq_sqrt, Finset.sum_comm]; rfl

theorem abs_le_frob (i j) : |A i j| ≤ frob A := PiLp.norm_apply_le (matVec A) (i, j)

/-- Cauchy-Schwarz. -/
theorem abs_trace_mul_le (B : Matrix κ ι ℝ) : |(A * B).trace| ≤ frob A * frob B := by
  simpa [inner_matVec] using abs_real_inner_le_norm (matVec Aᵀ) (matVec B)

/-! The laws of a norm, with `frob` on both sides. -/

theorem frob_smul (c : ℝ) (A : Matrix ι κ ℝ) : frob (c • A) = |c| * frob A := norm_smul c (matVec A)

@[simp] theorem frob_zero : frob (0 : Matrix ι κ ℝ) = 0 := norm_zero

@[simp] theorem frob_neg : frob (-A) = frob A := norm_neg (matVec A)

theorem frob_eq_zero {A : Matrix ι κ ℝ} : frob A = 0 ↔ A = 0 := norm_eq_zero.trans matVec.map_eq_zero_iff

theorem frob_add_le : frob (A + B) ≤ frob A + frob B := norm_add_le (matVec A) (matVec B)

theorem frob_sub_comm : frob (A - B) = frob (B - A) := norm_sub_rev (matVec A) (matVec B)

theorem frob_sub_le : frob (A - B) ≤ frob A + frob B := norm_sub_le (matVec A) (matVec B)

theorem frob_sub_le_add (C : Matrix ι κ ℝ) : frob (A - C) ≤ frob (A - B) + frob (B - C) :=
  norm_sub_le_norm_sub_add_norm_sub (matVec A) (matVec B) (matVec C)

theorem frob_sum_le {α : Type*} (s : Finset α) (f : α → Matrix ι κ ℝ) : frob (∑ a ∈ s, f a) ≤ ∑ a ∈ s, frob (f a) :=
  (congrArg norm (map_sum matVec ..)).trans_le (norm_sum_le ..)

theorem frob_sub_sq : frob (A - B) ^ 2 = frob A ^ 2 - 2 * (Aᵀ * B).trace + frob B ^ 2 := by
  rw [← inner_matVec, ← norm_sub_sq_real, frob, map_sub]

theorem IsSymm.frob_sq {A : Matrix ι ι ℝ} (h : A.IsSymm) : frob A ^ 2 = (A * A).trace := by rw [frob_sq_eq_trace, h.eq]

theorem IsSymm.frob_sub_sq {A : Matrix ι ι ℝ} (h : A.IsSymm) (B : Matrix ι ι ℝ) :
    frob (A - B) ^ 2 = frob A ^ 2 - 2 * (A * B).trace + frob B ^ 2 := by rw [Matrix.frob_sub_sq, h.eq]

theorem frob_single [DecidableEq ι] [DecidableEq κ] (i : ι) (j : κ) (c : ℝ) : frob (single i j c) = |c| := by
  simp [frob_eq_sqrt, single_apply, ite_and, Real.sqrt_sq_eq_abs]

theorem frob_submatrix_le {ι' κ' : Type*} [Fintype ι'] [Fintype κ'] {e : ι' → ι} {f : κ' → κ} (he : e.Injective)
    (hf : f.Injective) : frob (A.submatrix e f) ≤ frob A := by
  classical
  rw [frob_eq_sqrt, frob_eq_sqrt]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum_of_injOn e he.injOn (Finset.subset_univ _) (fun i _ => ?_)
    fun _ _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
  exact Finset.sum_le_sum_of_injOn f hf.injOn (Finset.subset_univ _) (fun _ _ => le_rfl) fun _ _ _ => sq_nonneg _

theorem frob_le_of_abs_le {A : Matrix ι κ ℝ} (hc : 0 ≤ c) (h : ∀ i j, |A i j| ≤ c) :
    frob A ≤ √(Fintype.card ι * Fintype.card κ) * c := by
  simpa using! PiLp.norm_le_sqrt_card_mul (x := matVec A) hc fun p => h p.1 p.2

theorem frob_le_card_mul {A : Matrix ι ι ℝ} (hc : 0 ≤ c) (h : ∀ i j, |A i j| ≤ c) : frob A ≤ Fintype.card ι * c := by
  simpa using frob_le_of_abs_le hc h

theorem frob_diagonal_sq [DecidableEq ι] (d : ι → ℝ) : frob (diagonal d) ^ 2 = ∑ i, d i ^ 2 := by
  rw [frob_sq_eq_trace]; simp [sq]

theorem abs_trace_le_frob (A : Matrix ι ι ℝ) : |A.trace| ≤ √(Fintype.card ι) * frob A := by
  classical
  have := abs_trace_mul_le 1 A
  rwa [Matrix.one_mul, frob_eq_sqrt_trace, transpose_one, Matrix.one_mul, trace_one] at this

@[fun_prop] theorem _root_.QL.continuous_matVec : Continuous (matVec : Matrix ι κ ℝ → _) :=
  matVec.toLinearMap.continuous_of_finiteDimensional

theorem frob_orth_mul [DecidableEq ι] {O : Matrix μ ι ℝ} (hO : Oᵀ * O = 1) : frob (O * A) = frob A := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), frob_sq_eq_trace, frob_sq_eq_trace, transpose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc Oᵀ, hO, Matrix.one_mul]

theorem frob_conj [DecidableEq κ] {O : Matrix ι κ ℝ} (hO : Oᵀ * O = 1) (D : Matrix κ κ ℝ) :
    frob (O * D * Oᵀ) = frob D := by
  rw [← frob_transpose, transpose_mul, transpose_transpose, frob_orth_mul _ hO, frob_transpose, frob_orth_mul _ hO]

/-! ## The matrices `v uᵀ` -/

variable (v v' : EuclideanSpace ℝ ι) (u u' : EuclideanSpace ℝ κ)

theorem inner_matVec_vecMulVec [DecidableEq κ] : ⟪matVec (vecMulVec v u), matVec A⟫_ℝ = ⟪v, lin A u⟫_ℝ := by
  rw [inner_matVec, transpose_vecMulVec, vecMulVec_mul, trace_vecMulVec, dotProduct_comm, ← dotProduct_mulVec,
    EuclideanSpace.inner_eq_dot]
  rfl

theorem inner_vecMulVec_vecMulVec :
    ⟪matVec (vecMulVec v u), matVec (vecMulVec v' u')⟫_ℝ = ⟪u, u'⟫_ℝ * ⟪v, v'⟫_ℝ := by
  rw [inner_matVec]
  simp [vecMulVec_mul_vecMulVec, trace_vecMulVec, EuclideanSpace.inner_eq_dot, mul_comm]

theorem frob_vecMulVec (x : ι → ℝ) (y : κ → ℝ) : frob (vecMulVec x y) = norm₂ x * norm₂ y := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), mul_pow, mul_comm]
  simpa only [real_inner_self_eq_norm_sq] using
    inner_vecMulVec_vecMulVec (toLp 2 x) (toLp 2 x) (toLp 2 y) (toLp 2 y)

end Matrix
