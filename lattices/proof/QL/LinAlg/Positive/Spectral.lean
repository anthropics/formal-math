/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.LinAlg.Positive.SimDiag
import QL.Comb.Sums
import QL.Num.Real.Root
import QL.LinAlg.Field.Factor
import QL.LinAlg.Matrix.Gershgorin

/-! # The spectral theorem for real symmetric matrices -/

public section

open Matrix
open scoped MatrixOrder

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] {A B : Matrix ι ι ℝ}
  {O : Matrix ι κ ℝ} {d e : κ → ℝ} {c : ℝ}

namespace QL

/-- The columns of `O` are an orthonormal basis of eigenvectors of `A`, for the eigenvalues `d`. -/
@[expose] def Spectral (A : Matrix ι ι ℝ) (O : Matrix ι κ ℝ) (d : κ → ℝ) : Prop := SimDiag 1 A O d

theorem Spectral.eq (h : Spectral A O d) : A = O * diagonal d * Oᵀ := by simpa using! h.eq_conj

namespace IsFrame

variable (h : IsFrame 1 O)
include h

theorem spectral (eq : A = O * diagonal d * Oᵀ) : Spectral A O d := ⟨h, eq ▸ Matrix.conj_conj h.left _⟩

theorem spectral_iff : Spectral A O d ↔ ∀ i, A *ᵥ O.col i = d i • O.col i := by
  have columns : (∀ i, A *ᵥ O.col i = d i • O.col i) ↔ A * O = O * diagonal d := by
    simp only [← ext_iff, funext_iff, mul_diagonal, mul_comm (O _ _)]
    exact forall_comm
  rw [columns]
  exact ⟨fun s => by rw [s.eq, Matrix.mul_assoc, h.left, Matrix.mul_one],
    fun e => h.spectral (by rw [← e, Matrix.mul_assoc, h.right, Matrix.mul_one])⟩

theorem spectral_one : Spectral 1 O fun _ => 1 := h.spectral (by simp [h.right])

end IsFrame

namespace Spectral

variable (h : Spectral A O d)
include h

theorem isSymm : A.IsSymm := h.eq ▸ (isSymm_diagonal d).conj O

theorem comp {μ : Type*} [Fintype μ] [DecidableEq μ] (σ : μ ≃ κ) : Spectral A (O.submatrix id σ) (d ∘ σ) :=
  ⟨h.toIsFrame.comp σ, (congrArg (submatrix · σ σ) h.diagonal).trans (submatrix_diagonal_equiv ..)⟩

theorem coord_mulVec (x : ι → ℝ) (i : κ) : (Oᵀ *ᵥ A *ᵥ x) i = d i * (Oᵀ *ᵥ x) i := by
  rw [h.eq, ← mulVec_mulVec, ← mulVec_mulVec, mulVec_mulVec, h.left, one_mulVec, mulVec_diagonal]

theorem mulVec_col (i : κ) : A *ᵥ O.col i = d i • O.col i := h.spectral_iff.1 h i

theorem quad_col (i : κ) : quad A (O.col i) = d i := by simp [quad_apply, h.mulVec_col, col_dotProduct_self h.left]

theorem quad_eq (x : ι → ℝ) : quad A x = ∑ i, d i * (Oᵀ *ᵥ x) i ^ 2 := by rw [h.eq, quad_conj_diagonal]

theorem dot_mulVec (x : ι → ℝ) : (A *ᵥ x) ⬝ᵥ (A *ᵥ x) = ∑ i, d i ^ 2 * (Oᵀ *ᵥ x) i ^ 2 := by
  simp only [h.dot, h.coord_mulVec, mul_pow]

theorem add (h' : Spectral B O e) : Spectral (A + B) O fun i => d i + e i :=
  h.spectral (by rw [← diagonal_add, Matrix.mul_add, Matrix.add_mul, ← h.eq, ← h'.eq])

theorem sub (h' : Spectral B O e) : Spectral (A - B) O fun i => d i - e i :=
  h.spectral (by rw [← diagonal_sub, Matrix.mul_sub, Matrix.sub_mul, ← h.eq, ← h'.eq])

theorem smul (c : ℝ) : Spectral (c • A) O fun i => c * d i :=
  h.spectral (by rw [h.eq, ← Matrix.smul_mul, ← Matrix.mul_smul, ← diagonal_smul]; rfl)

theorem const (c : ℝ) : Spectral (c • 1) O fun _ => c := by simpa using h.spectral_one.smul c

theorem neg : Spectral (-A) O fun i => -d i := by simpa using h.smul (-1)

theorem sum {α : Type*} {s : Finset α} {A : α → Matrix ι ι ℝ} {d : α → κ → ℝ} (hA : ∀ a ∈ s, Spectral (A a) O (d a)) :
    Spectral (∑ a ∈ s, A a) O fun i => ∑ a ∈ s, d a i := by
  simpa only [← Finset.sum_apply] using Finset.sum_rel (Spectral · O ·) (by simpa using! h.const 0) add hA

theorem mul (h' : Spectral B O e) : Spectral (A * B) O fun i => d i * e i :=
  h.spectral (by rw [h.eq, h'.eq, conj_mul_conj h.left, diagonal_mul_diagonal])

theorem pow (n : ℕ) : Spectral (A ^ n) O fun i => d i ^ n := by
  induction n with
  | zero => simpa using h.spectral_one
  | succ n ih => simpa only [pow_succ] using ih.mul h

theorem unique (h' : Spectral B O e) (he : ∀ i, d i = e i) : A = B := by rw [h.eq, h'.eq, funext he]

theorem inv (h0 : ∀ i, d i ≠ 0) : Spectral A⁻¹ O fun i => (d i)⁻¹ :=
  have s : Spectral _ O fun i => (d i)⁻¹ := h.spectral rfl
  inv_eq_right_inv ((h.mul s).unique h.spectral_one fun i => mul_inv_cancel₀ (h0 i)) ▸ s

theorem trace_eq : A.trace = ∑ i, d i := by simpa using h.trace_inv_mul

theorem det_eq : A.det = ∏ i, d i := by simpa using h.det_right

theorem posSemidef_iff : A.PosSemidef ↔ ∀ i, 0 ≤ d i := by simpa using SimDiag.posSemidef_iff h 0 (-1)

theorem posDef_iff : A.PosDef ↔ ∀ i, 0 < d i := by simpa using SimDiag.posDef_iff h 0 (-1)

theorem le_iff (h' : Spectral B O e) : A ≤ B ↔ ∀ i, d i ≤ e i := by
  simpa only [sub_nonneg] using! (h'.sub h).posSemidef_iff

theorem smul_le_iff (c : ℝ) : c • 1 ≤ A ↔ ∀ i, c ≤ d i := (h.const c).le_iff h

end Spectral

end QL

namespace Matrix

open QL

theorem IsHermitian.spectral (h : A.IsHermitian) : Spectral A h.eigenvectorUnitary h.eigenvalues :=
  (isFrame_one_iff.2 h.eigenvectorUnitary.2).spectral h.spectral_theorem

theorem IsSymm.exists_spectral (h : A.IsSymm) : ∃ (O : Matrix ι ι ℝ) (d : ι → ℝ), Spectral A O d :=
  exists_simDiag .one h

/-- The spectral theorem, with the eigenvalues in decreasing order. -/
theorem IsHermitian.exists_spectral₀ (h : A.IsHermitian) : ∃ O, Spectral A O h.eigenvalues₀ :=
  ⟨_, by simpa [Function.comp_def, eigenvalues] using h.spectral.comp (Fintype.equivOfCardEq (Fintype.card_fin _))⟩

omit [DecidableEq ι] in
/-- An orthonormal basis of `U` that consists of eigenvectors of the compression of `A` to `U`. -/
theorem IsSymm.exists_orthonormal_conj_diagonal (h : A.IsSymm) (U : Submodule ℝ (ι → ℝ)) :
    ∃ (W : Matrix ι (Fin (Module.finrank ℝ U)) ℝ) (d : _ → ℝ),
      Wᵀ * W = 1 ∧ (∀ j, W.col j ∈ U) ∧ Wᵀ * A * W = diagonal d := by
  classical
  obtain ⟨P, d, diag⟩ := exists_simDiag (PosDef.conjTranspose_mul_self _ (subMat_injective U))
    (isHermitian_conjTranspose_mul_mul (subMat U) h)
  refine ⟨subMat U * P, d, ?_, fun j => (range_subMat U).le ⟨P.col j, rfl⟩, ?_⟩
  · simpa [Matrix.mul_assoc] using diag.orthonormal
  · simpa [Matrix.mul_assoc] using! diag.diagonal

/-! ## Determinant and trace -/

theorem PosSemidef.det_le_trace_pow [Nonempty ι] (h : A.PosSemidef) :
    A.det ≤ (A.trace / Fintype.card ι) ^ Fintype.card ι := by
  rw [h.1.spectral.det_eq, h.1.spectral.trace_eq]
  exact Real.prod_le_mean_pow Fintype.card_ne_zero h.eigenvalues_nonneg

/-- The least eigenvalue of a Gram matrix is at least `det Q / (Tr Q)^(r-1)` (P01 Lemma C.1 (b)). -/
theorem PosDef.det_div_trace_pow_smul_one_le (h : A.PosDef) : (A.det / A.trace ^ (Fintype.card ι - 1)) • 1 ≤ A := by
  obtain ⟨O, d, s⟩ := h.isSymm.exists_spectral
  have nonneg := s.posSemidef_iff.1 h.posSemidef
  refine (s.smul_le_iff _).2 fun i => div_le_of_le_mul₀ (pow_nonneg h.posSemidef.trace_nonneg _) (nonneg i) ?_
  rw [s.det_eq, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), ← Finset.card_univ,
    ← Finset.card_erase_of_mem (Finset.mem_univ i), ← Finset.prod_const, s.trace_eq]
  exact mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun j _ => nonneg j)
    fun j _ => Finset.single_le_sum (fun k _ => nonneg k) (Finset.mem_univ j)) (nonneg i)

/-- The least eigenvalue is at least the determinant, divided by a power of the trace (P04 Section A.2). -/
theorem PosDef.smul_one_le_of_det (h : A.PosDef) {δ τ : ℝ} (h₁ : 1 ≤ τ) (hτ : A.trace ≤ τ) (hδ : δ ≤ A.det) :
    (δ / τ ^ Fintype.card ι) • 1 ≤ A := by
  rcases isEmpty_or_nonempty ι with _ | _
  · exact (Subsingleton.elim ..).le
  have pow_le : A.trace ^ (Fintype.card ι - 1) ≤ τ ^ Fintype.card ι :=
    (pow_le_pow_left₀ h.trace_pos.le hτ _).trans (pow_le_pow_right₀ h₁ (Nat.sub_le ..))
  exact (smul_le_smul_of_nonneg_right (div_le_div₀ h.det_pos.le hδ (pow_pos h.trace_pos _) pow_le) zero_le_one).trans
    h.det_div_trace_pow_smul_one_le

end Matrix
