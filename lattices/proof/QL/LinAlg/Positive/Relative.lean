/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.LinAlg.Positive.SimDiag
import QL.LinAlg.Matrix.Inverse

/-! # The trace of a form relative to an inner product

For the eigenvalues `aᵢ` of `K` relative to `G`, `(G⁻¹ * K).trace` is `∑ aᵢ`, and `‖G⁻¹K‖ ≤ α` is `K ≤ α • G`, that is
`aᵢ ≤ α` (P01 Convention 9.4). -/

public section

namespace Matrix

open QL
open scoped MatrixOrder Kronecker

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {A B G G' K K' : Matrix ι ι ℝ}

theorem trace_inv_mul_nonneg (hG : G.PosDef) (hK : K.PosSemidef) : 0 ≤ (G⁻¹ * K).trace :=
  trace_mul_nonneg hG.inv.posSemidef hK

/-- `K ≤ Tr(G⁻¹K) G`: the largest eigenvalue of `K` relative to `G` is at most the trace (P01, proof of Lemma 17.2
(a)). -/
theorem le_trace_smul (hG : G.PosDef) (hK : K.PosSemidef) : K ≤ (G⁻¹ * K).trace • G := by
  obtain ⟨P, a, d⟩ := exists_simDiag hG hK.isHermitian
  exact (d.le_smul_iff _).2 fun i =>
    (Finset.single_le_sum (fun j _ => d.nonneg hK j) (Finset.mem_univ i)).trans_eq d.trace_inv_mul.symm

theorem exists_smul_le (hA : A.PosDef) (hB : B.PosSemidef) : ∃ ε : ℝ, 0 < ε ∧ ε • B ≤ A := by
  have pos : 0 < (A⁻¹ * B).trace + 1 := add_pos_of_nonneg_of_pos (trace_inv_mul_nonneg hA hB) one_pos
  refine ⟨_, inv_pos.2 pos, (smul_le_smul_of_nonneg_left ((le_trace_smul hA hB).trans ?_)
    (inv_pos.2 pos).le).trans_eq (inv_smul_smul₀ pos.ne' A)⟩
  exact smul_le_smul_of_nonneg_right (lt_add_one _).le hA.posSemidef.nonneg

omit [DecidableEq ι] in
/-- A positive definite form dominates a multiple of the standard one. -/
theorem PosDef.exists_mul_sum_sq_le (hA : A.PosDef) : ∃ δ > 0, ∀ x : ι → ℝ, δ * ∑ i, x i ^ 2 ≤ quad A x := by
  classical
  exact (exists_smul_le hA .one).imp fun _ h => ⟨h.1, fun x => by
    simpa [quad_one, dotProduct, sq] using quad_mono h.2 x⟩

theorem trace_inv_mul_mono (hG : G.PosDef) (h : K ≤ K') : (G⁻¹ * K).trace ≤ (G⁻¹ * K').trace :=
  trace_mul_mono_right hG.inv.posSemidef h

theorem trace_inv_mul_anti (hG : G.PosDef) (hK : K.PosSemidef) (h : G ≤ G') :
    (G'⁻¹ * K).trace ≤ (G⁻¹ * K).trace :=
  trace_mul_mono (inv_anti hG h) hK

theorem trace_inv_smul_mul {c : ℝ} (hc : c ≠ 0) (G K : Matrix ι ι ℝ) :
    ((c • G)⁻¹ * K).trace = (G⁻¹ * K).trace / c := by
  rw [inv_smul_of_ne hc, Matrix.smul_mul, trace_smul, smul_eq_mul, inv_mul_eq_div]

/-- `Tr(G⁻¹K) ≤ x · rank` if `K ≤ x G`. -/
theorem trace_inv_mul_le_card (hG : G.PosDef) {x : ℝ} (h : K ≤ x • G) : (G⁻¹ * K).trace ≤ x * Fintype.card ι := by
  simpa [nonsing_inv_mul G hG.isUnit_det] using trace_inv_mul_mono hG h

/-- `Tr(G⁻¹K) ≤ x n` if `0 ≤ K ≤ x G` and `K` has rank at most `n`. -/
theorem trace_inv_mul_le_rank (hG : G.PosDef) (hK : K.PosSemidef) {x : ℝ} (h : K ≤ x • G) :
    (G⁻¹ * K).trace ≤ x * K.rank := by
  obtain ⟨P, a, d⟩ := exists_simDiag hG hK.isHermitian
  have hP : IsUnit P.det := isUnit_det_of_left_inverse d.orthonormal
  rw [show (G⁻¹ * K).trace = ∑ i, a i from d.trace_inv_mul,
    ← rank_mul_eq_right_of_isUnit_det Pᵀ K (by rwa [det_transpose]), ← rank_mul_eq_left_of_isUnit_det P _ hP,
    show Pᵀ * K * P = diagonal a from d.diagonal, rank_diagonal, Fintype.card_subtype,
    ← Finset.sum_filter_ne_zero, mul_comm, ← nsmul_eq_mul]
  exact Finset.sum_le_card_nsmul _ _ _ fun i _ => (d.le_smul_iff x).1 h i

/-- Restriction to a subspace does not raise the relative trace (P01, proof of Lemma 17.2 (c)): in a `G`-orthonormal
basis that extends one of the range of `A`, some of the nonnegative terms drop out. -/
theorem trace_pull_le (hG : G.PosDef) (hK : K.PosSemidef) {A : Matrix ι κ ℝ} (hA : Function.Injective A.mulVec) :
    ((Aᵀ * G * A)⁻¹ * (Aᵀ * K * A)).trace ≤ (G⁻¹ * K).trace := by
  obtain ⟨P, part⟩ := exists_isFrame (hG.conjTranspose_mul_mul_same hA)
  obtain ⟨e, Q, whole, he⟩ := exists_isFrame_extension hG (W := A * P)
    (by simpa only [transpose_mul, Matrix.mul_assoc] using! part.orthonormal)
  rw [whole.trace_inv_mul_eq_sum]
  calc _ = ∑ j, quad (Aᵀ * K * A) (P.col j) := part.trace_inv_mul_eq_sum _
    _ = ∑ i ∈ Finset.univ.map e, quad K (Q.col i) := by simp only [Finset.sum_map, he, quad_conj]; rfl
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => hK.quad_nonneg _

theorem PosSemidef.sum_quad_col_le (h : K.PosSemidef) {W : Matrix ι κ ℝ} (hW : Wᵀ * W = 1) :
    ∑ j, quad K (W.col j) ≤ K.trace := by
  refine (trace_factor_eq_sum K Wᵀ).ge.trans ?_
  simpa [hW] using trace_pull_le .one h (mulVec_injective_of_mul_eq_one hW)

theorem trace_inv_kronecker (G K : Matrix ι ι ℝ) (G' K' : Matrix κ κ ℝ) :
    ((G ⊗ₖ G')⁻¹ * (K ⊗ₖ K')).trace = (G⁻¹ * K).trace * (G'⁻¹ * K').trace := by
  rw [inv_kronecker, ← mul_kronecker_mul, trace_kronecker]

end Matrix
