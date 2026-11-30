/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.LinAlg.Positive.Factor
import QL.Analysis.Matrix.Spectral

/-! # Traces of powers of real matrices -/

public section

namespace Matrix

open QL Finset
open scoped Matrix.Norms.L2Operator MatrixOrder

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {A : Matrix ι ι ℝ}

private theorem pow_mul_pow_le (a b : ℝ) {q q' r : ℕ} (h : q + q' = 2 * r) :
    a ^ q * b ^ q' + b ^ q * a ^ q' ≤ a ^ (2 * r) + b ^ (2 * r) := by
  have even (x : ℝ) : x ^ (2 * r) = |x| ^ q * |x| ^ q' := by rw [← pow_add, h, (even_two_mul r).pow_abs]
  have le_abs (x y : ℝ) : x ^ q * y ^ q' ≤ |x| ^ q * |y| ^ q' := by
    rw [← abs_pow, ← abs_pow, ← abs_mul]
    exact le_abs_self _
  have same_order : 0 ≤ (|a| ^ q - |b| ^ q) * (|a| ^ q' - |b| ^ q') := by
    rcases le_total |a| |b| with h | h
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 (by gcongr)) (sub_nonpos.2 (by gcongr))
    · exact mul_nonneg (sub_nonneg.2 (by gcongr)) (sub_nonneg.2 (by gcongr))
  linarith [even a, even b, le_abs a b, le_abs b a]

/-- `tr(A Y^q A Y^q') ≤ tr(A² Y^(2r))` for symmetric `A`, `Y` and `q + q' = 2r`. -/
theorem trace_mix_le {Y : Matrix ι ι ℝ} (hA : A.IsSymm) (hY : Y.IsSymm) {q q' r : ℕ} (h : q + q' = 2 * r) :
    (A * (Y ^ q * A * Y ^ q')).trace ≤ (A * A * Y ^ (2 * r)).trace := by
  obtain ⟨O, l, spec⟩ := hY.exists_spectral
  have power (n : ℕ) : Y ^ n = O * diagonal (l ^ n) * Oᵀ := (spec.pow n).eq
  have symm (i j) : (Oᵀ * A * O) j i = (Oᵀ * A * O) i j := (hA.conj Oᵀ).apply i j
  have diagonalized (q q' : ℕ) :
      (A * (Y ^ q * A * Y ^ q')).trace = ∑ i, ∑ j, (Oᵀ * A * O) i j ^ 2 * (l j ^ q * l i ^ q') := by
    have conj : (A * (Y ^ q * A * Y ^ q')).trace =
        (Oᵀ * A * O * diagonal (l ^ q) * (Oᵀ * A * O * diagonal (l ^ q'))).trace := by
      simp only [power, Matrix.mul_assoc]
      rw [trace_mul_comm Oᵀ]
      simp only [Matrix.mul_assoc]
    rw [conj]
    generalize Oᵀ * A * O = B at symm
    simp only [trace, diag_apply, mul_apply (M := B * _), mul_diagonal, Pi.pow_apply]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [symm i j]; ring
  have double (q q' : ℕ) : 2 * (A * (Y ^ q * A * Y ^ q')).trace =
      ∑ i, ∑ j, (Oᵀ * A * O) i j ^ 2 * (l j ^ q * l i ^ q' + l i ^ q * l j ^ q') := by
    simp only [diagonalized, two_mul, mul_add, sum_add_distrib]
    rw [sum_comm (f := fun i j => _ * (l i ^ q * _))]
    simp only [symm]
  refine le_of_mul_le_mul_left ((double q q').trans_le (le_of_le_of_eq ?_ (double 0 (2 * r)).symm) |>.trans_eq ?_)
    two_pos
  · gcongr ∑ _, ∑ _, _ * ?_ with i _ j
    simpa [add_comm] using pow_mul_pow_le (l j) (l i) h
  · rw [pow_zero, Matrix.one_mul, ← Matrix.mul_assoc]

theorem IsSymm.posSemidef_pow {Y : Matrix ι ι ℝ} (hY : Y.IsSymm) (r : ℕ) : (Y ^ (2 * r)).PosSemidef := by
  simpa only [two_mul, pow_add, transpose_pow, hY.eq] using posSemidef_mul_transpose (Y ^ r)

theorem PosSemidef.norm_pow_le_trace (h : A.PosSemidef) {p : ℕ} (hp : p ≠ 0) : ‖A‖ ^ p ≤ (A ^ p).trace := by
  cases isEmpty_or_nonempty ι
  · simp [Subsingleton.elim A 0, hp]
  obtain ⟨i, hi⟩ := Finite.exists_max h.1.eigenvalues
  have top : ‖A‖ ≤ h.1.eigenvalues i := (h.1.spectral.norm_le_iff (h.eigenvalues_nonneg i)).2 fun j =>
    (abs_of_nonneg (h.eigenvalues_nonneg j)).trans_le (hi j)
  rw [(h.1.spectral.pow p).trace_eq]
  exact (pow_le_pow_left₀ (norm_nonneg _) top p).trans
    (Finset.single_le_sum (fun j _ => pow_nonneg (h.eigenvalues_nonneg j) p) (Finset.mem_univ i))

theorem PosSemidef.trace_pow_le (h : A.PosSemidef) (p : ℕ) : (A ^ p).trace ≤ Fintype.card ι * ‖A‖ ^ p := by
  rw [(h.1.spectral.pow p).trace_eq, ← nsmul_eq_mul]
  exact Finset.sum_le_card_nsmul _ _ _ fun i _ =>
    pow_le_pow_left₀ (h.eigenvalues_nonneg i) ((le_abs_self _).trans (h.1.spectral.abs_le i)) p

theorem norm_pow_le_trace (X : Matrix ι κ ℝ) {p : ℕ} (hp : p ≠ 0) : ‖X‖ ^ (2 * p) ≤ ((X * Xᵀ) ^ p).trace := by
  rw [pow_mul, ← l2_opNorm_mul_transpose]
  exact (posSemidef_mul_transpose X).norm_pow_le_trace hp

theorem trace_le_norm_pow (X : Matrix ι κ ℝ) (p : ℕ) :
    ((X * Xᵀ) ^ p).trace ≤ Fintype.card ι * ‖X‖ ^ (2 * p) := by
  rw [pow_mul, ← l2_opNorm_mul_transpose]
  exact (posSemidef_mul_transpose X).trace_pow_le p

end Matrix
