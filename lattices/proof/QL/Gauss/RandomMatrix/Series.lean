/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Analysis.CStarAlgebra.Matrix
import QL.Gauss.Continuous.Polynomial
import QL.Analysis.Matrix.Trace
import QL.Prob.Tail.Laplace
import QL.Analysis.Matrix.Dilation
import QL.Algebra.Ring.Derivation
public import QLStatement.Base.Math.Blocks

/-! # The tail bound for rectangular matrix Gaussian series [Tro12, Corollary 4.2]

As in [Tro12]: Hermitian dilation and the Laplace transform method. The bound on the trace of the moment generating
function comes from the moment bounds `E tr Y^(2p) ≤ d (2p-1)‼ σ^(2p)` (Gaussian integration by parts), not from Lieb's
concavity theorem. -/

namespace QL

open MeasureTheory ProbabilityTheory Real Matrix MvPolynomial Finset
open scoped Matrix.Norms.L2Operator MatrixOrder Nat

variable {ι κ σ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype σ]

local notation "γ" => Measure.pi fun _ : σ => gaussianReal 0 1

omit [Fintype ι] [DecidableEq ι] in
private theorem isSymm_series {A : σ → Matrix ι ι ℝ} (hA : ∀ k, (A k).IsSymm) (g : σ → ℝ) :
    (∑ k, g k • A k).IsSymm := by
  simp [IsSymm, transpose_sum, (hA _).eq]

/-- The series as a matrix of polynomials. -/
private noncomputable def ser (A : σ → Matrix ι ι ℝ) : Matrix ι ι (MvPolynomial σ ℝ) :=
  ∑ k, (X k : MvPolynomial σ ℝ) • (A k).map C

omit [Fintype ι] [DecidableEq ι] in
private theorem eval_ser (A : σ → Matrix ι ι ℝ) (g : σ → ℝ) : (ser A).map (eval g) = ∑ k, g k • A k := by
  ext; simp [ser, Matrix.sum_apply]

omit [Fintype ι] [DecidableEq ι] in
private theorem pderiv_ser (A : σ → Matrix ι ι ℝ) (k : σ) : (ser A).map (pderiv k) = (A k).map C := by
  classical
  ext i j : 2; simp [ser, Matrix.sum_apply, pderiv_X, Pi.single_apply]

omit [DecidableEq ι] [Fintype σ] in
private theorem eval_trace (g : σ → ℝ) (M : Matrix ι ι (MvPolynomial σ ℝ)) :
    eval g M.trace = (M.map (eval g)).trace := by
  simp [trace]

private theorem integrable_trace (A : σ → Matrix ι ι ℝ) (m : ℕ) :
    Integrable (fun g => ((∑ k, g k • A k) ^ m).trace) γ := by
  simpa only [eval_trace, Matrix.map_pow, eval_ser] using integrable_eval_pi (ser A ^ m).trace

private theorem moment_step {A : σ → Matrix ι ι ℝ} (hA : ∀ k, (A k).IsSymm) {v : ℝ}
    (hv : ∑ k, A k * A k ≤ v • 1) (r : ℕ) :
    ∫ g, ((∑ k, g k • A k) ^ (2 * (r + 1))).trace ∂γ ≤ (2 * r + 1) * v * ∫ g,
      ((∑ k, g k • A k) ^ (2 * r)).trace ∂γ := by
  let P (k : σ) := ((A k).map C * ser A ^ (2 * r + 1)).trace
  have eval_const (g : σ → ℝ) (k) : ((A k).map C).map (eval g) = A k := by ext; simp
  have expand (g : σ → ℝ) : ((∑ k, g k • A k) ^ (2 * (r + 1))).trace = ∑ k, eval g (X k * P k) := by
    simp only [P, map_mul, eval_X, eval_trace, Matrix.map_mul, Matrix.map_pow, eval_ser, eval_const]
    rw [mul_add, mul_one, pow_succ', sum_mul, trace_sum]
    simp only [smul_mul_assoc, trace_smul, smul_eq_mul]
  have derivative (k) :
      pderiv k (P k) = ∑ q ∈ antidiagonal (2 * r), ((A k).map C * (ser A ^ q.1 * (A k).map C * ser A ^ q.2)).trace := by
    have const : ((A k).map (C : ℝ → MvPolynomial σ ℝ)).map (pderiv k) = 0 := by ext i j : 2; simp
    rw [← trace_sum, ← mul_sum, ← pderiv_ser, ← (pderiv k).matrix_map_pow, pderiv_ser, ← zero_add (_ * _),
      ← Matrix.zero_mul (ser A ^ (2 * r + 1)), ← const, ← (pderiv k).matrix_map_mul]
    simp [P, trace]
  simp only [expand]
  rw [integral_finsetSum _ fun k _ => integrable_eval_pi _, ← integral_const_mul]
  simp only [integral_X_mul_pi]
  rw [← integral_finsetSum _ fun k _ => integrable_eval_pi _]
  refine integral_mono (integrable_finsetSum _ fun k _ => integrable_eval_pi _)
    ((integrable_trace A _).const_mul _)
    fun g => ?_
  have hY := isSymm_series hA g
  simp only [derivative, map_sum, eval_trace, Matrix.map_mul, Matrix.map_pow, eval_ser, eval_const,
    mul_assoc (_ + _ : ℝ)]
  have bound := trace_mul_mono hv (hY.posSemidef_pow r)
  rw [smul_one_mul, trace_smul, smul_eq_mul] at bound
  refine le_trans ?_ (mul_le_mul_of_nonneg_left bound (by positivity))
  rw [sum_mul, trace_sum, mul_sum]
  refine sum_le_sum fun k _ =>
    (sum_le_card_nsmul _ _ _ fun q hq => trace_mix_le (hA k) hY (mem_antidiagonal.1 hq)).trans_eq ?_
  simp

private theorem moment_le {A : σ → Matrix ι ι ℝ} (hA : ∀ k, (A k).IsSymm) {v : ℝ} (h0 : 0 ≤ v)
    (hv : ∑ k, A k * A k ≤ v • 1) (p : ℕ) :
    (∫ g, ((∑ k, g k • A k) ^ (2 * p)).trace ∂γ) / (2 * p)! ≤ Fintype.card ι * ((v / 2) ^ p / p !) := by
  induction p with
  | zero => simp
  | succ p ih =>
    refine (div_le_div_of_nonneg_right (moment_step hA hv p) (Nat.cast_nonneg _)).trans ?_
    refine le_of_eq_of_le ?_ ((mul_le_mul_of_nonneg_left ih (show 0 ≤ v / 2 / (p + 1) by positivity)).trans_eq ?_)
    · rw [mul_add, mul_one, Nat.factorial_succ, Nat.factorial_succ]
      push_cast
      field
    · rw [Nat.factorial_succ]
      push_cast
      field

/-- PAPER. [Tro12, Corollary 4.2], for real matrices and Gaussian variables, as used in the proof of P04 Lemma 7.4. -/
public theorem matrixSeries (d₁ d₂ N : ℕ) (B : Fin N → Matrix (Fin d₁) (Fin d₂) ℝ) (t : ℝ) (ht : 0 ≤ t)
    (hv : 0 < max ‖∑ k, B k * (B k)ᵀ‖ ‖∑ k, (B k)ᵀ * B k‖) :
    (Measure.pi fun _ : Fin N => gaussianReal 0 1).real {g | t ≤ ‖∑ k, g k • B k‖} ≤
      (d₁ + d₂) * exp (-t ^ 2 / (2 * max ‖∑ k, B k * (B k)ᵀ‖ ‖∑ k, (B k)ᵀ * B k‖)) := by
  have ne : ¬ ∀ k, B k = 0 := fun h => by simp [h] at hv
  have : Nonempty (Fin d₁) := not_isEmpty_iff.1 fun _ => ne fun k => Subsingleton.elim ..
  have : Nonempty (Fin d₂) := not_isEmpty_iff.1 fun _ => ne fun k => Subsingleton.elim ..
  have hA (k) : (dilation (B k)).IsSymm := by simp [dilation, IsSymm, fromBlocks_transpose]
  simpa using measureReal_le_of_even_moments (fun p => integrable_trace (fun k => dilation (B k)) (2 * p))
    (fun p g => ((isSymm_series hA g).posSemidef_pow p).trace_nonneg) (Nat.cast_nonneg _) hv ht
    (moment_le hA hv.le (sum_dilation_sq_le B)) (S := {g | t ≤ ‖∑ k, g k • B k‖}) fun g hg p => by
      rw [dilation_sum]
      obtain rfl | hp := eq_or_ne p 0
      · simpa using mod_cast Nat.add_le_add (Fin.pos' (n := d₁)) (Fin.pos' (n := d₂))
      exact le_trans (by gcongr; exact hg) (norm_pow_le_dilation _ hp)

end QL
