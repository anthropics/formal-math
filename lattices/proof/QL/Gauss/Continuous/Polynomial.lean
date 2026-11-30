/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Tasks.Gram
public import Mathlib.Probability.Distributions.Gaussian.Real
import QL.Gauss.Continuous.Stein
import QL.Gauss.Continuous.Std
import Mathlib.Topology.Algebra.MvPolynomial
public import QL.Gauss.Weight.Mild
import QL.LinAlg.Form.Matrix

/-! # Gaussian integration by parts for polynomials in several variables -/

namespace QL

open MeasureTheory ProbabilityTheory MvPolynomial

variable {σ : Type} [Fintype σ]

local notation "γ" => gaussianReal 0 1

attribute [local fun_prop] MvPolynomial.continuous_eval

private theorem mild_eval (p : MvPolynomial σ ℝ) : Mild fun x : EuclideanSpace ℝ σ => eval x.ofLp p := by
  induction p using MvPolynomial.induction_on <;> simp only [eval_C, map_add, map_mul, eval_X] <;> fun_prop

omit [Fintype σ] in
private theorem hasLineDerivAt_eval [DecidableEq σ] (k : σ) (p : MvPolynomial σ ℝ) (x : EuclideanSpace ℝ σ) :
    HasLineDerivAt ℝ (fun x : EuclideanSpace ℝ σ => eval x.ofLp p) (eval x.ofLp (pderiv k p)) x (.single k 1) := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa [HasLineDerivAt] using hasDerivAt_const (0 : ℝ) a
  | add p q hp hq => simpa [HasLineDerivAt] using! HasDerivAt.add hp hq
  | mul_X p i hp =>
    have coordinate := ((hasDerivAt_id (0 : ℝ)).mul_const (EuclideanSpace.single k (1 : ℝ) i)).const_add (x i)
    simpa [HasLineDerivAt, pderiv_X, Pi.single_apply, eq_comm, add_comm, mul_comm, apply_ite (eval _)] using!
      HasDerivAt.mul hp coordinate

/-- Polynomials in independent standard normal variables are integrable. -/
public theorem integrable_eval_pi (p : MvPolynomial σ ℝ) : Integrable (fun g => eval g p) (Measure.pi fun _ : σ => γ) :=
  measurePreserving_toLp_stdGaussian.integrable_comp_of_integrable ((mild_eval p).integrable (by fun_prop))

/-- Gaussian integration by parts: `E[g_k p(g)] = E[∂_k p(g)]`. -/
public theorem integral_X_mul_pi (k : σ) (p : MvPolynomial σ ℝ) :
    ∫ g, eval g (X k * p) ∂(Measure.pi fun _ : σ => γ) = ∫ g, eval g (pderiv k p) ∂(Measure.pi fun _ : σ => γ) := by
  classical
  have parts := stein_stdGaussian (hasLineDerivAt_eval k p) (by fun_prop) (mild_eval p)
    ((mild_eval _).integrable (by fun_prop))
  rw [← map_pi_eq_stdGaussian, integral_map (by fun_prop) (by fun_prop), integral_map (by fun_prop) (by fun_prop)]
    at parts
  simpa [EuclideanSpace.inner_single_left, mul_comm] using parts

/-! ## Quadratic forms in independent standard normal variables -/

private theorem integral_coord_mul [DecidableEq σ] (p q : σ) :
    ∫ g, g p * g q ∂(Measure.pi fun _ : σ => γ) = if p = q then 1 else 0 := by
  simpa [pderiv_X, Pi.single_apply, eq_comm, apply_ite (eval _)] using integral_X_mul_pi p (X q)

private theorem integral_sq_mul_sq [DecidableEq σ] (p q : σ) :
    ∫ g, g p ^ 2 * g q ^ 2 ∂(Measure.pi fun _ : σ => γ) = if p = q then 3 else 1 := by
  have square : ∫ g, g q * g q ∂(Measure.pi fun _ : σ => γ) = 1 := by simpa using integral_coord_mul q q
  have parts := integral_X_mul_pi p (X p * (X q * X q))
  split_ifs with h
  · subst h
    have triple (x : ℝ) : x * (x + x) + x * x = 3 * (x * x) := by ring
    simpa [triple, integral_const_mul, square, sq, mul_assoc] using parts
  · simpa [pderiv_X, Ne.symm h, square, sq, mul_assoc] using parts

public theorem integrable_quad_pow_pi (M : Matrix σ σ ℝ) (k : ℕ) :
    Integrable (fun g => quad M g ^ k) (Measure.pi fun _ : σ => γ) := by
  simpa [quad_apply, dotProduct, Matrix.mulVec] using integrable_eval_pi (quad (M.map C) X ^ k)

public theorem integral_quad_pi (M : Matrix σ σ ℝ) : ∫ g, quad M g ∂(Measure.pi fun _ : σ => γ) = M.trace := by
  classical
  have expand (g : σ → ℝ) : quad M g = ∑ p : σ × σ, M p.1 p.2 * (g p.1 * g p.2) := by
    simp only [quad_apply, dotProduct, Matrix.mulVec, Finset.mul_sum, Fintype.sum_prod_type, mul_left_comm]
  have int (p : σ × σ) : Integrable (fun g => M p.1 p.2 * (g p.1 * g p.2)) (Measure.pi fun _ : σ => γ) := by
    have poly := integrable_eval_pi (C (M p.1 p.2) * (X p.1 * X p.2))
    simpa using poly
  simp only [expand, integral_finsetSum _ fun p _ => int p, integral_const_mul, integral_coord_mul]
  simp [Fintype.sum_prod_type, Matrix.trace]

public theorem integral_quad_diagonal_sq [DecidableEq σ] (d : σ → ℝ) :
    ∫ g, quad (Matrix.diagonal d) g ^ 2 ∂(Measure.pi fun _ : σ => γ) = (∑ p, d p) ^ 2 + 2 * ∑ p, d p ^ 2 := by
  have expand (g : σ → ℝ) :
      quad (Matrix.diagonal d) g ^ 2 = ∑ p : σ × σ, d p.1 * d p.2 * (g p.1 ^ 2 * g p.2 ^ 2) := by
    simp only [quad_apply, dotProduct, Matrix.mulVec_diagonal, sq, Finset.sum_mul_sum, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have int (p : σ × σ) :
      Integrable (fun g => d p.1 * d p.2 * (g p.1 ^ 2 * g p.2 ^ 2)) (Measure.pi fun _ : σ => γ) := by
    have poly := integrable_eval_pi (C (d p.1 * d p.2) * (X p.1 ^ 2 * X p.2 ^ 2))
    simpa using poly
  have split (p q : σ) : d p * d q * (if p = q then 3 else 1) = d p * d q + if p = q then 2 * d p ^ 2 else 0 := by
    split_ifs with h
    · rw [h]
      ring
    · ring
  simp only [expand, integral_finsetSum _ fun p _ => int p, integral_const_mul, integral_sq_mul_sq, split]
  rw [sq, Finset.sum_mul_sum]
  simp [Fintype.sum_prod_type, Finset.sum_add_distrib, Finset.mul_sum]

end QL
