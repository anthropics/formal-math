/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Lattice.Gauss.Op.Basic
public import QL.Prob.Pmf.Covariance
public import Mathlib.Analysis.Convex.Strong
import QL.Analysis.Calculus.Line
import QL.Analysis.Calculus.SecondDerivative
import QL.Gauss.Family.Sum
import QL.Lattice.Gauss.Op.Parallelogram

/-! # The covariance of the discrete Gaussian on a coset

[LRR26, Lemmas 3.2 and 3.3], for the quadratic forms of the matrices and second derivatives along lines. -/

public section

namespace QL

open Real Operator Euclid
open scoped InnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {L : Submodule ℤ V} {T : Op V}

/-- The mean of `⟪v, a⟫` if `v ∈ L` has a weight proportional to `ρ_T(v + y)`. -/
@[expose] noncomputable def cosetMean (T : Op V) (L : Submodule ℤ V) (y a : V) : ℝ :=
  (latticeLawOp L T (-y)).expectation fun v => ⟪(v : V), a⟫_ℝ

/-- `⟪a, Cov(D_{L+y,T}) a⟫`: the variance of `⟪v, a⟫` if `v ∈ L` has a weight proportional to `ρ_T(v + y)`. -/
@[expose] noncomputable def cosetVar (T : Op V) (L : Submodule ℤ V) (y a : V) : ℝ :=
  (latticeLawOp L T (-y)).cov (fun v => ⟪(v : V), a⟫_ℝ) fun v => ⟪(v : V), a⟫_ℝ

private theorem latticeLawOp_neg (y : V) : latticeLawOp L T (-y) = gaussianLaw fun v : L => qf (inv T) (v + y) := by
  simp only [latticeLawOp, sub_neg_eq_add]

private theorem cosetVar_neg (y a : V) : cosetVar T L y (-a) = cosetVar T L y a := by
  simp only [cosetVar, PMF.cov, inner_neg_right, PMF.ex_neg, neg_mul_neg]

variable [FiniteDimensional ℝ V] (h : IsDiscreteLattice L) (hT : IsPositiveDefinite T)

/-! ## Derivatives along the line `y + r a` -/

section
include hT

private theorem hasDerivAt_exponent (y a : V) (r : ℝ) (v : V) :
    HasDerivAt (fun r : ℝ => qf (inv T) (v + (y + r • a))) (2 * ⟪v, inv T a⟫_ℝ + 2 * ⟪y + r • a, inv T a⟫_ℝ) r := by
  have line := (hasDerivAt_line y a r).const_add v
  refine (line.inner ℝ ((inv T).hasFDerivAt.comp_hasDerivAt r line)).congr_deriv ?_
  rw [Function.comp_apply, ← hT.inv.symm.apply_clm a, real_inner_comm _ (inv T a), inner_add_left]
  ring

private theorem gaussFamily_exponent (y a : V) (r : ℝ) :
    GaussFamily 1 (fun (r : ℝ) v => qf (inv T) (v + (y + r • a))) r :=
  .qf contDiffAt_const (by fun_prop) hT.inv

include h

private theorem hasEx_of_mild (y : V) {g : V → ℝ} (hg : Mild g) :
    (gaussianLaw fun v : L => qf (inv T) (v + y)).HasEx fun v => g v := by
  simpa using (gaussFamily_exponent hT y 0 0).grows.hasEx h.gaussPoints hg

private theorem neg_log_div (y : V) :
    -log (rhoOp T y / rhoOpCoset T L y) = log (rhoOpCoset T L y) + π * qf (inv T) y := by
  rw [log_div (rhoOp_pos T y).ne' (rhoOpCoset_pos h hT y).ne', rhoOp, log_exp]
  ring

/-- The first derivative of `-log (ρ_T(y) / ρ_T(L + y))` is a mean. -/
theorem hasDerivAt_neg_log_div (y a : V) (r : ℝ) :
    HasDerivAt (fun r : ℝ => -log (rhoOp T (y + r • a) / rhoOpCoset T L (y + r • a)))
      (-(2 * π) * cosetMean T L (y + r • a) (inv T a)) r := by
  have mass := (gaussFamily_exponent hT y a r).hasDerivAt_log_gaussianSum h.gaussPoints (hasDerivAt_exponent hT y a r)
  have weight := (hasDerivAt_exponent hT y a r 0).const_mul π
  simp only [zero_add] at weight
  simp only [neg_log_div h hT]
  refine (mass.add weight).congr_deriv ?_
  rw [PMF.HasEx.ex_add (hasEx_of_mild h hT _ (g := fun v => 2 * ⟪v, inv T a⟫_ℝ) (by fun_prop)) (.const _),
    PMF.ex_const, PMF.ex_const_mul, cosetMean, latticeLawOp_neg, inner_zero_left]
  ring

/-- [LRR26, Lemma 3.3]: the second derivative of `-log (ρ_T(y) / ρ_T(L + y))` in the direction `a` is
`4π² ⟪a, T⁻¹ Cov(D_{L+y,T}) T⁻¹ a⟫`. -/
theorem hasDerivAt_cosetMean (y a : V) (r : ℝ) :
    HasDerivAt (fun r : ℝ => -(2 * π) * cosetMean T L (y + r • a) (inv T a))
      (4 * π ^ 2 * cosetVar T L (y + r • a) (inv T a)) r := by
  have mean := (gaussFamily_exponent hT y a r).hasDerivAt_ex h.gaussPoints (hasDerivAt_exponent hT y a r)
    (g := fun v => ⟪v, inv T a⟫_ℝ) (by fun_prop) (.const (r := fun _ => 1) contDiffAt_const)
    fun _ => hasDerivAt_const ..
  simp only [one_mul, zero_mul, add_mul, mul_assoc] at mean
  simp only [cosetMean, cosetVar, latticeLawOp_neg]
  refine (mean.const_mul _).congr_deriv ?_
  have linear (c : ℝ) := hasEx_of_mild h hT (y + r • a) (g := fun v => c * ⟪v, inv T a⟫_ℝ) (by fun_prop)
  have square := hasEx_of_mild h hT (y + r • a) (g := fun v => 2 * (⟪v, inv T a⟫_ℝ * ⟪v, inv T a⟫_ℝ)) (by fun_prop)
  rw [PMF.HasEx.ex_add square (by simpa only [mul_assoc] using linear (2 * _)),
    PMF.HasEx.ex_add (linear 2) (.const _)]
  simp only [PMF.ex_const, PMF.ex_const_mul, PMF.cov]
  ring

/-! ## The covariance is least on the lattice -/

/-- The logarithm of [LRR26, Lemma 3.1]; the quadratic terms cancel by the parallelogram law. -/
private theorem neg_log_div_parallelogram (x y : V) :
    2 * -log (rhoOp T x / rhoOpCoset T L x) + 2 * -log (rhoOp T y / rhoOpCoset T L y) ≤
      2 * -log (rhoOp T 0 / rhoOpCoset T L 0) + -log (rhoOp T (x + y) / rhoOpCoset T L (x + y)) +
        -log (rhoOp T (x - y) / rhoOpCoset T L (x - y)) := by
  have pos := rhoOpCoset_pos h hT
  have masses := log_le_log (mul_pos (pow_pos (pos x) 2) (pow_pos (pos y) 2)) (rhoOpCoset_sq_mul_sq_le h hT x y)
  simp (disch := positivity [pos 0, pos x, pos y, pos (x + y), pos (x - y)]) only [log_mul, log_pow] at masses
  have squares : qf (inv T) (x + y) + qf (inv T) (x - y) = 2 * qf (inv T) x + 2 * qf (inv T) y := by
    rw [sub_eq_add_neg, qf_add_right hT.inv.symm, qf_add_right hT.inv.symm, map_neg, inner_neg_right, qf_neg_right]
    ring
  simp only [neg_log_div h hT, qf_zero_right]
  linear_combination masses - π * squares

/-- [LRR26, Lemma 3.2]: the covariance is least on the lattice itself. -/
theorem cosetVar_zero_le (y a : V) : cosetVar T L 0 a ≤ cosetVar T L y a := by
  obtain ⟨b, rfl⟩ : ∃ b, a = inv T b := ⟨T a, (hT.inv_apply a).symm⟩
  let f (x : V) := -log (rhoOp T x / rhoOpCoset T L x)
  have min : IsMinOn (fun r : ℝ => f (y + r • b) + f (y + r • -b) - 2 * f (0 + r • b)) Set.univ 0 := fun r _ => by
    have := neg_log_div_parallelogram h hT y (r • b)
    simp only [Set.mem_ofPred_eq, f, zero_smul, add_zero, zero_add, sub_zero, smul_neg, ← sub_eq_add_neg]
    linarith
  have second := min.nonneg_of_hasDerivAt_deriv
    (fun r => ((hasDerivAt_neg_log_div h hT y b r).add (hasDerivAt_neg_log_div h hT y (-b) r)).sub
      ((hasDerivAt_neg_log_div h hT 0 b r).const_mul 2))
    (((hasDerivAt_cosetMean h hT y b 0).add (hasDerivAt_cosetMean h hT y (-b) 0)).sub
      ((hasDerivAt_cosetMean h hT 0 b 0).const_mul 2))
  simp only [zero_smul, add_zero, map_neg, cosetVar_neg] at second
  exact le_of_mul_le_mul_left (a := 8 * π ^ 2) (by linarith) (by positivity)

/-- [LRR26, (3.3)], from Lemmas 3.3 and 3.2: if `T⁻¹ Cov(D_{L,T}) T⁻¹ ⪰ c`, then `ρ_T(y) / ρ_T(L + y)` is
`4π²c`-strongly log-concave. -/
theorem strongConvexOn_neg_log_div {c : ℝ} (hc : ∀ a, c * ‖a‖ ^ 2 ≤ cosetVar T L 0 (inv T a)) :
    StrongConvexOn Set.univ (4 * π ^ 2 * c) fun y => -log (rhoOp T y / rhoOpCoset T L y) :=
  strongConvexOn_univ_of_hasDerivAt (f' := fun y a => -(2 * π) * cosetMean T L y (inv T a))
    (f'' := fun y a => 4 * π ^ 2 * cosetVar T L y (inv T a)) (hasDerivAt_neg_log_div h hT) (hasDerivAt_cosetMean h hT)
    fun y a => (mul_assoc ..).trans_le
      (mul_le_mul_of_nonneg_left ((hc a).trans (cosetVar_zero_le h hT y _)) (by positivity))

end

end QL
