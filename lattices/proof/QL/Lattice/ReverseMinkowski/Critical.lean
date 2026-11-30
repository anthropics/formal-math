/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Lattice.Gauss.Op.Covariance
import QL.Gauss.Family.Sum
import QL.Analysis.Calculus.Line
import QL.Analysis.Operator.Extend

/-! # The condition of first order at a maximum of the potential

[LRR26, (3.8)]. It is enough to vary `A` in the directions `a aᵀ`. -/

public section

namespace QL.ReverseMinkowski

open Real Operator Euclid Filter Topology InnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {L : Submodule ℤ V} {A H : Op V}

/-- A small symmetric change keeps an operator positive definite. -/
private theorem eventually_isPositiveDefinite (hA : IsPositiveDefinite A) (hH : H.IsSymmetric) :
    ∀ᶠ t : ℝ in 𝓝 0, IsPositiveDefinite (A + t • H) := by
  obtain ⟨δ, hδ, le⟩ := hA.exists_smul_one_le
  have small : ∀ᶠ t : ℝ in 𝓝 0, ‖t • H‖ < δ :=
    (continuous_id.smul continuous_const).norm.continuousAt.eventually_lt_const (by simpa using hδ)
  refine small.mono fun t ht => .of_qf (hA.symm.add (smul_symm hH t)) fun x hx => ?_
  have main : δ * ‖x‖ ^ 2 ≤ qf A x := by simpa using qf_mono le x
  have change : ‖t • H‖ * ‖x‖ ^ 2 < δ * ‖x‖ ^ 2 := by gcongr
  rw [qf_add]
  linarith [(abs_le.1 (abs_qf_le (t • H) x)).1]

/-- The derivative of `(A + tH)⁻¹` at `t = 0` is `-A⁻¹ H A⁻¹`. -/
private theorem hasDerivAt_qf_inv (hA : IsPositiveDefinite A) (H : Op V) (x : V) :
    HasDerivAt (fun t : ℝ => qf (inv (A + t • H)) x) (-qf H (inv A x)) 0 := by
  have inverse := (hasFDerivAt_ringInverse (𝕜 := ℝ) hA.isUnit.unit).comp_hasDerivAt_of_eq 0 (hasDerivAt_line A H 0)
    (by simp)
  refine ((formL x x).hasFDerivAt.comp_hasDerivAt 0 inverse).congr_deriv ?_
  simpa [qf_eq, ← Ring.inverse_of_isUnit hA.isUnit] using (hA.inv.symm x _).symm

omit [FiniteDimensional ℝ V] in
/-- The discrete Gaussian on a lattice is centered, so that the variance is the second moment. -/
private theorem cosetVar_zero_eq (summable : GaussSummable fun v : L => qf (inv A) v) (a : V) :
    cosetVar A L 0 a = (gaussianLaw fun v : L => qf (inv A) v).expectation fun v => ⟪(v : V), a⟫_ℝ ^ 2 := by
  have odd : ∑' v : L, exp (-π * qf (inv A) v) * ⟪(v : V), a⟫_ℝ = 0 := by
    rw [← self_eq_neg, ← tsum_neg, ← (Equiv.neg L).tsum_eq]
    simp
  simp only [cosetVar, latticeLawOp, PMF.cov, neg_zero, sub_zero, ex_gaussianLaw summable, odd, zero_div, mul_zero, sq]

/-- The derivative of `log ρ_A(L)` in the direction `a aᵀ`, term by term. -/
private theorem hasDerivAt_log_rhoOpCoset (h : IsDiscreteLattice L) (hA : IsPositiveDefinite A) (a : V) :
    HasDerivAt (fun t : ℝ => log (rhoOpCoset (A + t • rankOne ℝ a a) L 0)) (π * cosetVar A L 0 (inv A a)) 0 := by
  have path : ContDiffAt ℝ 1 (fun t : ℝ => inv (A + t • rankOne ℝ a a)) 0 :=
    ContDiffAt.comp (g := inv) (0 : ℝ) (by simpa using hA.contDiffAt_inv.of_le (m := 1) (mod_cast le_top))
      (by fun_prop)
  have family : GaussFamily 1 (fun t : ℝ => qf (inv (A + t • rankOne ℝ a a))) 0 :=
    (IsPositiveDefinite.gaussFamily (by simpa using hA.inv)).comp path
  have termwise := family.hasDerivAt_log_gaussianSum h.gaussPoints (hasDerivAt_qf_inv hA _)
  have adjoint (v : V) : ⟪a, inv A v⟫_ℝ = ⟪v, inv A a⟫_ℝ := (hA.inv.symm a v).symm.trans (real_inner_comm ..)
  rw [cosetVar_zero_eq (by simpa using gaussSummable_qf h hA.inv 0)]
  simpa [rhoOpCoset, rhoOp, gaussianSum, PMF.ex_neg, adjoint] using termwise

/-- [LRR26, (3.8)]: `A⁻¹ Cov(D_{L,A}) A⁻¹ = (Φ_L(A) / π) Id` at a positive definite maximum. -/
theorem cosetVar_eq_of_isMax (h : IsDiscreteLattice L) (hA : IsPositiveDefinite A)
    (max : ∀ B, IsPositiveDefinite B → log (rhoOpCoset B L 0) / tr B ≤ log (rhoOpCoset A L 0) / tr A) (a : V) :
    π * cosetVar A L 0 (inv A a) = log (rhoOpCoset A L 0) / tr A * ‖a‖ ^ 2 := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp [cosetVar, PMF.cov]
  have tr_ne : tr A ≠ 0 := (tr_pos hA.nonneg fun zero => (hA.qf_pos ha).ne' (zero ▸ qf_zero a)).ne'
  have trace : HasDerivAt (fun t : ℝ => tr (A + t • rankOne ℝ a a)) (‖a‖ ^ 2) 0 :=
    (tr.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_line A (rankOne ℝ a a) 0)).congr_deriv
      (by rw [← qf_one, ← tr_rankOne_mul, mul_one])
  have quotient := (hasDerivAt_log_rhoOpCoset h hA a).div trace (by simpa using tr_ne)
  have localMax :
      IsLocalMax (fun t : ℝ => log (rhoOpCoset (A + t • rankOne ℝ a a) L 0) / tr (A + t • rankOne ℝ a a)) 0 :=
    (eventually_isPositiveDefinite hA (symm_of_nonneg (rankOne_nonneg a))).mono fun t ht => by
      simpa only [zero_smul, add_zero] using max _ ht
  have critical := localMax.hasDerivAt_eq_zero quotient
  simp only [zero_smul, add_zero] at critical
  field_simp at critical ⊢
  linarith

/-- A lattice whose discrete Gaussian has a positive definite covariance has full rank. -/
theorem linearSpan_eq_top_of_cosetVar_pos (pos : ∀ a ≠ 0, 0 < cosetVar A L 0 a) : linearSpan L = ⊤ := by
  refine Submodule.orthogonal_eq_bot_iff.1 ((Submodule.eq_bot_iff _).2 fun a ha => by_contra fun ne => ?_)
  have zero (v : L) : ⟪(v : V), a⟫_ℝ = 0 := ha v (Submodule.subset_span v.2)
  simpa [cosetVar, PMF.cov, zero] using pos a ne

end QL.ReverseMinkowski
