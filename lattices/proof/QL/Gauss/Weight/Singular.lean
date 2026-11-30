/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Gauss.Weight.Operator
public import QL.Analysis.Operator.Extend
public import Mathlib.Topology.Semicontinuity.Basic
import QL.Analysis.Operator.Definite

/-! # The Gaussian weight of a positive semidefinite operator

[LRR26, proof of Lemma 3.4] extends `ρ_A` to singular `A ⪰ 0`: it is `exp(-π ⟪x, A⁺x⟫)` on the image of `A` and zero
elsewhere. The variational identity of that proof is the definition here. -/

public section

namespace QL

open Real Operator Filter Topology
open scoped InnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {A B : Op V} {U : Submodule ℝ V} {x : V}

/-- `ρ_A(x) = exp(-π sup_z (2⟪x, z⟫ - ⟪z, A z⟫))` -/
@[expose] noncomputable def rhoSing (A : Op V) (x : V) : ℝ := ⨅ z : V, exp (-π * (2 * ⟪x, z⟫_ℝ - qf A z))

private theorem bddBelow_terms (A : Op V) (x : V) :
    BddBelow (Set.range fun z : V => exp (-π * (2 * ⟪x, z⟫_ℝ - qf A z))) :=
  ⟨0, Set.forall_mem_range.2 fun _ => (exp_pos _).le⟩

private theorem rhoSing_le (A : Op V) (x z : V) : rhoSing A x ≤ exp (-π * (2 * ⟪x, z⟫_ℝ - qf A z)) :=
  ciInf_le (bddBelow_terms A x) z

theorem rhoSing_nonneg (A : Op V) (x : V) : 0 ≤ rhoSing A x := le_ciInf fun _ => (exp_pos _).le

theorem rhoSing_mono (h : A ≤ B) (x : V) : rhoSing A x ≤ rhoSing B x :=
  ciInf_mono (bddBelow_terms A x) fun z =>
    exp_le_exp.2 (mul_le_mul_of_nonpos_left (sub_le_sub_left (qf_mono h z) _) (neg_nonpos.2 pi_pos.le))

theorem rhoSing_zero (h : 0 ≤ A) : rhoSing A 0 = 1 :=
  le_antisymm (by simpa using rhoSing_le A 0 0)
    (le_ciInf fun z => by simpa using mul_nonneg pi_pos.le (qf_nonneg h z))

/-- An infimum of continuous functions of `A`. -/
theorem upperSemicontinuous_rhoSing (x : V) : UpperSemicontinuous fun A : Op V => rhoSing A x :=
  upperSemicontinuous_ciInf (fun A => bddBelow_terms A x) fun _ => Continuous.upperSemicontinuous (by fun_prop)

variable [FiniteDimensional ℝ V]

/-- The supremum is attained at `z = A⁻¹ x`. -/
theorem rhoSing_eq_rhoOp (h : IsPositiveDefinite A) (x : V) : rhoSing A x = rhoOp A x := by
  refine le_antisymm ((rhoSing_le A x (inv A x)).trans_eq ?_) (le_ciInf fun z => ?_)
  · rw [h.qf_inv_apply, ← qf_eq, two_mul, add_sub_cancel_right, rhoOp]
  · exact exp_le_exp.2 (mul_le_mul_of_nonpos_left (sub_le_iff_le_add.2 (h.two_inner_le x z)) (neg_nonpos.2 pi_pos.le))

/-- For `x ∈ U` the terms depend only on the component of `z` in `U`. -/
theorem rhoSing_extend_of_mem {Z : Op U} (h : IsPositiveDefinite Z) (x : U) :
    rhoSing (extend U Z) x = rhoOp Z x := by
  have onto : Function.Surjective U.orthogonalProjectionOnto := fun z =>
    ⟨z, U.orthogonalProjectionOnto_mem_subspace_eq_self z⟩
  rw [← rhoSing_eq_rhoOp h, rhoSing, rhoSing, ← onto.iInf_comp]
  simp only [qf_conj, U.inner_orthogonalProjectionOnto_eq_of_mem_left]

/-- For `x ∉ U` the terms tend to zero along the component of `x` orthogonal to `U`. -/
theorem rhoSing_extend_of_notMem (Z : Op U) (hx : x ∉ U) : rhoSing (extend U Z) x = 0 := by
  set y := Uᗮ.starProjection x
  have y_ne : y ≠ 0 := fun zero => hx (by simpa using Uᗮ.starProjection_apply_eq_zero_iff.1 zero)
  have inner_eq : ⟪x, y⟫_ℝ = ‖y‖ ^ 2 := by
    rw [real_inner_comm]
    exact Uᗮ.re_inner_starProjection_eq_normSq x
  have proj_eq : U.orthogonalProjectionOnto y = 0 :=
    Submodule.orthogonalProjectionOnto_eq_zero_iff.2 (Uᗮ.starProjection_apply_mem x)
  have along (t : ℝ) : rhoSing (extend U Z) x ≤ exp (-(2 * π * ‖y‖ ^ 2 * t)) := by
    refine (rhoSing_le _ x (t • y)).trans_eq (congrArg exp ?_)
    rw [qf_conj, map_smul, proj_eq, smul_zero, qf_zero_right, inner_smul_right, inner_eq]
    ring
  have vanish : Tendsto (fun t : ℝ => exp (-(2 * π * ‖y‖ ^ 2 * t))) atTop (𝓝 0) :=
    tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop (by positivity))
  exact le_antisymm (ge_of_tendsto' vanish along) (rhoSing_nonneg _ x)

theorem rhoSing_le_gaussianWeight {t : ℝ} (ht : 0 < t) (h : A ≤ t • (1 : Op V)) (x : V) :
    rhoSing A x ≤ gaussianWeight √t x := by
  rw [← rhoOp_smul_one (sqrt_pos.2 ht).ne', sq_sqrt ht.le, ← rhoSing_eq_rhoOp (pos_smul_one ht)]
  exact rhoSing_mono h x

end QL
