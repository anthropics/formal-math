/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Cited.PRS17
public import QL.Algo.Draw.Laws
public import QL.Data.Real.Closure
public import QL.Cited.Reg09.Classical.Basic
public import QL.Lattice.Euclid.Integer.Columns
public import QL.Algo.Problems.NonAdaptive
public import QL.Lattice.Ideal.Gauss
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
public import Mathlib.LinearAlgebra.Lagrange
public import QL.Algo.Field.Given.Place
public import Mathlib.Data.Nat.Nth
public import QL.Run.Party.Texts.Lines
public import QL.Close.Party.Next
public import QLStatement.Base.Tie.Given.Copies
public import Mathlib.NumberTheory.NumberField.Completion.InfinitePlace
import QL.NumberField.Real.Span

/-! # The algebra `K_ℝ` is `K ⊗ ℝ` -/

public section

namespace QL.NumberFields

open NumberField Module MeasureTheory QL.NumberFields
open scoped TensorProduct

variable {K : Type} [Field K] [NumberField K]

/-! ## The space `K_ℝ` -/

/-- PAPER. P01 Definition 29.1: `K_ℝ` is `K ⊗_ℚ ℝ`, and the norms are `‖x‖² = ∑_σ |σ(x)|²` and `‖x‖_∞ = max_σ
|σ(x)|`. -/
theorem exists_tensor_equiv : ∃ e : K ⊗[ℚ] ℝ ≃ₐ[K] RealAlgebra K, (∀ x r, e (x ⊗ₜ r) = r • ι₀ x) ∧
    ∀ y, ‖e y‖ ^ 2 = ∑ σ : K →+* ℂ, ‖extendEmb σ y‖ ^ 2 ∧ (e y).sup = ⨆ σ : K →+* ℂ, ‖extendEmb σ y‖ := by
  let : Algebra ℚ (RealAlgebra K) := ((algebraMap ℝ (RealAlgebra K)).comp (algebraMap ℚ ℝ)).toAlgebra
  have : IsScalarTower ℚ ℝ (RealAlgebra K) := .of_algebraMap_eq' rfl
  have : IsScalarTower ℚ K (RealAlgebra K) := .of_algebraMap_eq' (RingHom.ext_rat ..)
  let f : ℝ ⊗[ℚ] K →ₐ[ℝ] RealAlgebra K :=
    Algebra.TensorProduct.lift (Algebra.ofId ..) (IsScalarTower.toAlgHom ℚ K _) fun _ _ => .all ..
  let b := finBasis ℚ K
  let β := Basis.mk (linearIndependent_emb.2 b.linearIndependent) (span_emb_basis b).ge
  have basis_to_basis : f.toLinearMap = (Algebra.TensorProduct.basis ℝ b).equiv β (.refl _) :=
    (Algebra.TensorProduct.basis ℝ b).ext fun i => by
      rw [LinearEquiv.coe_coe, Basis.equiv_apply]
      simp [f, β]
  have bijective : Function.Bijective f := by
    change Function.Bijective f.toLinearMap
    exact basis_to_basis ▸ LinearEquiv.bijective _
  let e := (Algebra.TensorProduct.comm ℚ K ℝ).toRingEquiv.trans (AlgEquiv.ofBijective f bijective).toRingEquiv
  have pure (x : K) (r : ℝ) : e (x ⊗ₜ r) = r • ι₀ x := by simp [e, f, Algebra.smul_def]
  have component (σ : K →+* ℂ) (y) : (e y).ev σ = extendEmb σ y := by
    induction y with
    | tmul x r => simp [pure, extendEmb, mul_comm]
    | add x y hx hy => simp [hx, hy]
  refine ⟨.ofRingEquiv (f := e) fun x => (pure x 1).trans (one_smul ..), pure, fun y => ⟨?_, ?_⟩⟩
  · simp only [← component]
    exact (e y).norm_sq_eq_sum_ev
  · simp only [← component, RealAlgebra.norm_ev]
    have onto : Function.Surjective (InfinitePlace.mk (K := K)) := fun v => ⟨_, v.mk_embedding⟩
    exact (onto.iSup_comp fun v => ‖(e y).at v‖).symm

end QL.NumberFields
