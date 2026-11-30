/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.RingTheory.Discriminant
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.Etale.Field
import Mathlib.Algebra.Algebra.Hom.Rat
import QL.LinAlg.Field.Rank
import QL.Algebra.Basis.Eigenvalue
import QL.LinAlg.Matrix.Inverse

/-! # Reduced `ℚ`-algebras of finite dimension: products of number fields

Traces, norms and characteristic polynomials are read off the ring homomorphisms `K → ℂ`; there are `dim K` of them. -/

public section

namespace QL

open Module Matrix Polynomial
open scoped TensorProduct

variable {K ι : Type} [CommRing K] [Algebra ℚ K] [Module.Finite ℚ K]

instance : Finite (K →+* ℂ) := .of_equiv _ (RingHom.equivRatAlgHom (R := K) (S := ℂ)).symm

variable [Fintype ι] (b : Basis ι ℚ K)

/-- The matrix of the values `ψ(b_j)`. -/
private noncomputable def values : Matrix (K →+* ℂ) ι ℂ := of fun ψ j => ψ (b j)

variable [Fintype (K →+* ℂ)]

omit [Module.Finite ℚ K] in
private theorem linearIndependent_row : LinearIndependent ℂ (values b).row := by
  have dedekind := (linearIndependent_monoidHom K ℂ).comp (fun ψ : K →+* ℂ => ψ.toMonoidHom)
    RingHom.coe_monoidHom_injective
  refine Fintype.linearIndependent_iff.2 fun c hc => Fintype.linearIndependent_iff.1 dedekind c (funext fun x => ?_)
  have on_basis (j) : ∑ ψ, c ψ * ψ (b j) = 0 := by simpa [values] using congrFun hc j
  calc (∑ ψ, c ψ • (ψ : K → ℂ)) x = ∑ ψ, c ψ * ∑ j, (b.repr x j : ℂ) * ψ (b j) :=
        (Finset.sum_apply ..).trans (Finset.sum_congr rfl fun ψ _ => congrArg _ (map_eq_sum_repr b ψ.toRatAlgHom x))
    _ = ∑ j, (b.repr x j : ℂ) * ∑ ψ, c ψ * ψ (b j) := by
        simp only [Finset.mul_sum, mul_left_comm]
        exact Finset.sum_comm
    _ = 0 := by simp [on_basis]

variable [IsReduced K]

omit [Fintype (K →+* ℂ)] in
/-- The ring `ℂ ⊗ K` is a product of copies of `ℂ`. -/
private theorem linearIndependent_col : LinearIndependent ℂ (values b).col := by
  have : IsArtinianRing K := .of_finite ℚ K
  let _ (m : MaximalSpectrum K) : Field (K ⧸ m.asIdeal) := Ideal.Quotient.field m.asIdeal
  have := (Algebra.FormallyEtale.iff_exists_algEquiv_prod ℚ K).2 ⟨MaximalSpectrum K, inferInstance, _, inferInstance,
    inferInstance, (IsArtinianRing.equivPi K).restrictScalars ℚ, fun _ => inferInstance⟩
  let e := Algebra.FormallyEtale.equivPiOfIsSepClosed ℂ (ℂ ⊗[ℚ] K)
  refine Fintype.linearIndependent_iff.2 fun c hc =>
    Fintype.linearIndependent_iff.1 (b.baseChange ℂ).linearIndependent c (e.injective (funext fun p => ?_))
  let ψ : K →+* ℂ := ((Pi.evalRingHom _ p).comp e.toRingEquiv.toRingHom).comp
    (Algebra.TensorProduct.includeRight : K →ₐ[ℚ] ℂ ⊗[ℚ] K).toRingHom
  simpa [values, ψ] using congrFun hc ψ

include b in
private theorem card_eq_card : Fintype.card (K →+* ℂ) = Fintype.card ι :=
  (rank_eq_card_iff_row.2 (linearIndependent_row b)).symm.trans (rank_eq_card_iff_col.2 (linearIndependent_col b))

variable (K) in
theorem card_ringHom : Fintype.card (K →+* ℂ) = finrank ℚ K :=
  (card_eq_card (finBasis ℚ K)).trans (Fintype.card_fin _)

variable [DecidableEq ι]

/-- The eigenvalues of the multiplication by `x` are the numbers `ψ x`. -/
theorem charpoly_eq_prod_hom (x : K) :
    (Algebra.leftMulMatrix b x).charpoly.map (algebraMap ℚ ℂ) = ∏ ψ : K →+* ℂ, (X - C (ψ x)) :=
  charpoly_leftMulMatrix_eq_prod b (ψ := RingHom.toRatAlgHom) (card_eq_card b) (linearIndependent_col b) x

theorem trace_eq_sum_hom (x : K) : (Algebra.trace ℚ K x : ℂ) = ∑ ψ : K →+* ℂ, ψ x :=
  have b := finBasis ℚ K
  trace_eq_sum_of_indep b (ψ := RingHom.toRatAlgHom) (card_eq_card b) (linearIndependent_col b) x

theorem norm_eq_prod_hom (x : K) : (Algebra.norm ℚ x : ℂ) = ∏ ψ : K →+* ℂ, ψ x :=
  have b := finBasis ℚ K
  norm_eq_prod_of_indep b (ψ := RingHom.toRatAlgHom) (card_eq_card b) (linearIndependent_col b) x

omit [Fintype (K →+* ℂ)]

/-- The matrix of the trace form is `Vᵀ V` for the matrix `V` of the values. -/
theorem isUnit_det_traceMatrix : IsUnit (Algebra.traceMatrix ℚ b).det := by
  have := Fintype.ofFinite (K →+* ℂ)
  have gram : (Algebra.traceMatrix ℚ b).map (algebraMap ℚ ℂ) = (values b)ᵀ * values b := by
    ext i j
    simp [trace_eq_sum_hom, values, mul_apply]
  obtain ⟨Q, left⟩ := exists_mul_eq_one_of_col (linearIndependent_col b)
  classical
  have right := (mul_eq_one_comm_of_card_eq _ _ _ (card_eq_card b).symm).1 left
  have unit := isUnit_det_of_left_inverse (A := (values b)ᵀ * values b) (B := Q * Qᵀ) (by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Qᵀ, ← transpose_mul, right, transpose_one, Matrix.one_mul, left])
  rw [← gram, ← RingHom.mapMatrix_apply, ← RingHom.map_det] at unit
  exact .mk0 _ ((_root_.map_ne_zero _).1 unit.ne_zero)

theorem equivFun_eq_inv_mulVec (x : K) :
    b.equivFun x = (Algebra.traceMatrix ℚ b)⁻¹ *ᵥ fun j => Algebra.trace ℚ K (x * b j) := by
  rw [← Algebra.traceMatrix_of_basis_mulVec, inv_mulVec_cancel _ (isUnit_det_traceMatrix b)]

/-- The homomorphisms separate the points (LS19, Lemma 3.1). -/
theorem ext_hom {x y : K} (h : ∀ ψ : K →+* ℂ, ψ x = ψ y) : x = y := by
  rw [← sub_eq_zero]
  let b := finBasis ℚ K
  have coords := Fintype.linearIndependent_iff.1 (linearIndependent_col b) (fun j => b.repr (x - y) j)
    (funext fun ψ => by
      rw [Finset.sum_apply]
      exact (map_eq_sum_repr b ψ.toRatAlgHom (x - y)).symm.trans (by simp [h ψ]))
  exact b.ext_elem fun j => by simpa [-map_sub] using coords j

theorem isUnit_iff_forall_map_ne_zero {x : K} : IsUnit x ↔ ∀ ψ : K →+* ℂ, ψ x ≠ 0 := by
  refine ⟨fun h ψ => (h.map ψ).ne_zero, fun h => ?_⟩
  have : IsArtinianRing K := .of_finite ℚ K
  rw [IsArtinianRing.isUnit_iff_mem_nonZeroDivisors, mem_nonZeroDivisors_iff_right]
  exact fun y hy => ext_hom fun ψ => by simpa [h ψ] using congrArg ψ hy

end QL
