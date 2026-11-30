/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import QL.Tactic.Small
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-! # The change of a family of vectors by a matrix -/

public section

namespace Matrix

open Submodule

variable {R M N ι κ μ : Type*} [Fintype ι]

section Semiring

variable [Semiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]

/-- The vectors whose coordinates in the family `b` are the rows of `U`. -/
@[expose] def comb (U : Matrix κ ι R) (b : ι → M) : κ → M := fun k => Fintype.linearCombination R b (U k)

variable (U : Matrix κ ι R) (b : ι → M)

theorem comb_apply (k) : U.comb b k = ∑ i, U k i • b i := rfl

@[simp] theorem one_comb [DecidableEq ι] : (1 : Matrix ι ι R).comb b = b := by
  ext
  simp [comb_apply, one_apply]

theorem sum_smul_comb [Fintype κ] (x : κ → R) : ∑ k, x k • U.comb b k = ∑ i, (x ᵥ* U) i • b i := by
  simp only [comb_apply, vecMul, dotProduct, Finset.smul_sum, Finset.sum_smul, mul_smul]
  exact Finset.sum_comm

theorem mul_comb [Fintype κ] (T : Matrix μ κ R) : (T * U).comb b = T.comb (U.comb b) :=
  funext fun k => (sum_smul_comb U b (T k)).symm

theorem map_comb (f : M →ₗ[R] N) (k) : f (U.comb b k) = U.comb (f ∘ b) k := by simp [comb_apply]

theorem comb_row (A : Matrix ι μ R) : U.comb A.row = (U * A).row := by
  ext
  simp [comb_apply, mul_apply]

theorem comb_mem_span (k) : U.comb b k ∈ span R (Set.range b) :=
  sum_mem fun i _ => smul_mem _ _ (subset_span ⟨i, rfl⟩)

theorem span_comb_le : span R (Set.range (U.comb b)) ≤ span R (Set.range b) :=
  span_le.2 (Set.range_subset_iff.2 (comb_mem_span U b))

variable {U b}

/-- Vectors in the span of `b` are given by a matrix. -/
theorem exists_comb_eq {c : κ → M} (h : ∀ k, c k ∈ span R (Set.range b)) : ∃ U : Matrix κ ι R, U.comb b = c := by
  choose U hU using fun k => (mem_span_range_iff_exists_fun R).1 (h k)
  exact ⟨of U, funext hU⟩

theorem span_le_span_iff_comb {c : κ → M} :
    span R (Set.range c) ≤ span R (Set.range b) ↔ ∃ U : Matrix κ ι R, U.comb b = c :=
  ⟨fun h => exists_comb_eq fun k => h (subset_span ⟨k, rfl⟩), fun ⟨U, e⟩ => e ▸ span_comb_le U b⟩

theorem comb_left_injective (hb : LinearIndependent R b) : Function.Injective fun U : Matrix κ ι R => U.comb b :=
  fun _ _ h => Matrix.ext fun k => congrFun (hb.fintypeLinearCombination_injective (congrFun h k))

end Semiring

variable [CommRing R] [AddCommGroup M] [Module R M] {b c : ι → M}

theorem transpose_comb_col (U : Matrix ι κ R) (A : Matrix μ ι R) : Uᵀ.comb A.col = (A * U).col := by
  ext
  simp [comb_apply, mul_apply, mul_comm]

theorem map_intCast_comb (U : Matrix κ ι ℤ) (b : ι → M) : (U.map (Int.castRingHom R)).comb b = U.comb b := by
  ext
  simp [comb_apply, Int.cast_smul_eq_zsmul]

/-- Independent combinations of independent vectors are independent. -/
theorem linearIndependent_comb [Fintype κ] {U : Matrix κ ι R} (hU : LinearIndependent R U.row)
    (h : LinearIndependent R b) : LinearIndependent R (U.comb b) :=
  Fintype.linearIndependent_iff.2 fun _ hx => congrFun <| vecMul_injective_iff.2 hU
    ((funext (Fintype.linearIndependent_iff.1 h _ ((sum_smul_comb ..).symm.trans hx))).trans (zero_vecMul U).symm)

variable [DecidableEq ι] {U : Matrix ι ι R}

/-- The coefficients of independent combinations form a regular matrix. -/
theorem det_ne_zero_of_linearIndependent_comb [IsDomain R] (h : LinearIndependent R (U.comb b)) : U.det ≠ 0 :=
  fun zero =>
    have ⟨z, ne, hz⟩ := exists_vecMul_eq_zero_iff.2 zero
    ne (funext (Fintype.linearIndependent_iff.1 h z (by simp [sum_smul_comb, hz])))

/-- A basis and a family that generate the same module differ by an invertible matrix. -/
theorem exists_isUnit_comb_eq (hc : LinearIndependent R c) (h : span R (Set.range c) = span R (Set.range b)) :
    ∃ U : Matrix ι ι R, IsUnit U.det ∧ U.comb b = c := by
  obtain ⟨U, hU⟩ := span_le_span_iff_comb.1 h.le
  obtain ⟨V, hV⟩ := span_le_span_iff_comb.1 h.ge
  have inverse : U * V = 1 := comb_left_injective hc (by simp only [mul_comb, hV, hU, one_comb])
  exact ⟨U, isUnit_det_of_right_inverse inverse, hU⟩

variable (hU : IsUnit U.det)
include hU

theorem inv_comb_comb (b : ι → M) : U⁻¹.comb (U.comb b) = b := by rw [← mul_comb, nonsing_inv_mul U hU, one_comb]

/-- An invertible change of the generators keeps the span, … -/
theorem span_comb_of_isUnit (b : ι → M) : span R (Set.range (U.comb b)) = span R (Set.range b) :=
  (span_comb_le U b).antisymm (span_le_span_iff_comb.2 ⟨_, inv_comb_comb hU b⟩)

/-- … and linear independence. -/
theorem linearIndependent_comb_of_isUnit (h : LinearIndependent R b) : LinearIndependent R (U.comb b) :=
  linearIndependent_comb (linearIndependent_rows_of_isUnit ((isUnit_iff_isUnit_det U).2 hU)) h

end Matrix
