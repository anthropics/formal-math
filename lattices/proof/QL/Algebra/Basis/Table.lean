/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.RingTheory.Trace.Defs
import QL.LinAlg.Matrix.Inverse

/-! # Products, inverses and traces in an algebra, from its multiplication table -/

public section

namespace QL

open Module Matrix

variable {R K ι : Type} [CommRing R] [CommRing K] [Algebra R K] [Fintype ι] [DecidableEq ι] (b : Basis ι R K)

omit [DecidableEq ι] in
theorem equivFun_natCast_mul (d : ℕ) (x : K) (i) : b.equivFun (d * x) i = d * b.equivFun x i := by
  rw [← nsmul_eq_mul, map_nsmul, Pi.smul_apply, nsmul_eq_mul]

theorem equivFun_mul (x y : K) : b.equivFun (x * y) = Algebra.leftMulMatrix b x *ᵥ b.equivFun y :=
  (Algebra.leftMulMatrix_mulVec_repr b x y).symm

theorem leftMulMatrix_eq_table (x : K) (l j) :
    Algebra.leftMulMatrix b x l j = b.equivFun x ⬝ᵥ fun k => b.equivFun (b k * b j) l := by
  conv_lhs => rw [Algebra.leftMulMatrix_eq_repr_mul, ← b.sum_equivFun x]
  simp only [Finset.sum_mul, smul_mul_assoc, map_sum, map_smul]
  simp [dotProduct]

theorem isUnit_leftMulMatrix {x : K} : IsUnit (Algebra.leftMulMatrix b x) ↔ IsUnit x := by
  refine ⟨fun h => ?_, fun h => h.map _⟩
  obtain ⟨v, hv⟩ := mulVec_surjective_iff_isUnit.2 h (b.equivFun 1)
  exact .of_mul_eq_one (b.equivFun.symm v) (b.equivFun.injective (by rwa [equivFun_mul, b.equivFun.apply_symm_apply]))

/-- The inverse, which is zero for a non-unit. -/
theorem equivFun_inverse (x : K) : b.equivFun (Ring.inverse x) = (Algebra.leftMulMatrix b x)⁻¹ *ᵥ b.equivFun 1 := by
  rw [← map_ringInverse _ (isUnit_leftMulMatrix b).1, ← equivFun_mul, mul_one]

theorem trace_eq_table (x : K) :
    Algebra.trace R K x = ∑ l, b.equivFun x l * ∑ m, b.equivFun (b l * b m) m := by
  rw [Algebra.trace_eq_matrix_trace b]
  simp only [Matrix.trace, diag, leftMulMatrix_eq_table, dotProduct, Finset.mul_sum]
  exact Finset.sum_comm

end QL
