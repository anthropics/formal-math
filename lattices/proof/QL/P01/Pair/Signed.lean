/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.Pair.Basic
import QL.LinAlg.Matrix.Dot

/-! # The isometries of `ℤ^m` are the signed permutation matrices (Theorem 31.1, Corollary 42.6 (a)) -/

public section

namespace QL.Pair

open Matrix

variable {m : ℕ}

/-- The signed permutation matrix of `u_i ↦ (-1)^(a_i) u'_(σ i)`. -/
@[expose] def signedMat (R : Type) [Ring R] (σ : Equiv.Perm (Fin m)) (a : Fin m → Fin 2) : Matrix (Fin m) (Fin m) R :=
  of fun k i => if k = σ i then (-1) ^ (a i : ℕ) else 0

theorem neg_one_pow_mul_self {R : Type} [Ring R] (n : ℕ) : (-1 : R) ^ n * (-1) ^ n = 1 := by
  rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]

theorem map_signedMat (R : Type) [Ring R] (σ : Equiv.Perm (Fin m)) (a) :
    (signedMat ℤ σ a).map Int.cast = signedMat R σ a := by
  ext
  simp [signedMat]

theorem transpose_mul_signedMat (R : Type) [CommRing R] (σ : Equiv.Perm (Fin m)) (a) :
    (signedMat R σ a)ᵀ * signedMat R σ a = 1 := by
  ext i j
  by_cases h : i = j <;> simp [signedMat, mul_apply, one_apply, h, neg_one_pow_mul_self, eq_comm]

theorem isIsometry_std_iff {A : Matrix (Fin m) (Fin m) ℚ} :
    IsIsometry 1 ℤ^m 1 ℤ^m A ↔ ∃ σ a, A = signedMat ℚ σ a := by
  constructor
  · intro h
    choose z hz using fun i => mem_integerVectors_iff_ratV.1 (h.mulVec_mem (single_mem_integerVectors i))
    have column (i k) : A k i = z i k := by simpa using (congrFun (hz i) k).symm
    have orthonormal (i j) : z i ⬝ᵥ z j = if i = j then 1 else 0 := by
      have entry : (Aᵀ * A) i j = if i = j then 1 else 0 := by rw [← one_apply, ← h.form, Matrix.mul_one]
      simp only [mul_apply, transpose_apply, column] at entry
      exact_mod_cast entry
    choose σ unit zero using fun i => Int.exists_unit_entry ((orthonormal i i).trans (ite_eq_left rfl))
    have ne_zero (i) : z i (σ i) ≠ 0 := left_ne_zero_of_mul_eq_one (unit i)
    have injective : σ.Injective := fun i j same => by_contra fun ne => by
      have product : z i ⬝ᵥ z j = z i (σ i) * z j (σ j) := by
        rw [← same]
        exact Finset.sum_eq_single (σ i) (fun l _ hl => by rw [zero i l hl, zero_mul]) (by simp)
      exact mul_ne_zero (ne_zero i) (ne_zero j) (product.symm.trans ((orthonormal i j).trans (ite_eq_right ne)))
    refine ⟨.ofBijective σ injective.bijective_of_finite, fun i => if z i (σ i) = 1 then 0 else 1, ?_⟩
    ext k i
    rcases eq_or_ne k (σ i) with rfl | hk
    · rcases mul_self_eq_one_iff.1 (unit i) with sign | sign <;> simp [signedMat, column, sign]
    · simp [signedMat, column, hk, zero i k hk]
  · rintro ⟨σ, a, rfl⟩
    refine ⟨by rw [Matrix.mul_one, transpose_mul_signedMat], ?_⟩
    rw [← map_signedMat]
    exact act_std_iff.2 (.of_mul_eq_one_right _ (transpose_mul_signedMat ℤ σ a))

end QL.Pair
