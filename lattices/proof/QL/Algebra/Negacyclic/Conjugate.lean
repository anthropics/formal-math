/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Algebra.Negacyclic.Product

/-! # The conjugation `ζ ↦ ζ⁻¹` of `S[X]/(X^N + 1)` -/

public section

namespace QL.Negacyclic

open Matrix

variable {S T ι : Type} [CommRing S] [CommRing T] {N : ℕ} [NeZero N]

theorem conjugate_zeta_mul : conjugate (zeta S N) * zeta S N = 1 := by
  have := NeZero.pos N
  rw [conjugate, eval_zeta, ← pow_succ, show 2 * N - 1 + 1 = N * 2 by omega, pow_mul, zeta_pow_card, neg_one_sq]

@[simp] theorem coefficients_conjugate (a : Negacyclic S N) (j : Fin N) :
    coefficients (conjugate a) j = if j = 0 then coefficients a 0 else -coefficients a (-j) := by
  have h (l : Fin N) :
      conjugate (zeta S N ^ (l : ℕ)) = (if l = 0 then 1 else -1 : S) • zeta S N ^ ((-l : Fin N) : ℕ) := by
    refine left_inv_eq_right_inv (a := zeta S N ^ (l : ℕ)) (by rw [map_pow, ← mul_pow, conjugate_zeta_mul, one_pow]) ?_
    split_ifs with h
    · simp [h]
    · rw [mul_smul_comm, ← pow_add, Fin.val_neg, ite_eq_right h, Nat.add_sub_cancel' l.2.le, zeta_pow_card]
      simp
  conv_lhs => rw [eq_sum a]
  simp only [map_sum, map_smul, h, coefficients_zeta_pow, Finset.sum_apply]
  rw [Finset.sum_eq_single (-j) (fun l _ hl => ?_) (by simp)]
  · by_cases h : j = 0 <;> simp [h]
  · have : j ≠ -l := fun e => hl (by rw [e, neg_neg])
    split_ifs <;> simp [this]

theorem conjCoef_apply {α : Type} [Neg α] (c : Fin N → α) (j : Fin N) :
    conjCoef c j = if j = 0 then c 0 else -c (-j) := by
  by_cases h : j = 0
  · simp [conjCoef, h]
  · rw [conjCoef, dite_eq_right (by simpa using h), ite_eq_right h]
    exact congrArg (-c ·) (Fin.ext (by rw [Fin.val_neg, ite_eq_right h]))

theorem ofCoefficients_conjCoef (c : Fin N → S) : ofCoefficients (conjCoef c) = conjugate (ofCoefficients c) := by
  ext j
  simp [conjCoef_apply]

/-- `f ↦ f̄` is its own inverse. -/
@[simp] theorem conjugate_conjugate (a : Negacyclic S N) : conjugate (conjugate a) = a := by
  ext j
  by_cases h : j = 0 <;> simp [h]

theorem map_conjugate (f : S →+* T) (a : Negacyclic S N) : map f (conjugate a) = conjugate (map f a) := by
  ext j
  by_cases h : j = 0 <;> simp [h]

/-- The inner product of the vectors of coefficients of `a` and `b` is the constant coefficient of `a b̄`. -/
theorem coefficients_mul_conjugate_zero (a b : Negacyclic S N) :
    coefficients (a * conjugate b) 0 = ∑ j, coefficients a j * coefficients b j := by
  rw [coefficients_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : j = 0 <;> simp [h]

/-- The matrix of the conjugate is the transpose. -/
theorem rot_conjugate (a : Negacyclic S N) : rot (conjugate a) = (rot a)ᵀ := by
  have entry (b : Negacyclic S N) (j : Fin N) :
      coefficients b j = coefficients (b * conjugate (zeta S N ^ (j : ℕ))) 0 := by
    simp [coefficients_mul_conjugate_zero, coefficients_zeta_pow, Pi.single_apply, -map_pow]
  ext j l
  rw [transpose_apply, rot_eq, rot_eq, entry, entry _ l, ← conjugate_conjugate (a * _ * _), coefficients_conjugate,
    ite_eq_left rfl]
  simp only [map_mul, conjugate_conjugate, mul_right_comm]

theorem expand_scalar_conjugate [Fintype ι] [DecidableEq ι] (a : Negacyclic S N) :
    expand (scalar ι (conjugate a)) = (expand (scalar ι a))ᵀ := by
  ext p l
  by_cases h : p.1 = l.1 <;> simp [expand_apply, rot_conjugate, h, eq_comm]

/-- The dual of `R` with respect to the trace form of `K / ℚ` is `R^∨ = (1/n) R`. -/
theorem trace_dual_iff {n : ℕ} [NeZero n] (x : Negacyclic ℚ n) :
    (∀ y, ∃ z : ℤ, Algebra.trace ℚ (Negacyclic ℚ n) (x * toRat y) = z) ↔ ∃ y, (n : Negacyclic ℚ n) * x = toRat y := by
  simp only [trace_eq, ← coefficients_natCast_mul, ← mul_assoc]
  refine ⟨fun h => ?_, fun ⟨y, e⟩ z => ⟨_, by rw [e, ← map_mul, coefficients_map, eq_intCast]⟩⟩
  choose z hz using fun i : Fin n => h (conjugate (zeta ℤ n ^ (i : ℕ)))
  refine ⟨ofCoefficients z, ext fun i => ?_⟩
  simpa [map_conjugate, coefficients_mul_conjugate_zero, coefficients_zeta_pow, Pi.single_apply, -map_pow] using hz i

end QL.Negacyclic
