/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.RingTheory.Ideal.Span
public import QL.Tactic.Num.Sign
import Mathlib.RingTheory.Ideal.Operations
import QL.Comb.Sums

/-! # Dot products and the entries of the vectors -/

public section

variable {ι R : Type*} [Fintype ι]

theorem range_dotProduct [CommRing R] (x : ι → R) :
    (AddMonoidHom.mk' (· ⬝ᵥ x) (add_dotProduct · · x)).range = (Ideal.span (Set.range x)).toAddSubgroup :=
  AddSubgroup.ext fun _ => Ideal.mem_span_range_iff_exists_fun.symm

open Matrix in
/-- A matrix with real entries maps real vectors to real vectors. -/
theorem Matrix.star_mulVec_eq {κ : Type*} [CommRing R] [StarRing R] {N : Matrix κ ι R} (hN : Nᴴ = Nᵀ) {x : ι → R}
    (hx : star x = x) : star (N *ᵥ x) = N *ᵥ x := by rw [star_mulVec, hx, hN, vecMul_transpose]

@[sign] theorem dotProduct_self_nonneg [Ring R] [LinearOrder R] [IsOrderedRing R] (v : ι → R) : 0 ≤ v ⬝ᵥ v :=
  Finset.sum_nonneg fun _ _ => mul_self_nonneg _

variable [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] {u v : ι → R} {a b : R}

theorem abs_dotProduct_le (u : ι → R) (h : ∀ j, |v j| ≤ b) : |u ⬝ᵥ v| ≤ (∑ j, |u j|) * b := by
  rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  grw [abs_mul, h j]

theorem abs_dotProduct_le_card_mul (hu : ∀ i, |u i| ≤ a) (hv : ∀ i, |v i| ≤ b) :
    |u ⬝ᵥ v| ≤ Fintype.card ι * (a * b) := by
  refine (abs_dotProduct_le u hv).trans ?_
  rw [Finset.sum_mul, ← nsmul_eq_mul]
  exact Finset.sum_le_card_nsmul _ _ _ fun i _ => mul_le_mul_of_nonneg_right (hu i) ((abs_nonneg _).trans (hv i))

/-- An integer vector of norm one has one entry `±1`, and the others vanish. -/
theorem Int.exists_unit_entry {z : ι → ℤ} (h : z ⬝ᵥ z = 1) : ∃ k, z k * z k = 1 ∧ ∀ l ≠ k, z l = 0 := by
  classical
  obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero (h.trans_ne one_ne_zero)
  have entry_pos : 0 < z k * z k := (mul_self_nonneg _).lt_of_ne' hk
  have split : z k * z k + ∑ l ∈ Finset.univ.erase k, z l * z l = 1 :=
    (Finset.add_sum_erase _ (fun l => z l * z l) (Finset.mem_univ k)).trans h
  have rest_nonneg : 0 ≤ ∑ l ∈ Finset.univ.erase k, z l * z l := Finset.sum_nonneg fun l _ => mul_self_nonneg _
  have rest_zero : ∑ l ∈ Finset.univ.erase k, z l * z l = 0 := by omega
  rw [Finset.sum_eq_zero_iff_of_nonneg fun l _ => mul_self_nonneg _] at rest_zero
  exact ⟨k, by omega, fun l hl => mul_self_eq_zero.1 (rest_zero l (by simp [hl]))⟩
