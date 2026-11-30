/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.LinearAlgebra.Matrix.ElementaryRowOperations
public import QL.Tactic.Small
import QL.Comb.Sums
public import Mathlib.Algebra.Polynomial.OfFn
public import Mathlib.Data.ZMod.ValMinAbs
public import Mathlib.RingTheory.AdjoinRoot

/-! # Determinants by the entries: values and bounds -/

public section

namespace Matrix

open Finset

variable {ι R : Type*} [CommRing R] [Fintype ι] [DecidableEq ι] {A : Matrix ι ι R}

theorem det_rowScale (i : ι) (d : R) : (rowScale i d).det = d := by simp [rowScale]

variable [LinearOrder R] [IsStrictOrderedRing R]

/-- A positive determinant of a matrix with integer entries is at least one. -/
theorem one_le_det_of_int (int : ∀ i j, ∃ z : ℤ, A i j = z) (pos : 0 < A.det) : 1 ≤ A.det := by
  choose Z hZ using int
  obtain rfl : A = (of Z).map (↑) := ext hZ
  rw [← Int.cast_det] at pos ⊢
  exact_mod_cast pos

theorem map_det_le_prod_sum {F S : Type*} [CommRing S] [FunLike F S R] [RingSeminormClass F S R] (f : F)
    (one : f 1 ≤ 1) (A : Matrix ι ι S) : f A.det ≤ ∏ i, ∑ j, f (A i j) := by
  have sub_prod (a : ι → S) : f (∏ i, a i) ≤ ∏ i, f (a i) := prod_rel (f · ≤ ·) one
    (fun h h' => (map_mul_le_mul ..).trans (mul_le_mul h h' (apply_nonneg ..) ((apply_nonneg ..).trans h)))
    fun _ _ => le_rfl
  rw [← det_transpose, det_apply, prod_univ_sum]
  refine (le_sum_of_subadditive f (map_zero f).le (map_add_le_add f) ..).trans (sum_le_sum_of_injOn
    (fun σ : Equiv.Perm ι => (σ : ι → ι)) DFunLike.coe_injective.injOn (fun _ _ => by simp) (fun σ _ => ?_)
    fun _ _ _ => prod_nonneg fun _ _ => apply_nonneg ..)
  rcases Int.units_eq_one_or σ.sign with e | e <;> simpa [e] using sub_prod _

theorem abs_det_le_prod_sum_abs (A : Matrix ι ι R) : |A.det| ≤ ∏ i, ∑ j, |A i j| :=
  map_det_le_prod_sum AbsoluteValue.abs abs_one.le A

theorem abs_det_le_prod {b : ι → R} (h : ∀ i, ∑ j, |A i j| ≤ b i) : |A.det| ≤ ∏ i, b i :=
  A.abs_det_le_prod_sum_abs.trans (prod_le_prod₀ (fun _ _ => by positivity) fun i _ => h i)

theorem abs_det_le_two_pow_sum {b : ι → ℕ} (h : ∀ i, ∑ j, |A i j| ≤ 2 ^ b i) : |A.det| ≤ 2 ^ ∑ i, b i :=
  (abs_det_le_prod h).trans_eq (prod_pow_eq_pow_sum ..)

theorem abs_det_le_pow {x : R} (h : ∀ i j, |A i j| ≤ x) : |A.det| ≤ (Fintype.card ι * x) ^ Fintype.card ι :=
  (abs_det_le_prod (b := fun _ => Fintype.card ι * x) fun i =>
    (sum_le_sum fun j _ => h i j).trans_eq (by simp)).trans_eq (by simp)

theorem abs_adjugate_le_pow {x : R} (h1 : 1 ≤ x) (h : ∀ i j, |A i j| ≤ x) (i j) :
    |A.adjugate i j| ≤ (Fintype.card ι * x) ^ Fintype.card ι := by
  refine adjugate_apply A i j ▸ abs_det_le_pow fun k l => ?_
  rw [updateRow_apply, Pi.single_apply]
  split_ifs
  exacts [by simpa, by simpa using zero_le_one.trans h1, h k l]

end Matrix
