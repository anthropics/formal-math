/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.LinearAlgebra.Matrix.Integer
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import QL.Num.Rat.Denominator
import QL.Tactic.Num.Sign
import QL.LinAlg.Det.Entries

/-! # The common denominator `A.den` of a rational matrix and the integer matrix `A.num = A.den • A` -/

public section

namespace Matrix

variable {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℚ)

@[sign] theorem den_pos : 0 < A.den := Nat.pos_of_ne_zero A.den_ne_zero

theorem cast_num (i : m) (j : n) : (A.num i j : ℚ) = A.den * A i j := by
  rw [← A.num_div_den, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 A.den_ne_zero)]

theorem map_num : A.num.map (Int.castRingHom ℚ) = (A.den : ℚ) • A := ext A.cast_num

/-- The multiples of `A.den` are the numbers that clear all denominators. -/
theorem den_dvd_iff_int {d : ℕ} : A.den ∣ d ↔ ∀ i j, ∃ z : ℤ, d * A i j = z := by
  simp only [den_dvd_iff, Rat.exists_int_mul_iff]

theorem den_apply_dvd_prod (i : m) (j : n) : (A i j).den ∣ ∏ i, ∏ j, (A i j).den :=
  (Finset.dvd_prod_of_mem (fun j => (A i j).den) (Finset.mem_univ j)).trans
    (Finset.dvd_prod_of_mem (fun i => ∏ j, (A i j).den) (Finset.mem_univ i))

/-- A positive determinant is at least `D^(-n)` if `D` is a denominator of the entries. -/
theorem inv_pow_le_det {K ι : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [Fintype ι] [DecidableEq ι]
    {D : K} {A : Matrix ι ι K} (hD : 0 < D) (pos : 0 < A.det) (int : ∀ i j, ∃ z : ℤ, D * A i j = z) :
    (D ^ Fintype.card ι)⁻¹ ≤ A.det := by
  have cleared := one_le_det_of_int (A := D • A) int (by rw [det_smul]; positivity)
  rwa [det_smul, ← inv_le_iff_one_le_mul₀' (by positivity)] at cleared

end Matrix

/-- Finitely many rational numbers have a common denominator. -/
theorem Rat.exists_clear_den {ι : Type*} [Finite ι] (q : ι → ℚ) :
    ∃ (d : ℕ) (z : ι → ℤ), 0 < d ∧ ∀ i, (z i : ℚ) = d * q i := by
  obtain ⟨⟨d, pos⟩, int⟩ := IsLocalization.exist_integer_multiples_of_finite (Submonoid.pos ℤ) q
  choose z hz using int
  rw [Submonoid.mem_pos] at pos
  lift d to ℕ using pos.le
  exact ⟨d, z, mod_cast pos, fun i => by simpa using hz i⟩
