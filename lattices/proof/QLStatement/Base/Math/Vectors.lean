/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDefs.Common.Encodings
public import PaperDetails.P01.Conjugation
public import QLStatement.Base.Math.Places
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Data.ZMod.ValMinAbs
public import Mathlib.Probability.Distributions.Gaussian.Real

/-! TRUSTED; no machine here. Beyond `PaperDetails/Common/Vectors`: small operations on vectors and matrices. The lemmas
on `extendByZero` serve the definitions of `P01/Three/Shape`. -/

public section

namespace QL

open Matrix

variable {α : Type*} {a b m n : ℕ}

@[simp] theorem extendByZero_fin [Zero α] (c : Fin m → α) (i : Fin m) : extendByZero c i = c i := by simp [extendByZero]

theorem extendByZero_of_lt [Zero α] (c : Fin m → α) {i : ℕ} (h : i < m) : extendByZero c i = c ⟨i, h⟩ :=
  extendByZero_fin c ⟨i, h⟩

theorem extendByZero_of_le [Zero α] (c : Fin m → α) {i : ℕ} (h : m ≤ i) :
    extendByZero c i = 0 := by simp [extendByZero, h.not_gt]

theorem sum_range_extendByZero [AddCommMonoid α] (c : Fin m → α) : ∑ i ∈ .range m, extendByZero c i = ∑ i, c i := by
  rw [← Fin.sum_univ_eq_sum_range]; simp

/-- The first `n` coordinates, filled up with zeros. -/
@[expose] def resizeVec [Zero α] (n : ℕ) (c : Fin m → α) : Fin n → α := fun i => extendByZero c i

/-- The block `i` of `b` consecutive coordinates. -/
@[expose] def blockAt (v : Fin (a * b) → α) (i : Fin a) : Fin b → α := fun j => v (finProdFinEquiv (i, j))

/-- `gcd(z)` -/
@[expose] def content (z : Fin n → ℤ) : ℕ := Finset.univ.gcd fun j => (z j).natAbs

/-- `z` divided by the greatest common divisor of its coordinates. -/
@[expose] def primPart (z : Fin n → ℤ) : Fin n → ℤ := fun i => z i / content z

/-- The coordinates are rounded to multiples of `2^(-k)`. -/
@[expose] def roundVec {ι : Type} (k : ℕ) (x : ι → ℚ) : ι → ℚ := fun i => nearPlaces k (x i)

/-- The sum of the absolute values of the entries. -/
@[expose] def absSum {ι κ : Type} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℚ) : ℚ := ∑ i, ∑ j, |A i j|

/-- The coefficient vector `B⁻¹ x` of a point of the lattice that the columns of `B` generate. -/
@[expose] noncomputable def latCoef (B : Matrix (Fin n) (Fin n) ℚ) (x : Fin n → ℚ) : Fin n → ℤ :=
  fun i => ((B⁻¹ *ᵥ x) i).num

/-- `x mod 𝒫(B)`, for the parallelepiped of the columns of `B`. -/
@[expose] noncomputable def modCell (B : Matrix (Fin n) (Fin n) ℚ) (x : Fin n → ℚ) : Fin n → ℚ :=
  B *ᵥ fun i => Int.fract ((B⁻¹ *ᵥ x) i)

end QL
