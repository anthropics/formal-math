/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDetails.Common.Blocks
public import QL.Tactic.Small
import Mathlib.LinearAlgebra.Matrix.Reindex

/-! # Matrices in blocks: a first row and column; shears -/

public section

namespace QL

open Matrix

variable {R : Type*} [CommRing R]

theorem finSplit_inl {a m : ℕ} (i : Fin a) : finSplit a m (.inl i) = i.castLE (Nat.le_add_left a m) := rfl

theorem finSplit_inr {a m : ℕ} (i : Fin m) : finSplit a m (.inr i) = i.addNat a := Fin.ext (add_comm ..)

section
variable {n : ℕ} (s : R) (c : Fin n → R) (B : Matrix (Fin n) (Fin n) R)

private theorem symm_zero : (finSplit 1 n).symm 0 = .inl 0 := (finSplit 1 n).symm_apply_apply (.inl 0)

private theorem symm_succ (i : Fin n) : (finSplit 1 n).symm i.succ = .inr i :=
  (Equiv.symm_apply_eq _).2 (finSplit_inr i).symm

@[simp] theorem lowerCons_zero_zero : lowerCons s c B 0 0 = s := by simp [lowerCons, symm_zero]

@[simp] theorem lowerCons_zero_succ (l : Fin n) : lowerCons s c B 0 l.succ = 0 := by
  simp [lowerCons, symm_zero, symm_succ]

@[simp] theorem lowerCons_succ_zero (i : Fin n) : lowerCons s c B i.succ 0 = c i := by
  simp [lowerCons, symm_zero, symm_succ]

@[simp] theorem lowerCons_succ_succ (i l : Fin n) : lowerCons s c B i.succ l.succ = B i l := by
  simp [lowerCons, symm_succ]

theorem lowerCons_smul_one : lowerCons s 0 (s • (1 : Matrix (Fin n) (Fin n) R)) = s • 1 := by
  simp [lowerCons, smul_one_eq_diagonal]

end

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] (X X' : Matrix ι κ R)

theorem shear_mul_shear : shear X * shear X' = shear (X + X') := by simp [shear, fromBlocks_multiply, add_comm]

theorem shear_mul_neg : shear X * shear (-X) = 1 := by rw [shear_mul_shear]; simp [shear]

@[simp] theorem det_shear : (shear X).det = 1 := by simp [shear]

theorem shear_conj (A : Matrix ι ι R) (D : Matrix κ κ R) :
    shear X * fromBlocks A 0 0 D * (shear X)ᵀ = fromBlocks A (A * X) (Xᵀ * A) (D + Xᵀ * A * X) := by
  simp [shear, fromBlocks_multiply, fromBlocks_transpose, add_comm]

/-- The blocks of `Ω⁻¹ = S_(-X)ᵀ (A⁻¹ ⊕ D⁻¹) S_(-X)` for `Ω = S_X (A ⊕ D) S_Xᵀ`. -/
theorem inv_shear_conj {A : Matrix ι ι R} {D : Matrix κ κ R} (hA : IsUnit A.det) (hD : IsUnit D.det) :
    (shear X * fromBlocks A 0 0 D * (shear X)ᵀ)⁻¹ =
      fromBlocks (A⁻¹ + X * D⁻¹ * Xᵀ) (-(X * D⁻¹)) (-(D⁻¹ * Xᵀ)) D⁻¹ := by
  rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, ← transpose_nonsing_inv, inv_eq_right_inv (shear_mul_neg X),
    inv_eq_right_inv (A := fromBlocks A 0 0 D) (B := fromBlocks A⁻¹ 0 0 D⁻¹)
      (by simp [fromBlocks_multiply, mul_nonsing_inv _ hA, mul_nonsing_inv _ hD])]
  simp [shear, fromBlocks_multiply, fromBlocks_transpose, Matrix.mul_assoc]

end QL
