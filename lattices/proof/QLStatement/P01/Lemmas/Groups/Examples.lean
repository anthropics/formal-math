/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Lemmas.Groups.SignGroup

/-! TRUSTED; no machine here. Paper 1: the data of Example 2.7, the groups of Remark 3.7. -/

public section

namespace QL.Part1

open Matrix QL.Sieve

namespace RankTwo

/-- The Gram matrix of Example 2.7. -/
abbrev G : Matrix (Fin 2) (Fin 2) ℤ := !![5, 3; 3, 2]

/-- `u` -/
abbrev u : Fin 2 → ℤ := ![1, -1]

/-- `v` -/
abbrev v : Fin 2 → ℤ := ![-1, 2]

/-- The four matrices `x`. -/
abbrev four : Finset (Matrix (Fin 2) (Fin 2) ℤ) := {0, !![-1, 1; 1, -1], !![-1, 2; 2, -4], !![-2, 3; 3, -5]}

/-- Their residues modulo `2`. -/
abbrev fourMod : Finset (Matrix (Fin 2) (Fin 2) (ZMod 2)) :=
  {!![0, 0; 0, 0], !![1, 1; 1, 1], !![1, 0; 0, 0], !![0, 1; 1, 1]}

/-- The residue modulo `2` of a matrix modulo `4`. -/
abbrev mod2 (x : Gamma G 2) : Matrix (Fin 2) (Fin 2) (ZMod 2) := x.mat.map (ZMod.castHom (by decide) (ZMod 2))

end RankTwo

/-- The reduction `GL_r(ℤ) → GL_r(ℤ/n)`. -/
abbrev reduce (ι : Type) [Fintype ι] [DecidableEq ι] (n : ℕ) : GL ι ℤ →* GL ι (ZMod n) :=
  GeneralLinearGroup.map (Int.castRingHom (ZMod n))

variable {r : ℕ} (M : Matrix (Fin r) (Fin r) ℚ)

/-- `Uᵀ M U` -/
@[expose] def congrForm (U : GL (Fin r) ℤ) : Matrix (Fin r) (Fin r) ℚ := (ratM U.1)ᵀ * M * ratM U.1

theorem congrForm_mul (S U : GL (Fin r) ℤ) : congrForm M (S * U) = congrForm (congrForm M S) U := by
  have cast : ratM (S.1 * U.1) = ratM S.1 * ratM U.1 := Matrix.map_mul (f := Int.castRingHom ℚ)
  simp only [congrForm, Units.val_mul, cast, transpose_mul, Matrix.mul_assoc]

/-- The stabilizer of `M` in `GL_r(ℤ)`. -/
@[expose] def formStab : Subgroup (GL (Fin r) ℤ) where
  carrier := {U | congrForm M U = M}
  one_mem' := by simp [congrForm, ratM]
  mul_mem' {a b} ha hb := by rw [Set.mem_ofPred_eq, congrForm_mul, ha, hb]
  inv_mem' {a} ha := by
    rw [Set.mem_ofPred_eq, ← ha, ← congrForm_mul, mul_inv_cancel, ha]
    simp [congrForm, ratM]

end QL.Part1
