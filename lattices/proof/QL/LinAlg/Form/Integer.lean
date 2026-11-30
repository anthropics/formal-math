/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.LinAlg.Form.Rational
public import QLStatement.Base.Tasks.Gram
public import QLStatement.Base.Tasks.Linear
import QL.LinAlg.Form.Schwarz
import QL.LinAlg.Integer.Vectors

/-! # Forms at integer vectors

An integral lattice `J` with basis `(e_i)` is `ι → ℤ` with its Gram matrix `G`, and `J_ℚ` is `ι → ℚ`. An element `χ` of
the dual lattice `J^♯` is given by the integers `b(χ, e_j)`, its coordinates in the dual basis (P01 Definition 1.2). -/

public section

namespace QL

open Matrix

/-- An ellipsoid holds finitely many integer points. -/
theorem finite_quad_le {ι F : Type*} [Fintype ι] [DecidableEq ι] [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    [StarRing F] [TrivialStar F] [FloorRing F] {H : Matrix ι ι F} (hH : H.PosDef) (c : ι → F) (r : F) :
    {z : ι → ℤ | quad H (castVec (Int.castRingHom F) z - c) ≤ r}.Finite := by
  refine (Set.Finite.pi fun i =>
    Set.finite_Icc ⌊c i - (1 + H⁻¹ i i * r)⌋ ⌈c i + (1 + H⁻¹ i i * r)⌉).subset fun z hz i _ => ?_
  have sq_le : (z i - c i) ^ 2 ≤ H⁻¹ i i * r := coord_sq_le_mul hH le_rfl hz
  exact ⟨Int.cast_le.1 ((Int.floor_le _).trans (by nlinarith [sq_nonneg (z i - c i + 1)])),
    Int.cast_le.1 (le_trans (by nlinarith [sq_nonneg (z i - c i - 1)]) (Int.le_ceil _))⟩

variable {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℚ)

@[simp] theorem quadZ_zero : quadZ Q 0 = 0 := by simp [quad_apply]

@[simp] theorem quadZ_neg (x : Fin n → ℤ) : quadZ Q (-x) = quadZ Q x := by rw [quadZ, map_neg, quad_neg, quadZ]

theorem quadZ_zsmul (c : ℤ) (x : Fin n → ℤ) : quadZ Q (c • x) = (c : ℚ) ^ 2 * quadZ Q x := by
  rw [quadZ, castVec_smul, quad_smul_vec, eq_intCast]

variable {Q}

theorem rowsGram_apply_self {κ : Type*} (N : Matrix κ (Fin n) ℤ) (i : κ) : rowsGram Q N i i = quadZ Q (N i) := rfl

theorem quadZ_rowsGram {m : ℕ} (N : Matrix (Fin m) (Fin n) ℤ) (z : Fin m → ℤ) :
    quadZ (rowsGram Q N) z = quadZ Q (z ᵥ* N) := by
  rw [quadZ, quadZ, castVec_vecMul, rowsGram_eq, quad_mul_mul]

section
variable (hQ : Q.IsSymm)
include hQ

theorem quadZ_add (x y : Fin n → ℤ) : quadZ Q (x + y) = quadZ Q x + 2 * Q.bilin (ratV x) (ratV y) + quadZ Q y := by
  rw [quadZ, map_add, quad_add hQ, quadZ, quadZ]

theorem quadZ_sub (x y : Fin n → ℤ) : quadZ Q (x - y) = quadZ Q x - 2 * Q.bilin (ratV x) (ratV y) + quadZ Q y := by
  rw [quadZ, map_sub, quad_sub hQ, quadZ, quadZ]

theorem quadZ_add_two_smul (x y : Fin n → ℤ) :
    quadZ Q (x + 2 • y) = quadZ Q x + 4 * Q.bilin (ratV x) (ratV y) + 4 * quadZ Q y := by
  rw [quadZ, map_add, map_nsmul, ← Nat.cast_smul_eq_nsmul ℚ, quad_add hQ, map_smul, smul_eq_mul, quad_smul_vec,
    quadZ, quadZ]
  ring

end

variable (hQ : Q.PosDef)
include hQ

@[sign] theorem quadZ_pos {x : Fin n → ℤ} (h : x ≠ 0) : 0 < quadZ Q x :=
  hQ.quad_pos ((map_ne_zero_iff _ ratV_injective).2 h)

@[sign] theorem quadZ_nonneg (x : Fin n → ℤ) : 0 ≤ quadZ Q x := hQ.quad_nonneg _

theorem quadZ_add_le (x y : Fin n → ℤ) : quadZ Q (x + y) ≤ 2 * quadZ Q x + 2 * quadZ Q y := by
  rw [quadZ, map_add]
  exact Q.bilin.self_add_le (hQ.quad_nonneg _)

theorem finite_quadZ_le (r : ℚ) : {x | quadZ Q x ≤ r}.Finite := by
  simpa only [sub_zero] using finite_quad_le hQ 0 r

end QL

namespace Matrix.PosDef

open QL

variable {ι : Type} [Fintype ι] [DecidableEq ι] {G : Matrix ι ι ℤ} (hG : G.PosDef)
include hG

theorem linearIndependent_ofDual {W : Matrix ι ι ℤ} :
    LinearIndependent ℚ (fun i => Pair.ofDual G (W i)) ↔ W.det ≠ 0 := by
  rw [← det_map_ne_zero (f := Int.castRingHom ℚ) Int.cast_injective, ← isUnit_iff_ne_zero, ← isUnit_iff_isUnit_det,
    ← linearIndependent_rows_iff_isUnit]
  exact LinearMap.linearIndependent_iff (ratM G)⁻¹.mulVecLin
    (LinearMap.ker_eq_bot.2 (mulVec_injective_of_isUnit hG.map_intCast.inv.isUnit))

/-- In the coordinates of the dual basis the form is `G⁻¹`. -/
theorem bilin_ofDual (n n' : ι → ℤ) :
    (ratM G).bilin (Pair.ofDual G n) (Pair.ofDual G n') = (ratM G)⁻¹.bilin (ratV n) (ratV n') :=
  (bilin_inv_mulVec hG.map_intCast.isUnit_det ..).trans (hG.map_intCast.inv.isSymm.bilin_comm ..)

end Matrix.PosDef
