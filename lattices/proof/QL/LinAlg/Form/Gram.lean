/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.LinAlg.Form.Matrix
public import QL.LinAlg.Span.Comb
public import QL.LinAlg.Matrix.Conj

/-! # The Gram matrix of a family of vectors -/

public section

namespace QL

open Matrix

variable {ι κ μ R : Type*} [CommRing R]

section Family

variable {V : Type*} [AddCommGroup V] [Module R V]

section
variable {σ : R →+* R} (B : V →ₛₗ[σ] V →ₗ[R] R) (e : ι → V)

@[simp] theorem gramOn_apply (i j) : gramOn B e i j = B (e i) (e j) := rfl

@[simp] theorem dualCoords_apply (x i) : dualCoords B e x i = B (e i) x := rfl

variable [Fintype ι]

theorem gramOn_mulVec (y : ι → R) : gramOn B e *ᵥ y = dualCoords B e (∑ j, y j • e j) := by
  ext
  simp [mulVec, dotProduct, mul_comm]

theorem apply_sum_smul (t : ι → R) (x : V) : B (∑ i, t i • e i) x = castVec σ t ⬝ᵥ dualCoords B e x := by
  simp [dotProduct]

theorem sesq_gramOn (x y : ι → R) : (gramOn B e).sesq σ x y = B (∑ i, x i • e i) (∑ j, y j • e j) := by
  rw [sesq_apply, gramOn_mulVec, apply_sum_smul]

theorem gramOn_comb_map (U : Matrix κ ι R) : gramOn B (U.comb e) = U.map σ * gramOn B e * Uᵀ := by
  ext k l
  rw [← sesq_row, sesq_gramOn]
  rfl

end

variable (B : LinearMap.BilinForm R V) (e : ι → V)

theorem gramOn_smul (a : R) : gramOn (a • B) e = a • gramOn B e := rfl

theorem gramOn_sub (B' : LinearMap.BilinForm R V) : gramOn (B - B') e = gramOn B e - gramOn B' e := rfl

variable [Fintype ι]

theorem quad_gramOn (x : ι → R) : quad (gramOn B e) x = B (∑ i, x i • e i) (∑ i, x i • e i) := sesq_gramOn ..

theorem gramOn_comb (U : Matrix κ ι R) : gramOn B (U.comb e) = U * gramOn B e * Uᵀ := gramOn_comb_map B e U

theorem det_gramOn_comb [DecidableEq ι] (U : Matrix ι ι R) :
    (gramOn B (U.comb e)).det = U.det ^ 2 * (gramOn B e).det := by
  rw [gramOn_comb, det_conj_transpose]

end Family

/-! ## The rows of a matrix -/

variable [Fintype ι] {G : Matrix ι ι R} {V : Matrix κ ι R}

/-- A matrix is the Gram matrix of the unit vectors. -/
theorem gramOn_bilin_single [DecidableEq ι] (G : Matrix ι ι R) : gramOn G.bilin (Pi.single · 1) = G := by
  ext
  simp [bilin_apply]

/-- A form on `R^ι` is the form of its Gram matrix at the unit vectors. -/
theorem bilin_gramOn_single [DecidableEq ι] (B : LinearMap.BilinForm R (ι → R)) :
    (gramOn B (Pi.single · 1)).bilin = B :=
  LinearMap.ext₂ fun x y => (sesq_gramOn ..).trans (by rw [← pi_eq_sum_univ', ← pi_eq_sum_univ'])

theorem gramOn_sesq (σ : R →+* R) (G : Matrix ι ι R) (V : Matrix κ ι R) : gramOn (G.sesq σ) V.row = V.map σ * G * Vᵀ :=
  Matrix.ext (sesq_row σ G V V)

theorem dualCoords_bilin (G : Matrix ι ι R) (V : Matrix κ ι R) (x) : dualCoords G.bilin V.row x = (V * G) *ᵥ x :=
  mulVec_mulVec ..

theorem gramQ_apply (i j) : gramQ G V i j = G.bilin (V i) (V j) := rfl

theorem gramQ_eq (G : Matrix ι ι R) (V : Matrix κ ι R) : gramQ G V = V * G * Vᵀ := gramOn_sesq ..

@[simp] theorem gramQ_one [DecidableEq ι] : gramQ 1 V = V * Vᵀ := by rw [gramQ_eq, Matrix.mul_one]

theorem gramQ_mul [Fintype κ] (U : Matrix μ κ R) : gramQ G (U * V) = gramQ (gramQ G V) U :=
  (comb_row U V ▸ gramOn_comb G.bilin V.row U :).trans (gramQ_eq ..).symm

theorem bilin_vecMul [Fintype κ] (x y : κ → R) : G.bilin (x ᵥ* V) (y ᵥ* V) = (gramQ G V).bilin x y := by
  rw [vecMul_eq_sum, vecMul_eq_sum]
  exact (sesq_gramOn ..).symm

variable {K : Type*} [Field K]

theorem rowsGram_eq (G : Matrix ι ι K) (B : Matrix κ ι ℤ) :
    rowsGram G B = B.map (Int.castRingHom K) * G * (B.map (Int.castRingHom K))ᵀ := gramQ_eq ..

theorem rowsGram_mul [Fintype κ] (G : Matrix ι ι K) (N : Matrix μ κ ℤ) (B : Matrix κ ι ℤ) :
    rowsGram G (N * B) = rowsGram (rowsGram G B) N := by
  rw [rowsGram, Matrix.map_mul]
  exact gramQ_mul _

/-- The Gram matrix of integer vectors for an integral form is integral. -/
theorem rowsGram_intCast (G : Matrix ι ι ℤ) (B : Matrix κ ι ℤ) :
    rowsGram (G.map (Int.castRingHom K)) B = (B * G * Bᵀ).map (Int.castRingHom K) := by
  simp only [rowsGram_eq, Matrix.map_mul, transpose_map]

theorem gramOn_comb_int {E : Type*} [AddCommGroup E] [Module K E] (B : LinearMap.BilinForm K E) (e : ι → E)
    (U : Matrix κ ι ℤ) : gramOn B (U.comb e) = rowsGram (gramOn B e) U := by
  rw [← map_intCast_comb (R := K), gramOn_comb, rowsGram_eq]

variable [DecidableEq ι]

theorem rowsGram_one (G : Matrix ι ι K) : rowsGram G 1 = G := by simp [rowsGram_eq]

theorem det_rowsGram {G : Matrix ι ι K} {N : Matrix ι ι ℤ} (h : IsUnit N.det) : (rowsGram G N).det = G.det := by
  rw [rowsGram_eq, det_conj_transpose, det_map_ringHom, ← map_pow, Int.isUnit_sq h, map_one, one_mul]

end QL
