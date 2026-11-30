/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Math.Positive
public import PaperDetails.Common.Gram
public import QL.LinAlg.Form.Values
public import QL.LinAlg.Matrix.Cast
import QL.LinAlg.Matrix.Inverse
import QL.LinAlg.Matrix.Select

/-! # The forms `σ(x)ᵀ G y` and `xᵀ G y` of a matrix, and the values `xᵀ G x`

A free module with a basis indexed by `ι` is `ι → R`; a form on it is a matrix `G`, the dual form on the dual basis is
`G⁻¹`, and the restriction to the span of the columns of `M` is `Mᵀ G M` (P01 Convention 9.4). The forms and the values
are linear in `G`. -/

public section

variable {ι κ μ : Type*} [Fintype ι] {R S : Type*} [CommRing R] [CommRing S]

namespace Matrix

open QL

section
variable (σ : R →+* R) (G : Matrix ι ι R)

theorem sesq_apply (x y : ι → R) : G.sesq σ x y = castVec σ x ⬝ᵥ G *ᵥ y := rfl

theorem sesq_row (X : Matrix κ ι R) (Y : Matrix μ ι R) (i j) : G.sesq σ (X i) (Y j) = (X.map σ * G * Yᵀ) i j := by
  rw [Matrix.mul_assoc]
  rfl

theorem sesq_mulVec [Fintype κ] (M : Matrix ι κ R) (x y : κ → R) :
    G.sesq σ (M *ᵥ x) (M *ᵥ y) = ((M.map σ)ᵀ * G * M).sesq σ x y := by
  simp only [sesq_apply, castVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

end

theorem bilin_apply (G : Matrix ι ι R) (x y : ι → R) : G.bilin x y = x ⬝ᵥ G *ᵥ y := rfl

theorem toBilin'_eq_bilin [DecidableEq ι] (G : Matrix ι ι R) : G.toBilin' = G.bilin :=
  LinearMap.ext₂ G.toBilin'_apply'

theorem conj_apply (N : Matrix κ ι R) (G : Matrix ι ι R) (i j) : (N * G * Nᵀ) i j = G.bilin (N i) (N j) :=
  (sesq_row (.id R) G N N i j).symm

@[simp] theorem bilin_one [DecidableEq ι] : (1 : Matrix ι ι R).bilin = dotProductBilin R R :=
  LinearMap.ext₂ fun x y => congrArg (x ⬝ᵥ ·) (one_mulVec y)

theorem IsSymm.bilin_comm {G : Matrix ι ι R} (hG : G.IsSymm) (x y : ι → R) : G.bilin x y = G.bilin y x := by
  rw [bilin_apply, bilin_apply, dotProduct_mulVec, ← mulVec_transpose, hG.eq, dotProduct_comm]

theorem bilin_map (f : R →+* S) (G : Matrix ι ι R) (x y : ι → R) :
    (G.map f).bilin (castVec f x) (castVec f y) = f (G.bilin x y) := by
  rw [bilin_apply, ← castVec_mulVec, castVec_dotProduct, bilin_apply]

theorem bilin_inv_mulVec [DecidableEq ι] {A : Matrix ι ι R} (unit : IsUnit A.det) (v w : ι → R) :
    A.bilin (A⁻¹ *ᵥ v) (A⁻¹ *ᵥ w) = A⁻¹.bilin w v := by
  rw [bilin_apply, mulVec_inv_cancel A unit, dotProduct_comm, bilin_apply]

/-- Vectors that vanish outside a block see only the block. -/
theorem bilin_submatrix [Fintype κ] {e : κ → ι} (he : e.Injective) {x y : ι → R} (G : Matrix ι ι R)
    (hx : ∀ i ∉ Set.range e, x i = 0) (hy : ∀ i ∉ Set.range e, y i = 0) :
    (G.submatrix e e).bilin (x ∘ e) (y ∘ e) = G.bilin x y := by
  rw [bilin_apply, submatrix_mulVec_comp he G hy, dotProduct_comm, dotProduct_comp he _ hx, dotProduct_comm,
    bilin_apply]

end Matrix

namespace QL

open Matrix

theorem bilin_self (G : Matrix ι ι R) (x : ι → R) : G.bilin x x = quad G x := rfl

theorem quad_apply (G : Matrix ι ι R) (x : ι → R) : quad G x = x ⬝ᵥ G *ᵥ x := rfl

theorem quad_map (f : R →+* S) (G : Matrix ι ι R) (x : ι → R) : quad (G.map f) (castVec f x) = f (quad G x) :=
  bilin_map f G x x

/-! ## The values as functions of the vector -/

theorem quad_smul_vec (G : Matrix ι ι R) (c : R) (x : ι → R) : quad G (c • x) = c ^ 2 * quad G x :=
  G.bilin.self_smul x c

theorem quad_neg (G : Matrix ι ι R) (x : ι → R) : quad G (-x) = quad G x := G.bilin.self_neg x

theorem quad_add {G : Matrix ι ι R} (hG : G.IsSymm) (x y : ι → R) :
    quad G (x + y) = quad G x + 2 * G.bilin x y + quad G y := G.bilin.self_add (hG.bilin_comm y x)

theorem quad_sub {G : Matrix ι ι R} (hG : G.IsSymm) (x y : ι → R) :
    quad G (x - y) = quad G x - 2 * G.bilin x y + quad G y := G.bilin.self_sub (hG.bilin_comm y x)

theorem quad_add_add_quad_sub (M : Matrix ι ι R) (x y : ι → R) :
    quad M (x + y) + quad M (x - y) = 2 * quad M x + 2 * quad M y := M.bilin.self_add_add_self_sub x y

/-! ## The values for special matrices -/

theorem quad_one [DecidableEq ι] (x : ι → R) : quad 1 x = x ⬝ᵥ x := by rw [quad_apply, one_mulVec]

theorem quad_vecMulVec (w x : ι → R) : quad (vecMulVec w w) x = (w ⬝ᵥ x) ^ 2 := by
  simp [quad_apply, vecMulVec_mulVec, dotProduct_comm x, sq]

theorem quad_sum_vecMulVec (g : κ → ι → R) (t : Finset κ) (x : ι → R) :
    quad (∑ l ∈ t, vecMulVec (g l) (g l)) x = ∑ l ∈ t, (g l ⬝ᵥ x) ^ 2 := by
  simp [quad_vecMulVec]

theorem trace_mul_vecMulVec (A : Matrix ι ι R) (w : ι → R) : (A * vecMulVec w w).trace = quad A w := by
  rw [mul_vecMulVec, trace_vecMulVec, dotProduct_comm, quad_apply]

/-! ## Changes of the coordinates -/

variable [Fintype κ]

theorem quad_conj (M : Matrix ι κ R) (G : Matrix ι ι R) (x : κ → R) : quad (Mᵀ * G * M) x = quad G (M *ᵥ x) :=
  (sesq_mulVec (.id R) G M x x).symm

theorem quad_mul_mul (E : Matrix κ ι R) (A : Matrix ι ι R) (v : κ → R) :
    quad (E * A * Eᵀ) v = quad A (v ᵥ* E) := by
  rw [← mulVec_transpose, ← quad_conj, transpose_transpose]

theorem quad_transpose_mul (E : Matrix κ ι R) (v : ι → R) :
    quad (Eᵀ * E) v = (E *ᵥ v) ⬝ᵥ (E *ᵥ v) := by
  rw [quad_apply, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

theorem quad_conj_diagonal [DecidableEq κ] (O : Matrix ι κ R) (d : κ → R) (x : ι → R) :
    quad (O * diagonal d * Oᵀ) x = ∑ i, d i * (Oᵀ *ᵥ x) i ^ 2 := by
  rw [quad_mul_mul, ← mulVec_transpose]
  simp only [quad_apply, dotProduct, mulVec_diagonal]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem quad_fromBlocks (A : Matrix ι ι R) (D : Matrix κ κ R) (v : ι ⊕ κ → R) :
    quad (fromBlocks A 0 0 D) v = quad A (v ∘ Sum.inl) + quad D (v ∘ Sum.inr) := by
  simp [quad_apply, fromBlocks_mulVec, dotProduct, Fintype.sum_sum_type]

theorem quad_submatrix_equiv (σ : κ ≃ ι) (A : Matrix ι ι R) (v : ι → R) :
    quad (A.submatrix σ σ) (v ∘ σ) = quad A v := by
  simp [quad_apply, submatrix_mulVec_equiv, Function.comp_assoc]

theorem trace_factor_eq_sum (A : Matrix ι ι R) (V : Matrix κ ι R) : (V * A * Vᵀ).trace = ∑ i, quad A (V i) :=
  Finset.sum_congr rfl fun i _ => conj_apply V A i i

end QL
