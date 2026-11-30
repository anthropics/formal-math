/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Math.Tensor
public import QL.LinAlg.Tensor.By
public import QL.LinAlg.Span.Rows
public import QL.LinAlg.Form.Matrix
import QL.LinAlg.Field.Rank

/-! # Tensor products of two factors in coordinates; tensors as matrices -/

public section

open Matrix
open scoped Kronecker

variable {R : Type*} {ι κ ι' κ' : Type}

namespace Matrix

@[simp] theorem ofPairs_apply [Semiring R] (σ : ι × κ → R) (i j) : ofPairs σ i j = σ (i, j) := rfl

variable [CommRing R]

/-- `1 ⊗ A` acts as `A` on every slice. -/
theorem one_kronecker_mulVec [Fintype ι] [Fintype ι'] [DecidableEq ι'] (A : Matrix κ ι R) (x : ι' × ι → R) (a : ι') :
    (fun k => (((1 : Matrix ι' ι' R) ⊗ₖ A) *ᵥ x) (a, k)) = A *ᵥ fun i => x (a, i) := by
  ext k
  simp [mulVec, dotProduct, Fintype.sum_prod_type, one_apply]

theorem kronecker_map {R' ι κ ι' κ' : Type*} [CommRing R'] (f : R →+* R') (A : Matrix ι' ι R) (B : Matrix κ' κ R) :
    (A ⊗ₖ B).map f = A.map f ⊗ₖ B.map f := ext fun _ _ => map_mul f ..

theorem one_kronecker_map {R' : Type*} [CommRing R'] [DecidableEq ι'] (f : R →+* R') (A : Matrix κ ι R) :
    ((1 : Matrix ι' ι' R) ⊗ₖ A).map f = (1 : Matrix ι' ι' R') ⊗ₖ A.map f := by
  rw [kronecker_map, Matrix.map_one _ f.map_zero f.map_one]

theorem injective_kronecker_mulVec {E σ τ : Type} [Field E] [Fintype ι] [Fintype κ] [Fintype σ] [Fintype τ]
    {A : Matrix ι σ E} {B : Matrix κ τ E} (hA : Function.Injective A.mulVec) (hB : Function.Injective B.mulVec) :
    Function.Injective (A ⊗ₖ B).mulVec := by
  classical
  obtain ⟨L, hL⟩ := mulVec_injective_iff_exists_left_inverse.1 hA
  obtain ⟨L', hL'⟩ := mulVec_injective_iff_exists_left_inverse.1 hB
  exact mulVec_injective_iff_exists_left_inverse.2 ⟨L ⊗ₖ L', by rw [← mul_kronecker_mul, hL, hL', one_kronecker_one]⟩

end Matrix

namespace QL

variable [CommRing R]

theorem tensorOfTwo_apply {ι κ : Type*} (x : ι → R) (y : κ → R) (p) : tensorOfTwo x y p = x p.1 * y p.2 := rfl

theorem kronecker_mulVec_tensorOfTwo {ι κ ι' κ' : Type*} [Fintype ι] [Fintype κ] (A : Matrix ι' ι R)
    (B : Matrix κ' κ R) (x : ι → R) (y : κ → R) : (A ⊗ₖ B) *ᵥ tensorOfTwo x y = tensorOfTwo (A *ᵥ x) (B *ᵥ y) := by
  ext p
  simp only [mulVec, dotProduct, tensorOfTwo_apply, kroneckerMap_apply, Fintype.sum_prod_type, Finset.sum_mul_sum,
    mul_mul_mul_comm]

theorem tensorOfTwo_dotProduct {ι κ : Type*} [Fintype ι] [Fintype κ] (x x' : ι → R) (y y' : κ → R) :
    tensorOfTwo x y ⬝ᵥ tensorOfTwo x' y' = (x ⬝ᵥ x') * (y ⬝ᵥ y') := by
  simp only [dotProduct, tensorOfTwo_apply, Fintype.sum_prod_type, Finset.sum_mul_sum, mul_mul_mul_comm]

theorem tensorOfTwo_single [DecidableEq ι] [DecidableEq κ] (i : ι) (j : κ) :
    tensorOfTwo (Pi.single i (1 : R)) (Pi.single j 1) = Pi.single (i, j) 1 := by
  ext ⟨a, b⟩
  by_cases h : a = i <;> simp [tensorOfTwo_apply, Pi.single_apply, h]

theorem castVec_tensorOfTwo {R' ι κ : Type*} [CommRing R'] (f : R →+* R') (x : ι → R) (y : κ → R) :
    castVec f (tensorOfTwo x y) = tensorOfTwo (castVec f x) (castVec f y) := funext fun _ => map_mul f ..

theorem sesq_kronecker_tensorOfTwo {ι κ : Type*} [Fintype ι] [Fintype κ] (σ : R →+* R) (F : Matrix ι ι R)
    (F' : Matrix κ κ R) (x x' : ι → R) (y y' : κ → R) :
    (F ⊗ₖ F').sesq σ (tensorOfTwo x y) (tensorOfTwo x' y') = F.sesq σ x x' * F'.sesq σ y y' := by
  simp only [sesq_apply, castVec_tensorOfTwo, kronecker_mulVec_tensorOfTwo, tensorOfTwo_dotProduct]

theorem tensorSpan_map {A : Type*} [CommRing A] [Algebra A R] [Fintype ι] [Fintype κ] (B : Matrix ι' ι R)
    (C : Matrix κ' κ R) (X : Submodule A (ι → R)) (Y : Submodule A (κ → R)) :
    tensorSpan (X.map (B.mulVecLin.restrictScalars A)) (Y.map (C.mulVecLin.restrictScalars A)) =
      (tensorSpan X Y).map ((B ⊗ₖ C).mulVecLin.restrictScalars A) := by
  simp only [tensorBy_eq_map₂, Submodule.map₂_map_map, Submodule.map_map₂]
  exact congrArg (Submodule.map₂ · X Y) (LinearMap.ext₂ fun x y => (kronecker_mulVec_tensorOfTwo B C x y).symm)

theorem tensorSpan_top [Finite ι] [Finite κ] : tensorSpan (⊤ : Submodule R (ι → R)) (⊤ : Submodule R (κ → R)) = ⊤ := by
  classical
  rw [← (Pi.basisFun R (ι × κ)).span_eq, ← (Pi.basisFun R ι).span_eq, ← (Pi.basisFun R κ).span_eq, tensorSpan,
    tensorBy_span]
  exact congrArg _ (Set.ext fun _ => by simp [tensorOfTwo_single, eq_comm])

variable {X : Submodule R (ι → R)} {Y : Submodule R (κ → R)} {σ : ι × κ → R}

theorem swap_mem_tensorSpan (h : σ ∈ tensorSpan X Y) : σ ∘ Prod.swap ∈ tensorSpan Y X :=
  apply_mem_of_mem_tensorBy (.funLeft R R Prod.swap)
    (fun _ hx _ hy => Set.mem_of_eq_of_mem (funext fun _ => mul_comm ..) (mem_tensorBy hy hx)) h

theorem row_mem_of_mem_tensorSpan (h : σ ∈ tensorSpan X Y) (i : ι) : (fun j => σ (i, j)) ∈ Y :=
  apply_mem_of_mem_tensorBy (.funLeft R R (i, ·)) (fun x _ _ hy => Y.smul_mem (x i) hy) h

theorem col_mem_of_mem_tensorSpan (h : σ ∈ tensorSpan X Y) (j : κ) : (fun i => σ (i, j)) ∈ X :=
  row_mem_of_mem_tensorSpan (swap_mem_tensorSpan h) j

variable [Fintype κ]

theorem ofPairs_mulVec_mem (h : σ ∈ tensorSpan X Y) (z : κ → R) : ofPairs σ *ᵥ z ∈ X :=
  mulVec_mem_of_col (col_mem_of_mem_tensorSpan h) z

/-- The rank of a tensor in `X ⊗ Y` is at most `dim X`. -/
theorem rank_ofPairs_le {F : Type*} [Field F] [Finite ι] {X : Submodule F (ι → F)} {Y : Submodule F (κ → F)}
    {σ : ι × κ → F} (h : σ ∈ tensorSpan X Y) : (ofPairs σ).rank ≤ Module.finrank F X :=
  Submodule.finrank_mono (by rintro _ ⟨z, rfl⟩; exact ofPairs_mulVec_mem h z)

variable [Fintype ι]

theorem tensorOfTwo_dotProduct_eq (x : ι → R) (y : κ → R) (σ : ι × κ → R) :
    tensorOfTwo x y ⬝ᵥ σ = x ⬝ᵥ ofPairs σ *ᵥ y := by
  simp only [dotProduct, mulVec, tensorOfTwo_apply, ofPairs_apply, Fintype.sum_prod_type, Finset.mul_sum, mul_assoc,
    mul_comm (y _)]

theorem ofPairs_kronecker_mulVec (A : Matrix ι' ι R) (B : Matrix κ' κ R) (σ : ι × κ → R) :
    ofPairs ((A ⊗ₖ B) *ᵥ σ) = A * ofPairs σ * Bᵀ :=
  Matrix.ext fun i j => (tensorOfTwo_dotProduct_eq (A i) (B j) σ).trans (dotProduct_mulVec ..)

/-- `A ⊗ B` maps `X ⊗ Y` into `X' ⊗ Y'` if `A` maps `X` into `X'` and `B` maps `Y` into `Y'`. -/
theorem kronecker_mulVec_mem {X' : Submodule R (ι' → R)} {Y' : Submodule R (κ' → R)} {A : Matrix ι' ι R}
    {B : Matrix κ' κ R} (hA : ∀ x ∈ X, A *ᵥ x ∈ X') (hB : ∀ y ∈ Y, B *ᵥ y ∈ Y') (h : σ ∈ tensorSpan X Y) :
    (A ⊗ₖ B) *ᵥ σ ∈ tensorSpan X' Y' :=
  apply_mem_of_mem_tensorBy (A ⊗ₖ B).mulVecLin
    (fun x hx y hy => kronecker_mulVec_tensorOfTwo A B x y ▸ mem_tensorBy (hA x hx) (hB y hy) :) h

/-- On `X ⊗ Y` the map `A ⊗ B` depends only on the restrictions of `A` to `X` and of `B` to `Y`. -/
theorem kronecker_mulVec_congr {A A' : Matrix ι' ι R} {B B' : Matrix κ' κ R} (hA : ∀ x ∈ X, A *ᵥ x = A' *ᵥ x)
    (hB : ∀ y ∈ Y, B *ᵥ y = B' *ᵥ y) (h : σ ∈ tensorSpan X Y) : (A ⊗ₖ B) *ᵥ σ = (A' ⊗ₖ B') *ᵥ σ :=
  sub_eq_zero.1 <| apply_mem_of_mem_tensorBy ((A ⊗ₖ B).mulVecLin - (A' ⊗ₖ B').mulVecLin) (W := ⊥)
    (fun x hx y hy => by simp [kronecker_mulVec_tensorOfTwo, hA x hx, hB y hy]) h

omit [Fintype ι] [Fintype κ] in
theorem tensorSpan_range [Fintype ι'] [Fintype κ'] (A : Matrix ι ι' R) (B : Matrix κ κ' R) :
    tensorSpan (LinearMap.range A.mulVecLin) (LinearMap.range B.mulVecLin) = LinearMap.range (A ⊗ₖ B).mulVecLin := by
  simpa [tensorSpan_top] using tensorSpan_map A B (⊤ : Submodule R _) ⊤

end QL
