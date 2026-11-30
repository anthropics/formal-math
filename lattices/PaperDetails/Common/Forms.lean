/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDetails.Common.Vectors
public import PaperDefs.Common.Lattices
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.BilinearForm.DualLattice
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! The forms of a matrix; Gram matrices, dual families, coordinates and Gram-Schmidt vectors of families; projections;
duals, unimodular and integral lattices. -/

@[expose] public section

namespace QL

/-- Bilinear forms with rational values. -/
abbrev RatForm (V : Type) [AddCommGroup V] [Module ℚ V] : Type := LinearMap.BilinForm ℚ V

variable {R V ι : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-- The Gram matrix of a family, for a bilinear or sesquilinear form. -/
def gramOn {σ : R →+* R} (B : V →ₛₗ[σ] V →ₗ[R] R) (e : ι → V) : Matrix ι ι R := .of fun i j => B (e i) (e j)

/-- The numbers `B(e_i, x)`; for a basis `e`, the coordinates of `x` in the dual basis. -/
def dualCoords {σ : R →+* R} (B : V →ₛₗ[σ] V →ₗ[R] R) (e : ι → V) : V →ₗ[R] ι → R := .pi fun i => B (e i)

/-- `P` is the orthogonal projector onto `W`. -/
structure IsProj [Fintype ι] (W : Submodule R (ι → R)) (P : Matrix ι ι R) : Prop
    extends LinearMap.IsProj W P.mulVecLin where
  symm : P.IsSymm

end QL

namespace Matrix

variable {ι R : Type*} [Fintype ι] [CommRing R]

/-- The form `σ(x)ᵀ G y` of the matrix `G`; for the complex conjugation it is `xᴴ G y`. -/
def sesq (σ : R →+* R) : Matrix ι ι R →ₗ[R] (ι → R) →ₛₗ[σ] (ι → R) →ₗ[R] R where
  toFun G := .mk₂'ₛₗ σ (.id R) (fun x y => QL.castVec σ x ⬝ᵥ G *ᵥ y) (by simp)
    (fun c x y => by simp [QL.castVec, dotProduct, Finset.mul_sum, mul_assoc]) (by simp [mulVec_add])
    (by simp [mulVec_smul])
  map_add' _ _ := LinearMap.ext₂ (by simp [add_mulVec])
  map_smul' _ _ := LinearMap.ext₂ (by simp [smul_mulVec])

/-- The form `xᵀ G y` of the matrix `G`. -/
abbrev bilin : Matrix ι ι R →ₗ[R] LinearMap.BilinForm R (ι → R) := sesq (.id R)

end Matrix

namespace LinearMap.BilinForm

section
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (B : LinearMap.BilinForm K V)

open Classical in
/-- `π_X`, the orthogonal projection onto `X`. -/
noncomputable def proj (X : Submodule K V) : V →ₗ[K] V :=
  if h : IsCompl X (B.orthogonal X) then X.projection _ h else 0

open Classical in
/-- The orthogonal projector onto `W`, by which a subspace is encoded; `0` if there is none (`isProj_projOf`). -/
noncomputable def _root_.QL.projOf {K ι : Type} [Field K] [Fintype ι] (W : Submodule K (ι → K)) :
    Matrix ι ι K :=
  LinearMap.toMatrix' (proj (dotProductBilin K K) W)

/-- The family in the span of `e` that is dual to `e`. -/
noncomputable def dualFamily {ι : Type*} [Fintype ι] [DecidableEq ι] (e : ι → V) (l : ι) : V :=
  ∑ k, (QL.gramOn B e)⁻¹ l k • e k

/-- The coordinates in `e` of the projection of `x` onto the span of `e`. -/
noncomputable def coords {ι : Type*} [Fintype ι] [DecidableEq ι] (e : ι → V) (x : V) : ι → K :=
  (QL.gramOn B e)⁻¹.mulVec (QL.dualCoords B e x)

/-- The Gram-Schmidt vector `ṽ_i`, the component of `v_i` that is orthogonal to the `v_j` with `j < i`. -/
def gramSchmidt {ι : Type*} [LinearOrder ι] [LocallyFiniteOrderBot ι] [WellFoundedLT ι] (v : ι → V) (i : ι) : V :=
  v i - ∑ j : Finset.Iio i, (B (v i) (gramSchmidt v j) / B (gramSchmidt v j) (gramSchmidt v j)) • gramSchmidt v j
termination_by WellFoundedLT.toWellFoundedRelation.wf.wrap i
decreasing_by all_goals exact Finset.mem_Iio.1 j.2

end

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] (B : LinearMap.BilinForm K V)

/-- The dual `Λ♯`: the vectors `y` of the span of `Λ` with `B(y, Λ) ⊆ ℤ`. -/
def dualLattice (Λ : Submodule ℤ V) : Submodule ℤ V := (QL.linearSpan Λ K).restrictScalars ℤ ⊓ B.dualSubmodule Λ

/-- `Λ` is unimodular: `Λ = Λ♯`. -/
def IsUnimodular (Λ : Submodule ℤ V) : Prop := Λ = B.dualLattice Λ

/-- `Λ` is integral: `B(Λ, Λ) ⊆ ℤ`. -/
def IsIntegralOn (Λ : Submodule ℤ V) : Prop := ∀ x ∈ Λ, ∀ y ∈ Λ, ∃ n : ℤ, B x y = n

end LinearMap.BilinForm
