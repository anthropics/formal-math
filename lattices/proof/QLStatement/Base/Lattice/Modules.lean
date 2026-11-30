/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Math.Ring
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import QLStatement.Base.Lattice.Basic

/-! TRUSTED; no machine here. Module lattices over `R = ℤ[X]/(Xⁿ + 1)` in a Euclidean space (paper 1, Definition 9.3),
submodules of `R^ι` with the norm of the vector of coefficients. -/

public section

/-! ## Module lattices -/

namespace QL.Euclid

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The image of a sublattice under an isometry of the space. -/
@[expose] def act (ζ : F ≃ₗᵢ[ℝ] F) (W : Submodule ℤ F) : Submodule ℤ F := linearImage (ζ.toLinearEquiv : F →ₗ[ℝ] F) W

/-- `(Λ, ζ)` is a module lattice of ring degree `n` and rank `k` (Definition 9.3), without the condition that the inner
products are rational. An isometry of `Λ` extends to the space `F` (`ModuleLattices.exists_isometry_extend`). -/
structure IsModLat (n k : ℕ) (Λ : Submodule ℤ F) (ζ : F ≃ₗᵢ[ℝ] F) : Prop where
  pow_two : ∃ a, n = 2 ^ a
  isLat : IsDiscreteLattice Λ
  rk_eq : latticeRank Λ = k * n
  act_eq : act ζ Λ = Λ
  pow_apply : ∀ x ∈ Λ, (ζ ^ n) x = -x

open scoped InnerProductSpace in
/-- The inner products of the vectors of `Λ` are rational. -/
@[expose] def IsRational (Λ : Submodule ℤ F) : Prop := ∀ x ∈ Λ, ∀ y ∈ Λ, ∃ q : ℚ, ⟪x, y⟫_ℝ = q

/-- `W` is a submodule of `(Λ, ζ)`. -/
structure IsSubmod (ζ : F ≃ₗᵢ[ℝ] F) (W Λ : Submodule ℤ F) : Prop where
  le : W ≤ Λ
  act_eq : act ζ W = W

/-- `W` is a line of the module lattice `(Λ, ζ)` of ring degree `n`. -/
structure IsLine (n : ℕ) (ζ : F ≃ₗᵢ[ℝ] F) (W Λ : Submodule ℤ F) : Prop extends IsSubmod ζ W Λ where
  isSat : IsSaturated W Λ
  rk_eq : latticeRank W = n

/-- `L` is a line of `M` with `nd L < nd M`. -/
structure IsDenseLine (n : ℕ) (ζ : F ≃ₗᵢ[ℝ] F) (L M : Submodule ℤ F) : Prop extends IsLine n ζ L M where
  nd_lt : normalizedDet L < normalizedDet M

/-- The cyclic module `R x`, where `R` acts through `ζ`: the group spanned by the `ζⁱ x`. -/
@[expose] def cyc (ζ : F ≃ₗᵢ[ℝ] F) (x : F) : Submodule ℤ F := .span ℤ (Set.range fun i : ℕ => (ζ ^ i) x)

end QL.Euclid

/-! ## `R` and `R^ι` in Euclidean space -/

namespace QL

open Negacyclic

variable {κ ι : Type} [Fintype κ]

/-- The isometry that moves coordinate `σ i` to `i`, with the sign changed where `p i` holds. -/
@[expose] noncomputable def signedPerm (σ : κ ≃ κ) (p : κ → Prop) [DecidablePred p] :
    EuclideanSpace ℝ κ ≃ₗᵢ[ℝ] EuclideanSpace ℝ κ where
  toFun x := WithLp.toLp 2 fun i => if p i then -x (σ i) else x (σ i)
  invFun x := WithLp.toLp 2 fun i => if p (σ.symm i) then -x (σ.symm i) else x (σ.symm i)
  map_add' x y := by ext i; by_cases h : p i <;> simp [h, add_comm]
  map_smul' c x := by ext i; by_cases h : p i <;> simp [h]
  left_inv x := by ext i; by_cases h : p (σ.symm i) <;> simp [h]
  right_inv x := by ext i; by_cases h : p i <;> simp [h]
  norm_map' x := by
    simp only [EuclideanSpace.norm_eq]
    congr 1
    refine (Fintype.sum_equiv σ _ _ fun i => ?_)
    by_cases h : p i <;> simp [h]

/-- Multiplication by `ζ` on `R ⊗ ℝ = ℝⁿ`. -/
@[expose] noncomputable def zetaIso (n : ℕ) [NeZero n] : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
  signedPerm (Equiv.subRight 1) (· = 0)

/-- Multiplication by `ζ` on `R^ι ⊗ ℝ`: the coefficients move up by one, and `ζⁿ = -1`. -/
@[expose] noncomputable def zetaVec (ι : Type) [Fintype ι] (n : ℕ) [NeZero n] :
    EuclideanSpace ℝ (ι × Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (ι × Fin n) :=
  signedPerm ((Equiv.refl ι).prodCongr (Equiv.subRight 1)) (·.2 = 0)

variable {n : ℕ} [NeZero n]

/-- `R → ℝⁿ`, by coefficients: its norm is the paper's `‖·‖` on `R`. -/
@[expose] noncomputable def embed : Negacyclic ℤ n →ₗ[ℤ] EuclideanSpace ℝ (Fin n) :=
  Euclid.integerPoint ∘ₗ Negacyclic.coefficients

/-- `R^ι → ℝ^(ι × n)`, by coefficients, those of entry `i` multiplied by `w i`. -/
@[expose] noncomputable def embedVec (w : ι → ℝ) : (ι → Negacyclic ℤ n) →ₗ[ℤ] EuclideanSpace ℝ (ι × Fin n) where
  toFun z := WithLp.toLp 2 fun p => w p.1 * ((z p.1).coefficients p.2 : ℝ)
  map_add' x y := by ext j; simp [mul_add]
  map_smul' c x := by
    ext j
    simp [-zsmul_eq_mul]
    rw [zsmul_eq_mul, mul_left_comm]

/-- An ideal of `R` with the Euclidean norm of the vector of coefficients. -/
@[expose] noncomputable def idealLat (𝔞 : Ideal (Negacyclic ℤ n)) : Submodule ℤ (EuclideanSpace ℝ (Fin n)) :=
  (𝔞.restrictScalars ℤ).map embed

/-- A submodule of `R^ι` with the norm of the vector of coefficients, those of entry `i` multiplied by `w i`. -/
@[expose] noncomputable def modLat (w : ι → ℝ) (M : Submodule (Negacyclic ℤ n) (ι → Negacyclic ℤ n)) :
    Submodule ℤ (EuclideanSpace ℝ (ι × Fin n)) :=
  (M.restrictScalars ℤ).map (embedVec w)

end QL
