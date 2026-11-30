/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Data.Enc
public import QLStatement.Base.Tasks.Basic
public import PaperDetails.Common.Linear
public import QLStatement.Base.Math.Vectors
public import PaperDefs.Common.Lattices

/-! TRUSTED; no machine here. Beyond `PaperDetails/Common/Linear`: how subgroups of rational vector spaces, linear maps
and subspaces are written. `QL/Algo/Readings` states what they are, in textbook form. -/

public section

namespace QL

open Matrix Module

variable {r : ℕ}

section
variable {ι κ : Type}

/-- An integer matrix as a real matrix. -/
abbrev realM (M : Matrix ι κ ℤ) : Matrix ι κ ℝ := M.map (Int.castRingHom ℝ)

/-- A rational matrix as a real matrix. -/
noncomputable abbrev matR (A : Matrix ι κ ℚ) : Matrix ι κ ℝ := A.map (Rat.castHom ℝ)

/-- The vector `y = ∑ j, n_j e_j^*` with `b(y, e_i) = n_i`, for the Gram matrix `G` of `b` at the basis `(e_i)`. -/
@[expose] noncomputable def Pair.ofDual [Fintype ι] [DecidableEq ι] (G : Matrix ι ι ℤ) (n : ι → ℤ) : ι → ℚ :=
  (ratM G)⁻¹ *ᵥ ratV n

end

/-! ## Hermite normal forms; vectors are rows -/

/-- The remainder of `y` modulo the rows of the upper triangular matrix `T`. -/
@[expose] def reduceByRows (T : Matrix (Fin r) (Fin r) ℤ) (y : Fin r → ℤ) : Fin r → ℤ :=
  (List.finRange r).foldl (fun y i => y - (y i / T i i) • T i) y

/-! ## Rational vector spaces -/

section

/-- A rational vector space with fixed coordinates. -/
class QCoord (V : Type) [AddCommGroup V] [Module ℚ V] where
  /-- the dimension -/
  dim : ℕ
  /-- the coordinates -/
  qcoord : V ≃ₗ[ℚ] (Fin dim → ℚ)

export QCoord (qcoord)

noncomputable instance : QCoord ℚ := ⟨1, (LinearEquiv.funUnique (Fin 1) ℚ ℚ).symm⟩

variable {V : Type} [AddCommGroup V] [Module ℚ V] [QCoord V]

/-- The coordinates of the entries, one entry after the other. -/
noncomputable instance {ι : Type} [Enumeration ι] : QCoord (ι → V) where
  dim := Enumeration.card ι * QCoord.dim V
  qcoord :=
    { toFun x p := qcoord (x (Enumeration.equiv ι p.divNat)) p.modNat
      invFun y i := qcoord.symm fun j => y (finProdFinEquiv ((Enumeration.equiv ι).symm i, j))
      map_add' x y := by ext; simp
      map_smul' a x := by ext; simp
      left_inv x := by
        ext i
        have h (j) : (finProdFinEquiv ((Enumeration.equiv ι).symm i, j)).divNat = (Enumeration.equiv ι).symm i ∧
            (finProdFinEquiv ((Enumeration.equiv ι).symm i, j) : Fin (_ * QCoord.dim V)).modNat = j :=
          Prod.ext_iff.1 (finProdFinEquiv.symm_apply_apply _)
        simp [h]
      right_inv y := by
        ext p
        simpa using congrArg y (finProdFinEquiv.apply_symm_apply p) }

/-- The least `d ≥ 1` for which all elements of `d X` have integer coordinates (`0` if there is none). -/
@[expose] noncomputable def zDen (X : Submodule ℤ V) : ℕ :=
  sInf {d | 0 < d ∧ ∀ x ∈ X, (d : ℚ) • qcoord x ∈ integerVectors _}

/-- The vector with the coordinates `z / d`. -/
@[expose] noncomputable def zDiv (V : Type) [AddCommGroup V] [Module ℚ V] [QCoord V] (d : ℕ) :
    (Fin (QCoord.dim V) → ℤ) →ₗ[ℤ] V where
  toFun z := qcoord.symm ((d : ℚ)⁻¹ • ratV z)
  map_add' a b := by simp
  map_smul' c a := by rw [map_zsmul, smul_comm, map_zsmul, RingHom.id_apply]

/-- The coordinates of `d X`, as a subgroup of `ℤ^dim`. -/
@[expose]
noncomputable def zInt (d : ℕ) (X : Submodule ℤ V) : Submodule ℤ (Fin (QCoord.dim V) → ℤ) := X.comap (zDiv V d)

/-- The HNF basis of a finitely generated subgroup `X`: that of `d X`, divided by the least denominator `d`. -/
@[expose] noncomputable def zBasis (X : Submodule ℤ V) : Fin (finrank ℤ X) → V := fun i =>
  zDiv V (zDen X) (hnfBasis (finrank ℤ X) (zInt (zDen X) X) i)

end

/-- A subspace: its orthogonal projector, which exists over a formally real field. -/
noncomputable instance {ι K : Type} [Field K] [IsFormallyReal K] [Enc K] [Fintype ι] [Enumeration ι] [Enc ι] :
    Enc (Submodule K (ι → K)) := ⟨fun W => enc (projOf W)⟩

/-! ## Finitely generated subgroups -/

/-- In a rational vector space with coordinates it is `zBasis`. -/
noncomputable instance {V : Type} [AddCommGroup V] [Module ℚ V] [QCoord V] : ZGen V := ⟨zBasis⟩

variable {M : Type} [AddCommGroup M]

variable [ZGen M]

/-- The canonical basis of a group of rank at most `D`, followed by zeros. -/
@[expose] noncomputable def rankBasis (D : ℕ) (X : Submodule ℤ M) : Fin D → M := padRows D (List.ofFn (zgen X))

end QL
