/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.LinAlg.Form.Residual
public import Mathlib.Data.Matrix.ColumnRowPartitioned
import QL.LinAlg.Form.Dual
import QL.LinAlg.Matrix.Inverse
public import QLStatement.Base.Math.Blocks

/-! # The block LDL decomposition and the Schur complement of the first block -/

public section

namespace QL

open Matrix Submodule

variable {ι κ κ' ρ : Type*} [Fintype ι] [Fintype κ] [Fintype κ'] [Fintype ρ] [DecidableEq ι] [DecidableEq κ]

section
variable {K : Type*} [Field K] {Ω : Matrix (ι ⊕ κ) (ι ⊕ κ) K}

theorem eq_shear_conj (symm : Ω.IsSymm) (unit : IsUnit Ω.toBlocks₁₁.det) :
    Ω = shear (regr Ω) * fromBlocks Ω.toBlocks₁₁ 0 0 (schurComplement Ω) * (shear (regr Ω))ᵀ := by
  have corner : Ω.toBlocks₁₁ᵀ = Ω.toBlocks₁₁ := symm.submatrix Sum.inl
  have side : Ω.toBlocks₁₂ᵀ = Ω.toBlocks₂₁ := by ext i j; exact symm.apply _ _
  rw [shear_conj, regr, schurComplement, transpose_mul, transpose_nonsing_inv, corner, side,
    mul_nonsing_inv_cancel_left _ _ unit, nonsing_inv_mul_cancel_right _ _ unit, ← Matrix.mul_assoc, sub_add_cancel,
    fromBlocks_toBlocks]

/-- The decomposition is unique. -/
theorem eq_of_shear_conj {X : Matrix ι κ K} {A : Matrix ι ι K} {D : Matrix κ κ K} (unit : IsUnit Ω.toBlocks₁₁.det)
    (e : Ω = shear X * fromBlocks A 0 0 D * (shear X)ᵀ) : A = Ω.toBlocks₁₁ ∧ X = regr Ω ∧ D = schurComplement Ω := by
  rw [shear_conj] at e
  subst e
  rw [toBlocks_fromBlocks₁₁] at unit
  simp [regr, schurComplement, nonsing_inv_mul_cancel_left _ _ unit, Matrix.mul_assoc]

/-- The square is completed. -/
theorem quad_eq_add_quad_schurComplement (symm : Ω.IsSymm) (unit : IsUnit Ω.toBlocks₁₁.det) (v : ι ⊕ κ → K) : quad Ω v =
    quad Ω.toBlocks₁₁ (v ∘ Sum.inl + regr Ω *ᵥ (v ∘ Sum.inr)) + quad (schurComplement Ω) (v ∘ Sum.inr) := by
  rw [congrArg (quad · v) (eq_shear_conj symm unit), quad_mul_mul, quad_fromBlocks, shear, vecMul_fromBlocks]
  simp [vecMul_transpose]

theorem inv_schurComplement (symm : Ω.IsSymm) (unit : IsUnit Ω.toBlocks₁₁.det)
    (unit' : IsUnit (schurComplement Ω).det) : (schurComplement Ω)⁻¹ = Ω⁻¹.submatrix Sum.inr Sum.inr := by
  rw [congrArg (·⁻¹) (eq_shear_conj symm unit), inv_shear_conj _ unit unit']
  rfl

theorem det_eq_mul_det_schurComplement (unit : IsUnit Ω.toBlocks₁₁.det) :
    Ω.det = Ω.toBlocks₁₁.det * (schurComplement Ω).det := by
  let := Ω.toBlocks₁₁.invertibleOfIsUnitDet unit
  rw [schurComplement, ← invOf_eq_nonsing_inv, ← det_fromBlocks₁₁, fromBlocks_toBlocks]

theorem sch_inr_eq_schurComplement (symm : Ω.IsSymm) (unit : IsUnit Ω.toBlocks₁₁.det) (unit' : IsUnit Ω.det) :
    sch Sum.inr Ω = schurComplement Ω := by
  have rest := isUnit_of_mul_isUnit_right (det_eq_mul_det_schurComplement unit ▸ unit')
  rw [sch, ← inv_schurComplement symm unit rest, nonsing_inv_nonsing_inv _ rest]

omit [Fintype κ] [DecidableEq κ] in
theorem isSymm_schurComplement (symm : Ω.IsSymm) : (schurComplement Ω).IsSymm := by
  have side : Ω.toBlocks₁₂ = Ω.toBlocks₂₁ᵀ := by ext i j; exact symm.apply _ _
  rw [schurComplement, side]
  exact (symm.submatrix Sum.inr).sub ((symm.submatrix Sum.inl).inv.conj _)

omit [Fintype κ] [DecidableEq κ] in
theorem schurComplement_map {L : Type*} [Field L] (f : K →+* L) :
    schurComplement (Ω.map f) = (schurComplement Ω).map f := by
  rw [schurComplement, schurComplement, Matrix.map_sub _ (map_sub f), Matrix.map_mul, Matrix.map_mul, ← inv_map_ringHom]
  rfl

omit [Fintype κ] [DecidableEq κ] in
theorem schurComplement_smul {c : K} (hc : c ≠ 0) : schurComplement (c • Ω) = c • schurComplement Ω := by
  change c • Ω.toBlocks₂₂ - c • Ω.toBlocks₂₁ * (c • Ω.toBlocks₁₁)⁻¹ * c • Ω.toBlocks₁₂ = _
  simp [schurComplement, inv_smul_of_ne hc, smul_sub, smul_smul, hc]

omit [DecidableEq κ] [Fintype κ'] in
/-- A change of basis that keeps the span of the first block. -/
theorem schurComplement_conj (unit : IsUnit Ω.toBlocks₁₁.det) {P : Matrix ι ι K} (hP : IsUnit P.det) (Y : Matrix κ' ι K)
    (M : Matrix κ' κ K) : schurComplement (fromBlocks P 0 Y M * Ω * (fromBlocks P 0 Y M)ᵀ) =
      M * schurComplement Ω * Mᵀ := by
  rw [← fromBlocks_toBlocks Ω]
  simp [schurComplement, fromBlocks_transpose, fromBlocks_multiply, Matrix.mul_inv_rev, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, nonsing_inv_mul_cancel_left _ _ hP,
    mul_nonsing_inv_cancel_left _ _ (isUnit_det_transpose P hP), nonsing_inv_mul_cancel_left _ _ unit,
    mul_nonsing_inv_cancel_left _ _ unit]

/-- The Gram matrix of the components orthogonal to the first block is the Schur complement. -/
theorem gramOn_eq_schurComplement {V : Type*} [AddCommGroup V] [Module K V] {B : LinearMap.BilinForm K V}
    {v : ι ⊕ κ → V} {w : κ → V} (symm : ∀ x y, B x y = B y x) (unit : IsUnit (gramOn B (v ∘ .inl)).det)
    (h : ∀ j, IsResidual B (span K (Set.range (v ∘ .inl))) (v (.inr j)) (w j)) :
    gramOn B w = schurComplement (gramOn B v) :=
  (exists_gramOn_eq_shear_conj symm h).elim fun _ e => (eq_of_shear_conj (Ω := gramOn B v) unit e).2.2

/-- The Gram matrix of the rows of `C`, projected orthogonally to the rows of `Y`. -/
theorem gramQ_sub_eq_schurComplement {G : Matrix ρ ρ K} (symm : G.IsSymm) {Y : Matrix ι ρ K}
    (unit : IsUnit (gramQ G Y).det) (C : Matrix κ ρ K) :
    gramQ G (C - C * G * Yᵀ * (gramQ G Y)⁻¹ * Y) = schurComplement (gramQ G (fromRows Y C)) := by
  refine gramOn_eq_schurComplement (v := (fromRows Y C).row) symm.bilin_comm unit fun j => ?_
  have gram : (gramQ G Y)⁻¹ᵀ = (gramQ G Y)⁻¹ := (gramQ_eq G Y ▸ symm.conj Y :).inv
  have coords : G.bilin.coords Y.row (C j) = (C * G * Yᵀ * (gramQ G Y)⁻¹) j :=
    (LinearMap.BilinForm.coords_bilin ..).trans <| show ((gramQ G Y)⁻¹ * Y * G) *ᵥ C j = _ by
      rw [← vecMul_transpose, transpose_mul, transpose_mul, symm.eq, gram, Matrix.mul_assoc C, Matrix.mul_assoc C,
        Matrix.mul_assoc G]
      rfl
  have residual := LinearMap.BilinForm.isResidual_sub_sum_coords unit (C j)
  rwa [coords, ← comb_apply, comb_row] at residual

end

variable {F : Type*} [Field F] [LinearOrder F] [StarRing F] [TrivialStar F] {Ω : Matrix (ι ⊕ κ) (ι ⊕ κ) F}

theorem posDef_shear_conj (X : Matrix ι κ F) (hΩ : Ω.PosDef) : (shear X * Ω * (shear X)ᵀ).PosDef :=
  hΩ.conj (vecMul_injective_of_isUnit (.of_mul_eq_one _ (shear_mul_neg X)))

omit [TrivialStar F] in
theorem posDef_sch {e : κ → ι} {Ω : Matrix ι ι F} (he : e.Injective) (hΩ : Ω.PosDef) : (sch e Ω).PosDef :=
  (hΩ.inv.submatrix he).inv

theorem posDef_schurComplement (hΩ : Ω.PosDef) : (schurComplement Ω).PosDef :=
  sch_inr_eq_schurComplement hΩ.isSymm (hΩ.submatrix Sum.inl_injective).isUnit_det hΩ.isUnit_det ▸
    posDef_sch Sum.inr_injective hΩ

end QL
