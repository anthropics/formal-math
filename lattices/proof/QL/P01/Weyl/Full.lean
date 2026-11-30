/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Lemmas.Three.Row
import QL.P01.Weyl.Standard
import QL.P01.Weyl.Places
import QL.LinAlg.Tensor.Two
import QL.P01.Weyl.Word
import QL.P01.Weyl.Tab

/-! # `V_ν` in the coordinates `x_Q` (Definition C.7)

A vector of `V_ν` is given by its coordinates `x_Q`; forms, functionals and maps by their matrices in the basis
`(y_Q)`. -/

public section

namespace QL

open Matrix

open scoped Kronecker

variable {δ : ℕ} {R R' : Type*} [CommRing R] [CommRing R'] {F : Type*} [Field F] {ν ν' lam : Shape δ}

theorem yM_map (f : R →+* R') : (yM ν R).map f = yM ν R' := by
  ext
  simp

theorem yM_submatrix : (yM ν R).submatrix Subtype.val id = (1 : Matrix (SST ν) (SST ν) R) := by
  ext Q Q'
  simpa [mul_apply, ssCoord, one_apply] using congrArg (fun M => ((M Q Q' : ℤ) : R)) (ssCoord_mul_yMat ν)

/-- A matrix with columns in `V_ν` is determined by its semistandard rows. -/
theorem yM_mul_submatrix [CharZero F] {κ : Type*} {M : Matrix (Tab ν) κ F} (h : ∀ j, M.col j ∈ V ν F) :
    yM ν F * M.submatrix Subtype.val id = M :=
  Matrix.ext fun A j => congrFun (yMat_mulVec_coord (h j)) A

theorem ssVal_map (f : R →+* R') (γ : Matrix (Fin δ) (Fin δ) R) : ssVal ν (γ.map f) = f ∘ ssVal ν γ :=
  funext fun _ => wordVal_map ..

instance (ν : Shape δ) : Nonempty (SST ν) := ⟨ssTop ν⟩

instance : Unique (SST (0 : Shape δ)) :=
  ⟨⟨ssTop _⟩, fun _ => by exact Subtype.ext (funext fun i => absurd i.2 (by simp))⟩

theorem ssVal_one : ssVal ν (1 : Matrix (Fin δ) (Fin δ) R) = Pi.single (ssTop ν) 1 := by
  ext Q
  simp [ssVal, wordVal_one_eq_hw, hw, Pi.single_apply, ssTop, Subtype.ext_iff]

/-- `y_Q = 𝗉_ν` for the tableau with the columns `[c_i]`. -/
theorem yM_col_ssTop : (yM ν R).col (ssTop ν) = hw ν R := by
  have h : yM ν ℚ *ᵥ ssVal ν 1 = wordVal ν.len 1 := yMat_mulVec_coord (wordVal_mem_VW 1)
  rw [ssVal_one, mulVec_single_one, wordVal_one_eq_hw] at h
  ext A
  have h' : yMat ν A (ssTop ν) = hw ν ℤ A := Int.cast_injective (α := ℚ) <| by
    simpa [hw, Pi.single_apply] using congrFun h A
  simp [h', hw, Pi.single_apply]

theorem ssMat_map (f : R →+* R') (γ : Matrix (Fin δ) (Fin δ) R) : ssMat ν (γ.map f) = (ssMat ν γ).map f := by
  rw [ssMat, wordMat_map, ← yM_map f, ← Matrix.map_mul, submatrix_map, ssMat]

private theorem map_sub_ssMat (f : R →+* R') (γ : Matrix (Fin δ) (Fin δ) R) :
    (yM ν R * ssMat ν γ - wordMat ν.len γ * yM ν R).map f =
      yM ν R' * ssMat ν (γ.map f) - wordMat ν.len (γ.map f) * yM ν R' := by
  simp only [Matrix.map_sub _ (map_sub f), Matrix.map_mul, yM_map, ssMat_map, wordMat_map]

theorem yM_mul_ssMat (γ : Matrix (Fin δ) (Fin δ) R) : yM ν R * ssMat ν γ = wordMat ν.len γ * yM ν R := by
  let A := MvPolynomial (Fin δ × Fin δ) ℤ
  have h := map_sub_ssMat (ν := ν) (algebraMap A (FractionRing A)) (genMat δ ℤ)
  rw [ssMat.eq_1 _ (Matrix.map _ _), yM_mul_submatrix (F := FractionRing A) fun Q => by
    rw [← mulVec_single_one, ← mulVec_mulVec, ← mat_wordRep]
    exact invariant_VW.mulVec_mem _ (yMat_mulVec_mem _), sub_self] at h
  rw [← sub_eq_zero, ← genMat_map_evalAt γ, ← map_sub_ssMat]
  ext B Q
  exact (congrArg (evalAt γ) ((map_eq_zero_iff _ (IsFractionRing.injective A _)).1 (congrFun₂ h B Q))).trans
    (map_zero _)

theorem ssMat_col_ssTop (γ : Matrix (Fin δ) (Fin δ) R) : (ssMat ν γ).col (ssTop ν) = ssVal ν γ := by
  ext Q
  rw [ssVal, wordVal_eq_mulVec_hw, ← yM_col_ssTop]
  rfl

theorem yM_mulVec_ssVal (γ : Matrix (Fin δ) (Fin δ) R) : yM ν R *ᵥ ssVal ν γ = wordVal ν.len γ := by
  rw [wordVal_eq_mulVec_hw, ← ssMat_col_ssTop, ← yM_col_ssTop]
  exact funext fun A => (congrFun₂ (yM_mul_ssMat γ) A (ssTop ν) :)

theorem span_ssVal [CharZero F] : Submodule.span F (Set.range (ssVal (R := F) ν)) = ⊤ := by
  refine Submodule.map_injective_of_injective (f := (yM ν F).mulVecLin) yMat_injective ?_
  rw [Submodule.map_top, range_yMat, V, VW_eq_span, Submodule.map_span, ← Set.range_comp]
  exact congrArg (Submodule.span F <| Set.range ·) (funext yM_mulVec_ssVal)

theorem ssMat_one : ssMat ν (1 : Matrix (Fin δ) (Fin δ) R) = 1 := by
  rw [ssMat, wordMat_one, Matrix.one_mul, yM_submatrix]

theorem ssMat_mul (γ γ' : Matrix (Fin δ) (Fin δ) R) : ssMat ν (γ * γ') = ssMat ν γ * ssMat ν γ' := by
  rw [ssMat, wordMat_mul, Matrix.mul_assoc, ← yM_mul_ssMat, ← Matrix.mul_assoc]
  rfl

theorem ssMat_mulVec_ssVal (γ x : Matrix (Fin δ) (Fin δ) R) : ssMat ν γ *ᵥ ssVal ν x = ssVal ν (γ * x) := by
  rw [← ssMat_col_ssTop, ← ssMat_col_ssTop, ssMat_mul]
  rfl

theorem ssForm_map (f : R →+* R') (H : Matrix (Fin δ) (Fin δ) R) : ssForm ν (H.map f) = (ssForm ν H).map f := by
  simp only [ssForm, Matrix.map_mul, transpose_map, yM_map, wordMat_map]

theorem ssForm_transpose (H : Matrix (Fin δ) (Fin δ) R) : ssForm ν Hᵀ = (ssForm ν H)ᵀ := by
  simp only [ssForm, transpose_mul, transpose_transpose, wordMat_transpose, Matrix.mul_assoc]

theorem ssForm_smul (c : R) (H : Matrix (Fin δ) (Fin δ) R) : ssForm ν (c • H) = c ^ ν.size • ssForm ν H := by
  rw [ssForm, wordMat_smul, ν.sum_len_eq_size, Matrix.mul_smul, Matrix.smul_mul, ssForm]

theorem ssForm_conj (γ H γ' : Matrix (Fin δ) (Fin δ) R) :
    ssForm ν (γᵀ * H * γ') = (ssMat ν γ)ᵀ * ssForm ν H * ssMat ν γ' := by
  simp only [ssForm, wordMat_mul, wordMat_transpose, Matrix.mul_assoc, yM_mul_ssMat]
  rw [← Matrix.mul_assoc, ← transpose_mul, ← yM_mul_ssMat, transpose_mul, Matrix.mul_assoc]

/-- The value of `H_ν` at two flag vectors is a product of determinants. -/
theorem ssVal_ssForm (H x y : Matrix (Fin δ) (Fin δ) R) :
    ssVal ν x ⬝ᵥ ssForm ν H *ᵥ ssVal ν y = ssVal ν (xᵀ * H * y) (ssTop ν) := by
  rw [ssForm, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, yM_mulVec_ssVal, yM_mulVec_ssVal,
    wordVal_dotProduct ν.len_le]
  rfl

theorem posDef_ssForm {H : Matrix (Fin δ) (Fin δ) ℝ} (hH : H.PosDef) : (ssForm ν H).PosDef :=
  (posDef_wordMat hH).conjTranspose_mul_mul_same yMat_injective

theorem isUnit_det_ssForm_one : IsUnit (ssForm ν (1 : Matrix (Fin δ) (Fin δ) ℚ)).det := by
  have h := (posDef_ssForm (ν := ν) .one).det_pos.ne'
  rw [← Matrix.map_one (Rat.castHom ℝ) (map_zero _) (map_one _), ssForm_map, ← RingHom.mapMatrix_apply,
    ← RingHom.map_det] at h
  exact Ne.isUnit ((map_ne_zero _).1 h)

theorem pr_eq (ν : Shape δ) : pr ν = yM ν ℚ * (ssForm ν 1)⁻¹ * (yM ν ℚ)ᵀ := by
  refine IsProj.projOf_eq ⟨⟨fun x => ?_, fun x hx => ?_⟩, show transpose _ = _ from ?_⟩
  · rw [mulVecLin_apply, ← mulVec_mulVec, ← mulVec_mulVec]
    exact yMat_mulVec_mem _
  · have h := nonsing_inv_mul _ (isUnit_det_ssForm_one (ν := ν))
    rw [mulVecLin_apply, ← yMat_mulVec_coord hx, mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc]
    rw [show (yM ν ℚ)ᵀ * yM ν ℚ = ssForm ν 1 by rw [ssForm, wordMat_one, Matrix.mul_one], h, Matrix.mul_one]
  · simp only [transpose_mul, transpose_transpose, transpose_nonsing_inv, ← ssForm_transpose, transpose_one,
      Matrix.mul_assoc]

/-! ## Products -/

theorem range_kronecker_yM [CharZero F] : LinearMap.range (yM ν F ⊗ₖ yM ν' F).mulVecLin = VV ν ν' F := by
  rw [← tensorSpan_range, range_yMat, range_yMat, VV]

theorem kronecker_yM_injective : Function.Injective (yM ν F ⊗ₖ yM ν' F).mulVec :=
  Function.LeftInverse.injective (g := fun x p => x (p.1.1, p.2.1)) fun z => by
    conv_rhs => rw [← one_mulVec z, ← one_kronecker_one, ← yM_submatrix, ← yM_submatrix]
    rfl

theorem ssAdd_mulVec_ssVal (γ : Matrix (Fin δ) (Fin δ) R) :
    (ssAdd ν ν').map Int.cast *ᵥ ssVal (ν + ν') γ = tensorOfTwo (ssVal ν γ) (ssVal ν' γ) := by
  ext p
  refine (congrFun (yM_mulVec_ssVal γ) ((Tab.addEquiv ν ν').symm (p.1.1, p.2.1))).trans ?_
  rw [wordVal_add, Function.comp_apply, Equiv.apply_symm_apply]
  rfl

theorem kronecker_mul_ssAdd : (yM ν R ⊗ₖ yM ν' R) * (ssAdd ν ν').map Int.cast =
    (yM (ν + ν') R).submatrix (Tab.addEquiv ν ν').symm id := by
  have h : (yM ν ℚ ⊗ₖ yM ν' ℚ) * (ssAdd ν ν').map Int.cast = (yM (ν + ν') ℚ).submatrix (Tab.addEquiv ν ν').symm id := by
    refine toLin'.injective (LinearMap.ext_on_range span_ssVal fun γ => ?_)
    rw [toLin'_apply, toLin'_apply, ← mulVec_mulVec, ssAdd_mulVec_ssVal, kronecker_mulVec_tensorOfTwo, yM_mulVec_ssVal,
      yM_mulVec_ssVal, ← ((Tab.addEquiv ν ν').comp_symm_eq _ _).2 (wordVal_add γ), ← yM_mulVec_ssVal]
    rfl
  ext p Q
  have h' := congrFun₂ h p Q
  simp only [mul_apply, kroneckerMap_apply, map_apply, submatrix_apply] at h' ⊢
  exact_mod_cast congrArg (Int.cast : ℤ → R) (by exact_mod_cast h')

theorem ssAdd_injective : Function.Injective ((ssAdd ν ν').map (Int.cast : ℤ → F)).mulVec := fun x y h => by
  have h' := congrArg ((yM ν F ⊗ₖ yM ν' F) *ᵥ ·) h
  simp only [mulVec_mulVec, kronecker_mul_ssAdd] at h'
  exact yMat_injective ((Tab.addEquiv ν ν').symm.surjective.injective_comp_right h')

theorem ssForm_add (H : Matrix (Fin δ) (Fin δ) R) : ssForm (ν + ν') H =
    ((ssAdd ν ν').map Int.cast)ᵀ * (ssForm ν H ⊗ₖ ssForm ν' H) * (ssAdd ν ν').map Int.cast := by
  have e := (reindex_addEquiv ν ν').symm.mat_eq H
  rw [Rep.mat_kron, mat_wordRep, mat_wordRep, mat_wordRep] at e
  rw [ssForm, ssForm, ssForm, mul_kronecker_mul, mul_kronecker_mul, kroneckerMap_transpose,
    Matrix.mul_assoc _ _ (_ ⊗ₖ _), ← Matrix.mul_assoc _ _ᵀ, ← transpose_mul, Matrix.mul_assoc _ (_ * _),
    Matrix.mul_assoc _ (_ ⊗ₖ _), kronecker_mul_ssAdd, e, transpose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv,
    Matrix.mul_assoc]
  rfl

/-! ## Maps on `V_ν ⊗ V_ν'` -/

variable [CharZero F] {A : Matrix (Tab lam) (Tab ν × Tab ν') ℚ}

theorem yM_mul_ssMap (h : A ∈ HomTo (pairRep ν ν') (VV ν ν' ℚ) lam) :
    yM lam ℚ * ssMap A = A * (yM ν ℚ ⊗ₖ yM ν' ℚ) :=
  yM_mul_submatrix fun _ => projOf_mul_eq_iff.1 h.2.2 _

private theorem map_mul_kronecker : (A * (yM ν ℚ ⊗ₖ yM ν' ℚ)).map (Rat.cast : ℚ → F) =
    A.map Rat.cast * (yM ν F ⊗ₖ yM ν' F) := by
  rw [← Rat.coe_castHom, Matrix.map_mul, kronecker_map, yM_map, yM_map]

theorem yM_mul_ssMap_map (h : A ∈ HomTo (pairRep ν ν') (VV ν ν' ℚ) lam) :
    yM lam F * (ssMap A).map Rat.cast = A.map Rat.cast * (yM ν F ⊗ₖ yM ν' F) := by
  rw [← map_mul_kronecker, ← yM_mul_ssMap h, ← Rat.coe_castHom, Matrix.map_mul, yM_map]

theorem ssMap_mul_ssMat (h : A ∈ HomTo (pairRep ν ν') (VV ν ν' ℚ) lam) (γ : Matrix (Fin δ) (Fin δ) F) :
    (ssMap A).map Rat.cast * (ssMat ν γ ⊗ₖ ssMat ν' γ) = ssMat lam γ * (ssMap A).map Rat.cast := by
  have e := (h.1.map_ratCast (F := F)).mul_mat γ
  rw [Rep.mat_kron, mat_wordRep, mat_wordRep, mat_wordRep] at e
  refine ext_iff_mulVec.2 fun x => yMat_injective ?_
  simp only [mulVec_mulVec, ← Matrix.mul_assoc, yM_mul_ssMat]
  rw [Matrix.mul_assoc (wordMat _ _), yM_mul_ssMap_map h, Matrix.mul_assoc, ← mul_kronecker_mul, yM_mul_ssMat,
    yM_mul_ssMat, mul_kronecker_mul, ← Matrix.mul_assoc, e, Matrix.mul_assoc]

theorem wt_eq_of_ssMap_ne_zero (h : A ∈ HomTo (pairRep ν ν') (VV ν ν' ℚ) lam) {Q : SST lam} {p : SST ν × SST ν'}
    (h0 : ssMap A Q p ≠ 0) : p.1.1.wt + p.2.1.wt = Q.1.wt := by
  obtain ⟨B, -, hB⟩ := Finset.exists_ne_zero_of_sum_ne_zero h0
  simp only [kroneckerMap_apply, map_apply, ne_eq, mul_eq_zero, Int.cast_eq_zero, not_or, id] at hB
  rw [← wt_eq_of_yMat_ne_zero hB.2.1, ← wt_eq_of_yMat_ne_zero hB.2.2]
  exact (h.1.wt_eq hB.1).symm

theorem ssMap_mulVec_eq_zero_iff (h : A ∈ HomTo (pairRep ν ν') (VV ν ν' ℚ) lam) {x : SST ν × SST ν' → F} :
    (ssMap A).map Rat.cast *ᵥ x = 0 ↔ A.map Rat.cast *ᵥ (yM ν F ⊗ₖ yM ν' F) *ᵥ x = 0 := by
  rw [mulVec_mulVec, ← yM_mul_ssMap_map h, ← mulVec_mulVec, ← yMat_injective.eq_iff, mulVec_zero]

end QL
