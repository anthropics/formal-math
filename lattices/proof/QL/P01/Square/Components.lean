/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Lemmas.Descent.Square
import QL.P01.Weyl.Decomp
import QL.P01.Weyl.Full
import QL.LinAlg.Tensor.Two
import QL.P01.Weyl.Standard
import QL.P01.Weyl.Tab

/-! # Forms `u ∘ R` and components of bilinear forms on `V_ν` (Theorem 21.2 (a), proof of Lemma 21.9)

Forms and functionals are written in the coordinates `x_Q`. -/

public section

namespace QL.Square

open Matrix
open scoped Kronecker

variable {δ : ℕ} {ν ν' μ μ' : Shape δ} {ι κ : Type} {E F F' : Type} [Field E] [Field F] [Field F']

theorem sigmaOf_eq [Fintype ι] (R : Matrix (Tab μ) ι ℚ) : sigmaOf F R = Rᵀ.map Rat.cast *ᵥ hw μ F := by
  ext p
  simp [sigmaOf, hw]

theorem sigmaOf_mem [CharZero F] {R : Matrix (Tab μ) (Tab ν × Tab ν') ℚ}
    (hR : R ∈ HomTo (pairRep ν ν') (VV ν ν' ℚ) μ) : sigmaOf F R ∈ VV ν ν' F := by
  rw [sigmaOf_eq, ← extQ_VV]
  exact Hom.mulVec_mem (Hom.transpose hR) _

/-- `V_(2ν)` is spanned by the squares of the flag vectors. -/
theorem Vsq_eq_span : Vsq ν F = Submodule.span F {z | ∃ y, IsFlagTensor ν.len y ∧ z = tensorOfTwo y y} := by
  refine le_antisymm (fun z hz => ?_) (Submodule.span_le.2 ?_)
  · have h := (Submodule.span_le (p := (Submodule.span F {z | ∃ y, IsFlagTensor ν.len y ∧ z = tensorOfTwo y y}).comap
      (LinearMap.funLeft F F (Tab.addEquiv ν ν).symm))).2 ?_ hz
    · simpa [← LinearMap.comp_apply, ← LinearMap.funLeft_comp] using h
    rintro _ ⟨c, x, hx, rfl⟩
    refine Submodule.smul_mem _ c (Submodule.subset_span ⟨_, ⟨1, x, hx, rfl⟩, funext fun p => ?_⟩)
    rw [LinearMap.funLeft_apply, wordVal_add, Function.comp_apply, Equiv.apply_symm_apply, one_smul]
  · rintro _ ⟨_, ⟨c, x, hx, rfl⟩, rfl⟩
    refine Submodule.subset_span ⟨c * c, x, hx, funext fun A => ?_⟩
    simp [wordVal_add, tensorOfTwo_apply, mul_assoc]

theorem formOf_apply [Fintype ι] [Fintype κ] (A : Matrix κ (ι × ι) F) (u : κ → F) (x y : ι → F) :
    x ⬝ᵥ formOf A u *ᵥ y = u ⬝ᵥ A *ᵥ tensorOfTwo x y := by
  rw [dotProduct_mulVec u, dotProduct_comm _ (tensorOfTwo x y), tensorOfTwo_dotProduct_eq]
  rfl

theorem formOf_map [Fintype κ] (f : F →+* F') (A : Matrix κ (ι × ι) F) (u : κ → F) :
    (formOf A u).map f = formOf (A.map f) (f ∘ u) := by
  ext
  simp [formOf, ofPairs_apply, vecMul, dotProduct]

theorem ssR_map (f : F →+* F') (R : Matrix (Tab μ) (Tab ν × Tab ν') ℚ) :
    (ssR F R).map f = ssR F' R := by
  ext
  simp

theorem ssComp_map [CharZero F] [CharZero F'] (f : F →+* F') (R : Matrix (Tab μ) (Tab ν × Tab ν) ℚ)
    (X : Matrix (SST ν) (SST ν) F) : ssComp R (X.map f) = f ∘ ssComp R X := by
  ext
  simp [ssComp, vecMul, dotProduct]

/-- PAPER. Theorem 21.2 (a): `compMat R` is the matrix of the component. -/
theorem ssComp_eq_compMat [CharZero F] (R : Matrix (Tab μ) (Tab ν × Tab ν) ℚ)
    (X : Matrix (SST ν) (SST ν) F) : ssComp R X = X.uncurry ᵥ* (compMat R).map Rat.cast := by
  refine (vecMul_smul ..).symm.trans (congrArg _ ?_)
  ext
  simp [compMat]

section Coordinates

variable {R : Matrix (Tab μ) (Tab ν × Tab ν') ℚ} {R' : Matrix (Tab μ') (Tab ν × Tab ν') ℚ}

private theorem submatrix_kronecker_yM :
    (yM ν E ⊗ₖ yM ν' E).submatrix (fun p : SST ν × SST ν' => (p.1.1, p.2.1)) id = 1 := by
  rw [← one_kronecker_one, ← yM_submatrix, ← yM_submatrix]
  rfl

/-- A vector of `V_ν ⊗ V_ν'` is recovered from its coordinates `x_Q`. -/
private theorem kronecker_yM_mul {A : Matrix (Tab ν × Tab ν') κ ℚ} (hA : ∀ j, A.col j ∈ VV ν ν' ℚ) :
    (yM ν ℚ ⊗ₖ yM ν' ℚ) * A.submatrix (fun p => (p.1.1, p.2.1)) id = A := by
  choose x hx using fun j => range_kronecker_yM.ge (hA j)
  obtain rfl : (yM ν ℚ ⊗ₖ yM ν' ℚ) * (of x)ᵀ = A := Matrix.ext fun i j => congrFun (hx j) i
  rw [submatrix_mul _ _ _ id _ Function.bijective_id, submatrix_kronecker_yM, Matrix.one_mul, submatrix_id_id]

private theorem ssMap_mul_ssAdj (h : R' ∈ HomTo (pairRep ν ν') (VV ν ν' ℚ) μ') :
    ssMap R * ssAdj R' = (R * R'ᵀ * yM μ' ℚ).submatrix (fun Q : SST μ => Q.1) id := by
  rw [Matrix.mul_assoc, ← kronecker_yM_mul (A := R'ᵀ * yM μ' ℚ) fun j =>
    projOf_mul_eq_iff.1 (Hom.transpose h).2.2 ((yM μ' ℚ).col j), ← Matrix.mul_assoc]
  rfl

private theorem ssAdj_mul_ssMap (h : R ∈ HomTo (pairRep ν ν') (VV ν ν' ℚ) μ) : ssAdj R * ssMap R =
    (Rᵀ * R * (yM ν ℚ ⊗ₖ yM ν' ℚ)).submatrix (fun p => (p.1.1, p.2.1)) id := by
  rw [Matrix.mul_assoc, ← yM_mul_ssMap h, ← Matrix.mul_assoc]
  rfl

theorem ssComp_formOf_eq (R : Matrix (Tab μ) (Tab ν × Tab ν) ℚ) [Fintype κ] (A : Matrix κ (SST ν × SST ν) E)
    (u : κ → E) : ssComp R (formOf A u) = (homInner R R : E)⁻¹ • u ᵥ* (A * (ssAdj R).map Rat.cast) :=
  congrArg ((homInner R R : E)⁻¹ • ·) (vecMul_vecMul u A _)

theorem formOf_submatrix_swap {ι : Type} [Fintype κ] (A : Matrix κ (ι × ι) E) (u : κ → E) :
    formOf (A.submatrix id Prod.swap) u = (formOf A u)ᵀ := rfl

/-- A bilinear form as a functional on the tensor square. -/
@[expose] def flat : Matrix ι ι E →ₗ[E] ι × ι → E := ⟨⟨fun X p => X p.1 p.2, fun _ _ => rfl⟩, fun _ _ => rfl⟩

theorem flat_formOf [Fintype ι] [Fintype κ] (A : Matrix κ (ι × ι) E) (u : κ → E) (x : ι × ι → E) :
    flat (formOf A u) ⬝ᵥ x = u ⬝ᵥ A *ᵥ x := (dotProduct_mulVec u A x).symm

theorem flat_transpose [Fintype ι] (X : Matrix ι ι E) (x : ι × ι → E) :
    flat Xᵀ ⬝ᵥ x = flat X ⬝ᵥ x ∘ Prod.swap := Fintype.sum_equiv (Equiv.prodComm _ _) _ _ fun _ => rfl

variable [CharZero E] {R : Matrix (Tab μ) (Tab ν × Tab ν) ℚ} {c : ℚ} (h : R.submatrix id Prod.swap = c • R)
include h

private theorem ssAdj_swap :
    ((ssAdj R).map (Rat.cast : ℚ → E)).submatrix Prod.swap id = (c : E) • (ssAdj R).map Rat.cast := by
  change (ssAdj (R.submatrix id Prod.swap)).map _ = _
  rw [h, ssAdj, transpose_smul, Matrix.smul_mul]
  exact Matrix.ext fun _ _ => Rat.cast_mul ..

/-- The interchange of the two factors preserves `I = R* V` if it multiplies `R` by a number. -/
private theorem swap_mem_range {x : SST ν × SST ν → E}
    (hx : x ∈ LinearMap.range ((ssAdj R).map (Rat.cast : ℚ → E)).mulVecLin) :
    x ∘ Prod.swap ∈ LinearMap.range ((ssAdj R).map (Rat.cast : ℚ → E)).mulVecLin := by
  obtain ⟨y, rfl⟩ := hx
  refine ⟨(c : E) • y, ?_⟩
  rw [mulVecLin_apply, mulVec_smul, ← smul_mulVec, ← ssAdj_swap h]
  rfl

/-- Proof of 21.9, (i): the interchange of the two factors multiplies `u ∘ R` by the sign of `R`. -/
private theorem formOf_transpose (u : SST μ → E) : (formOf (ssR E R) u)ᵀ = (c : E) • formOf (ssR E R) u := by
  have e : (ssMap R).submatrix id Prod.swap = ssMap (R.submatrix id Prod.swap) :=
    Matrix.ext fun _ _ => Fintype.sum_equiv (Equiv.prodComm _ _) _ _ fun _ => congrArg _ (mul_comm ..)
  rw [h, ssMap, ssMap, Matrix.smul_mul] at e
  rw [← formOf_submatrix_swap, ← map_smul, show (ssR E R).submatrix id Prod.swap = (c : E) • ssR E R from
    Matrix.ext fun i j => (congrArg Rat.cast (congrFun₂ e i j)).trans (Rat.cast_mul ..)]
  exact congrArg Matrix.ofPairs ((vecMul_smul ..).trans (smul_vecMul ..).symm)

/-- The interchange of the two factors multiplies a component by the sign of the map. -/
theorem ssComp_transpose (X : Matrix (SST ν) (SST ν) E) : ssComp R Xᵀ = (c : E) • ssComp R X := by
  have e : flat Xᵀ ᵥ* (ssAdj R).map Rat.cast = flat X ᵥ* ((ssAdj R).map Rat.cast).submatrix Prod.swap id :=
    funext fun _ => flat_transpose ..
  refine (congrArg ((homInner R R : E)⁻¹ • ·) e).trans ?_
  rw [ssAdj_swap h, vecMul_smul, smul_comm]
  rfl

end Coordinates

variable {𝒜 : Type} [LinearOrder 𝒜] {lam : 𝒜 → Shape δ}

theorem mem_ssFil {R : ∀ α, Matrix (Tab (lam α)) (Tab ν × Tab ν) ℚ} {α : 𝒜} {x : SST ν × SST ν → E} :
    x ∈ ssFil E R α ↔ ∀ β > α, ssR E (R β) *ᵥ x = 0 := by
  simp [ssFil]

variable [CharZero E] {R : ∀ α, Matrix (Tab (lam α)) (Tab ν × Tab ν) ℚ}
  {π : ∀ α, Matrix (Tab (lam α)) (Tab ν × Tab ν) ℤ} (h : DecompHyp ν ν lam R π)
include h

theorem ssR_mul_ssAdj (α : 𝒜) :
    ssR E (R α) * (ssAdj (R α)).map Rat.cast = (pieceNorm R α : E) • (1 : Matrix _ _ E) := by
  have e : pr (lam α) * yM (lam α) ℚ = yM (lam α) ℚ := projOf_mul_eq_iff.2 yMat_mulVec_mem
  rw [ssR, ← Rat.coe_castHom, ← Matrix.map_mul, ssMap_mul_ssAdj (h.hom α), h.mul_transpose, Matrix.smul_mul, e,
    submatrix_smul, Pi.smul_apply, Pi.smul_apply, yM_submatrix]
  ext i j
  by_cases hij : i = j <;> simp [hij]

theorem ssR_mul_ssAdj_of_ne {α β : 𝒜} (hne : α ≠ β) :
    ssR E (R α) * (ssAdj (R β)).map (Rat.cast : ℚ → E) = 0 := by
  rw [ssR, ← Rat.coe_castHom, ← Matrix.map_mul, ssMap_mul_ssAdj (h.hom β), h.orth _ _ hne, Matrix.zero_mul]
  exact Matrix.map_zero _ Rat.cast_zero

theorem ssComp_formOf (α : 𝒜) (u : SST (lam α) → E) : ssComp (R α) (formOf (ssR E (R α)) u) = u := by
  rw [ssComp_formOf_eq, ssR_mul_ssAdj h, vecMul_smul, vecMul_one]
  exact inv_smul_smul₀ (Rat.cast_ne_zero.2 (h.pieceNorm_pos α).ne') u

theorem ssComp_formOf_of_ne {α β : 𝒜} (hne : α ≠ β) (u : SST (lam β) → E) :
    ssComp (R α) (formOf (ssR E (R β)) u) = 0 := by
  rw [ssComp_formOf_eq, ssR_mul_ssAdj_of_ne h hne.symm, vecMul_zero, smul_zero]

/-- Proof of 21.2, Step 2: the components of a sum `∑ u_β ∘ R_β` are the `u_β`. -/
theorem ssComp_sum {ℬ : Type} [Fintype ℬ] {i : ℬ → 𝒜} (hi : Function.Injective i)
    (u : ∀ β, SST (lam (i β)) → E) (α : ℬ) : ssComp (R (i α)) (∑ β, formOf (ssR E (R (i β))) (u β)) = u α := by
  rw [map_sum, Fintype.sum_eq_single α fun β hβ => ssComp_formOf_of_ne h (hi.ne hβ.symm) _, ssComp_formOf h]

/-- The component at `α` vanishes exactly if the form vanishes on `I_α`. -/
theorem ssComp_eq_zero_iff (α : 𝒜) (X : Matrix (SST ν) (SST ν) E) :
    ssComp (R α) X = 0 ↔ ∀ y, flat X ⬝ᵥ (ssAdj (R α)).map Rat.cast *ᵥ y = 0 := by
  simp only [dotProduct_mulVec, dotProduct_eq_zero_iff]
  exact smul_eq_zero_iff_right (inv_ne_zero (Rat.cast_ne_zero.2 (h.pieceNorm_pos α).ne'))

variable [Fintype 𝒜]

theorem sum_ssAdj_mul_ssR :
    ∑ α, (pieceNorm R α : E)⁻¹ • ((ssAdj (R α)).map Rat.cast * ssR E (R α)) = 1 := by
  have e : (pr ν ⊗ₖ pr ν) * (yM ν ℚ ⊗ₖ yM ν ℚ) = yM ν ℚ ⊗ₖ yM ν ℚ := by
    rw [← mul_kronecker_mul, show pr ν * yM ν ℚ = yM ν ℚ from projOf_mul_eq_iff.2 yMat_mulVec_mem]
  rw [← h.sum_proj, Matrix.sum_mul] at e
  ext i j
  have := (congrFun₂ e (i.1.1, i.2.1) j).trans (congrFun₂ submatrix_kronecker_yM i j)
  simp only [Matrix.sum_apply, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul] at this
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, ssR, ← Rat.coe_castHom, ← Matrix.map_mul,
    ssAdj_mul_ssMap (h.hom _), map_apply, submatrix_apply, id]
  simpa [one_apply, apply_ite (Rat.cast : ℚ → E)] using congrArg (Rat.cast : ℚ → E) this

/-- Proof of 21.2, Step 2: every bilinear form is the sum of the `[X]_α ∘ R_α`. -/
theorem sum_formOf_ssComp (X : Matrix (SST ν) (SST ν) E) :
    ∑ α, formOf (ssR E (R α)) (ssComp (R α) X) = X := by
  have e := congrArg ((fun p => X p.1 p.2) ᵥ* ·) (sum_ssAdj_mul_ssR (E := E) h)
  simp only [vecMul_sum, vecMul_smul, vecMul_one, ← vecMul_vecMul] at e
  ext i j
  rw [Matrix.sum_apply, ← congrFun e (i, j), Finset.sum_apply]
  exact Finset.sum_congr rfl fun α _ => congrFun (smul_vecMul ..) _

/-- `X_(≤ α) = ⨁_(β ≤ α) I_β` in the coordinates `x_Q`. -/
private theorem ssFil_eq (α : 𝒜) :
    ssFil E R α = ⨆ β ≤ α, LinearMap.range ((ssAdj (R β)).map (Rat.cast : ℚ → E)).mulVecLin := by
  refine le_antisymm (fun x hx => ?_) (iSup₂_le fun β hβ => ?_)
  · rw [← one_mulVec x, ← sum_ssAdj_mul_ssR h, sum_mulVec]
    refine sum_mem fun β _ => ?_
    rw [smul_mulVec, ← mulVec_mulVec]
    refine Submodule.smul_mem _ _ ?_
    rcases le_or_gt β α with hle | hlt
    · exact Submodule.mem_iSup_of_mem β (Submodule.mem_iSup_of_mem hle ⟨_, rfl⟩)
    · rw [mem_ssFil.1 hx β hlt, mulVec_zero]
      exact zero_mem _
  · rintro _ ⟨y, rfl⟩
    exact mem_ssFil.2 fun γ hγ => by
      rw [mulVecLin_apply, mulVec_mulVec, ssR_mul_ssAdj_of_ne h (hβ.trans_lt hγ).ne', zero_mulVec]

/-- Proof of 21.9, (i): a sum `X = ∑ u_β ∘ R_β` vanishes on `X_(≤ α)` if and only if `u_β = 0` for all `β ≤ α`. -/
theorem vanish_iff (α : 𝒜) (X : Matrix (SST ν) (SST ν) E) :
    (∀ x ∈ ssFil E R α, flat X ⬝ᵥ x = 0) ↔ ∀ β ≤ α, ssComp (R β) X = 0 := by
  simp only [ssComp_eq_zero_iff h, ssFil_eq h]
  exact ⟨fun h0 β hβ y => h0 _ (Submodule.mem_iSup_of_mem β (Submodule.mem_iSup_of_mem hβ ⟨y, rfl⟩)),
    fun h0 => iSup₂_le (a := LinearMap.ker (dotProductBilin E E (flat X))) fun β hβ _ ⟨y, hy⟩ => hy ▸ h0 β hβ y⟩

variable {p : 𝒜 → Prop} (hp : ∀ α, p α → (R α).submatrix id Prod.swap = R α)
  (hn : ∀ α, ¬p α → (R α).submatrix id Prod.swap = -R α)

omit h [Fintype 𝒜] [LinearOrder 𝒜] in
include hn in
/-- A symmetric form has no components with the sign `-`. -/
theorem ssComp_eq_zero_of_isSymm {α : 𝒜} (hα : ¬p α) {X : Matrix (SST ν) (SST ν) E} (hX : X.IsSymm) :
    ssComp (R α) X = 0 := by
  have e := ssComp_transpose ((hn α hα).trans (neg_one_smul ℚ _).symm) X
  rw [hX.eq, Rat.cast_neg, Rat.cast_one, neg_one_smul, eq_neg_iff_add_eq_zero, ← two_smul E] at e
  exact (smul_eq_zero_iff_right two_ne_zero).1 e

omit h [Fintype 𝒜] [LinearOrder 𝒜] in
include hp in
/-- The form `u ∘ R_α` is symmetric for the sign `+`. -/
theorem isSymm_formOf {α : 𝒜} (hα : p α) (u : SST (lam α) → E) : (formOf (ssR E (R α)) u).IsSymm := by
  simpa using! formOf_transpose ((hp α hα).trans (one_smul ℚ _).symm) u

include hp hn

/-- Proof of 21.9, (ii): the interchange of the factors preserves the `I_β`, hence `X_(≤ α)`. -/
theorem swap_mem_ssFil {α : 𝒜} {x : SST ν × SST ν → E} (hx : x ∈ ssFil E R α) :
    x ∘ Prod.swap ∈ ssFil E R α := by
  rw [ssFil_eq h] at hx ⊢
  rw [show x ∘ Prod.swap = LinearMap.funLeft E E Prod.swap x from rfl, ← Submodule.mem_comap]
  refine (iSup₂_le (fun β hβ y hy => ?_) : _ ≤ Submodule.comap _ _) hx
  refine Submodule.mem_iSup_of_mem β (Submodule.mem_iSup_of_mem hβ ?_)
  by_cases hb : p β
  · exact swap_mem_range ((hp β hb).trans (one_smul ℚ _).symm) hy
  · exact swap_mem_range ((hn β hb).trans (neg_one_smul ℚ _).symm) hy

/-- Proof of 21.9, (i): the symmetric forms are the sums over the `α` with the sign `+`. -/
theorem isSymm_iff_ssComp {X : Matrix (SST ν) (SST ν) E} : X.IsSymm ↔ ∀ α, ¬p α → ssComp (R α) X = 0 := by
  refine ⟨fun hX α hα => ssComp_eq_zero_of_isSymm hn hα hX, fun h0 => ?_⟩
  rw [← sum_formOf_ssComp h X, IsSymm, transpose_sum]
  refine Finset.sum_congr rfl fun α _ => (em (p α)).elim (isSymm_formOf hp · _) fun hα => ?_
  rw [h0 α hα, map_zero, transpose_zero]

end QL.Square
