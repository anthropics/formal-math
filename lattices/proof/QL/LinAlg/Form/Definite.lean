/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.LinAlg.Form.Gram
public import QL.Tactic.Num.Sign

/-! # Positive definite and semidefinite matrices, by the values of their forms -/

public section

namespace Matrix

open QL

variable {ι κ R : Type*} {A : Matrix ι ι R}

theorem PosDef.isUnit_det [Fintype ι] [DecidableEq ι] [Field R] [PartialOrder R] [StarRing R] (h : A.PosDef) :
    IsUnit A.det := (isUnit_iff_isUnit_det A).1 h.isUnit

section
variable [Ring R] [PartialOrder R] [StarRing R]

theorem posDef_submatrix_equiv (e : κ ≃ ι) : (A.submatrix e e).PosDef ↔ A.PosDef :=
  ⟨fun h => by simpa using h.submatrix e.symm.injective, fun h => h.submatrix e.injective⟩

theorem PosSemidef.diag_le_trace [Fintype ι] [IsOrderedAddMonoid R] (h : A.PosSemidef) (i : ι) : A i i ≤ A.trace :=
  Finset.single_le_sum (f := A.diag) (fun _ _ => h.diag_nonneg) (Finset.mem_univ i)

variable [TrivialStar R]

theorem PosSemidef.isSymm (h : A.PosSemidef) : A.IsSymm := h.1.isSymm

theorem PosDef.isSymm (h : A.PosDef) : A.IsSymm := h.1.isSymm

variable [Fintype ι] [Fintype κ]

theorem PosSemidef.conj (h : A.PosSemidef) (E : Matrix κ ι R) : (E * A * Eᵀ).PosSemidef :=
  conjTranspose_eq_transpose_of_trivial E ▸ h.mul_mul_conjTranspose_same E

theorem PosDef.conj (h : A.PosDef) {E : Matrix κ ι R} (hE : Function.Injective fun v => v ᵥ* E) :
    (E * A * Eᵀ).PosDef := conjTranspose_eq_transpose_of_trivial E ▸ h.mul_mul_conjTranspose_same hE

variable [StarOrderedRing R]

theorem posSemidef_transpose_mul (E : Matrix κ ι R) : (Eᵀ * E).PosSemidef :=
  conjTranspose_eq_transpose_of_trivial E ▸ posSemidef_conjTranspose_mul_self E

theorem posSemidef_mul_transpose (E : Matrix ι κ R) : (E * Eᵀ).PosSemidef := posSemidef_transpose_mul Eᵀ

omit [Fintype κ]

theorem posSemidef_vecMulVec_self (w : ι → R) : (vecMulVec w w).PosSemidef := by
  simpa using posSemidef_vecMulVec_self_star w

theorem posSemidef_sum_vecMulVec (g : κ → ι → R) (t : Finset κ) : (∑ l ∈ t, vecMulVec (g l) (g l)).PosSemidef :=
  posSemidef_sum _ fun l _ => posSemidef_vecMulVec_self (g l)

end

variable [Fintype ι] [CommRing R] [LinearOrder R] [StarRing R] [TrivialStar R] {x : ι → R}

theorem _root_.QL.posDef_iff_quad : A.PosDef ↔ A.IsSymm ∧ ∀ x, x ≠ 0 → 0 < quad A x := by
  rw [posDef_iff_dotProduct_mulVec]
  simp only [IsHermitian, conjTranspose_eq_transpose_of_trivial, IsSymm, star_trivial, quad_apply]

theorem _root_.QL.posSemidef_iff_quad : A.PosSemidef ↔ A.IsSymm ∧ ∀ x, 0 ≤ quad A x := by
  rw [posSemidef_iff_dotProduct_mulVec]
  simp only [IsHermitian, conjTranspose_eq_transpose_of_trivial, IsSymm, star_trivial, quad_apply]

theorem PosSemidef.quad_nonneg (hA : A.PosSemidef) (x : ι → R) : 0 ≤ quad A x := (posSemidef_iff_quad.1 hA).2 x

theorem PosDef.quad_pos (hA : A.PosDef) (hx : x ≠ 0) : 0 < quad A x := (posDef_iff_quad.1 hA).2 x hx

@[sign] theorem PosDef.quad_nonneg (hA : A.PosDef) (x : ι → R) : 0 ≤ quad A x := hA.posSemidef.quad_nonneg x

theorem PosDef.eq_zero_of_quad_eq_zero (hA : A.PosDef) (hx : quad A x = 0) : x = 0 :=
  by_contra fun ne => (hA.quad_pos ne).ne' hx

theorem PosSemidef.fromBlocks [Fintype κ] [IsOrderedAddMonoid R] {D : Matrix κ κ R} (hA : A.PosSemidef)
    (hD : D.PosSemidef) : (fromBlocks A 0 0 D).PosSemidef :=
  posSemidef_iff_quad.2 ⟨hA.isSymm.fromBlocks transpose_zero hD.isSymm, fun _ =>
    (add_nonneg (hA.quad_nonneg _) (hD.quad_nonneg _)).trans_eq (quad_fromBlocks ..).symm⟩

section
variable [DecidableEq ι] [StarOrderedRing R] [NoZeroDivisors R] (h : IsUnit A.det)
include h

theorem posDef_transpose_mul : (Aᵀ * A).PosDef :=
  conjTranspose_eq_transpose_of_trivial A ▸
    PosDef.conjTranspose_mul_self A (mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det A).2 h))

theorem posDef_mul_transpose : (A * Aᵀ).PosDef := posDef_transpose_mul (isUnit_det_transpose A h)

end

/-! ## Descent along an embedding of ordered rings -/

section
variable {S : Type*} [CommRing S] [LinearOrder S] [StarRing S] [TrivialStar S] {f : R →+* S} (hf : StrictMono f)
include hf

theorem PosSemidef.of_map (h : (A.map f).PosSemidef) : A.PosSemidef :=
  posSemidef_iff_quad.2 ⟨map_injective hf.injective h.isSymm, fun x =>
    hf.le_iff_le.1 ((map_zero f).trans_le ((h.quad_nonneg _).trans_eq (quad_map f A x)))⟩

theorem PosDef.of_map (h : (A.map f).PosDef) : A.PosDef :=
  posDef_iff_quad.2 ⟨map_injective hf.injective h.isSymm, fun x ne => hf.lt_iff_lt.1 ((map_zero f).trans_lt
    ((h.quad_pos ((map_ne_zero_iff _ (castVec_injective hf.injective)).2 ne)).trans_eq (quad_map f A x)))⟩

end

end Matrix

namespace QL

open Matrix

variable {ι κ F : Type*} [Fintype ι] [Field F] [LinearOrder F] [StarRing F] {A : Matrix ι ι F}

theorem quad_inv_mulVec_self [DecidableEq ι] (hA : A.PosDef) (w : ι → F) : quad A (A⁻¹ *ᵥ w) = quad A⁻¹ w :=
  bilin_inv_mulVec hA.isUnit_det w w

variable [TrivialStar F]

theorem posDef_gramQ [Fintype κ] {V : Matrix κ ι F} (hA : A.PosDef) (hV : LinearIndependent F V.row) :
    (gramQ A V).PosDef := gramQ_eq A V ▸ hA.conj (vecMul_injective_iff.2 hV)

variable [IsStrictOrderedRing F]

theorem posDef_rowsGram_of_indep [Fintype κ] {B : Matrix κ ι ℤ} (hA : A.PosDef)
    (hB : LinearIndependent ℤ B.row) : (rowsGram A B).PosDef :=
  posDef_gramQ hA (linearIndependent_row_map_intCast.2 hB)

theorem posDef_rowsGram [DecidableEq ι] {B : Matrix ι ι ℤ} (hA : A.PosDef) (hB : B.det ≠ 0) :
    (rowsGram A B).PosDef := posDef_rowsGram_of_indep hA (linearIndependent_rows_of_det_ne_zero hB)

/-! ## Gram matrices of a symmetric form -/

section
variable {V : Type*} [AddCommGroup V] [Module F V] {B : LinearMap.BilinForm F V} {e : ι → V}
  (symm : ∀ i j, B (e i) (e j) = B (e j) (e i))
include symm
omit [IsStrictOrderedRing F]

theorem posSemidef_gramOn : (gramOn B e).PosSemidef ↔ ∀ x ∈ Submodule.span F (Set.range e), 0 ≤ B x x := by
  simp only [posSemidef_iff_quad, quad_gramOn, Submodule.mem_span_range_iff_exists_fun]
  exact ⟨fun h _ ⟨x, e⟩ => e ▸ h.2 x, fun h => ⟨.ext fun i j => symm j i, fun x => h _ ⟨x, rfl⟩⟩⟩

theorem posDef_gramOn (li : LinearIndependent F e) (pos : ∀ x ∈ Submodule.span F (Set.range e), x ≠ 0 → 0 < B x x) :
    (gramOn B e).PosDef :=
  posDef_iff_quad.2 ⟨.ext fun i j => symm j i, fun x hx => quad_gramOn B e x ▸
    pos _ ((Submodule.mem_span_range_iff_exists_fun F).2 ⟨x, rfl⟩) fun h =>
      hx (funext (Fintype.linearIndependent_iff.1 li x h))⟩

end

end QL

/-! ## The kernel of a semidefinite form -/

namespace Matrix

open QL

variable {ι κ F : Type*} [Fintype ι] [Field F] [LinearOrder F] [IsStrictOrderedRing F] [StarRing F] [TrivialStar F]
  {A : Matrix ι ι F}

/-- A vector on which a semidefinite form vanishes lies in its kernel. -/
theorem PosSemidef.mulVec_eq_zero (h : A.PosSemidef) {x : ι → F} (zero : quad A x = 0) : A *ᵥ x = 0 :=
  dotProduct_eq_zero _ fun y => (dotProduct_comm ..).trans <| (h.isSymm.bilin_comm y x).trans <|
    LinearMap.congr_fun ((A.bilin.apply_apply_same_eq_zero_iff h.quad_nonneg ⟨h.isSymm.bilin_comm⟩).1 zero) y

theorem posDef_iff_ker : A.PosDef ↔ A.PosSemidef ∧ LinearMap.ker A.mulVecLin = ⊥ := by
  refine ⟨fun h => ⟨h.posSemidef, eq_bot_iff.2 fun x (hx : A *ᵥ x = 0) => h.eq_zero_of_quad_eq_zero ?_⟩,
    fun ⟨h, ker⟩ => posDef_iff_quad.2 ⟨h.isSymm, fun x hx => (h.quad_nonneg x).lt_of_ne' fun zero => ?_⟩⟩
  exacts [by simp [quad_apply, hx], hx (ker.le (h.mulVec_eq_zero zero))]

theorem PosSemidef.posDef_of_det_ne_zero [DecidableEq ι] (h : A.PosSemidef) (ne : A.det ≠ 0) : A.PosDef :=
  posDef_iff_ker.2 ⟨h, eq_bot_iff.2 fun _ => eq_zero_of_mulVec_eq_zero ne⟩

theorem PosDef.fromBlocks [DecidableEq ι] [Fintype κ] [DecidableEq κ] {D : Matrix κ κ F}
    (hA : A.PosDef) (hD : D.PosDef) : (fromBlocks A 0 0 D).PosDef :=
  (hA.posSemidef.fromBlocks hD.posSemidef).posDef_of_det_ne_zero <| by
    rw [det_fromBlocks_zero₂₁]; exact mul_ne_zero hA.isUnit_det.ne_zero hD.isUnit_det.ne_zero

/-- A symmetric form is semidefinite if and only if it is definite on a complement of its kernel. -/
theorem IsSymm.posSemidef_iff_posDef_gramOn [Fintype κ] {b : κ → ι → F} (hA : A.IsSymm) (hb : LinearIndependent F b)
    (hc : IsCompl (LinearMap.ker A.mulVecLin) (Submodule.span F (Set.range b))) :
    A.PosSemidef ↔ (gramOn A.bilin b).PosDef := by
  refine ⟨fun h => posDef_gramOn (fun _ _ => hA.bilin_comm ..) hb fun x hx ne => (h.quad_nonneg x).lt_of_ne' ?_,
    fun h => posSemidef_iff_quad.2 ⟨hA, fun x => ?_⟩⟩
  · exact fun zero => ne (Submodule.disjoint_def.1 hc.disjoint x (h.mulVec_eq_zero zero) hx)
  obtain ⟨y, hy : A *ᵥ y = 0, z, hz, rfl⟩ := Submodule.mem_sup.1 (hc.sup_eq_top.ge (Submodule.mem_top (x := x)))
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun F).1 hz
  rw [quad_add hA, hA.bilin_comm, quad_apply, bilin_apply, hy, ← bilin_self, ← quad_gramOn]
  simpa using h.quad_nonneg c

end Matrix
