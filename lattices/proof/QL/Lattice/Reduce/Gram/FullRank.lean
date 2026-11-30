/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Routines.Lattice
import QL.LinAlg.Hermite.Basic
import QL.Lattice.Reduce.Gram.Size
import QL.LinAlg.Positive.Factor
public import QL.LinAlg.Gram.Definite

/-! # A basis from a full-rank set (P01 Lemma A.1)

The lattice is `ℤ^n` with the Gram matrix `G`; the rows of `V` are the full-rank set, the rows of the result the
basis. -/

public section

namespace QL

open Matrix

variable {n : ℕ} {K : Type*} [Field K] [LinearOrder K] [FloorRing K]
  [IsStrictOrderedRing K] [StarRing K] [TrivialStar K] {G : Matrix (Fin n) (Fin n) K}
  {V : Matrix (Fin n) (Fin n) ℤ}

theorem isUnit_det_flagBasis (hV : V.det ≠ 0) : IsUnit (flagBasis V).det := by
  rw [flagBasis, det_transpose]
  exact isUnit_det_hnfTransform (linearIndependent_cols_of_det_ne_zero hV)

omit [IsStrictOrderedRing K] [StarRing K] [TrivialStar K] in
/-- P01 Lemma A.1: the result is a basis of `L`. -/
theorem isUnit_det_basisOfFullRank (G : Matrix (Fin n) (Fin n) K) (hV : V.det ≠ 0) :
    IsUnit (basisOfFullRank G V).det := by
  rw [basisOfFullRank, det_mul, det_sizeRed, one_mul]
  exact isUnit_det_flagBasis hV

/-! ## The first two sentences of the proof: the `v_i` are the rows of `V`, the `e_i` those of `flagBasis V` -/

section

open Submodule

/-- `ℚ v₁ + ⋯ + ℚ vᵢ`, with `i` members. -/
@[expose] def rowFlag (V : Matrix (Fin n) (Fin n) ℤ) (i : ℕ) : Submodule ℚ (Fin n → ℚ) :=
  span ℚ {x | ∃ j : Fin n, j.val < i ∧ x = fun l => (V j l : ℚ)}

private theorem rowFlag_mul_le {N : Matrix (Fin n) (Fin n) ℚ} {A B : Matrix (Fin n) (Fin n) ℤ}
    (hN : ∀ a l, a < l → N a l = 0) (e : A.map (Int.cast : ℤ → ℚ) = N * B.map (↑)) (i : ℕ) :
    rowFlag A i ≤ rowFlag B i := by
  refine span_le.2 ?_
  rintro _ ⟨j, hj, rfl⟩
  have : (fun l => (A j l : ℚ)) = ∑ a, N j a • fun l => (B a l : ℚ) := by
    ext l
    simpa [mul_apply] using congrFun (congrFun e j) l
  rw [SetLike.mem_coe, this]
  refine sum_mem fun a _ => ?_
  rcases lt_or_ge j a with h | h
  · simp [hN j a h]
  · exact smul_mem _ _ (subset_span ⟨a, lt_of_le_of_lt h hj, rfl⟩)

private theorem eq_hnf_mul (hV : V.det ≠ 0) : V = (hnf Vᵀ)ᵀ * flagBasis V ∧ IsHNFWith (hnf Vᵀ) id :=
  have h : LinearIndependent ℤ Vᵀ.row := linearIndependent_cols_of_det_ne_zero hV
  ⟨by rw [flagBasis, ← transpose_mul, hnfTransform_mul h, transpose_transpose], isHNF_iff_id.1 (isHNF_hnf h)⟩

private theorem rowFlag_flagBasis (hV : V.det ≠ 0) (i : ℕ) : rowFlag V i = rowFlag (flagBasis V) i := by
  obtain ⟨e, hT⟩ := eq_hnf_mul hV
  set N : Matrix (Fin n) (Fin n) ℚ := (hnf Vᵀ)ᵀ.map (↑)
  have tri : N.BlockTriangular OrderDual.toDual := fun a l h => by simpa [N] using hT.zero l a h
  have e' : V.map (Int.cast : ℤ → ℚ) = N * (flagBasis V).map (↑) :=
    (congrArg (·.map (Int.castRingHom ℚ)) e).trans (Matrix.map_mul (f := Int.castRingHom ℚ))
  have u : IsUnit N.det := ((det_map_ne_zero (f := Int.castRingHom ℚ) Int.cast_injective).2 fun h =>
    hV (by rw [e, det_mul, h, zero_mul])).isUnit
  have := N.invertibleOfIsUnitDet u
  exact (rowFlag_mul_le (fun a l h => tri h) e' i).antisymm (rowFlag_mul_le
    (fun a l h => blockTriangular_inv_of_blockTriangular tri h) (by rw [e', nonsing_inv_mul_cancel_left _ _ u]) i)

/-- Proof of P01 Lemma A.1: `e₁, …, eᵢ` generate `L ∩ (ℚ v₁ + ⋯ + ℚ vᵢ)`; they are independent, as `(e_i)` is a basis of
`L` (`isUnit_det_flagBasis`). -/
theorem mem_rowFlag_iff (hV : V.det ≠ 0) (i : ℕ) (x : Fin n → ℤ) :
    (fun l => (x l : ℚ)) ∈ rowFlag V i ↔ x ∈ span ℤ {y | ∃ j : Fin n, j.val < i ∧ y = flagBasis V j} := by
  rw [rowFlag_flagBasis hV]
  have u := isUnit_det_flagBasis hV
  generalize flagBasis V = E at u
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have hx : x = ∑ a, (x ᵥ* E⁻¹) a • E a := by
      conv_lhs => rw [← vecMul_one x, ← nonsing_inv_mul _ u, ← vecMul_vecMul, vecMul_eq_sum]
    rw [hx]
    refine sum_mem fun a _ => ?_
    rcases lt_or_ge a.val i with ha | ha
    · exact smul_mem _ _ (subset_span ⟨a, ha, rfl⟩)
    have le : rowFlag E i ≤ LinearMap.ker (LinearMap.proj a ∘ₗ (E⁻¹.map (Int.cast : ℤ → ℚ)).vecMulLinear) := by
      refine span_le.2 ?_
      rintro _ ⟨j, hj, rfl⟩
      have := congrFun (congrFun (mul_nonsing_inv _ u) j) a
      rw [one_apply_ne (by rintro rfl; omega)] at this
      simpa [mul_apply, vecMul, dotProduct] using congrArg (Int.cast : ℤ → ℚ) this
    have : (x ᵥ* E⁻¹) a = 0 := by
      have := le h
      simp only [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.proj_apply, vecMulLinear_apply, vecMul, dotProduct,
        map_apply] at this ⊢
      exact_mod_cast this
    simp [this]
  · induction h using span_induction with
    | mem y hy => obtain ⟨j, hj, rfl⟩ := hy; exact subset_span ⟨j, hj, rfl⟩
    | zero => convert zero_mem (rowFlag E i)
    | add y z _ _ hy hz => convert add_mem hy hz; simp
    | smul c y _ hy => convert smul_mem _ (c : ℚ) hy; simp

/-- Proof of P01 Lemma A.1: `vᵢ` lies in `L ∩ (ℚ v₁ + ⋯ + ℚ vᵢ)`, so `vᵢ = ∑ T_ij e_j` with `j ≤ i`; modulo
`ℚ v₁ + ⋯ + ℚ vᵢ₋₁` it is the nonzero integral multiple `T_ii eᵢ`. -/
theorem exists_lower_mul_flagBasis (hV : V.det ≠ 0) :
    ∃ T : Matrix (Fin n) (Fin n) ℤ, V = T * flagBasis V ∧ (∀ i j, i < j → T i j = 0) ∧ ∀ i, T i i ≠ 0 := by
  have row (i : Fin n) : ∃ c : Fin n → ℤ, (∀ j, i < j → c j = 0) ∧ ∑ j, c j • flagBasis V j = V i := by
    have mem := (mem_rowFlag_iff hV (i + 1) (V i)).1 (subset_span ⟨i, i.1.lt_succ_self, rfl⟩)
    generalize V i = x at mem
    induction mem using span_induction with
    | mem y hy =>
      obtain ⟨j, hj, rfl⟩ := hy
      exact ⟨Pi.single j 1, fun l lt => Pi.single_eq_of_ne (by omega) _,
        (Finset.sum_eq_single j (by simp +contextual) (by simp)).trans (by simp)⟩
    | zero => exact ⟨0, fun _ _ => rfl, by simp⟩
    | add y z _ _ hy hz =>
      obtain ⟨⟨c, low, rfl⟩, c', low', rfl⟩ := And.intro hy hz
      exact ⟨c + c', fun j lt => by simp [low j lt, low' j lt], by simp [add_smul, Finset.sum_add_distrib]⟩
    | smul a y _ hy =>
      obtain ⟨c, low, rfl⟩ := hy
      exact ⟨a • c, fun j lt => by simp [low j lt], by simp [mul_smul, Finset.smul_sum]⟩
  choose T lower sum using row
  have product : V = of T * flagBasis V := by
    ext i l
    simpa [mul_apply] using (congrFun (sum i) l).symm
  refine ⟨of T, product, lower, fun i zero => hV ?_⟩
  have triangular : (of T).BlockTriangular OrderDual.toDual := fun a l h => lower a l h
  rw [product, det_mul, det_of_isLowerTriangular _ triangular,
    Finset.prod_eq_zero (f := fun j => of T j j) (Finset.mem_univ i) zero, zero_mul]

end

/-- P01 Lemma A.1 for Gram matrices over an ordered field: `‖ẽᵢ‖² ≤ ‖ṽᵢ‖²`, as `‖ṽᵢ‖² = T_ii² ‖ẽᵢ‖²` and size reduction
does not change the `ẽᵢ`. On the vectors this is `lem_basis`. -/
theorem gsSq_basisOfFullRank_le (hG : G.PosDef) (hV : V.det ≠ 0) (i : Fin n) :
    gsSq (rowsGram G (basisOfFullRank G V)) i ≤ gsSq (rowsGram G V) i := by
  have pos := gsSq_pos (posDef_rowsGram hG (isUnit_det_flagBasis hV).ne_zero)
  obtain ⟨T, product, lower, ne⟩ := exists_lower_mul_flagBasis hV
  have multiple : gsSq (rowsGram G V) i = (T i i : K) ^ 2 * gsSq (rowsGram G (flagBasis V)) i := by
    conv_lhs => rw [product, rowsGram_mul, rowsGram_eq _ T, gsSq_conj_lower (fun a l h => by simpa using lower a l h)
      (fun a => by simpa using ne a) fun a => (pos a).ne']
    rfl
  have one_le : (1 : K) ≤ (T i i : K) ^ 2 := mod_cast (sq_pos_of_ne_zero (ne i) : 1 ≤ T i i ^ 2)
  rw [multiple, basisOfFullRank, rowsGram_mul]
  exact (gsSq_sizeRed (fun a => (pos a).ne') i).trans_le (le_mul_of_one_le_left (pos i).le one_le)

/-- P01 Lemma A.1: the basis is size-reduced. -/
theorem isSizeReduced_basisOfFullRank (hG : G.PosDef) (hV : V.det ≠ 0) :
    IsSizeReduced (rowsGram G (basisOfFullRank G V)) := by
  rw [basisOfFullRank, rowsGram_mul]
  exact isSizeReduced_sizeRed (gsSq_ne_zero (posDef_rowsGram hG (isUnit_det_flagBasis hV).ne_zero))

/-- The size of the Gram matrix in A.1: its entries are at most `n R` if the `vᵢ` have squared norms `≤ R`. -/
theorem abs_gram_basisOfFullRank_le (hG : G.PosDef) (hV : V.det ≠ 0) {R : K} (hR : ∀ i, rowsGram G V i i ≤ R)
    (i j : Fin n) : |rowsGram G (basisOfFullRank G V) i j| ≤ n * R := by
  have hB := posDef_rowsGram hG (isUnit_det_basisOfFullRank G hV).ne_zero
  have hd := (isSizeReduced_basisOfFullRank hG hV).diag_le_mul hB fun l =>
    (gsSq_basisOfFullRank_le hG hV l).trans ((gsSq_le_diag (posDef_rowsGram hG hV) l).trans (hR l))
  exact hB.posSemidef.abs_apply_le hd i j

end QL
