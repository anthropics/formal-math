/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.RingTheory.DedekindDomain.Different
public import PaperDefs.P01.PartFive
public import QLStatement.P01.Conjectures
import QL.LinAlg.Form.Rational
import QL.Lattice.Euclid.Integer.Columns
import QL.Lattice.Euclid.Flag.Basic

/-! # Paper 1: the gap to the Gaussian heuristic, from the Gram matrix -/

public section

namespace QL.P01

open Matrix Euclid
open scoped MatrixOrder

variable {r : ℕ} {S : Square r ℚ}

private theorem ratio_latM (hr : 1 ≤ r) {B : Square r ℝ} (det : B.det ≠ 0) (gram : Bᵀ * B = S.map (↑)) :
    Codes.gh (latM B) / successiveMinimum (latM B) 1 = heuristicRatio S := by
  have basis := isBasis_col det
  have rank : latticeRank (latM B) = r := basis.latticeRank_eq_card.trans (Fintype.card_fin r)
  have volume : covolume (latM B) = √S.det := by
    rw [covol_latM det, Rat.cast_det, ← gram, det_mul, det_transpose, Real.sqrt_mul_self_eq_abs]
  have norm (x : Fin r → ℤ) : √((fun i => (x i : ℚ)) ⬝ᵥ S *ᵥ (fun i => (x i : ℚ)) : ℚ) =
      ‖(WithLp.toLp 2 (B *ᵥ fun i => (x i : ℝ)) : EuclideanSpace ℝ _)‖ := by
    have cast : (((fun i => (x i : ℚ)) ⬝ᵥ S *ᵥ (fun i => (x i : ℚ)) : ℚ) : ℝ) =
        (fun i => (x i : ℝ)) ⬝ᵥ S.map (↑) *ᵥ fun i => (x i : ℝ) := by simp [dotProduct, mulVec]
    rw [cast, ← gram, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, EuclideanSpace.norm_eq]
    simp [dotProduct, sq]
  have zero (x : Fin r → ℤ) : (B *ᵥ fun i => (x i : ℝ)) = 0 ↔ x = 0 :=
    ⟨fun h => funext fun i => Int.cast_eq_zero.1 (congrFun (eq_zero_of_mulVec_eq_zero det h) i),
      fun h => by simp [h, ← Pi.zero_def]⟩
  rw [Codes.gh, heuristicRatio, rank, volume, ballVol,
    ← (isLeast_lam_one basis.isLat (basis.isLat.one_le_rk_iff.1 (hr.trans rank.ge))).csInf_eq]
  refine congrArg (_ / sInf ·) (Set.ext fun l => ⟨?_, ?_⟩)
  · rintro ⟨y, ⟨mem, ne⟩, rfl⟩
    obtain ⟨x, hx⟩ := mem_latM_iff_mulVec.1 mem
    exact ⟨x, fun h => ne (WithLp.ofLp_injective 2 (hx.trans ((zero x).2 h))), by rw [norm, ← hx]⟩
  · rintro ⟨x, ne, rfl⟩
    exact ⟨_, ⟨mem_latM_iff_mulVec.2 ⟨x, rfl⟩, fun h => ne ((zero x).1 (congrArg WithLp.ofLp h))⟩, (norm x).symm⟩

theorem gap_eq (hr : 1 ≤ r) (hS : S.PosDef) : gap S = Iso.formGap S := by
  have pos : (S.map (↑) : Square r ℝ).PosDef := Matrix.posDef_map_ratCast_iff.2 hS
  set B := CFC.sqrt (S.map (↑) : Square r ℝ)
  have symm : Bᵀ = B := (CFC.sqrt_nonneg _).posSemidef.isHermitian
  have gram : Bᵀ * B = S.map (↑) := (congrArg (· * B) symm).trans (CFC.sqrt_mul_sqrt_self _ pos.posSemidef.nonneg)
  have det : B.det ≠ 0 := fun zero => pos.det_pos.ne' (by rw [← gram, det_mul, zero, mul_zero])
  have inverse : B⁻¹ᵀᵀ * B⁻¹ᵀ = S⁻¹.map (↑) := by
    rw [transpose_transpose, transpose_nonsing_inv, ← Matrix.mul_inv_rev, gram]
    refine inv_eq_left_inv ((Matrix.map_mul (f := Rat.castHom ℝ)).symm.trans ?_)
    rw [nonsing_inv_mul _ hS.isUnit_det]
    simp
  rw [gap, ← ratio_latM hr det gram, ← ratio_latM hr (by simp [det]) inverse, ← dual_latM det]
  rfl

end QL.P01
