/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Algo.Lattice.Data.Basis
import QL.Algo.Lattice.Rat.Frame
import QL.Num.Real.Root
import QL.Algo.Lattice.LLL
import QL.Lattice.Reduce.Reduced

/-! # The LLL basis and the nearest plane algorithm on the lattice of a rational basis -/

public section

namespace QL.Common

open Euclid (successiveMinimum)
open Submodule Matrix
open Euclid (IsSiegelReduced)
open scoped ENNReal

variable {d n : ℕ} {B : RatMatrix d n} {v t : RatVector d}

theorem babai_mem (B : RatMatrix d n) (t : RatVector d) : toSpace (babai B t) ∈ latticeOf B :=
  mulVec_mem_latP B _

namespace HasIndependentColumns

variable (h : HasIndependentColumns B)
include h

/-! ## The nearest plane algorithm -/

theorem sub_coords_mem_orthogonal (t : RatVector d) :
    toSpace t - rationalPoint (fun j => toSpace (B.col j)) (coords B t) ∈
      (span ℝ (Set.range fun j => toSpace (B.col j)))ᗮ :=
  h.isGram.sub_pt_mem_orthogonal fun _ => inner_toSpace ..

/-- Decoding within `2^(-(n+1)/2) λ₁`, for a reduced basis. -/
theorem babai_eq (red : IsSiegelReduced fun j => toSpace (B.col j)) (hv : toSpace v ∈ latticeOf B)
    (lt : 2 ^ (n + 1) * ‖toSpace v - toSpace t‖ ^ 2 < successiveMinimum (latticeOf B) 1 ^ 2) : babai B t = v := by
  obtain ⟨z, rfl⟩ := mem_latP.1 hv
  rw [babai, h.isGram.nearestPlane_eq_of_isRed (h.sub_coords_mem_orthogonal t) red]
  rwa [latPoint_col_eq, norm_sub_rev]

/-! ## The output of the LLL algorithm -/

theorem isBasis_lllOf : HasIndependentColumns (lllOf B) :=
  h.mul_int (by rw [det_transpose]; exact (lllRat_spec h.posDef).1.ne_zero)

theorem latP_lllOf : latticeOf (lllOf B) = latticeOf B :=
  latP_mul B (by rw [det_transpose]; exact (lllRat_spec h.posDef).1)

theorem isLLL_lllOf : IsLLL (colGram (lllOf B)) := by
  convert (lllRat_spec h.posDef).2 using 1
  simp only [colGram, lllOf, rowsGram_eq, transpose_mul, transpose_map, transpose_transpose, Matrix.mul_assoc]
  rfl

theorem isRed_lllOf : IsSiegelReduced fun j => toSpace ((lllOf B).col j) := h.isBasis_lllOf.isGram.isRed h.isLLL_lllOf

/-- The columns of `lllOf B` as a basis of the lattice in `ℝ^d`. -/
theorem real_lllOf : IsBasis (fun j => toSpace ((lllOf B).col j)) (latticeOf B) :=
  ⟨h.isBasis_lllOf.linearIndependent, h.latP_lllOf⟩

theorem isFull_lllOf : AreIndependentLatticeVectors B (lllOf B).col := ⟨h.real_lllOf.mem, h.isBasis_lllOf⟩

omit h in
/-- [LLL82, (1.12)] for the output of the algorithm on rational columns. -/
theorem norm_lllOf_le (h : HasIndependentColumns B) (i : Fin n) :
    ‖toSpace ((lllOf B).col i)‖ ≤ 2 ^ ((n - 1 : ℝ) / 2) * successiveMinimum (latticeOf B) (i + 1) :=
  h.isRed_lllOf.norm_le_lam h.real_lllOf i.1.lt_succ_self i.2

/-- [Bab86, Theorem 3.1]: the nearest plane algorithm finds a closest vector up to the factor `2^(n/2)`. -/
theorem norm_babai_lllOf_le (t : RatVector d) :
    ‖toSpace (babai (lllOf B) t) - toSpace t‖ ≤ 2 ^ ((n : ℝ) / 2) * Metric.infDist (toSpace t) (latticeOf B) := by
  obtain ⟨v, hv, e⟩ := exists_closest_pt B (toSpace t)
  have factor := h.isBasis_lllOf.isGram.norm_sub_plane_sq_le_of_isLLL (h.isBasis_lllOf.sub_coords_mem_orthogonal t)
    h.isLLL_lllOf (h.real_lllOf.spannedLattice_eq.ge hv)
  refine le_of_sq_le_sq ?_ (by positivity)
  rwa [mul_pow, Real.rpow_half_sq zero_le_two, Real.rpow_natCast, ← e, norm_sub_rev, norm_sub_rev (toSpace v), babai,
    ← latPoint_col_eq]

theorem babai_lllOf_eq (hv : toSpace v ∈ latticeOf B)
    (lt : ‖toSpace v - toSpace t‖ < 2 ^ (-(n + 1 : ℝ) / 2) * successiveMinimum (latticeOf B) 1) :
    babai (lllOf B) t = v := by
  refine h.isBasis_lllOf.babai_eq h.isRed_lllOf (h.latP_lllOf.ge hv) ?_
  have := pow_lt_pow_left₀ lt (norm_nonneg _) two_ne_zero
  rwa [mul_pow, Real.rpow_half_sq zero_le_two, Real.rpow_neg zero_le_two, lt_inv_mul_iff₀ (by positivity),
    ← Nat.cast_succ, Real.rpow_natCast, ← h.latP_lllOf] at this

end HasIndependentColumns

end QL.Common
