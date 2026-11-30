/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Math.ListSpan
public import QL.LinAlg.Integer.Basis
public import QL.LinAlg.Span.Rows
public import Mathlib.LinearAlgebra.Matrix.Block
import QL.Comb.Segments
import QL.Comb.List.Family
import QL.LinAlg.Span.Triangular

/-! # The flag of the groups that the first members of a family generate -/

public section

namespace QL

open Matrix Module Submodule

section

variable {E : Type} [AddCommGroup E] {k : ℕ} {X : Submodule ℤ E}

theorem flag_mono (b : Fin k → E) : Monotone (flag b) := fun _ _ h =>
  span_mono (Set.image_mono fun _ hi => lt_of_lt_of_le hi h)

@[simp] theorem flag_zero (b : Fin k → E) : flag b 0 = ⊥ := by simp [flag]

theorem flag_eq_spannedLattice (b : Fin k → E) {r : ℕ} (h : r ≤ k) : flag b r = spannedLattice (b ∘ Fin.castLE h) := by
  rw [flag, spannedLattice, Fin.range_comp_castLE]

theorem flag_of_le (b : Fin k → E) {r : ℕ} (hr : k ≤ r) : flag b r = spannedLattice b := by
  rw [flag, Fin.setOfPred_val_lt_of_le hr, Set.image_univ]

theorem flag_succ (b : Fin k → E) (i : Fin k) : flag b (i + 1) = flag b i ⊔ ℤ ∙ b i := by
  rw [flag, Fin.setOfPred_val_lt_succ, ← Set.Iio_insert, Set.image_insert_eq, span_insert, sup_comm]
  rfl

theorem listSpan_take (b : Fin k → E) (r : ℕ) : listSpan ℤ ((List.ofFn b).take r) = flag b r := by
  rw [flag, listSpan, List.setOfPred_mem_take_ofFn]

theorem mem_flag {b : Fin k → E} {r : ℕ} {x : E} :
    x ∈ flag b r ↔ ∃ z : Fin k → ℤ, (∀ j : Fin k, r ≤ j → z j = 0) ∧ latticePoint b z = x := by
  rw [flag, Finsupp.mem_span_image_iff_linearCombination]
  refine Finsupp.equivFunOnFinite.exists_congr fun z => and_congr ?_ ?_
  · simp [Finsupp.mem_supported']
  · rw [Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ (by simp)]
    rfl

section
variable {K : Type} [Ring K] [Module K E] {b : Fin k → E}

theorem linearSpan_flag (b : Fin k → E) (r : ℕ) : linearSpan (flag b r) K = span K (b '' {i | (i : ℕ) < r}) :=
  span_span_of_tower ..

/-- The first `r` vectors of a basis are a basis of the term `flag b r`. -/
theorem IsBasis.take (hb : IsBasis b X K) {r : ℕ} (h : r ≤ k) : IsBasis (b ∘ Fin.castLE h) (flag b r) K :=
  ⟨hb.indep.comp _ (Fin.castLE_injective h), (flag_eq_spannedLattice b h).symm⟩

theorem IsBasis.latticeRank_flag [CharZero K] (hb : IsBasis b X K) {r : ℕ} (h : r ≤ k) : latticeRank (flag b r) = r :=
  (hb.take h).latticeRank_eq

end

/-- A lower triangular change of the family keeps the spaces that the terms span. -/
theorem linearSpan_flag_comb {K : Type} [Field K] [CharZero K] [Module K E] {b : Fin k → E}
    {T : Matrix (Fin k) (Fin k) ℤ} (lower : T.IsLowerTriangular) (h : LinearIndependent K (T.comb b)) (r : ℕ) :
    linearSpan (flag (T.comb b) r) K = linearSpan (flag b r) K := by
  have det := det_ne_zero_of_linearIndependent_comb (h.restrict_scalars' ℤ)
  rw [det_of_isLowerTriangular T lower, Finset.prod_ne_zero_iff] at det
  rw [linearSpan_flag, linearSpan_flag, ← map_intCast_comb (R := K)]
  exact IsLowerTriangular.span_comb (lower.map (Int.castRingHom K))
    (fun i => Int.cast_ne_zero.2 (det i (Finset.mem_univ i))) b
    fun _ _ le => (Fin.le_def.1 le).trans_lt

end

/-! ## Rows of integer matrices -/

variable {n r k : ℕ} {x : Fin n → ℤ}

theorem mem_flag_row {B : Matrix (Fin r) (Fin n) ℤ} :
    x ∈ flag B.row k ↔ ∃ z : Fin r → ℤ, (∀ j : Fin r, k ≤ j → z j = 0) ∧ z ᵥ* B = x := by
  simp only [mem_flag, vecMul_eq_sum]
  rfl

theorem flag_row_eq_top_iff {B : Matrix (Fin n) (Fin n) ℤ} : flag B.row n = ⊤ ↔ IsUnit B.det := by
  rw [flag_of_le _ le_rfl, spannedLattice, ← range_vecMulLinear, LinearMap.range_eq_top, ← isUnit_iff_isUnit_det]
  exact vecMul_surjective_iff_isUnit

/-- The lattice of the first `k` unit vectors. -/
abbrev unitFlag (n k : ℕ) : Submodule ℤ (Fin n → ℤ) := flag (1 : Matrix (Fin n) (Fin n) ℤ).row k

theorem mem_unitFlag : x ∈ unitFlag n k ↔ ∀ j : Fin n, k ≤ j → x j = 0 := by simp [mem_flag_row]

theorem unitFlag_top : unitFlag n n = ⊤ := flag_row_eq_top_iff.2 (by simp)

end QL
