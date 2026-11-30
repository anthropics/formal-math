/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.LinAlg.Euclid.Segments
import QL.LinAlg.Integer.Basis

/-! # Size-reduced and LLL-reduced families: initial segments, one more vector; the nearest plane bound -/

public section

open scoped InnerProductSpace

namespace QL.Euclid

open InnerProductSpace (gramSchmidt)
open Submodule

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {k l : ℕ} {b : Fin k → F}

theorem indep_cast (e : l = k) : LinearIndependent ℝ (b ∘ Fin.cast e) ↔ LinearIndependent ℝ b :=
  linearIndependent_equiv (finCongr e)

omit [InnerProductSpace ℝ F] in
theorem spannedLattice_cast (b : Fin k → F) (e : l = k) : spannedLattice (b ∘ Fin.cast e) = spannedLattice b :=
  spannedLattice_comp_of_surjective b (finCongr e).surjective

theorem sizeReduced_cast (e : l = k) : SizeReduced (b ∘ Fin.cast e) ↔ SizeReduced b := by subst e; rfl

theorem isSiegelReduced_cast (e : l = k) : IsSiegelReduced (b ∘ Fin.cast e) ↔ IsSiegelReduced b := by subst e; rfl

theorem IsSiegelReduced.castLE (red : IsSiegelReduced b) (h : l ≤ k) : IsSiegelReduced (b ∘ Fin.castLE h) where
  size i j lt := by
    rw [gramSchmidtNorm, gramSchmidtVector_castLE]
    exact red.size (.castLE h i) (.castLE h j) lt
  siegel i j e := by simpa only [gramSchmidtVector_castLE] using red.siegel (.castLE h i) (.castLE h j) e

theorem SizeReduced.snoc {x : F} (h : SizeReduced b)
    (hx : ∀ j, |⟪x, gramSchmidt ℝ b j⟫_ℝ| ≤ 1 / 2 * ‖gramSchmidt ℝ b j‖ ^ 2) :
    SizeReduced (Fin.snoc b x : Fin (k + 1) → F) := by
  intro i j lt
  obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.2 (Fin.ne_last_of_lt lt)
  rw [gramSchmidtNorm, gramSchmidtVector_snoc_castSucc]
  induction i using Fin.lastCases with
  | last => simpa using hx j
  | cast i => simpa using h i j (Fin.castSucc_lt_castSucc_iff.1 lt)

/-- The nearest plane bound: a vector whose Gram-Schmidt coordinates are at most `1/2` is short. -/
theorem norm_sq_le_sum_gramSchmidtVector {ι : Type*} [LinearOrder ι] [LocallyFiniteOrderBot ι] [WellFoundedLT ι]
    {b : ι → F} {x : F} {s : Finset ι} (hs : IsLowerSet (s : Set ι)) (hx : x ∈ span ℝ (b '' s))
    (small : ∀ i ∈ s, |⟪x, gramSchmidt ℝ b i⟫_ℝ| ≤ 1 / 2 * ‖gramSchmidt ℝ b i‖ ^ 2) :
    ‖x‖ ^ 2 ≤ 1 / 4 * ∑ i ∈ s, ‖gramSchmidt ℝ b i‖ ^ 2 := by
  rw [eq_sum_gramSchmidtVector_of_mem hs hx, norm_sq_sum_gramSchmidtVector, Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  have coord : |⟪gramSchmidt ℝ b i, x⟫_ℝ / ‖gramSchmidt ℝ b i‖ ^ 2| ≤ 1 / 2 := by
    rw [abs_div, abs_sq, real_inner_comm]
    exact div_le_of_le_mul₀ (sq_nonneg _) (by norm_num) (small i hi)
  exact (sq_le_sq' (abs_le.1 coord).1 (abs_le.1 coord).2).trans_eq (by norm_num)

end QL.Euclid
