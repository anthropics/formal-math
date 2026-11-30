/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Lattice.Gauss.Op.Covariance
public import QL.Lattice.Euclid.Section
import QL.Analysis.Operator.Extend
import QL.Lattice.ReverseMinkowski.Potential
import QL.Lattice.ReverseMinkowski.Critical

/-! # A lattice subspace with a discrete Gaussian of large covariance -/

public section

namespace QL.ReverseMinkowski

open Real Operator Euclid

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {L : Submodule ℤ V}

/-- [LRR26, Lemma 3.4]; `U` is the image of the matrix there and `A` its restriction to `U`. -/
theorem exists_subspace (h : IsDiscreteLattice L) (h0 : L ≠ ⊥) (dense : covolume L ≤ 1) :
    ∃ U : Submodule ℝ V, U ≠ ⊥ ∧ linearSpan (cut U L) = ⊤ ∧ ∃ A : Op U, IsPositiveDefinite A ∧
      ∀ a, 1 / (2 * π * exp 1) * ‖a‖ ^ 2 ≤ cosetVar A (cut U L) 0 (inv A a) := by
  obtain ⟨_, nonneg, ne, large, max⟩ := exists_isMaxOn_potential h h0 dense
  obtain ⟨U, A, hA, rfl⟩ := exists_eq_extend nonneg
  have U_ne : U ≠ ⊥ := by
    rintro rfl
    exact ne (by rw [Subsingleton.elim A 0, map_zero])
  have : Nontrivial U := Submodule.nontrivial_iff_ne_bot.2 U_ne
  have max_on_U (B : Op U) (hB : IsPositiveDefinite B) :
      log (rhoOpCoset B (cut U L) 0) / tr B ≤ log (rhoOpCoset A (cut U L) 0) / tr A := by
    rw [← potential_extend hB, ← potential_extend hA]
    exact max _ (extend_nonneg hB.nonneg) (extend_ne_zero hB.isUnit.ne_zero)
  have cov (a : U) : 1 / (2 * π * exp 1) * ‖a‖ ^ 2 ≤ cosetVar A (cut U L) 0 (inv A a) := by
    refine le_of_mul_le_mul_left ?_ pi_pos
    calc π * (1 / (2 * π * exp 1) * ‖a‖ ^ 2) = 1 / (2 * exp 1) * ‖a‖ ^ 2 := by field
      _ ≤ potential L (extend U A) * ‖a‖ ^ 2 := by gcongr
      _ = π * cosetVar A (cut U L) 0 (inv A a) := by
          rw [potential_extend hA, cosetVar_eq_of_isMax inferInstance hA max_on_U]
  refine ⟨U, U_ne, linearSpan_eq_top_of_cosetVar_pos (A := A) fun a ha => ?_, A, hA, cov⟩
  have image_ne : A a ≠ 0 := (map_ne_zero_iff _ (ContinuousLinearMap.isUnit_iff_bijective.1 hA.isUnit).1).2 ha
  rw [← hA.inv_apply a]
  exact (cov (A a)).trans_lt' (by positivity)

end QL.ReverseMinkowski
