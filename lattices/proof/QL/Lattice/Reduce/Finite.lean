/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Lattice.Euclid.Basic
import QL.Lattice.Reduce.Reduced

/-! # Only finitely many sublattices have a determinant below a given bound (Stuhler 1976, Grayson 1984) -/

public section

namespace QL.Euclid

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {Λ : Submodule ℤ E}

/-- The vectors of a reduced basis of a sublattice of bounded determinant are bounded. -/
theorem IsDiscreteLattice.finite_covol_le (h : IsDiscreteLattice Λ) (C : ℝ) :
    {W | W ≤ Λ ∧ covolume W ≤ C}.Finite := by
  obtain ⟨m, m_pos, m_le, short⟩ : ∃ m : ℝ, 0 < m ∧ m ≤ 1 ∧ ∀ x ∈ Λ, x ≠ 0 → m ≤ ‖x‖ := by
    rcases eq_or_ne Λ ⊥ with rfl | h0
    · exact ⟨1, one_pos, le_rfl, fun x hx ne => (ne hx).elim⟩
    · exact ⟨_, lt_min one_pos (lam_one_pos h h0), min_le_left .., fun x hx ne =>
        (min_le_right ..).trans (lam_one_le hx ne)⟩
  have finite := h.finite_norm_le √(2 ^ (latticeRank Λ * latticeRank Λ) * C ^ 2 / (m ^ 2) ^ latticeRank Λ)
  refine (finite.finite_subsets.image (Submodule.span ℤ)).subset fun W ⟨sub, le⟩ => ?_
  have hL : IsDiscreteLattice W := h.mono sub
  have rank := h.rk_mono sub
  obtain ⟨b, hb, red⟩ := hL.exists_isSiegelReduced
  refine ⟨_, Set.range_subset_iff.2 fun i => ⟨sub (hb.mem i), Real.le_sqrt_of_sq_le ?_⟩, hb.spannedLattice_eq⟩
  have others : (m ^ 2) ^ latticeRank Λ ≤ ∏ j ∈ Finset.univ.erase i, ‖b j‖ ^ 2 :=
    (pow_le_pow_of_le_one (sq_nonneg m) (pow_le_one₀ m_pos.le m_le) ((Finset.card_le_univ _).trans (by simpa))).trans
      ((Finset.prod_const _).ge.trans (Finset.prod_le_prod₀ (fun _ _ => sq_nonneg m) fun j _ => by
        gcongr; exact short _ (sub (hb.mem j)) (hb.indep.ne_zero j)))
  rw [le_div_iff₀ (by positivity)]
  calc ‖b i‖ ^ 2 * (m ^ 2) ^ latticeRank Λ ≤ ∏ j, ‖b j‖ ^ 2 := by
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]; gcongr
    _ ≤ 2 ^ (latticeRank Λ * latticeRank Λ) * C ^ 2 := (red.prod_norm_sq_le hb).trans (by
      gcongr
      exacts [one_le_two, (Nat.div_le_self ..).trans (Nat.mul_le_mul rank ((Nat.sub_le ..).trans rank))])

end QL.Euclid
