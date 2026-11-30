/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Lattice.Filtration.Profile
import QL.Lattice.Smoothing.Smooth

/-! # The numbers `nd_j` bound the Gaussian mass and the smoothing parameter from below ((11.2), Corollary 11.4 (c)) -/

public section

namespace QL.Euclid

open Finset

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {X : Submodule ℤ F} {l : ℝ}

/-- PAPER. P01 (11.2), the inequality: `∏_j max {1, λ / nd_j X} ≤ ρ_λ(X)`. -/
theorem prod_max_le_rhoSet (h : IsDiscreteLattice X) (hl : 0 < l) :
    ∏ j ∈ Icc 1 (latticeRank X), max 1 (l / successiveNormalizedDet X j) ≤ gaussianMass l (X : Set F) := by
  rw [← pow_div_covol_below h hl]
  exact (pow_div_covol_le_gaussianMass (isLat_below h l) hl).trans (gaussianMass_mono h hl (below_le h l) subset_rfl)

theorem div_le_of_gaussianMass_le (h : IsDiscreteLattice X) (h0 : X ≠ ⊥) {ε s : ℝ} (hs : 0 < s)
    (hε : gaussianMass (1 / s) ((dual X : Set F) \ {0}) ≤ ε) :
    successiveNormalizedDet X (latticeRank X) / s ≤ 1 + ε := by
  have hr := Nat.one_le_iff_ne_zero.2 (h.rk_eq_zero_iff.not.2 h0)
  have e := (prod_le_prod_of_subset_of_one_le₀ (singleton_subset_iff.2 (mem_Icc.2 ⟨le_rfl, h.rk_dual ▸ hr⟩))
    (fun _ _ => by positivity) fun _ _ _ => le_max_left _ _).trans (prod_max_le_rhoSet h.isLat_dual (one_div_pos.2 hs))
  rw [prod_singleton, ndj_dual h le_rfl hr, Nat.add_sub_cancel, div_div_div_comm, div_one, one_div_div] at e
  rw [gaussianMass_diff_zero h.isLat_dual (one_div_pos.2 hs)] at hε
  linarith [le_of_max_le_right e]

/-- PAPER. P01 Corollary 11.4 (c): `(2/3) nd_r X ≤ η_{1/2}(X)`. -/
theorem ndj_last_le_smoothing (h : IsDiscreteLattice X) (h0 : X ≠ ⊥) :
    2 / 3 * successiveNormalizedDet X (latticeRank X) ≤ smoothingParameter (1 / 2) X := by
  obtain ⟨hs, hε⟩ := (isLeast_smoothing h h0 one_half_pos).1
  have display : successiveNormalizedDet X (latticeRank X) / smoothingParameter (1 / 2) X ≤ 3 / 2 :=
    (div_le_of_gaussianMass_le h h0 hs hε).trans_eq (by norm_num)
  linarith [(div_le_iff₀ hs).1 display]

end QL.Euclid
