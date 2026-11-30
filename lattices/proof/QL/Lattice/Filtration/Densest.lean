/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Lattice.Euclid.Sub.Saturated
import QL.Lattice.Euclid.Sub.Submodular
import QL.Lattice.Euclid.Volume.Exterior
import QL.Lattice.Euclid.Flag.Basic
import QL.Comb.Sequence
import QL.LinAlg.Saturated.Integer

/-! # Sublattices of least determinant -/

public section

namespace QL.Euclid.IsDiscreteLattice

open Real Set

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {L : Submodule ℤ F}
  {j k : ℕ} {x : ℝ}

/-- PAPER. P04 Section 2.2: in each rank there is a sublattice of least determinant, a primitive one; determinants are
norms of vectors of the exterior powers. -/
theorem exists_least_covol (h : IsDiscreteLattice L) (hk : k ≤ latticeRank L) :
    ∃ W, IsSaturated W L ∧ latticeRank W = k ∧ ∀ W' ≤ L, latticeRank W' = k → covolume W ≤ covolume W' := by
  obtain ⟨b, hb⟩ := exists_isBasis h
  obtain ⟨_, ⟨U, hU, rank, rfl⟩, least⟩ := exists_min_of_finite_le id
    (s := {x | ∃ W ≤ L, latticeRank W = k ∧ covolume W = x})
    ⟨_, (hb.isSaturated_flag k).le, hb.latticeRank_flag hk, rfl⟩
    ((finite_covol_values h k _).subset fun _ => And.symm)
  exact ⟨_, (satOf L U).2, (h.rk_satOf hU).trans rank, fun X hX rank' =>
    (h.covol_satOf_le hU).trans (least _ ⟨X, hX, rank', rfl⟩)⟩

variable (h : IsDiscreteLattice L)
include h

/-- A function of rank and determinant that increases with the determinant has a minimum on the sublattices of rank at
least `j`, and a primitive sublattice attains it. -/
theorem exists_isSat_min (φ : ℕ → ℝ → ℝ) (mono : ∀ k, MonotoneOn (φ k) (Ioi 0)) (hj : j ≤ latticeRank L) :
    ∃ W, IsSaturated W L ∧ j ≤ latticeRank W ∧
      ∀ X ≤ L, j ≤ latticeRank X → φ (latticeRank W) (covolume W) ≤ φ (latticeRank X) (covolume X) := by
  choose! W sat rank least using fun k (hk : k ≤ latticeRank L) => h.exists_least_covol hk
  obtain ⟨k, hk, best⟩ :=
    (Finset.Icc j (latticeRank L)).exists_min_image (fun k => φ k (covolume (W k))) ⟨j, by simp [hj]⟩
  obtain ⟨j_le, le⟩ := Finset.mem_Icc.1 hk
  refine ⟨W k, sat k le, (rank k le).symm ▸ j_le, fun X hX j_le' => ?_⟩
  have rank_le := h.rk_mono hX
  rw [rank k le]
  exact (best _ (Finset.mem_Icc.2 ⟨j_le', rank_le⟩)).trans
    (mono _ (h.mono (sat _ rank_le).le).covol_pos (h.mono hX).covol_pos (least _ rank_le X hX rfl))

/-- `ln det W - t rk W` has a minimum (proof of P04 Lemma 7.2). -/
theorem exists_isSat_min_log (t : ℝ) :
    ∃ W, IsSaturated W L ∧ ∀ X ≤ L, log (covolume W) - t * latticeRank W ≤ log (covolume X) - t * latticeRank X :=
  have ⟨W, sat, _, least⟩ := h.exists_isSat_min (fun k d => log d - t * k)
    (fun _ _ pos _ _ le => sub_le_sub_right (log_le_log pos le) _) (Nat.zero_le _)
  ⟨W, sat, fun X hX => least X hX (Nat.zero_le _)⟩

end QL.Euclid.IsDiscreteLattice
