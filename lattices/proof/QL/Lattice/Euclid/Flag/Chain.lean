/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Lattice.Euclid.Dual.Duality
import QL.Comb.Sequence

/-! # Chains of primitive sublattices -/

public section

namespace QL.Euclid.IsSaturatedChain

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L : Submodule ℤ F} {Y : ℕ → Submodule ℤ F}
  {i j k : ℕ} (hY : IsSaturatedChain L Y k)
include hY

theorem mono (hij : i ≤ j) (hj : j ≤ k) : Y i ≤ Y j :=
  le_of_steps (fun l _ hl => (hY.lt l (hl.trans_le hj)).le) hij

theorem isSat_of_le (hij : i ≤ j) (hj : j ≤ k) :
    IsSaturated (Y i) (Y j) :=
  (hY.isSat i (hij.trans hj)).of_le (hY.mono hij hj) (hY.isSat j hj).le

theorem isSat_succ (hi : i < k) : IsSaturated (Y i) (Y (i + 1)) :=
  hY.isSat_of_le i.le_succ hi

theorem pos (h0 : L ≠ ⊥) : 0 < k :=
  Nat.pos_of_ne_zero fun e => h0 (by rw [← hY.last, e, hY.zero])

variable (h : IsDiscreteLattice L)
include h

theorem isLat (hi : i ≤ k) : IsDiscreteLattice (Y i) := h.mono (hY.isSat i hi).le

variable [FiniteDimensional ℝ F]

theorem rk_lt (hi : i < k) : latticeRank (Y i) < latticeRank (Y (i + 1)) :=
  (hY.isSat_succ hi).rk_lt (hY.isLat h hi) (hY.lt i hi).ne

theorem le_rk (hi : i ≤ k) :
    i ≤ latticeRank (Y i) := by
  induction i with
  | zero => exact Nat.zero_le _
  | succ i ih => exact (ih (by omega)).trans_lt (hY.rk_lt h hi)

theorem isLat_along (hi : i < k) :
    IsDiscreteLattice (quotientLattice (Y i) (Y (i + 1))) :=
  (hY.isSat_succ hi).isLat_along (hY.isLat h hi)

theorem covol_eq_prod (hi : i ≤ k) :
    covolume (Y i) = ∏ j ∈ .range i, covolume (quotientLattice (Y j) (Y (j + 1))) := by
  induction i with
  | zero => simp [hY.zero, covol_bot]
  | succ i ih =>
    rw [Finset.prod_range_succ, ← ih (by omega), (hY.isSat_succ hi).covol_eq_mul (hY.isLat h hi)]

end QL.Euclid.IsSaturatedChain
