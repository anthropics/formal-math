/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.LinAlg.Canonical.Basic
import Mathlib.LinearAlgebra.FreeModule.Finite.Quotient

/-! # The index of a subgroup from the Hermite normal form -/

public section

namespace QL

open Module Submodule Matrix

variable {M : Type} [AddCommGroup M] [ZGen M] [LawfulZGen M] {X : Submodule ℤ M}

/-- The index is the determinant of the HNF basis, in the coordinates of the canonical basis of `X`. -/
theorem relIndex_eq (hX : X.FG) (W : Submodule ℤ M) : W.toAddSubgroup.relIndex X.toAddSubgroup =
    (hnfBasis (finrank ℤ X) (W.comap (latticePoint (zgen X)))).det.natAbs := by
  have in_coords : W.toAddSubgroup.relIndex X.toAddSubgroup =
      Nat.card ((Fin (finrank ℤ X) → ℤ) ⧸ W.comap (latticePoint (zgen X))) := by
    conv_lhs => rw [← (isBasis_zgen hX).range_latticePoint]
    exact (W.toAddSubgroup.index_comap (latticePoint (zgen X)).toAddMonoidHom).symm
  rw [in_coords]
  generalize W.comap (latticePoint (zgen X)) = K
  generalize finrank ℤ X = n at K
  by_cases h : finrank ℤ K = n
  · obtain ⟨hT, e⟩ := hnfBasis_spec h
    rw [← card_quotient_rowSpan hT.det_pos.ne', e]
  · have : Nonempty (Fin n) :=
      ⟨⟨0, Nat.pos_of_ne_zero fun e => h (by subst e; exact finrank_zero_of_subsingleton (R := ℤ) (M := K))⟩⟩
    rw [hnfBasis_of_ne h, det_zero]
    exact Nat.card_eq_zero.2 (.inr (not_finite_iff_infinite.1 fun a => h (by simpa using (finiteQuotient_iff K).1 a)))

end QL
