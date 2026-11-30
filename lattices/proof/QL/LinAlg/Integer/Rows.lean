/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDetails.Common.Linear
import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient

/-! # The index of the group that the rows of an integer matrix generate -/

public section

open Matrix

theorem QL.card_quotient_rowSpan {ι : Type} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℤ} (h : M.det ≠ 0) :
    Nat.card ((ι → ℤ) ⧸ rowSpan M) = M.det.natAbs := by
  have ind := linearIndependent_rows_of_det_ne_zero h
  have rows : (↑) ∘ Module.Basis.span ind = M.row :=
    funext fun i => congrArg Subtype.val (Module.Basis.span_apply ind i)
  refine (Submodule.natAbs_det_basis_change (Pi.basisFun ℤ ι) _ (.span ind)).symm.trans ?_
  rw [rows, Pi.basisFun_det_apply]
  rfl
