/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Routines.Quick

/-! TRUSTED. Paper 4: assertions that hold for one choice of the procedures that approximate real numbers. -/

public section

namespace QL.P04

open Matrix Real

/-- The procedures take polynomial time. -/
@[expose] def QuickReals [Draw.Reals] [HasApp (2 * π)] : Prop :=
  Draw.Reals.Quick ∧ QuickApp (fun _ : Unit => 2 * π) fun _ => ()

/-- The assertion `p` holds for one choice of procedures that approximate real numbers in polynomial time. -/
@[expose] def WithReals (p : ∀ [Draw.Reals] [HasApp (2 * π)], Prop) : Prop :=
  ∃ (_ : Draw.Reals) (_ : HasApp (2 * π)), QuickReals ∧ p

end QL.P04
