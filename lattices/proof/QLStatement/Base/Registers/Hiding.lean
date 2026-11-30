/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDetails.Common.States
public import PaperDetails.Common.Hiding

/-! TRUSTED; no machine here. Controlled operators. States are in `PaperDetails/Common/States` and
`PaperDetails/Common/Hiding`; a register is a finite type of basis states. -/

public section

namespace QL

open Matrix

namespace Ket

variable {A B : Type}

/-- The operator `|a⟩|Ξ⟩ ↦ |a⟩ U a |Ξ⟩`. -/
@[expose] def ctl {C : Type} [DecidableEq A] (U : A → Matrix C B ℂ) : Matrix (A × C) (A × B) ℂ :=
  .of fun x y => if x.1 = y.1 then U x.1 x.2 y.2 else 0

end Ket

end QL
