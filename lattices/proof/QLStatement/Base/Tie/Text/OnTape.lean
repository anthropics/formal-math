/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Tie.Text.Loops

/-! TRUSTED; no machine here. A text with coins as a deterministic computation: the coins are read from a tape. -/

public section

namespace QL.Alg

/-- The next `n` bits are taken from the tape, in one step; «failure» if fewer are left. -/
@[expose] def tape : Host coinSig noInterface (List Bool) := fun n ω =>
  tick.bind fun _ => pure (if n ≤ ω.length then some (fun i => ω.getD i false, ω.drop n) else none)

/-- The output of `t` when the coins are read from the tape `ω`; `none` if the tape is too short, an arbitrary value if
`t` does not terminate on it. -/
@[expose] noncomputable def onTape {α : Type} (t : Alg coinSig α) (ω : List Bool) : Option α :=
  (t.hosted tape ω).val.map Prod.fst

end QL.Alg
