/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Tie.Text.Loops

/-! TRUSTED; no machine here. Exhaustive search. -/

public section

namespace QL.Alg

/-- Exhaustive search: the numbers from `a` on are tested in turn, up to the first that passes. -/
@[expose] def search {S : Interface} (line : List ℕ) (test : ℕ → Bool) (a : ℕ) : Alg S ℕ :=
  .loop (fun x => do
    let r ← .step line (x, test x)
    pure (if r.2 then .inr x else .inl (x + 1))) a

end QL.Alg
