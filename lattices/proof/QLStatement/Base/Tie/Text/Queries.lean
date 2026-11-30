/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Tie.Text.Basic

/-! TRUSTED; no machine here. The list of the queries of an execution. -/

public section

namespace QL

/-- The queries are seen, each from the moment at which it is put, and the answers lie in `ans`; records are not
seen. -/
@[expose] def Display.queries {S : Interface} (ans : AllowedAnswers S) : Display S S.Query :=
  ⟨fun q l o => l = [q] ∧ ∀ a ∈ o, ans q a, fun _ l _ => l = []⟩

end QL
