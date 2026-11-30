/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDetails.Common.Parties

/-! The number of queries of a party. -/

@[expose] public section

namespace QL.Cryptography

/-- At most `n` queries in every execution. -/
abbrev Process.Calls {S : Interface} {α : Type} (t : Process S α) (n : ℕ) : Prop := t.Costs (fun _ => 1) n

end QL.Cryptography
