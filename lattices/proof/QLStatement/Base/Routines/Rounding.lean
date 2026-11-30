/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDetails.Common.Logarithm
public import QLStatement.Base.Math.Places
public import QLStatement.Base.Math.Roots
public import QLStatement.Base.Tasks.Basic

/-! TRUSTED; no machine here. Residues, rounded to their first binary digits. -/

public section

namespace QL

/-- The first `p'` of `p` binary digits. -/
@[expose] def dropTo {p : ℕ} (p' : ℕ) (b : ZMod (2 ^ p)) : ZMod (2 ^ p') := (b.val / 2 ^ (p - p') : ℕ)

end QL
