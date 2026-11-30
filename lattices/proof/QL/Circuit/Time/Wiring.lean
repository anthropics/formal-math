/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Circuit.Time.Size
public import QL.Circuit.Time.Eval

/-! # The wire of an input is computed in polynomial time -/

public section

namespace QL

open Circuit

namespace Poly

variable {Γ : Ctx}
  {n : Γ.ι → ℕ}

derive_poly slot

end Poly

end QL
