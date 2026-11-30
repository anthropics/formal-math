/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDefs.Common.Programs

/-! TRUSTED; no machine here. Tests whose answers may be unreadable. -/

public section

namespace QL.Common

variable {I : Type}

/-- The probability that a test accepts a random input with the law `ν`. -/
@[expose] noncomputable def RandomFunction.accepts (𝒪 : RandomFunction I fun _ => Bool) (ν : PMF I) : ℝ :=
  (ν.bind 𝒪).prob {o | o = some true}

/-- The signed advantage in distinguishing `ν₁` from `ν₀`; the advantage is its absolute value. -/
@[expose] noncomputable def RandomFunction.signedAdvantage (𝒪 : RandomFunction I fun _ => Bool) (ν₁ ν₀ : PMF I) :
    ℝ :=
  𝒪.accepts ν₁ - 𝒪.accepts ν₀

end QL.Common
