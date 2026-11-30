/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Run.Short.Basic
public import QL.Data.Basic.Enc
import QL.Data.Index.Choices

/-! # The call for coins -/

public section

namespace QL

variable {Γ : Ctx}

@[poly] theorem Feas.coin {pace : Pace} {ans : Γ.ι → AllowedAnswers coinSig} {n : Γ.ι → ℕ} (h : PolyU Γ n) :
    Feas Γ ans fun i => .ask (S := coinSig) (n i) :=
  .ask h ((Small.pi (PolyEnum.fin h) .all_bool).mono fun _ _ _ _ => trivial)

end QL
