/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDetails.Common.Problem

/-! TRUSTED; no machine here. Allowed answers for two interfaces side by side. -/

public section

namespace QL

/-- The answers allowed for either kind of query. -/
@[expose] def AllowedAnswers.add {S S' : Interface} (a : AllowedAnswers S) (a' : AllowedAnswers S') :
    AllowedAnswers (S ⊞ S') := Sum.rec a a'

end QL
