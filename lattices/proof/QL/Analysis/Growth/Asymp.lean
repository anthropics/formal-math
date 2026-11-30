/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Analysis.Growth.Basic
public import QL.Analysis.Asymp.Tactic.Rules

/-! # The notions `Scale` and `ExpEq` as hypotheses and goals of `asymp` -/

public section

namespace QL

open Filter Real Topology

attribute [asymp_elim] Scale.top

attribute [asymp_goal] ExpEq.mk

end QL
