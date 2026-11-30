/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public meta import Lean.Meta.Tactic.Simp.RegisterCommand
public import QL.Tactic.Small

/-! # The simp set `pmf` -/

/-- The monad laws of `PMF`: `do`-blocks become chains of `bind` that end in `map` or `pure`. -/
register_simp_attr pmf
