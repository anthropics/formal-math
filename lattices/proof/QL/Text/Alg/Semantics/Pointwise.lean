/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public meta import QL.Tactic.Meta.SpecialCase
public import Mathlib.Basic.ENNReal.Basic
public import QLMeta.Rule

/-! # Rules on values, read at a point -/

public meta section

namespace QL.Alg

open Lean Meta Terms

/-- The rule for the values `ω → ℝ≥0∞`; their structure is found by instance search. -/
def atValues (rule : Expr) : MetaM Expr := withLocalDecl `ω .implicit (mkSort 1) fun ω => do
  mkLambdaFVars #[ω] <| ← specialize rule fun n d info next => do
    if n == `V then return ← next (← mkArrow ω (mkConst ``ENNReal))
    if info.isInstImplicit then if let .some found ← trySynthInstance d then return ← next found
    withLocalDecl n info d next

/-- `@[pointwise] theorem r` on values in `V` gives `r_apply` on the values `ω → ℝ≥0∞` of oracles with a state, where
each comparison is made in a state. -/
syntax (name := pointwise) "pointwise" : attr

initialize
  registerSpecialCase `pointwise "the rule in a given state of the oracles" (·.appendAfter "_apply") atValues
    [``Pi.le_def, ``funext_iff, `QL.Payoff.add_apply, ``bot_eq_zero, ``Pi.zero_apply, ``add_zero]

end QL.Alg
