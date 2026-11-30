/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public meta import QL.Tactic.Meta.SpecialCase
import Mathlib.Basic.Real.Basic
public import QLMeta.Rule

/-! # The attribute `@[at_real]`, for the rules of ordered fields that the tactic `logs` applies -/

public meta section

namespace QL.Logs

open Lean Meta Terms

/-- The rule at the type `ℝ`. Its statement has the instances that a statement on `ℝ` gets when it is written. -/
def atReal (rule : Expr) : MetaM Expr := do
  let proof ← specialize (mkConst rule.constName (rule.constLevels!.map fun _ => 0)) fun name domain info next => do
    if domain.isSort then next (mkConst ``Real)
    else if info.isInstImplicit then next (← synthInstance domain)
    else withLocalDecl name info domain next
  let statement ← Meta.transform (← inferType proof) (pre := fun e => do
    let type ← inferType e
    if (← isClass? type).isSome then return .done (← synthInstance type) else return .continue)
  mkExpectedTypeHint proof statement

initialize registerSpecialCase `at_real "declares n.real, the case of the real numbers" (· ++ `real) atReal []

end QL.Logs
