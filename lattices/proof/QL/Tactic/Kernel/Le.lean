/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public meta import Crypto.Lang.Tactic

/-! # Inequalities of natural numbers that the kernel evaluates -/

namespace QL

open Lean Meta Elab Tactic

/-- Closes `a ≤ b` in `ℕ` by evaluation in the kernel, also if variables occur that the values do not depend on. -/
syntax (name := kernelLe) "kernel_le" : tactic

@[tactic kernelLe, inherit_doc kernelLe] public meta def evalKernelLe : Tactic := fun _ => withMainContext do
  let_expr LE.le _ _ a b := ← whnfR (← instantiateMVars (← getMainTarget))
    | throwError "kernel_le: the goal is not an inequality"
  Crypto.Lang.closeChecked (← getMainGoal) (mkApp3 (mkConst ``Nat.le_of_ble_eq_true) a b eagerReflBoolTrue)
  replaceMainGoal []

end QL
