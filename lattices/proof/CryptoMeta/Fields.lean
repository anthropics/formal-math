/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public meta import Lean.Meta.WHNF

/-! # Reading a field of a structure that is given by a definition -/

namespace Crypto

open Lean Meta

/-- For `e = x.field args`, the field applied to `args`, if `eval` brings `x` to a constructor. -/
public meta def readField? {m : Type → Type} [Monad m] [MonadEnv m] (e : Expr) (eval : Expr → m (Option Expr))
    (classes := false) : m (Option Expr) := do
  let some info ← e.getAppFn.constName?.bindM getProjectionFnInfo? | return none
  let some x := e.getAppArgs[info.numParams]? | return none
  if info.fromClass && !classes then return none
  let some x ← eval x | return none
  unless x.isAppOf info.ctorName do return none
  return (x.getArg! (info.numParams + info.i)).beta (e.getAppArgs.extract (info.numParams + 1))

end Crypto
