/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Poly.Given.Family
public meta import Lean.Elab.Tactic.Basic

/-! # What is known passes to a larger context -/

public section

namespace QL

open Lean Meta Elab Tactic in
/-- `along o`, for `o : Δ.Le Γ π`: the hypotheses on `Γ` and on families `Γ.all J` pass to `Δ` and keep their names. -/
elab "along " o:ident : tactic => withMainContext do
  let passage ← whnfR (← inferType (← elabTerm o none))
  let (Γ, π) := (passage.getArg! 1, ← Term.exprToSyntax (passage.getArg! 2))
  let names (e : Expr) := e == Γ || e.isApp && e.getAppFn.isConst && e.getArg! 0 == Γ
  for d in ← getLCtx do
    let type ← instantiateMVars d.type
    let visible := ((← getLCtx).findFromUserName? d.userName).any (·.fvarId == d.fvarId)
    unless visible && !d.isImplementationDetail && (← isProp type) && (← isClass? type).isNone do continue
    let h := mkIdent d.userName
    if type.isForall then
      if names type.bindingDomain! then evalTactic (← `(tactic| try replace $h := fun p => $h ($π p)))
    else if h.getId != o.getId && type.getAppArgs.any names then
      evalTactic (← `(tactic| first
        | replace $h := $(h).le $o | replace $h := $(h).le ($(o).all (P := fun _ _ => True)) | skip))
      evalTactic (← `(tactic| try dsimp only at $h:ident))

/-- `kept x := c`: the text of `c` comes next; its value is kept and read by `x`. -/
macro "kept " x:ident " := " c:term : tactic => `(tactic| (refine ($c).keep fun o $x => ?_; along o; clear o))

end QL
