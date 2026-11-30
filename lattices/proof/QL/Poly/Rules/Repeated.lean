/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Poly.Rules.Layers
public meta import Lean.Elab.Term.TermElabM

/-! # Several layers at once: `h.weaken⁺` -/

public meta section

namespace QL.Weaken

open Lean Meta Elab Term Parser PolyTac

/-- The term `h` and the rules for the layers `ext` and `sub`, if the text is `h.weaken` or `h.ext`. -/
def rules (stx : Syntax) : Option (Term × Name × Name) := do
  let (h, rule) ← match stx with
    | .ident info raw (.str h@(.str ..) rule) _ => some (Syntax.ident info raw h [], rule)
    | .node _ ``Parser.Term.proj #[h, _, .ident info raw (.str fields rule) _] =>
      some (if fields.isAnonymous then h else stx.setArg 2 (.ident info raw fields []), rule)
    | _ => none
  match rule with
  | "weaken" => some (⟨h⟩, `weaken, `weakenSub)
  | "ext" => some (⟨h⟩, `ext, `sub)
  | _ => none

/-- After other terms, `⁺` keeps its meaning (the positive part). -/
@[run_parser_attribute_hooks] def afterRule : Parser := checkStackTop (rules · |>.isSome) "`.weaken` or `.ext`"

/-- `h.weaken⁺` is `h` in the context of the expected type: it stands for `h.weaken.weakenSub ..`, with `weaken` for
each layer `ext` and `weakenSub` for each layer `sub` that this context has above the context of `h`. In the same way
`h.ext⁺` stands for `h.ext.sub ..`. -/
syntax:max (name := repeated) (priority := high) term:max afterRule noWs "⁺" : term

/-- The arguments of a statement that are contexts. -/
def contexts (type : Expr) : MetaM (Array Expr) := do
  (← instantiateMVars type).cleanupAnnotations.headBeta.getAppArgs.filterM fun a =>
    return (← whnfR (← inferType a)).isConstOf ``Ctx

/-- `Δ`, its unfoldings and the contexts that it extends, the newest first. -/
partial def below (Δ : Expr) : MetaM (List Expr) := do
  let next ← if isLayer Δ then pure (some (Δ.getArg! 0)) else if Δ.isFVar then Δ.fvarId!.getValue?
    else if Δ.isProj then reduceProj? Δ else unfoldDefinition? Δ
  return Δ :: (← next.elim (pure []) (below ·.headBeta))

/-- Waits until the innermost context of `Δ` is known. -/
def known (Δ : Expr) : TermElabM (List Expr) := do
  let steps ← below (← instantiateMVars Δ)
  if steps.any (·.getAppFn.isMVar) then
    tryPostpone
    throwError "`⁺` cannot count the layers of a context that is not known yet; write the rules out{indentExpr Δ}"
  return steps

@[term_elab repeated, inherit_doc repeated]
def elabRepeated : TermElab := fun stx expected? => withExpectedType expected? fun expected => do
  let some (h, ext, sub) := rules stx[0] | throwUnsupportedSyntax
  let h ← elabTerm h none
  let (given, wanted) := (← contexts (← inferType h), ← contexts expected)
  if let (#[_, Θ], #[_, Θ']) := (given, wanted) then discard (known Θ' *> isDefEq Θ Θ')
  let (some Γ, some Δ) := (given[0]?, wanted[0]?)
    | throwError "`⁺` finds no context in{indentExpr (← inferType h)}\nor in the expected type{indentExpr expected}"
  let (steps, _) := (← known Δ, ← known Γ)
  let some n ← steps.toArray.findIdxM? (withReducible <| isDefEq Γ ·)
    | throwError "`⁺`: the expected context{indentExpr Δ}\ndoes not extend{indentExpr Γ}"
  let chain ← ((steps.take n).filter isLayer).foldrM (init := ← exprToSyntax h) fun (layer : Expr) t =>
    `(($t).$(mkIdent (if isSub layer then sub else ext)):ident)
  elabTerm chain expected

end QL.Weaken
