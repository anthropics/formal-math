/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Poly.Tactic.Code
public meta import Lean.Elab.Tactic.ElabTerm

/-! # The components of a computed tuple -/

public meta section

namespace QL.PolyTac

open Lean Meta Elab Tactic

/-- `unpack h with a b c`, for `h : Poly Γ fun i => (x i, y i, z i)`: `a : Poly Γ x`, `b : Poly Γ y`, `c : Poly Γ z`, or
`PolyU` for a number in unary. A structure counts as the tuple that encodes it; `_` skips a component. -/
elab &"unpack " h:term " with" names:(ppSpace colGt binderIdent)+ : tactic => withMainContext do
  let mut proof ← elabTerm h none
  let #[Γ, _, _, f] := (← whnfR (← instantiateMVars (← inferType proof))).getAppArgs
    | throwError "unpack: `Poly Γ f` is expected"
  let mut rest := f
  for name in names, k in [0:names.size] do
    let last := k + 1 == names.size
    let whole := rest
    let first ← if last then pure whole else family Γ fun i => return (← asPair (whole.beta #[i])).1
    let head ← if last then pure proof else withDefault (mkAppM ``PolyT.hd #[proof])
    if let `(binderIdent| $name:ident) := name then
      let type ← match if first.isLambda then unary? first.bindingBody! else none with
        | some n => mkAppM ``PolyU #[Γ, first.updateLambdaE! (situations Γ) n]
        | none => mkAppOptM ``Poly #[Γ, none, none, first]
      evalTactic (← `(tactic| have $name : $(← Term.exprToSyntax type) := $(← Term.exprToSyntax head)))
    unless last do
      rest ← family Γ fun i => return (← asPair (whole.beta #[i])).2
      proof ← withDefault (mkAppM ``PolyT.tl #[proof])

end QL.PolyTac
