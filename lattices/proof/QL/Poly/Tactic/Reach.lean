/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Poly.Tactic.Facts

/-! # From one context to another -/

public meta section

namespace QL.PolyTac

open Lean Meta Elab Tactic Terms

/-- The ways to reach a situation of `Δ` from the situation `x` of `Γ`: the situation, with unknowns, and how to prove
`Γ.Le Δ` once they are known. -/
partial def reach (g : MVarId) (fs : Array Fact) (Γ x Δ : Expr) :
    MetaM (List (MetaM (Expr × MetaM (Expr × List MVarId)))) := do
  let dom ← inferType x
  let lam (b : Expr) : MetaM Expr := do
    let b ← instantiateMVars b
    if b.hasExprMVar then failure
    return .lam `i dom (b.abstract #[x]) .default
  let via (o : Expr) : MetaM (Expr × MetaM (Expr × List MVarId)) := do
    return (← tidy (mkApp (← mapOf o) x), pure (o, []))
  let mut out := []
  if let some o ← observing? (over Γ Δ) then
    out := [via o]
  for f in fs do
    if f.head == ``Ctx.Le && !f.ty.isForall then if ← withReducible (isDefEq (f.ty.getArg! 1) Δ) then
      if let some o ← observing? (over Γ (f.ty.getArg! 0)) then
        out := out ++ [do via (← if o.isAppOf ``Ctx.Le.refl then pure f.pf else mkAppM ``Ctx.Le.trans #[o, f.pf])]
  let Δ' ← showCtx Δ
  let wrap (σ v : Expr) : MetaM (Expr × Expr) := do
    let σ ← whnfR σ
    let P := (mkApp σ.appArg! v).headBeta
    return (mkApp4 (.const ``Subtype.mk σ.getAppFn.constLevels!) σ.appFn!.appArg! σ.appArg! v (← mkFreshExprMVar P), P)
  let ι ← whnfR (situations Δ')
  let cond (P : Expr) : MetaM Expr := do
    let P ← lam (← tidy P)
    fresh g (.forallE `i dom P.bindingBody! .default)
  if Δ'.isAppOf ``Ctx.ext then
    return out ++ (← reach g fs Γ x (Δ'.getArg! 0)).map fun m => do
      let (i, k) ← m
      let v ← unknown (mkApp (Δ'.getArg! 1) i).headBeta
      let (w, P) ← wrap (mkApp ι.appArg! i) v
      return (mkAppN (.const ``Sigma.mk ι.getAppFn.constLevels!) (ι.getAppArgs ++ #[i, w]), do
        let (o, gs) ← k
        let a ← lam v
        let hx ← fresh g
          (mkAppN (.const ``Poly []) #[Γ, ← lam (← tidy (mkApp (Δ'.getArg! 1) i)),
            ← lam (← tidy (mkApp (Δ'.getArg! 2) i)), a])
        let hP ← cond P
        return (← mkAppOptM ``Ctx.Le.cut #[Δ'.getArg! 0, Γ, Δ'.getArg! 1, Δ'.getArg! 2, Δ'.getArg! 3, none, o, a,
          hx, hP], gs ++ [hx.mvarId!, hP.mvarId!]))
  if isSub Δ' then
    return out ++ (← reach g fs Γ x (Δ'.getArg! 0)).map fun m => do
      let (i, k) ← m
      let (w, P) ← wrap ι i
      return (w, do
        let (o, gs) ← k
        let hP ← cond P
        return (← mkAppOptM ``Ctx.Le.toSub #[Δ'.getArg! 0, Γ, Δ'.getArg! 1, none, o, hP], gs ++ [hP.mvarId!]))
  if Δ.isFVar then return out
  return out ++ [do
    let v ← unknown ι
    return (v, do
      let h ← fresh g (mkApp3 (.const ``Ctx.Le []) Γ Δ (← lam v))
      return (h, [h.mvarId!]))]

/-- The judgment `h` in the situations that `o : Γ.Le Δ φ` reaches. -/
def transport (head : Name) (h o : Expr) : MetaM Expr := do
  if let some e ← observing? (mkAppM (head ++ `le) #[h, o]) then return e
  unless o.isAppOfArity ``Ctx.Le.cut 10 do failure
  mkAppM (head ++ `at) #[h, o.getArg! 6, o.getArg! 8, o.getArg! 9]

/-- What is known in the situation `x`: the conditions that it holds, and the facts on all situations. -/
partial def heldAt (fs : Array Fact) (x : Expr) : MetaM (Array Expr) := do
  let ι ← instantiateMVars (← inferType x)
  let Γ? := if ι.isAppOfArity ``Ctx.ι 1 then some ι.appArg! else none
  let mut out := #[]
  for f in fs do
    if let .forallE _ d b _ := f.ty then
      if f.head != ``Poly && b.hasLooseBVars then if ← withReducible (isDefEq d ι) then out := out.push (mkApp f.pf x)
  let σ ← whnfR (← match Γ? with | some Γ => do pure (situations (← showCtx Γ)) | none => pure ι)
  let lower (y : Expr) : MetaM (Array Expr) := do
    let some Γ := Γ? | heldAt fs y
    let Γ ← showCtx Γ
    unless isLayer Γ do return #[]
    withLocalDeclD `j (situations (Γ.getArg! 0)) fun j => return (← heldAt fs j).map (·.replaceFVar j y)
  if σ.isAppOf ``Sigma then
    let s := Expr.proj ``Sigma 1 x
    if (← whnfR (← inferType s)).isAppOf ``Subtype then out := out.push (.proj ``Subtype 1 s)
    return out ++ (← lower (.proj ``Sigma 0 x))
  if σ.isAppOf ``Subtype then return out.push (.proj ``Subtype 1 x) ++ (← lower (.proj ``Subtype 0 x))
  return out

end QL.PolyTac
