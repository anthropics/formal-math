/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Poly.Core.Poly
public import QLMeta.Terms
public meta import Mathlib.Lean.Expr.Basic

/-! # Contexts, their layers and their situations as terms -/

public meta section

namespace QL.PolyTac

open Lean Meta Terms

/-! ## Contexts and situations -/

/-- The type `Γ.ι`. -/
def situations (Γ : Expr) : Expr := mkApp (.const ``Ctx.ι []) Γ

/-- The function of the situation of `Γ`. -/
def family {m : Type → Type} [Monad m] [MonadLiftT MetaM m] [MonadControlT MetaM m] (Γ : Expr) (f : Expr → m Expr) :
    m Expr := withLocalDeclD `i (situations Γ) fun i => do (mkLambdaFVars #[i] (← f i) : MetaM _)

/-- Whether `e` is a context. -/
def isCtx (e : Expr) : MetaM Bool := return (← inferType e).isConstOf ``Ctx

/-- The first argument of a statement that is a context. -/
def ctxOf? (e : Expr) : MetaM (Option Expr) := e.getAppArgs.findM? isCtx

/-- The map `φ` of `o : Δ.Le Γ φ`. -/
def mapOf (o : Expr) : MetaM Expr := return (← whnfR (← inferType o)).appArg!

/-! ## Layers -/

/-- Whether `Δ` is written as `Γ.sub R`. -/
def isSub (Δ : Expr) : Bool := Δ.isAppOf ``Ctx.sub

/-- Whether `Δ` is written as `Γ.ext α P` or `Γ.sub R`. -/
def isLayer (Δ : Expr) : Bool := Δ.isAppOf ``Ctx.ext || isSub Δ

/-- The context as `Γ.ext α P` or `Γ.sub R`, if it has such a form by definition. -/
partial def layer? (Δ : Expr) : MetaM (Option Expr) := do
  if isLayer Δ then return Δ
  (← if Δ.isFVar then Δ.fvarId!.getValue? else unfoldDefinition? Δ).bindM (layer? ·.headBeta)

/-- The context with abbreviations unfolded until `ext` or `sub` is seen. -/
def showCtx (Γ : Expr) : MetaM Expr := return (← withReducible (layer? Γ)).getD Γ

/-- The contexts that `Δ` extends, each with the next one. -/
partial def layers (Δ : Expr) : MetaM (List (Expr × Expr)) := do
  let shown ← showCtx Δ
  unless isLayer shown do return []
  return (shown.getArg! 0, shown) :: (← layers (shown.getArg! 0))

/-- For the situation `p` of a layer: the situation below. -/
def beneath (layer p : Expr) : Expr := .proj (if isSub layer then ``Subtype else ``Sigma) 0 p

/-- For the situation `p` of `Γ.ext α P`: the newest object. -/
def newest (p : Expr) : Expr := .proj ``Subtype 0 (.proj ``Sigma 1 p)

/-- For the situation `p` of a layer: the condition that it holds. -/
def condition (layer p : Expr) : Expr := .proj ``Subtype 1 (if isSub layer then p else .proj ``Sigma 1 p)

/-- The proof that `Γ` extends `Δ`. -/
partial def over (Γ Δ : Expr) : MetaM Expr := do
  if ← withReducible (isDefEq Γ Δ) then return ← mkAppOptM ``Ctx.Le.refl #[Γ]
  let Γ ← showCtx Γ
  unless isLayer Γ do failure
  let args := Γ.getAppArgs.map some
  mkAppOptM (if isSub Γ then ``Ctx.Le.sub else ``Ctx.Le.ext)
    (#[args[0]!, none] ++ args[1:] ++ #[none, some (← over (Γ.getArg! 0) Δ)])

/-! ## Numbers in unary -/

/-- The number `n`, if `e` is `UnaryNumber.mk n`. -/
def unary? (e : Expr) : Option Expr := if e.isAppOfArity ``UnaryNumber.mk 1 then e.appArg! else none

/-- The number below `UnaryNumber.mk`, or the term itself. -/
def number (e : Expr) : Expr := (unary? e).getD e

/-- `UnaryNumber.mk n` -/
def inUnary (n : Expr) : Expr := mkApp (.const ``UnaryNumber.mk []) n

end QL.PolyTac
