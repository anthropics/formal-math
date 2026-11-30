/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Poly.Tactic.Enc.Cases

/-! # The proof that an encoding is injective -/

public meta section

namespace QL.EncDerive

open Lean Meta Terms PolyTac

/-- From equations `enc a = enc b` to the goal, the easy ones first. -/
partial def injLoop (g : MVarId) (hs : List Name) (stuck : Nat := 0) : MetaM Unit := do
  let h :: rest := hs | g.refl
  let r ← observing? <| g.withContext do
    let hv := (← getLocalDeclFromUserName h).toExpr
    let some (_, a, b) := (← instantiateMVars (← inferType hv)).eq? | failure
    unless ← isDefEq (← inferType a.appArg!) (← inferType b.appArg!) do failure
    let mut e := mkApp3 (← mkAppOptM ``Enc.Injective.inj #[a.getArg! 0, a.getArg! 1, none]) a.appArg! b.appArg! hv
    let mut ty ← mkEq a.appArg! b.appArg!
    if let (some (m, some symbol), some (n, _)) := (← counted? a.appArg!, ← counted? b.appArg!) then
      e := mkApp3 (← mkAppM ``List.replicate_left_injective #[symbol]) m n e
      ty ← mkEq m n
    let (v, g) ← (← g.assert `e ty e).intro1P
    let #[s] ← g.cases v | failure
    return s.mvarId
  match r with
  | some g => injLoop g rest
  | none => if stuck ≥ hs.length then g.refl else injLoop g (rest ++ [h]) (stuck + 1)

/-- The proof that the encoding `inst` of `named` is injective; `named` unfolds to the inductive type `T` with the
constructors `ns`. -/
def proveInj (named T inst : Expr) (ns : List Name) : MetaM Expr :=
  withCases T inst ns fun cs => withCases T inst ns fun ds => do
    let code := mkEnc T inst
    let claim (a b : Expr) : MetaM Expr := do mkArrow (← mkEq (code a) (code b)) (← mkEq a b)
    let P ← withLocalDeclD `a T fun a => withLocalDeclD `b T fun b => do
      mkLambdaFVars #[a] (← mkForallFVars #[b] (← claim a b))
    let all ← byCases T cs P fun c => do
      byCases T ds (← withLocalDeclD `b T fun b => do mkLambdaFVars #[b] (← claim c.value b)) fun d => do
        withLocalDeclD `h (← mkEq (code c.value) (code d.value)) fun h => do
        let proof : MetaM Expr := do
          let goal ← mkEq c.value d.value
          if c.name != d.name then
            let way ← telling [c, d]
            let e ← subtreeEq way h
            let some f := (← refute? c way true e) <|> (← refute? d way true (← mkEqSymm e)) | failure
            return ← mkFalseElim goal f
          let g ← mkFreshExprMVar goal
          let mut g' := g.mvarId!
          let mut ns := []
          for ((t, w), u, _) in (← leaves c.tree).zip (← leaves d.tree) do
            if t == u then continue
            let n := Name.mkSimple s!"h{ns.length}"
            g' := (← (← g'.assert n (← mkEq (← asCode t) (← asCode u)) (← subtreeEq w h)).intro1P).2
            ns := ns ++ [n]
          injLoop (← g'.clear h.fvarId!) ns
          instantiateMVars g
        mkLambdaFVars #[h] (← proof)
    mkAppOptM ``Enc.Injective.mk #[named, inst, all]

/-- `[Enc.Injective α]` for each `[Enc α]` among `ps`. -/
def withInj {α : Type} [Inhabited α] (ps : Array Expr) (k : Array Expr → MetaM α) : MetaM α := do
  let ds ← ps.filterMapM fun p => do
    forallTelescopeReducing (← inferType p) fun ys t => do
      unless t.isAppOfArity ``Enc 1 do return none
      let ty ← mkForallFVars ys (mkApp2 (.const ``Enc.Injective []) t.appArg! (mkAppN p ys))
      return some (`inj, BinderInfo.instImplicit, fun _ => pure ty)
  withLocalDecls ds k

/-- The instance `Enc.Injective T`, if `proof` finds it. -/
def injInstance (base : Name) (us : List Name) (ps : Array Expr) (proof : MetaM Expr) : MetaM Unit :=
  discard <| observing? <| withInj ps fun js => do
    let pf ← instantiateMVars (← proof)
    addThm (base ++ `encInj) us (ps ++ js.filter fun j => pf.containsFVar j.fvarId!) (← inferType pf) pf
    addInstance (base ++ `encInj) .global (eval_prio default)

end QL.EncDerive
