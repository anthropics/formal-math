/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public meta import QL.Tactic.Meta.SpecialCase
public import Mathlib.Algebra.Order.Monoid.Prod
public import QLMeta.Rule

/-! # Rules on costs, read for two counts -/

public meta section

namespace QL.Alg

open Lean Meta Terms

/-- The names of the two counts for a price or a cost. -/
def countNames : Name → Name × Name
  | `r => (`c, `e)
  | `r' => (`c', `e')
  | `Φ => (`C, `E)
  | n => (n, n.appendAfter "'")

/-- The arguments for costs in `ℕ × ℕ`, the worst answers, and rounds that count `(0, 1)`. -/
def atCounts (n : Name) (d : Expr) (info : BinderInfo) (next : Expr → MetaM Expr) : MetaM Expr := do
  let pair := mkApp2 (mkConst ``Prod [0, 0]) (mkConst ``Nat) (mkConst ``Nat)
  if n == `B then return ← next pair
  if n == `τ then return ← next (toExpr ((0, 1) : ℕ × ℕ))
  if n == `L then return ← next (← mkAppM `QL.Laws.on #[← getFVarFromUserName `ans])
  if info.isInstImplicit && !d.hasFVar then return ← next (← synthInstance d)
  unless d.getForallBody == pair do return ← withLocalDecl n info d next
  if n == `N || n == `M then return ← withLocalDecl n info (mkConst ``Nat) fun x => do next (← mkAppM ``Prod.mk #[x, x])
  let count ← forallTelescope d fun ys _ => mkForallFVars ys (mkConst ``Nat)
  withLocalDecl (countNames n).1 info count fun x => withLocalDecl (countNames n).2 info count fun y => do
    next (← forallTelescope d fun ys _ => do mkLambdaFVars ys (← mkAppM ``Prod.mk #[mkAppN x ys, mkAppN y ys]))

/-- `@[counted] theorem Spends.r` gives the rule `Meets.r`. -/
syntax (name := counted) "counted" : attr

initialize
  registerSpecialCase `counted "the rule for the numbers of calls and of rounds" (.str `QL.Alg.Meets ·.getString!)
    (specialize · atCounts)
    [`QL.Alg.spends_pair, `QL.Alg.natCast_pair, ``Prod.mk_add_mk, ``Prod.mk_mul_mk, ``Prod.mk_sub_mk, ``Prod.mk_le_mk,
      ``Prod.zero_eq_mk, ``Prod.one_eq_mk, ``Prod.exists, ``add_zero, ``and_self, ``and_imp]

end QL.Alg
