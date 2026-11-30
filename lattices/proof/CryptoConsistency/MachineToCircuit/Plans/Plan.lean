/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import CryptoConsistency.Models.Circuits

/-! # Circuit plans

A plan is the shape of a circuit family, the same for every size n: loops over rounds t around loops over rows r
around gates, whose wires are affine in t and r. -/

namespace Crypto.Complexity.Plans

/-- The form `base + perRound·t + perRow·r` in the round `t` and the row `r`. -/
public structure Affine : Type where
  (base perRound perRow : LenExpr)

namespace Affine

variable (n t r : ℕ)

/-- The value at size `n`, in round `t` and row `r`. -/
@[expose] public def eval (a : Affine) : ℕ := a.base.eval n + a.perRound.eval n * t + a.perRow.eval n * r

/-- A form that mentions no index. -/
@[expose] public def cst (e : LenExpr) : Affine := ⟨e, .const 0, .const 0⟩

/-- Its value is that of the expression. -/
@[simp] public theorem eval_cst (e : LenExpr) : (cst e).eval n t r = e.eval n := by simp [cst, eval, LenExpr.eval]

/-- `k` wires further. -/
@[expose] public def add (a : Affine) (k : ℕ) : Affine := { a with base := .add a.base (.const k) }

/-- Its value is `k` more. -/
@[simp] public theorem eval_add (a : Affine) (k : ℕ) : (a.add k).eval n t r = a.eval n t r + k := by
  simp only [add, eval, LenExpr.eval]; omega

end Affine

/-- A gate on wires that are forms. -/
public abbrev Item : Type := Gate × List Affine

/-- The gate at size `n`, in round `t` and row `r`. -/
@[expose] public def Item.eval (n t r : ℕ) (it : Item) : RawGate := (it.1, it.2.map (Affine.eval n t r))

/-- A loop of `count` turns. -/
public structure Loop (α : Type) : Type where
  count : LenExpr
  body : List α

/-- The gates at size `n`, if `f i a` are those of the member `a` of the body in turn `i`. -/
@[expose] public def Loop.unroll {α : Type} (n : ℕ) (f : ℕ → α → List RawGate) (L : Loop α) : List RawGate :=
  (List.range (L.count.eval n)).flatMap fun i => L.body.flatMap (f i)

/-- A loop over rows. -/
public abbrev Rows : Type := Loop Item

/-- Its gates at size `n`, in round `t`. -/
public abbrev Rows.unroll (n t : ℕ) : Rows → List RawGate := Loop.unroll n fun r it => [it.eval n t r]

/-- A circuit plan: the width, and loops over rounds. -/
public structure Plan : Type where
  width : LenExpr
  loops : List (Loop Rows)

/-- The gates at size `n`. -/
@[expose] public def Plan.raw (P : Plan) (n : ℕ) : List RawGate := P.loops.flatMap (Loop.unroll n (Rows.unroll n))

end Crypto.Complexity.Plans
