/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Crypto.Comp.Simulate

/-! # The result of a classical computation -/

namespace Crypto.Comp

open ITree

universe u v

variable {Ω Ξ : Type} {Θ : QSig Ω Ξ} {α : Type u} {β : Type v}

/-- The result when `O` answers the calls; operations on qubits are skipped. -/
@[expose] public def eval (O : (o : Ω) → BitVec (Θ.inW o) → BitVec (Θ.outW o)) : Comp Θ α → Option α
  | .done a => some a
  | .ask (.call o) q k => eval O (k (O o q))
  | .ask .measure _ k => eval O (k false)
  | .ask (.qcall _) _ k | .ask (.idle _) _ k | .ask (.gate _) _ k | .ask .alloc _ k | .ask .free _ k => eval O (k ())
  | .ask .abort _ _ => none

variable {O : (o : Ω) → BitVec (Θ.inW o) → BitVec (Θ.outW o)}

@[simp] public theorem eval_done (a : α) : eval O (.done a) = some a := rfl

@[simp] public theorem eval_call (o : Ω) (q : BitVec (Θ.inW o)) (k : BitVec (Θ.outW o) → Comp Θ α) :
    eval O (.ask (.call o) q k) = eval O (k (O o q)) := rfl

@[simp] public theorem eval_bind (t : Comp Θ α) (f : α → Comp Θ β) :
    eval O (t.bind f) = (eval O t).bind fun a => eval O (f a) := by
  induction t with
  | done => rfl
  | ask e q k ih => cases e <;> first | exact ih _ | rfl

@[simp] public theorem eval_map (t : Comp Θ α) (f : α → β) : eval O (t.map f) = (eval O t).map f := by
  induction t with
  | done => rfl
  | ask e q k ih => cases e <;> first | exact ih _ | rfl

@[simp] public theorem eval_rename (ρ : ℕ → ℕ) (t : Comp Θ α) : eval O (rename ρ t) = eval O t := by
  induction t with
  | done => rfl
  | ask e q k ih => cases e <;> first | exact ih _ | rfl

/-- The handler that answers by the computations `a` and ignores coherent queries. -/
public abbrev answeredBy {Ω' Ξ' : Type} {Θ' : QSig Ω' Ξ'}
    (a : (o : Ω') → BitVec (Θ'.inW o) → Comp Θ (BitVec (Θ'.outW o))) : Handler Θ' Θ Unit :=
  { call o q s := (a o q).map (·, s), qcall _ := .done }

/-- Under answers given at once, a classical computation returns its value. -/
public theorem simulate_of_eval {Ω' Ξ' α : Type} {Θ' : QSig Ω' Ξ'} {t : Comp Θ α} {y : α} (cl : t.Classical)
    (h : eval O t = some y) : simulate (answeredBy (Θ := Θ') fun o q => .done (O o q)) 0 t () = .done (y, ()) := by
  induction t with
  | done => cases h; rfl
  | ask e q k ih =>
    cases e
    case call => exact ih _ (cl _) h
    case idle => exact ih _ cl h
    case abort => cases h
    all_goals exact cl.elim

end Crypto.Comp
