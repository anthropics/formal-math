/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Heed.Steer
public import QL.Quantum.Built.OneCircuit.Cells
public import QL.Quantum.Built.OneCircuit.Shape

/-! # Operations on cells, carried out as the control orders them -/

public section

namespace QL.Deferred

open Crypto

/-- The cells are the first wires that stay in place. -/
@[expose] def Order.given : Order Crypto.Gate → QL.Order
  | .inl (g, l) => .gate g (l.map (false, ·))
  | .inr c => .read (false, c)

variable {S : Type} (N : ℕ) (op : S → Option (Order Crypto.Gate)) (next : S → Bool → S)

/-- The control, with the number of steps that are left. -/
@[expose] def steer : Steer (ℕ × S) where
  step x := if x.1 = 0 then (.idle, x) else ((op x.2).filter (·.valid N)).elim (.idle, x.1 - 1, next x.2 false) fun o =>
    (o.given, x.1 - 1, if o.isLeft then next x.2 false else x.2)
  told x b := (x.1, next x.2 b)

/-- In `k` steps from `s` to `s'` the control gives the valid orders in the list and is told these outcomes. -/
inductive Orders : ℕ → S → List (Order Crypto.Gate × Bool) → S → Prop
  | done {s} : Orders 0 s [] s
  | idle {k s l s'} : (op s).filter (·.valid N) = none → Orders k (next s false) l s' → Orders (k + 1) s l s'
  | gate {k s g l s'} : (op s).filter (·.valid N) = some (.inl g) → Orders k (next s false) l s' →
      Orders (k + 1) s ((.inl g, false) :: l) s'
  | read {k s c b l s'} : (op s).filter (·.valid N) = some (.inr c) → Orders k (next s b) l s' →
      Orders (k + 1) s ((.inr c, b) :: l) s'

variable {N op next} {k : ℕ} {s : S}

/-- A valid order is an operation on the cells, and no other order is. -/
theorem Order.elem_cases (o : Option (Order Crypto.Gate)) :
    (o.filter (·.valid N) = none ∧ o.bind (Order.elem N) = none) ∨
    (∃ g l q, o.filter (·.valid N) = some (.inl (g, l)) ∧ o.bind (Order.elem N) = some (.gate ⟨_, g, rfl⟩ q) ∧
      l.length = g.numQubits ∧ ∀ j, l.getD j.1 0 = q j) ∨
    ∃ c : Fin N, o.filter (·.valid N) = some (.inr c) ∧ o.bind (Order.elem N) = some (.measure c) := by
  rcases o with _ | ⟨g, l⟩ | c
  · exact .inl ⟨rfl, rfl⟩
  · by_cases valid : l.length = Gates.arity g ∧ l.Nodup ∧ ∀ c ∈ l, c < N
    · exact .inr (.inl ⟨g, l, _, by simpa [Order.valid] using valid, dite_eq_left valid, valid.1,
        fun j => List.getD_eq_getElem _ _ (valid.1 ▸ j.2)⟩)
    · exact .inl ⟨by simpa [Order.valid] using valid, dite_eq_right valid⟩
  · by_cases valid : c < N
    · exact .inr (.inr ⟨⟨c, valid⟩, by simpa [Order.valid] using valid, dite_eq_left valid⟩)
    · exact .inl ⟨by simpa [Order.valid] using valid, dite_eq_right valid⟩

/-- A step of the control. -/
theorem steer_succ (z) : ((steer N op next).step (k + 1, s)).1 = ((op s).filter (·.valid N)).elim .idle Order.given ∧
    (steer N op next).after (k + 1, s) z = (k, next s (((op s).filter (·.valid N)).any (·.isRight) && z)) := by
  rcases e : (op s).filter (·.valid N) with _ | _ | _ <;> simp [Steer.after, steer, e, Order.given, QL.Order.reads]

end QL.Deferred
