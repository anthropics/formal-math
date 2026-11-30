/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Tie.Circuit.Written

/-! TRUSTED. The copies of a named circuit among the segments of a written list of gates. -/

public section

namespace QL

/-- The same hardware; beside a segment stands the number of its parts that carry out a copy of the circuit `name`. -/
@[expose] def Hardware.counting {P Λ : Type} (H : Hardware P Λ) (name : ℕ) : Hardware (P × ℕ) Λ where
  append p q := (H.append p.1 q.1, p.2 + q.2)
  name n p := (H.name n p.1, (if n = name then 1 else 0) + p.2)
  settles := H.settles
  applies p _ _ _ U lay lay' := p.2 = 0 ∧ H.applies p.1 U lay lay'
  shows p _ v lay := p.2 = 0 ∧ H.shows p.1 v lay
  leaves p _ v alike lay := p.2 = 0 ∧ H.leaves p.1 v alike lay
  measures p _ _ v lay lay' := p.2 = 0 ∧ H.measures p.1 v lay lay'
  guards p := H.guards p.1

/-- Every list of gates from `G` that carries out the circuits `U x`, for some inputs `x`, falls into segments of which
`n` carry out a copy of the circuit `name`, for a number `n` with `ok n`. These are the copies that the printed circuit
has; what gates the other segments consist of is not seen, and only a bound for the size limits them. -/
@[expose] def Placed.Contain (G : Type) [Gates G] [Gates.Matrices G] {X : Type} {A B : X → Type}
    (U : ∀ x, Staged (A x) (B x)) (name : ℕ) (ok : ℕ → Prop) : Prop :=
  ∀ (X' : Type) (φ : X' → X) (w : ℕ) (l : List (Placed w G)) lay lay', (∃ a, (lay a).isSome) →
    Compiles (hardware w G) l (fun x => U (φ x)) lay lay' →
    ∃ n, ok n ∧ Compiles ((hardware w G).counting name) (l, n) (fun x => U (φ x)) lay lay'

end QL
