/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Player.Plan
public import QLStatement.Base.Tie.Circuit.Clocked

/-! # What is seen of a stream that sees its outcomes -/

public section

namespace QL

open Crypto

/-- The stream follows a way to its last state, whose first bits are the answer `s`. Seen are new qubits, the acts for
the orders, the measurement of the qubits, and the record of the answer. -/
@[expose] def Stream.Heard {Ω : Type} {ar : Arity Ω Empty} (J : Stream) (s : List Bool) (l : List (Sight ar)) : Prop :=
  ∃ (L N base : ℕ) (moves : List Obeyed) (last : List QAct) (state : List Bool), J.b ≤ L ∧ L ≤ N ∧
    Way J.b J.code J.state moves state ∧ s = padded J.b state ∧ (∀ m ∈ moves, m.Real) ∧ QAct.Cleared base last ∧
    l.map Prod.fst = (.fresh base N :: (Obeyed.acts L moves).map (QAct.shift base) ++ last ++ [QAct.free N]).map .act ++
      (toWords (BitVec.ofFnLE fun i : Fin s.length => s[i])).map .note

/-- A way through the plot is a way of the program. -/
theorem Stream.Grows.way {b c k s t} (h : Grows b c k s t) (w) : Way b c s (t.moves w) (t.last w) := by
  induction h with
  | done rests => exact .done rests
  | @next _ _ s' o _ _ ev _ _ ih =>
    have same z : o.told s' z = o.told s' (o.reads && z) := by cases h : o.reads <;> simp [Order.told, h]
    exact .next ev (same _ ▸ ih _ w.2)

end QL
