/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Tie.Circuit.Socket
public import QLStatement.Base.Tie.Party.Marks

/-! TRUSTED. A classical party inside a circuit: its queries are answered by circuits, measurements are deferred, and
its draws are made from a tape of fair bits. -/

public section

namespace QL.Caller

open Cryptography

variable {S : Interface} [InterfaceCode S] {W α : Type} [Enc α] {r : ℕ} (u : List Bool → Text S α)

/-- On the tape `s.1`, after the exchanges `s.2` (the latest first): all records so far and the next message. -/
@[expose] noncomputable def next (s : List Bool × History S) : List BinaryTree × (S.Query ⊕ α) :=
  (u s.1).upTo s.2.reverse

/-- If the next message is a query `q`, then `R q` answers it. Once the party has its output, `R d` runs idle. -/
@[expose] noncomputable def exchange (d : S.Query) (R : ∀ q, Caller W r (S.Answer q)) (s : List Bool × History S) :
    Caller W r (List Bool × History S) :=
  (R ((next u s).2.elim id fun _ => d)).map fun a => (s.1, if (next u s).2.isLeft then ⟨_, a⟩ :: s.2 else s.2)

/-- The circuit `tape` provides the tape; then `n` exchanges; the result is the message that follows them. Before and
after each exchange some qubits hold the records and the next message. -/
@[expose] noncomputable def party (tape : Caller W 0 (List Bool)) (n : ℕ) (d : S.Query)
    (R : ∀ q, Caller W r (S.Answer q)) :
    Caller W (0 + n * r) (S.Query ⊕ α) :=
  (iter (S := fun _ => List Bool × History S) ((tape.map (·, [])).shown fun s => enc (next u s))
    (fun _ s => (exchange u d R s).shown fun s => enc (next u s)) n).map fun s => (next u s).2

end QL.Caller
