/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Tie.Given.Copies
public import QLStatement.Base.Tie.Circuit.Rounds
public import QLStatement.Base.Tie.Run.Untold

/-! TRUSTED. Marked texts inside circuits; programs that are given a quantum circuit. -/

public section

namespace QL

open Common Cryptography

/-! ## A marked text inside a circuit -/

namespace Caller

variable {W α : Type} {S : Interface} [InterfaceCode S] [Enc α] {r r' : ℕ}

/-- The party `u` on a tape of `m` fair bits, with `n` exchanges; `z` stands for a missing output. -/
@[expose] noncomputable def enact (u : List Bool → Text S α) (m n : ℕ) (d : S.Query) (z : α)
    (R : ∀ q, Caller W r (S.Answer q)) :
    Caller W (0 + n * r) α := (party u ((of (.coins m)).map .ofFn) n d R).map (Sum.elim (fun _ => z) id)

/-- The circuit `E` carries out the text `t` within `ε`, with fair bits for its draws; `R q` answers the query `q`.
The set `ans` contains all that `R` may answer to the queries that `t` may put. The circuit has `r` registers for each
of the `n` exchanges and none for the tape. -/
@[expose] def Enacts (E : Caller W r' α) (t : Text S α) (ε : ℝ) (R : ∀ q, Caller W r (S.Answer q)) : Prop :=
  ∃ (ans : AllowedAnswers S) (m n : ℕ) (u : _) (d : _) (z : α), t.Taped ans ε m u ∧
    (∀ ω l x, (u ω).party.Next ans l x → l.length ≤ n) ∧
    (∀ q, t.party.Asked ans q → ∀ s, ans q ((R q).out s)) ∧
    r' = 0 + n * r ∧ HEq E (enact u m n d z R)

end Caller

end QL

/-! ## The programs that are given a quantum circuit follow a printed algorithm -/

namespace QL.Common

/-- Told `u` and given `x`, the three programs follow `A`, whatever the circuit over the gates `G`; gates that are
missing are replaced within `ε`. The third one calls the unitary implementation of the circuit in its input, which is
written with the given CNOT gate. -/
@[expose] def QProg.FollowsOver (G : Type) [Gates G] [Gates.Matrices G] [Enc G] [Density.Cnot G] (ε : ℝ)
    {α β : Type} [Enc α] [Enc β] (P : QProg) (u : ℕ) (x : α) (A : Printed β) : Prop :=
  let A' : Printed (Option β) := A.within fun t => t.bind fun y => .pure (some y)
  (∀ C : QuantumCircuit G, C.WellFormed →
    P.calls.alg.FollowsOver G ε C u (x, unary C.inputQubits, unary C.outputQubits) A' ∧
      P.given.FollowsOver ε C u (x, C) A') ∧
  ∀ D : Density.Device G, P.device.FollowsOn (a := D.input.length) (o := D.output.length) D.adviceQubits D.called
    ε u (x, D) A'

/-- None of the three programs uses the number `u` that it is told. -/
@[expose] def QProg.Untold (P : QProg) : Prop := P.calls.alg.Untold ∧ P.given.Untold ∧ P.device.Untold

end QL.Common
