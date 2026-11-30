/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Tie.Circuit.Banks

/-! TRUSTED. Executions in which qubits are held by the runs of the circuits only. -/

public section

namespace QL

open Crypto

variable {Ω : Type} {ar : Arity Ω Empty}

/-- As `Display.onInputs`, but nothing is seen beside the records and the runs, and a run takes its qubits when the
machine holds none. -/
@[expose] def Display.alone {S : Interface} (R : ∀ q, Set (InputTrial (S.Answer q))) {m : S.Query → ℕ}
    (read : ∀ q, BitVec (m q) → S.Answer q) (page : S.Query → Set (List Bool) → Set QAct.Plan) :
    Display S (Sight ar) where
  call q l o := l = [] ∧ o = none ∨
    ∃ F ∈ R q, F.following (F.lookUp (page q)) (read q) l o ∧ ∀ e ∈ l.head?, ∃ n, e.1 = .act (.fresh 0 n)
  note v := .once fun _ l => l.map (·.1) = (wordsOf v).map .note

end QL
