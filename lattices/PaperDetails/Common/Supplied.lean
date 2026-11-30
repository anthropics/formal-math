/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import CryptoDefs.Foundations

/-! Runs that start on given qubits (quantum advice). The program finds the qubits of a bank `K`, which it names
`0, 1, …`; like the words of the input, they count neither as steps nor as space. -/

@[expose] public section

namespace QL

open Crypto Prog

variable {Ω Ξ : Type} [DecidableEq Ω] [DecidableEq Ξ] (ar : Arity Ω Ξ) (O : Oracle ar) (R : QOracle ar) (P : Prog Ω Ξ)
  (K : QBank) (ps : List ℕ) (T : ℕ) (input : List Word)

omit [DecidableEq Ω] [DecidableEq Ξ] in
/-- The start of a run (`Cfg.start`), on the qubits `K`. -/
abbrev startOn {ar : Arity Ω Ξ} : Cfg Ω Ξ (Transcript ar) :=
  ⟨⟨⟨P, 0, id, K.W, 0, .oracle, .oracle⟩, [], [.start ps input], []⟩, K⟩

/-- The configurations after `T` transitions, with their charges. -/
noncomputable def execFrom : List (Cfg Ω Ξ (Transcript ar) × Tally Ω Ξ) :=
  exec ar O R T (startOn P K ps input)

/-- The outcomes of the run: `Prog.run`, word for word, but from the qubits `K`. -/
noncomputable def runFrom (m : ℕ) : List (Outcome Ω Ξ (Transcript ar) m) :=
  (execFrom ar O R P K ps T input).map fun r =>
    let h := decide (r.1.Final ∧ P.length + (ps.map wt).sum + r.2.own ≤ T)
    ⟨h, if h then readBits r.1.C.mem (r.1.C.aregs 0) m else 0, r.1.side, if h then r.1.bank.qs.trace.re else 0,
      P.length + (ps.map wt).sum + r.2.own, r.2.calls, P.length + r.2.space, cohDepth r.2.events [] []⟩

end QL
