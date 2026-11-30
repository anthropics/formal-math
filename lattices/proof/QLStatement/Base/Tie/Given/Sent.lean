/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Model.Listing
public import QLStatement.Base.Tie.Given.Copies
public import QLStatement.Base.Tie.Run.Untold

/-! TRUSTED. A quantum algorithm (paper 3, Section 2.1) that is given a circuit without advice and has circuits run gate
by gate, in time polynomial in the size of the given circuit and in a number `u` that it is not told. Consistency:
`QL/Consistency/Circuits/Copies`. -/

public section

namespace QL.Common.BitwiseOracleProgram

open Crypto Density

variable {G α γ : Type} [Gates G] [Gates.Matrices G] [Enc G] [Enc α] [Enc γ] (P : BitwiseOracleProgram) (u : ℝ) (x : α)
  (w : ℕ) (C : QuantumCircuit G)

/-- The program has circuits over `G` run on qubits in the state `|0⟩`. A query lists a circuit gate by gate in `w`
words, and a call costs these words; the time is that of `Allows`. The query holds the number of registers for the
further qubits of `C` in unary, not these qubits; if `x` contains `C`, there are at most `64 w |x|` of them in each
query. They cost no step here; with a step for each, the time stays polynomial. `Φ` holds of the law of the output,
where the output `none` is the failure. -/
@[expose] def Sends (Φ : PMF (Option γ) → Prop) : Prop :=
  P.Runs u x w (laboratory (.basis 0 : QState C.otherQubits) G).spec
    fun μ : PMF (Option (Option γ)) => Φ (μ.map Option.join)

/-- Whatever the oracle answers, the program executes the text `τ`, which generates templates, and sends each of them
written out (`Copies`): a call as the gates of `C` or their inverses, with the lines of `Z` (NOT, CNOT and Toffoli
gates) around the copies and for tests and exchanges. The width of `Z` is not used. -/
@[expose] def SendsWritten (Z : Glue G) (τ : Alg (Ask (Template G) fun _ => List Bool) γ) : Prop :=
  BehavesOn (ar := oracleAndCoin (64 * w)) ⊤ P.prog x
    (τ.Shown (sentDisplay (Copies · C (Z.lines C.inputQubits C.outputQubits C.otherQubits)) _))

end QL.Common.BitwiseOracleProgram
