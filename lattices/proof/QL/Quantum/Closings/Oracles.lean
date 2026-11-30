/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Built.Universal.Untold
public import QL.Quantum.Closings.Untold
public import Crypto.World.Labeled

/-! # The oracles that run templates with given circuits exist -/

public section

namespace QL.Common.QuantumCircuit

open Crypto Common

variable {G : Type} [Gates G] [Gates.Matrices G] [Gates.Lawful G] {C : QuantumCircuit G}

/-- For `PolyOracleProgram.Coherent`: there is an oracle that obeys `C.spec`. -/
theorem exists_obeys (hC : C.WellFormed) (W : ℕ) (G' : Type := Crypto.Gate) [Gates G'] [Gates.Matrices G'] [Enc G']
    [Enc.Injective G'] [Spelling G'] {E : HEnv} [Spelling.Sound G' E] [HMode] [Phase] [Hosts G'] :
    ∃ K : AnswerLaw W, Obeys K (C.spec G') :=
  have := total_spec hC G'
  Common.exists_obeys _ W

/-- There is an oracle for a circuit with mixed advice. -/
theorem exists_obeysM (h : C.WellFormed) (σ : C.State) (W : ℕ) (G' : Type := Crypto.Gate) [Gates G'] [Gates.Matrices G']
    [Enc G'] [Enc.Injective G'] [Spelling G'] {E : HEnv} [Spelling.Sound G' E] [HMode] [Phase] [Hosts G'] :
    ∃ K : AnswerLaw W, Obeys K (C.specWithState σ G') :=
  have := total_specM h σ G'
  Common.exists_obeys _ W

end QL.Common.QuantumCircuit
