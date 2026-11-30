/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import QL.Named.Gates
import QL.P02.PartThree.Prep
import QL.Named.Library.Circuits

/-! # Paper 2, Lemma B.1, with the programs that write the circuits

The meaning of the statements is fixed by `QLStatement/P02/Lemmas/Three/Prep`. -/

namespace QL.P02

/-- The program that writes the circuit with controlled rotations, and the exponent of its time. -/
def stateWriter : Machine.Source × ℕ from exists_gaussianStates
/-- LEMMA B.1. Nothing is assumed. -/
theorem gaussianStates_named : GaussianStates stateWriter.1.plain stateWriter.2 := by named

/-- The same over the set of gates that `kit` describes. -/
def stateWriterOver (kit : Kit) : Machine.Source × ℕ from exists_gaussianStatesOver kit kit.table
/-- The circuit of Lemma B.1 over every set of gates as in Section 19.1 (Appendix B.1). Nothing is assumed. -/
theorem gaussianStatesOver_named : GateSet.OverStandard fun 𝒢 kit =>
    GaussianStatesOver 𝒢 (stateWriterOver kit).1.plain (stateWriterOver kit).2 := by named

/-- The hypotheses of the lemma can be met, for all `n ≥ 8`, `R = 2^l ≥ 2` (Section 19.2) and `p ≥ 1`; the witness
has rank 1. -/
theorem prepInput_named {n l p : ℕ} (large : 8 ≤ n) (even : 1 ≤ l) (precision : 1 ≤ p) :
    ∃ x : PrepInput, x.n = n ∧ x.l = l ∧ x.p = p := exists_prepInput large even precision

end QL.P02

#named
