/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import QL.Lattice.Hermitian.Degree.Laws
import QL.P01.Lemmas.Encodings
import QL.P01.Counts.Machine.Arithmetic
import QLStatement.Base.Tie.Circuit.Stages
import QL.Extract.Closed
import QL.Named.Library.Algo
import QL.Named.Library.Closing

/-! # Paper 1, Appendix C: the end theorems, of named programs -/

namespace QL

namespace AppC

open Machine

/-- The programs for arithmetic, linear algebra and Hermite normal forms, and their constant. -/
def calculators : (Fin 5 → Source) × ℕ from exists_arithmetic
/-- Text after Definition C.2, before (Canonical encoding). -/
theorem arithmetic_named : Arithmetic (fun i => (calculators.1 i).plain) calculators.2 := by named

/-- The program of Lemma C.1 (c), and its constant. -/
def restricter : Source × ℕ from exists_sublattices
/-- Lemma C.1 (c), the time -/
theorem sublattices_named : Sublattices restricter.1.plain restricter.2 := by named

/-- The program of Lemma C.3 (a), and its constant. -/
def splitter : Source × ℕ from exists_pseudoBases
/-- Lemma C.3 (a) -/
theorem pseudoBases_named : PseudoBases splitter.1.plain splitter.2 := by named

/-- The program of Lemma C.3 (b), and its constant. -/
def encoder : Source × ℕ from exists_zBases
/-- Lemma C.3 (b) -/
theorem zBases_named : ZBases encoder.1.plain encoder.2 := by named

/-- The programs of Lemma C.4 (a), and their constant. -/
def signTesters : Source × Source × Source × ℕ from exists_definiteness
/-- Lemma C.4 (a) -/
theorem definiteness_named :
    Definiteness signTesters.1.plain signTesters.2.2.2 signTesters.2.1.plain signTesters.2.2.1.plain := by named

/-- The program of Lemma C.4 (b), and its constant. -/
def eigenBounder : Source × ℕ from exists_eigenvalues
/-- Lemma C.4 (b) -/
theorem eigenvalues_named : Eigenvalues eigenBounder.1.plain eigenBounder.2 := by named

/-- The programs of Lemma C.4 (c), and their constant. -/
def degreeTesters : Source × Source × Source × ℕ from exists_degrees
/-- Lemma C.4 (c) -/
theorem degrees_named :
    Degrees degreeTesters.1.plain degreeTesters.2.2.2 degreeTesters.2.1.plain degreeTesters.2.2.1.plain := by named

/-- The programs of Lemma C.6 (a), and their constant. -/
def dualizers : Source × Source × Source × Source × ℕ from exists_integrality
/-- Lemma C.6 (a) -/
theorem integrality_named : Integrality dualizers.1.plain dualizers.2.2.2.2 dualizers.2.1.plain dualizers.2.2.1.plain
    dualizers.2.2.2.1.plain := by named

/-- The program of Lemma C.8, and its constant. -/
def weylWriter : Tape.Source × ℕ from exists_weylLattices
/-- Lemma C.8 -/
theorem weylLattices_named : WeylLattices weylWriter.1.det weylWriter.2 := by named

end AppC

end QL

#named
