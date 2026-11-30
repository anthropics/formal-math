/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import QL.Named.Gates
import QL.P02.PartThree.Tests
import QL.Named.Library.Quantum

/-! # Paper 2, Lemmas 20.3 and 23.3, of named programs

Nothing is assumed. Lemma 20.3 is Lemma 3.3 of paper 3. -/

namespace QL.P02

open Common

/-- The program that the data describe, with its exponent. -/
def polyProg (x : Machine.Source × ℕ) : PolyProg := (x.1.plain, x.2)

/-- The data of the program that writes the distinguisher of Lemma 23.3, for the bases that the program `W` computes. -/
def gapWriter (kit : Kit) (W : PolyProg) : Machine.Source × ℕ from exists_fromGapSolver kit W kit.table

/-- The data of the program that computes the bases of Corollary 18.2. -/
def basisFinder : Machine.Source × ℕ from exists_findsBases

/-- The data of the programs that write the distinguisher of Lemma 20.3, for rational and for real `α`. -/
def solverWriter (kit : Kit) : Machine.Source × ℕ × Machine.Source × ℕ from exists_fromSolver kit kit.table

/-- No assumption. Lemma 20.3; P03 Lemma 3.3. -/
theorem fromSolver_named : GateSet.OverStandard fun 𝒢 kit =>
    FromSolver 𝒢 (polyProg ((solverWriter kit).1, (solverWriter kit).2.1)) (polyProg (solverWriter kit).2.2) := by named

/-- No assumption. Lemma 23.3. -/
theorem fromGapSolver_named : GateSet.OverStandard fun 𝒢 kit =>
    FromGapSolver 𝒢 (fun W => polyProg (gapWriter kit W)) (polyProg basisFinder) := by
  refine .of_kits fun 𝒢 kit fits => ⟨fun W b finds => ?_, ?_⟩ <;> unfold polyProg
  · named exists_fromGapSolver kit W 𝒢 fits b finds
  · named exists_findsBases

/-- The hypotheses of the two lemmas can be met. -/
example := And.intro @exists_solverCase @exists_gapCase

end QL.P02

#named
