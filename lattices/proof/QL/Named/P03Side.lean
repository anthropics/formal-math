/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import QL.Named.Gates
import QL.P03.Limits.Repeat
import QL.P03.Side.TwoSubroutines
import QL.Named.Library.Crypto
import QL.Named.Library.Quantum

/-! # Paper 3: claims of the running text, of named programs

Nothing is assumed. -/

namespace QL.P03

open QL.Common

/-- The programs that are read off the kit for the set of gates, with the words for rotations and phase shifts. -/
private def turns (kit : Kit) from @Kit.Fits.turning kit kit.table

/-- The search for `δ` after Theorem A: the data of the program. -/
def searchesMade (kit : Kit) : Made × ℕ × Ticker × ℕ × (BinaryTree × ℕ × ℕ) × Expand.Linear from
    exists_searches (turns kit)
/-- P03 Section 5.1: the values `δ = 2^(-j)` in turn, without a bound. -/
theorem searches_named : GateSet.OverStandard fun 𝒢 kit =>
    let (s, e, g, l, w, s') := searchesMade kit
    Searches 𝒢.Gate s.oalg (Expand.sweeper l w (s.oalg.paired g) s') cA e := by named

@[inherit_doc searchesMade]
def cappedMade (kit : Kit) : Made × ℕ from exists_searchesUpTo (turns kit)
/-- P03 Section 5.1, with circuits over the set of gates, up to a given bound. -/
theorem searchesUpTo_named : GateSet.OverStandard fun 𝒢 kit =>
    SearchesUpTo 𝒢.Gate (cappedMade kit).1.oalg cA (cappedMade kit).2 := by named

/-- The variant of Fact 2.2 for two subroutines: the data of the program that writes the circuit, and the exponent. -/
def builderTwo (kit : Kit) (P : PolyOracleProgram) : Tape.Source × ℕ from
    exists_togetherTwo kit P kit.table P.widthExponent P.timeExponent
/-- P03 Lemma 18.8, proof, step «A variant of Fact 2.2». -/
theorem togetherTwo_named : GateSet.OverStandard fun 𝒢 kit => ∀ P : PolyOracleProgram,
    TogetherTwo 𝒢 P (builderTwo kit P).1.det (builderTwo kit P).2 := by named

end QL.P03

#named
