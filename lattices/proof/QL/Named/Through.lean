/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import QL.Named.Gates
import QL.P02.AverageCase.Remarks
import QL.P02.Cited.SearchLWE
import QL.P02.PartOne.End
import QL.P02.PartTwo.ThmB
import QL.P02.PartThree.Text
import QL.P02.PartThree.ThroughSis
import QL.Named.Library.Errors
import QL.Named.Library.Short

/-! # Paper 2: claims of the abstract and of the running text, of named programs -/

namespace QL.P02

open Common End

/-- The data of the programs. -/
def madeThrough (kit : Kit) : MadeTwo × MadeTwo from exists_throughSis kit kit.table
@[inherit_doc madeThrough] def Rand.madePrimal : MadeAfter from Rand.exists_sivpFromPrimal

/-- Section 18.3, «Reductions through SIS». Nothing is assumed. -/
theorem throughSis : GateSet.OverStandard fun 𝒢 kit =>
    ThroughSis 𝒢.Gate (madeThrough kit).1.forms (madeThrough kit).2.forms cThrough := by named

/-- P02 abstract: SIVP reduces to Hermite-SVP on random lattices. Nothing is assumed. -/
theorem Rand.sivpFromPrimal : SivpFromPrimal cB madePrimal.oalg cB ∧ SivpFromPrimal 2 madePrimal.oalg cAll := by named

/-- Statements of Part 1 that speak of no program: the text after Definition 1.2, Theorem A, Corollary 9.1, Theorems
10.2 and 11.1 and Corollary 11.2; oracles exist; Remark 3.11. Nothing is assumed. -/
theorem withoutPrograms : MinimaSolve ∧ CoversLine ∧ ClassParameters ∧ FewerRows ∧ TrivialSIS ∧ AjtaiParameters ∧
    SolversExist ∧ AgreesWithCanonical :=
  ⟨minimaSolve, coversLine, classParameters, fewerRows, trivialSIS, ajtaiParameters, solversExist, agreesWithCanonical⟩

/-- P02, after Theorem C: vectors as that theorem finds them solve SVP, SIVP and SMP; no program here. Nothing is
assumed. -/
theorem spansSolve_named : SpansSolve constC := spansSolve

/-! ## The two results that Section 18.3 cites -/

/-- The data of the program that finds the secret of LWE samples with a test. -/
def madeInverter : MadeAfter from MM11.exists_proposition410
/-- The data of the program that solves SIS with a circuit for search LWE. -/
def madeSisSolver : MadeQ from SSTX09.exists_theorem41

/-- [MM11] Proposition 4.10 (ii). Nothing is assumed. -/
theorem proposition410 : MM11.Proposition410 madeInverter.oalg := by named

/-- [SSTX09] Theorem 4.1. Nothing is assumed. -/
theorem theorem41 : SSTX09.Theorem41 madeSisSolver.qalg SSTX09.cLoss := by named

end QL.P02

#named
