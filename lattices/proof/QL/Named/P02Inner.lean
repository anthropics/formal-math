/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import QL.P02.Inner.Facts
import QL.P02.Inner.Trials
import QL.Extract.Closed
import QL.Named.Library.Algo
import QL.Named.Library.Closing

/-! # Paper 2, Lemma 2.2 and Sections 4, 6, 8 and 10.1: the algorithms over any subroutine or trial, of named programs

Nothing is assumed. -/

namespace QL.P02

open Common End

/-- Lemma 2.2, and the exponent of the time; P03 Lemma 1.2. -/
def progQuotient : Machine.Source × ℕ from exists_liftsQuotient

/-- P02 Lemma 2.2, last claim; P03 Lemma 1.2. -/
theorem progQuotient_spec : LiftsQuotient progQuotient.1.plain progQuotient.2 := by named

/-- Theorem 4.5, Corollary 4.6, and the exponent of the sizes; P03 Corollary 4.15. -/
def progCut : (Tape.Source × ℕ) × (Tape.Source × ℕ) × ℕ from exists_dilateReduce

/-- P02 Theorem 4.5 and Corollary 4.6; P03 Corollary 4.15. -/
theorem progCut_spec : DilateReduce (asker progCut.1) (asker progCut.2.1) progCut.2.2 := by named

/-- Proposition 10.7, and the exponent of the sizes. -/
def progCutModules : (Tape.Source × ℕ) × (Tape.Source × ℕ) × ℕ from exists_dilateModules

/-- P02 Proposition 10.7. -/
theorem progCutModules_spec :
    DilateModules (asker progCutModules.1) (asker progCutModules.2.1) progCutModules.2.2 := by named

/-- Theorem 6.6, and the exponent of the sizes and of the number of runs. -/
def progTrials : (Tape.Source × ℕ) × ℕ from exists_filtrationFromTrials

/-- P02 Theorem 6.6. -/
theorem progTrials_spec : FiltrationFromTrials (asker progTrials.1) progTrials.2 := by named

/-- Theorem 8.3, and the exponent of the sizes and of the number of runs. -/
def progClosestTrials : (Tape.Source × ℕ) × ℕ from exists_closestFromTrials

/-- P02 Theorem 8.3. -/
theorem progClosestTrials_spec : ClosestFromTrials (asker progClosestTrials.1) progClosestTrials.2 := by named

end QL.P02

#named
