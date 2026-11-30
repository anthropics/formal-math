/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import QL.Named.PartFiveCircuits
import QL.Named.Library.Fields
import QL.Named.Library.Quantum
import QL.P01.Apply.EndIsoms
import QL.P01.Apply.EndSolver
import QL.P01.Apply.Final
import QL.P01.Eight.End.Module
import QL.P01.Exchange.End
import QL.P01.SharpEnds.Group

/-! # Paper 1, Part 5: the programs of Sections 31 and 39 to 42 -/

namespace QL.Iso

open Sharp Long NumberFields

/-! ## Section 31 -/

/-- Theorem 31.1. -/
def decomposer : Source × ℕ from exists_decomposes circuits
/-- Theorem 31.2 (a). -/
def frameSplitter : Source × ℕ from exists_summandsFromFrames circuits
/-- Theorem 31.2 (b). -/
def splitter : Source × ℕ from exists_summands circuits
/-- Theorem 31.4. -/
def groupFinder : Source × ℕ from exists_generators circuits
/-- Theorem 31.5. -/
def moduleMatcher : Source₂ × ℕ from exists_moduleIsometries circuits
/-- Theorem 31.7 (a). -/
def oshFinder : Source × ℕ from exists_oshGenerators circuits
/-- Theorem 31.7 (b). -/
def matcher : Source₂ × ℕ from exists_allIsometries circuits

/-! ## Section 39 -/

/-- The program of Proposition 39.3. -/
def hullFinder : Source × ℕ from exists_hullVectors circuits

/-- The program of Theorem 39.6. -/
def anyFinder : Source × ℕ from exists_generatorsFromAnyBasis circuits

/-- The program of Corollary 39.8. -/
def standardFinder : Source × ℕ from exists_standardIsometries circuits

/-- The program of Remark 39.9. -/
def moduleFinder : Source × ℕ from exists_moduleLatticeIsometries circuits

/-! ## Theorem 40.3 -/

/-- The program of Theorem 40.3 (a). -/
def flagFinder : Source × ℕ from exists_flagIsometries circuits

/-- The program of Theorem 40.3 (b). -/
def piLister : Source₂ × ℕ from exists_allPiIsometries circuits

/-- The program of Theorem 40.3 (c). -/
def residueFinder : Source × ℕ from exists_residueIsometries circuits

/-! ## Sections 41 and 42 -/

/-- Theorem 41.3 (a). -/
def twGenerator : Source × ℕ from exists_twGenerators circuits
/-- Theorem 41.3 (b). -/
def twMatcher : Source₂ × ℕ from exists_twIsometries circuits
/-- Remark 41.7. -/
def complexMatcher : Source₂ × ℕ from exists_complexIsometries circuits
/-- Remark 42.2. -/
def residueLifter : Source × ℕ from exists_fromResidue circuits
/-- Remark 42.3. -/
def imageSplitter : Source × ℕ from exists_summandsInImage circuits
/-- Corollary 42.4. -/
def shortSplitter : Source × ℕ from exists_decomposesShort circuits
/-- Corollary 42.6 (a). -/
def codeMatcher : Source₂ × ℕ from exists_codeIsometry circuits

end QL.Iso

#named
