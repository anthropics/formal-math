/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import QL.Cited.HBD17.Quick
import QL.Close.Short.Quick
import QL.P01.Claims.Methods
import QL.P01.Claims.RankOne
import QL.P01.Eight.End.Module
import QL.P01.Sharp.Circuit.EndIdeals
import QL.Extract.Closed
import QL.Named.Library.Fields

/-! # Paper 1, Sections 31 and 39: claims of the running text on programs, of named programs; the time of the methods
in Parts 4 and 5. Nothing is assumed. -/

namespace QL

open RankOne Iso

/-- The classical program for modules of rank one on which `ζ` acts as an isometry (Section 31.6). -/
def rankOneSolver : Machine.Source × ℕ from exists_solvedBy
/-- Section 31.6. -/
theorem rankOne_named : SolvedBy rankOneSolver.1.plain rankOneSolver.2 := by named

/-- The classical program of LS19, Theorem 1.5 (the case `u = 1` of Corollary 39.8). -/
def standardOneSolver : Machine.Source × ℕ from exists_standardRankOne
/-- After Corollary 39.8. -/
theorem standardOne_named : StandardRankOne standardOneSolver.1.plain standardOneSolver.2 := by named

/-- The classical program that finds generators from a pseudo-basis (Remark 39.9). -/
def generatorFinder : Machine.Source × ℕ from exists_pseudoGenerators
/-- Remark 39.9, last sentence: from a pseudo-basis. -/
theorem pseudoGenerators_named : PseudoGenerators generatorFinder.1.plain generatorFinder.2 := by named

/-- The classical program that finds the Gram matrix and the action from generators (Remark 39.9). -/
def moduleConverter : Machine.Source × ℕ from exists_convertsModules
/-- Remark 39.9, last sentence: from generators. -/
theorem convertsModules_named : ConvertsModules moduleConverter.1.plain moduleConverter.2 := by named

/-- Table 31.1, caption, fifth row. -/
theorem idealsAskEven_holds : ∀ C₂ ≥ 1, Text.IdealsAskEven C₂ := fun _ => Sharp.idealsAskEven

/-- The methods are the instances that all end theorems of Parts 4 and 5 use. -/
theorem methods_quick_named : Five.Quick standardOneSolver.1.plain standardOneSolver.2 where
  smith := quickSmith
  roots := Roots.quick
  presents := NumberFields.Presents.quick
  sines := Pair.Sines.quick
  numbering := Exchange.Numbering.quick
  twostep := Pair.twostepQuick
  strings := Bab16.methods_quick
  orders := standardOne_named

#named

end QL
