/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDetails.P01.PartFive
public import QLStatement.Base.Registers.Qubits
public import QLStatement.Base.Number.NumberField
public import QLStatement.Base.Machine.Run
public import QLStatement.Base.Model.Quantum
public import QLStatement.Base.Registers.Distance
import QL.Papers.P01.Apply
import QL.Papers.P01.Groups
import QL.Papers.P01.SharpSampling
import QL.Papers.P01.Standard
import QL.P01.SharpEnds.Group
import QL.P01.SharpEnds.Vectors
import QL.P01.Sharp.Circuit.Written
import QL.P01.Apply.Final
import QL.P01.Apply.EndIsoms
import QL.P01.Exchange.End
import QL.P01.Eight.End
import QL.P01.Eight.End.Standard
import QL.P01.Claims.SharpFirst
import QL.P01.Conjectures.Decompose
import QL.P01.Conjectures.Main
import QL.Papers.P01.Setting

/-! # Paper 1, Sections 31 and 38 to 42 in their minimal forms -/

public section

namespace QL.P01

open Iso

theorem theorem_31_1 : Theorem_31_1 :=
  have ⟨_, _, good⟩ := Sharp.exists_good
  have ⟨_, _, h⟩ := exists_decomposes good
  theorem_31_1_of (h _ le_rfl)

theorem theorem_31_2a : Theorem_31_2a :=
  have ⟨_, _, good⟩ := Sharp.exists_good
  have ⟨_, _, h⟩ := exists_summandsFromFrames good
  theorem_31_2a_of (h _ le_rfl)

theorem theorem_31_2b : Theorem_31_2b :=
  have ⟨_, _, good⟩ := Sharp.exists_good
  have ⟨_, _, h⟩ := exists_summands good
  theorem_31_2b_of (h _ le_rfl)

theorem theorem_31_4 : Theorem_31_4 :=
  have ⟨_, _, good⟩ := Sharp.exists_good
  have ⟨_, _, h⟩ := exists_generators good
  theorem_31_4_of (h _ le_rfl)

theorem theorem_31_5 : Theorem_31_5 :=
  have ⟨_, _, good⟩ := Sharp.exists_good
  have ⟨_, _, h⟩ := exists_moduleIsometries good
  theorem_31_5_of (h _ le_rfl)

theorem abstract_moduleIsometries_detailed : Abstract_moduleIsometries_detailed :=
  have ⟨_, _, good⟩ := Sharp.exists_good
  have ⟨_, _, h⟩ := exists_moduleIsometries good
  abstract_moduleIsometries_detailed_of (h _ le_rfl).smallModules

theorem theorem_31_7a : Theorem_31_7a :=
  have ⟨_, _, good⟩ := Sharp.exists_good
  have ⟨_, _, h⟩ := exists_oshGenerators good
  theorem_31_7a_of (h _ le_rfl)

theorem theorem_31_7b : Theorem_31_7b :=
  have ⟨_, _, good⟩ := Sharp.exists_good
  have ⟨_, _, h⟩ := exists_allIsometries good
  theorem_31_7b_of (h _ le_rfl)

theorem abstract_lowerBoundsFail : Abstract_lowerBoundsFail :=
  have ⟨_, _, good⟩ := Sharp.exists_good
  have ⟨_, _, search⟩ := exists_rotationSearch good
  have ⟨_, _, distinguish⟩ := exists_tellsScalePairs good
  lowerBoundsFail_of search distinguish

theorem statement_smallerBounds : Statement_smallerBounds := fun C C' a =>
  (Sharp.T_lt C C' a).mono fun _ less k hk κ _ short => T_eq hk.1 ▸ less k hk.2 (64 * κ) (by omega) short

theorem abstract_barnesWall_detailed : Abstract_barnesWall_detailed :=
  have ⟨_, _, good⟩ := Sharp.exists_good
  have ⟨_, _, h⟩ := exists_scaledIsometries good
  abstract_barnesWall_of h

theorem abstract_barnesWall : Abstract_barnesWall := abstract_barnesWall_detailed.1

theorem statement_searchBoundFails : Statement_searchBoundFails :=
  have ⟨_, _, good⟩ := Sharp.exists_good
  have ⟨_, _, rotations⟩ := exists_rotationSearch good
  have ⟨_, _, barnesWall⟩ := exists_barnesWallSearch good
  searchBoundFails_of rotations barnesWall

theorem statement_distinguishingBoundFails : Statement_distinguishingBoundFails :=
  have ⟨_, _, good⟩ := Sharp.exists_good
  have ⟨_, _, h⟩ := exists_tellsScalePairs good
  distinguishingBoundFails_of h

theorem statement_randomCodes : Statement_randomCodes :=
  have ⟨_, _, good⟩ := Sharp.exists_good
  have ⟨_, _, h⟩ := exists_codeSearch good
  randomCodes_of (searchesRandomCodes h)

theorem proposition_38_2a : Proposition_38_2a :=
  have ⟨_, _, good⟩ := Sharp.exists_good
  have ⟨_, _, h⟩ := exists_sharpSamples good
  proposition_38_2a_of (h _ le_rfl)

theorem proposition_38_2b : Proposition_38_2b :=
  have ⟨_, _, good⟩ := Sharp.exists_good
  have ⟨_, _, h⟩ := exists_sharpDual good
  proposition_38_2b_of (h _ le_rfl)

theorem proposition_38_2c : Proposition_38_2c :=
  have ⟨_, _, good⟩ := Sharp.exists_good
  have ⟨_, _, h⟩ := exists_sharpShape good
  proposition_38_2c_of (h _ le_rfl)

theorem proposition_39_3 : Proposition_39_3 :=
  have ⟨_, _, good⟩ := Sharp.exists_good
  have ⟨_, _, h⟩ := exists_hullVectors good
  proposition_39_3_of (h _ le_rfl)

theorem theorem_39_6 : Theorem_39_6 :=
  have ⟨_, _, good⟩ := Sharp.exists_good
  have ⟨_, _, h⟩ := exists_generatorsFromAnyBasis good
  theorem_39_6_of (h _ le_rfl)

theorem corollary_39_8 : Corollary_39_8 :=
  have ⟨_, _, good⟩ := Sharp.exists_good
  have ⟨_, _, h⟩ := exists_standardIsometries good
  corollary_39_8_of (h _ le_rfl)

theorem theorem_40_3a : Theorem_40_3a :=
  have ⟨_, _, good⟩ := Sharp.exists_good
  have ⟨_, _, h⟩ := exists_flagIsometries good
  theorem_40_3a_of (h _ le_rfl)

theorem theorem_40_3b : Theorem_40_3b :=
  have ⟨_, _, good⟩ := Sharp.exists_good
  have ⟨_, _, h⟩ := exists_allPiIsometries good
  theorem_40_3b_of (h _ le_rfl)

theorem theorem_40_3c : Theorem_40_3c :=
  have ⟨_, _, good⟩ := Sharp.exists_good
  have ⟨_, _, h⟩ := exists_residueIsometries good
  theorem_40_3c_of (h _ le_rfl)

theorem theorem_41_3a : Theorem_41_3a :=
  have ⟨_, _, good⟩ := Sharp.exists_good
  have ⟨_, _, h⟩ := exists_twGenerators good
  theorem_41_3a_of (h _ le_rfl)

theorem theorem_41_3b : Theorem_41_3b :=
  have ⟨_, _, good⟩ := Sharp.exists_good
  have ⟨_, _, h⟩ := exists_twIsometries good
  theorem_41_3b_of (h _ le_rfl)

theorem remark_42_2 : Remark_42_2 :=
  have ⟨_, _, good⟩ := Sharp.exists_good
  have ⟨_, _, h⟩ := exists_fromResidue good
  remark_42_2_of (h _ le_rfl)

theorem corollary_42_4 : Corollary_42_4 :=
  have ⟨_, _, good⟩ := Sharp.exists_good
  have ⟨_, _, h⟩ := exists_decomposesShort good
  corollary_42_4_of (h _ le_rfl)

theorem corollary_42_6a : Corollary_42_6a :=
  have ⟨_, _, good⟩ := Sharp.exists_good
  have ⟨_, _, h⟩ := exists_codeIsometry good
  corollary_42_6a_of (h _ le_rfl)

end QL.P01
