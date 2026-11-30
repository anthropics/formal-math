/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDetails.P01.Cases
import all Init.Data.Nat.Power2.Basic
import QL.Minimal.MLKEMLikeMessage
import QL.Minimal.ModuleLWE
import QL.Minimal.ModuleLWEGeneral
import QL.Minimal.ModuleSIS
import QL.Minimal.Rotation
import QL.Minimal.Units
import QL.Minimal.UnitVectorsFromGram
import QL.Papers.P01.Setting

/-! # Paper 1: the statements of `PaperDefs/P01/Cases` and `PaperDetails/P01/Cases`

Each follows from the theorem off which `QL/Named/Minimal…` reads its program. -/

public section

namespace QL.Minimal

theorem rotation : RotationTheorem :=
  have ⟨_, C, _, h⟩ := IntLat.exists_rotationsOnTables
  ⟨_, _, _, solves_of_rotationsOnTables (C := C + 81) (h _ (IntLat.allows_TT le_rfl)) fun _ _ _ _ => le_rfl⟩

theorem IntegralLattice.unitVectors : IntegralLattice.UnitVectorsTheorem :=
  have ⟨_, _, _, h⟩ := IntLat.exists_unitsOnTables
  ⟨_, _, _, IntegralLattice.solves_unitVectors h⟩

theorem IntegralLattice.summands : IntegralLattice.SummandsTheorem :=
  have ⟨_, _, _, h⟩ := IntLat.exists_unitsOnTables
  ⟨_, _, _, IntegralLattice.solves_summands h⟩

theorem unitVectorsFromGram : UnitVectorsFromGramTheorem :=
  have ⟨_, _, good⟩ := Sharp.exists_good
  have ⟨_, _, _, _, solves⟩ := exists_gramUnitFinder good
  ⟨_, _, _, solves⟩

theorem moduleSIS_exists : ModuleSISTheorem := by
  obtain ⟨P, c, -, solves⟩ := exists_kernelFinder
  refine ⟨P.long.withCoin, c, ?_⟩
  rintro rows pos columns wide _ large ⟨a, rfl⟩
  rw [Nat.log2_two_pow]
  exact solves rows pos columns wide a large

theorem moduleLWE_exists : ModuleLWETheorem :=
  have ⟨P, c, _, solves⟩ := exists_secretFinder
  ⟨P.long.withCoin, c, fun rank pos =>
    eventually_of_threshold fun a large => Nat.log2_two_pow.symm ▸ solves rank pos a large⟩

theorem ModuleLWEGeneral.allRanks : ModuleLWEGeneral.AllRanksTheorem :=
  have ⟨_, _, _, solves⟩ := ModuleLWEGeneral.exists_searcher
  ⟨_, _, solves⟩

namespace MLKEMLike

theorem keyRecoveryInFamilies : KeyRecoveryInFamiliesTheorem := by
  obtain ⟨P, c, -, solves⟩ := exists_keyFinder
  refine ⟨P.long.withCoin, c, ?_⟩
  rintro p mem _ large ⟨a, rfl⟩
  rw [Nat.log2_two_pow]
  exact solves p mem a ((Nat.pow_le_pow_iff_right one_lt_two).1 large)

theorem messageRecoveryInFamilies : MessageRecoveryInFamiliesTheorem := by
  obtain ⟨P, c, -, solves⟩ := exists_messageFinder
  refine ⟨P.long.withCoin, c, ?_⟩
  rintro p mem _ large ⟨a, rfl⟩
  rw [Nat.log2_two_pow]
  exact solves p mem a ((Nat.pow_le_pow_iff_right one_lt_two).1 large)

end MLKEMLike

end QL.Minimal
