/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import QL.Papers.P01.Runs
import QL.Named.PartThree
import QL.Papers.P01.Filtration
import QL.Papers.P01.Oracle
import QL.Papers.P01.Sis

/-! # Paper 1, the statements with the program Verify of Theorem A in their minimal forms, from the named programs -/

namespace QL.P01

theorem theorem_A : Theorem_A := theorem_A_of ModuleLattices.theoremA_named

theorem corollary_9_9 : Corollary_9_9 := by
  obtain ⟨_, _, _, _, _, all⟩ := ModuleLattices.all_named
  obtain ⟨⟨time, -, only, -⟩, filtration, -⟩ := all.filtration
  exact ⟨_, _, _, ⟨time, only⟩, fun Λ κ => .of_pos (filtration Λ κ)⟩

theorem corollary_9_9_detailed : Corollary_9_9_detailed :=
  have ⟨_, _, _, _, _, all⟩ := ModuleLattices.all_named
  corollary_9_9_detailed_of ModuleLattices.theoremA_named all.filtration.2.1

private theorem isVerify : ModuleLattices.IsVerify ModuleLattices.verifier ModuleLattices.verifyConst := by
  rw [ModuleLattices.verifier_eq]
  named ModuleLattices.exists_verify using fun h => h _ (le_max_left ..)

theorem corollary_9_11 : Corollary_9_11 :=
  have ⟨_, _, _, _, _, all⟩ := ModuleLattices.all_named
  corollary_9_11_of (isVerifierOfTheoremA ModuleLattices.theoremA_named) isVerify all.filtration.2.1

theorem theorem_Ba_detailed : Theorem_Ba_detailed :=
  theorem_Ba_detailed_of (isVerifierOfTheoremA ModuleLattices.theoremA_named) isVerify

theorem theorem_Ba : Theorem_Ba := theorem_Ba_of theorem_Ba_detailed

theorem theorem_Db_detailed : Theorem_Db_detailed := by
  obtain ⟨_, _, _, _, _, all⟩ := ModuleLattices.all_named
  obtain ⟨⟨time, -, only, -⟩, filtration, -⟩ := all.filtration
  exact theorem_Db_detailed_of (isVerifierOfTheoremA ModuleLattices.theoremA_named) time only filtration

theorem theorem_Db : Theorem_Db := theorem_Db_of theorem_Db_detailed

theorem corollary_24_8_detailed : Corollary_24_8_detailed := corollary_24_8_detailed_of ModuleLattices.theoremA_named

theorem corollary_24_8 : Corollary_24_8 := corollary_24_8_of corollary_24_8_detailed

end QL.P01
