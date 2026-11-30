/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import QL.Named.PartTwo
import QL.Minimal.ModuleLWEGeneral

/-! # Paper 1, a consequence of Theorem 9.1: the minimal statement, of a named program -/

namespace QL.Minimal

/-- What is read off the proof: the source of the program and the constant. -/
def generalSecretFinderData : Machine.Source × ℕ from ModuleLWEGeneral.exists_searcher

/-- The program. It is read off the same proof as the program of Theorem 9.1. -/
def generalSecretFinder : Crypto.Prog (Crypto.Adjoin Empty) Empty := generalSecretFinderData.1.long.withCoin

/-- The constant `C` in the time. -/
def generalSecretFinderExponent : ℕ := Named.after generalSecretFinderData

/-- AUXILIARY (`Solves`, the body of `ModuleLWEGeneral.AllRanksTheorem`, is defined in `QL/Minimal`). -/
theorem generalSecretFinder_solves : ModuleLWEGeneral.Solves generalSecretFinder generalSecretFinderExponent := by
  named ModuleLWEGeneral.exists_searcher using And.right

/-- The same program executes the algorithm of Theorem 9.1, over the algorithm of Corollary 9.9 and the circuits of
Part 1. -/
theorem generalSecretFinder_executes : ExecutesSearchText generalSecretFinder := by
  named ModuleLWEGeneral.exists_searcher using And.left

/-- Beside paper 1, a consequence of Theorem 9.1; the program is `generalSecretFinder`. -/
theorem moduleLWEGeneral_named : ModuleLWEGeneral.AllRanksTheorem := ⟨_, _, generalSecretFinder_solves⟩

end QL.Minimal

#named
