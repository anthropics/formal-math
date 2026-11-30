/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDefs.P01.Cases
import all Init.Data.Nat.Power2.Basic
import QL.Minimal.MLDSALike

/-! # Paper 1: the statement of `PaperDefs/P01/Cases` on schemes like ML-DSA

It follows from the theorem off which `QL/Named/MinimalDSA` reads its program. -/

public section

namespace QL.Minimal.MLDSALike

theorem keyRecoveryInFamilies : KeyRecoveryInFamiliesTheorem := by
  obtain ⟨P, c, -, solves⟩ := exists_keyFinder
  refine ⟨P.long.withCoin, c, ?_⟩
  rintro p mem _ large ⟨a, rfl⟩
  rw [Nat.log2_two_pow]
  exact solves p mem a ((Nat.pow_le_pow_iff_right one_lt_two).1 large)

end QL.Minimal.MLDSALike
