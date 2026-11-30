/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDefs.Common.Circuits

/-! TRUSTED. Unitary gates. -/

@[expose] public section

namespace QL

/-- The gates are unitary and do not change their controls. -/
class Gates.Lawful (G : Type) [Gates G] [Gates.Matrices G] : Prop where
  unitary : ∀ g : G, Matrices.mat g ∈ Matrix.unitaryGroup _ ℂ
  keeps : ∀ (g : G) j x y, control g j → Matrices.mat g x y ≠ 0 → x[j] = y[j]

end QL
