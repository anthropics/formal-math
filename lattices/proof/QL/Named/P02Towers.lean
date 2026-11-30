/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import QL.P02.Tower.End
import QL.Quantum.Uniform.Op
import QL.Quantum.Registers.Lined
import QL.Extract.Closed
import QL.Named.Library.Algo
import QL.Named.Library.Closing

/-! # Paper 2: the programs of Proposition 11.6, which Theorem 11.1 and paper 3 run -/

namespace QL.P02

open Common End

/-- Proposition 11.6, the first algorithm. -/
def progCoprime₁ : MadeGuest from exists_towers.1
/-- Proposition 11.6, the second algorithm. -/
def progCoprime₂ : MadeGuest from exists_towers.2

/-- AUXILIARY, for the files whose programs run these two; the end theorem is `progCoprime_spec`. The clause `recalls`
of `Carries` is for answers of bounded size and says nothing here. -/
theorem progCoprime_towers : Towers₁ progCoprime₁.oalg ∧ Towers₂ progCoprime₂.oalg := by named

/-- P02 Proposition 11.6. -/
theorem progCoprime_spec : CoprimeSolutions cTower progCoprime₁.oalg progCoprime₂.oalg :=
  coprimeSolutions progCoprime_towers.1 progCoprime_towers.2

end QL.P02

#named
