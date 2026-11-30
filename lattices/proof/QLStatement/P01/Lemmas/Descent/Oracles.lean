/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Three.Descent
public import QLStatement.Base.Tie.Gauss.Oracle
public import QLStatement.P01.Lemmas.AppendixC.Bits

/-! TRUSTED. No machine here. Correct rank-two oracles (paper 1, Definition 17.7). -/

public section

namespace QL

variable {E : Type} [Field E] [NumberField E]

/-- The correct answers, for the number `a₀`. -/
@[expose] def correct (a₀ : ℚ) : AllowedAnswers (planeSig E) := fun q a => q.Correct a₀ a

/-- Gaussian sampling oracles, fair bits, correct rank-two oracles. -/
@[expose] noncomputable def gaussTwo (a₀ : ℚ) : Laws (Two E) := gauss.add (.on (correct a₀))

/-- The bit length of the input (Π, ϰ) in the sense of Definition C.2, the number ϰ being given by e^(2ϰ). -/
@[expose] noncomputable def RankTwo.Query.bits {k : ℕ} (q : RankTwo.Query (EN k)) : ℕ :=
  HasBits.bits (q.data, q.x)

end QL
