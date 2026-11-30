/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Tie.Gauss.Sampling
public import QLStatement.Base.Tie.Text.Laws

/-! TRUSTED. No machine here. Gaussian sampling oracles (paper 1, Definition 9.5), as texts see them. -/

public section

open scoped ENNReal

namespace QL

/-- The Gaussian sampling oracles whose answers satisfy `lim`. -/
@[expose]
def gaussOn (lim : AllowedAnswers sampSig) :
    Laws sampSig := fun I => {μ | (I.Valid → I.Close μ) ∧ ∀ y, μ y ≠ 0 → lim I y}

/-- Gaussian sampling oracles (paper 1, Definition 9.5, the bound on bit lengths left aside), and fair bits. -/
@[expose] noncomputable def gauss : Laws SamplingAndCoins := (gaussOn ⊤).add .fair

/-- The price that counts the calls to the sampling oracle. -/
@[expose] def sampCalls : SamplingAndCoins.Query → ℝ≥0∞ := Sum.elim 1 0

/-- The call is made on a sampling instance of positive dimension at most `D`, or it asks for random bits. -/
@[expose] def OnInstance (D : ℕ) : SamplingAndCoins.Query → Prop := Sum.elim (fun I => I.Valid ∧ 1 ≤ I.D ∧ I.D ≤ D) ⊤

end QL
