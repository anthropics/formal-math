/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDetails.Common.Parties
public import PaperDetails.Common.Problem

/-! Parties without queries, samples in `do` notation, parties that execute a party. -/

@[expose] public section

namespace QL.Cryptography

/-- No queries. -/
abbrev silent : Interface := noInterface

namespace Process

variable {S S' : Interface} {α σ : Type}

/-- Draw a sample. -/
def lift (μ : PMF α) : Process S α := draw μ ret

/-- In `do` notation, `x ← μ` draws a sample. -/
instance instMonadLiftPMF : MonadLift PMF.{0} (Process S) := ⟨lift⟩

/-- The party that executes `t` once and answers its queries by `h`, from the state `s` on. -/
def simulate (h : ∀ q, σ → Process S' (S.Answer q × σ)) : Process S α → σ → Process S' (α × σ)
  | ret a, s => ret (a, s)
  | ask q k, s => (h q s).bind fun r => (k r.1).simulate h r.2
  | draw μ k, s => draw μ fun b => (k b).simulate h s

end Process

end QL.Cryptography
