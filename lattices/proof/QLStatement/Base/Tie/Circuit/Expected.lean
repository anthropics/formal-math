/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Tie.Circuit.Inputs
public import QLStatement.Base.Tie.Circuit.Socket
public import QLStatement.Base.Tie.Text.Mean

/-! TRUSTED; no machine here. The expected number of calls and rounds of a text, and the laws of the answers if the
calls are circuits. -/

public section

namespace QL

open scoped ENNReal

variable {S : Interface}

/-- The expected number of calls and of rounds of loops, plus the expected value of `f` at the output, if the answer to
a call `q` has one of the laws `L q`, whatever came before; the worst laws are taken, and a call without a law costs
`∞`. -/
@[expose] noncomputable def Alg.expected (L : ∀ q, Set (PMF (S.Answer q))) {α : Type} (t : Alg S α)
    (f : α → ℝ≥0∞) : ℝ≥0∞ :=
  t.mean (fun q g => ⨅ _ : (L q).Nonempty, 1 + ⨆ μ ∈ L q, ∑' a, μ a * g a) 1 f

/-- The laws of the outputs of the circuits `R q` on their inputs. -/
@[expose] def InputTrial.laws (R : ∀ q, Set (InputTrial (S.Answer q))) (q : S.Query) : Set (PMF (S.Answer q)) :=
  {μ | ∃ F ∈ R q, (F.R F.input).HasLaw μ}

end QL
