/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Run.Party.Texts.Lines
import QL.Run.Party.Texts.Tape
public import QL.Data.Sizes.Parameter

/-! # Texts for a law: the law and the time in one judgment -/

public section

namespace QL.Cryptography

open Process

variable {Γ : Ctx} {β : Γ.ι → Type} [∀ i, Enc (β i)] {t : ∀ i, Text silent (β i)}
  {μ : ∀ i, PMF (β i)}

/-- The output of the text `t i` has the law `μ i`, in polynomial time. -/
structure Sampling (Γ : Ctx) {β : Γ.ι → Type} [∀ i, Enc (β i)] (t : ∀ i, Text silent (β i)) (μ : ∀ i, PMF (β i)) :
    Prop where
  law : ∀ i, (t i).law = μ i
  time : ExactText Γ t

end QL.Cryptography
