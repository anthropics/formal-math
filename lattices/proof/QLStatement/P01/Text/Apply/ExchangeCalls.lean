/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Text.Apply.Exchange
public import QLStatement.P01.Text.Apply.Five

/-! TRUSTED. Part 5 of paper 1: Theorem 40.3 (a), (c) down to the circuits. -/

public section

namespace QL

open Matrix

namespace Five.Calls

open Exchange

variable [Lagrange.Program] {S : Interface} (𝒞 : Calls S)

/-- Theorem 40.3 (a). -/
@[expose] noncomputable def reduction : ∀ q, Alg S (flagSig.Answer q) :=
  .answeredBy (S₂ := flagSig) Exchange.reduction (.either 𝒞.hull 𝒞.any)

/-- Theorem 40.3 (c). -/
@[expose] noncomputable def residue : ∀ q, Alg S (residueSig.Answer q) :=
  .answeredBy (S₂ := residueSig) Exchange.residue (.either 𝒞.hull 𝒞.any)

end Five.Calls

end QL
