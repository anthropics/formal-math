/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Tie.Run.Asking

/-! TRUSTED. Programs whose queries do not depend on the answers. -/

public section

namespace QL.Common

/-- The words that the coin returns. -/
@[expose] def coinWords {W : ℕ} (es : List (Event (oracleAndCoin W))) : List Crypto.Word :=
  es.filterMap fun | .call ⟨none, _, x⟩ => some x | _ => none

/-- The words that are sent to the oracle. -/
@[expose] def queryWords {W : ℕ} (es : List (Event (oracleAndCoin W))) : List (BitVec W) :=
  es.filterMap fun | .call ⟨some none, q, _⟩ => some q | _ => none

/-- NON-ADAPTIVE: told `u` and given `x`, two branches of `P` that read the same sequence of coins (one may read
fewer than the other) make the same queries, whatever the answers are. -/
@[expose] def PolyOracleProgram.NonAdaptive {α : Type} [Enc α] (P : PolyOracleProgram) (u : ℕ) (x : α) : Prop :=
  ∀ κ input, Gives κ input x → ∃ P', Voices P' P.prog ∧ ∀ O O' (r r' : BitVec (P.width κ u)) es es',
    Occurs (oracleAndCoin (P.width κ u)) ⊤ [κ, u] input P' O r es →
    Occurs (oracleAndCoin (P.width κ u)) ⊤ [κ, u] input P' O' r' es' →
      coinWords es <+: coinWords es' → queryWords es = queryWords es'

end QL.Common
