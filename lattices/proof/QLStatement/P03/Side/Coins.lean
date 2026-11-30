/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Tie.Run.Trace
public import QLStatement.P03.Data.Solvers
public import PaperDetails.Common.Coins

/-! TRUSTED. Paper 3, Definition 21.1 for a classical algorithm that uses coins. -/

public section

namespace QL.P03

open QL.Common

variable (G : Type) [Gates G] [Gates.Matrices G] [Enc G]

/-- No assumption. P03 Definition 21.1: if `M` returns a circuit as in the definition whatever its coins are, then so
does the program without the calls of the coin; so the statements of Section 21 hold for such reductions too. -/
@[expose] def CoinsIdle : Prop := ∀ {ι : Type} [Enc ι] {I I' : ι → Type} {O : ∀ i, I i → Type} {O' : ∀ i, I' i → Type}
  [∀ i, Enc (I i)] [∀ i x, Enc (O i x)] [∀ i, Enc (I' i)] [∀ i x, Enc (O' i x)] (dom : ι → Prop)
  (P : ∀ i, Search (I i) (O i)) (P' : ∀ i, Search (I' i) (O' i)) (M : CoinProgram) (d : ℕ),
  NearLinearWith G dom P P' Crypto.Arity.empty.withCoin M d → NearLinearReduction G dom P P' (silence M) d

end QL.P03
