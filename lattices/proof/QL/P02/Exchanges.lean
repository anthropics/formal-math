/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Close.Format.Reading
public import QL.Machine.Recorded.TraceSide
public import QLStatement.P02.Text.TwoRuns

/-! # The coins and the queries in a transcript -/

namespace QL

open Crypto Common

variable {W : ℕ} {x : Transcript (oracleAndCoin W)}

/-- The words that the coin has returned, the latest first. -/
public abbrev coinsIn (x : Transcript (oracleAndCoin W)) : List Word := x.log.map (·.2)

/-- The words that have been sent to the oracle, the latest first. -/
public abbrev queriesIn (x : Transcript (oracleAndCoin W)) : List (BitVec W) := x.base.log.map (·.1)

public theorem words_eq_of_exchanges {es : List (Event (oracleAndCoin W))} (h : Machine.exchanges es = x.reverse) :
    coinWords es = (coinsIn x).reverse ∧ queryWords es = (queriesIn x).reverse := by
  have calls {β : Type} (f : Exchange _ _ → Option β) :
      (es.filterMap fun | .call e => f e | _ => none) = (x.filterMap f).reverse := by
    rw [← List.filterMap_reverse, ← h, Machine.exchanges, List.filterMap_filterMap]
    congr 1
    funext e
    cases e <;> rfl
  simp only [coinsIn, queriesIn, Transcript.log, Transcript.base, List.map_filterMap, List.filterMap_filterMap, ← calls,
    coinWords, queryWords]
  constructor <;> congr 1 <;> funext e <;> obtain ⟨_ | _ | ⟨⟨⟩⟩, _, _⟩ | _ | _ := e <;> rfl

end QL
