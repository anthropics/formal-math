/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import QL.Cited.LM09.Closed
import QL.Extract.Closed
import QL.Named.Library.Reductions

/-! # Cited reductions between lattice problems, of named programs -/

/-! ## [LM09], the self-reduction of BDD and Theorems 1, 2 and 4 -/

namespace QL.LM09

open Common

/-- The self-reduction of `BDD`, for the constant `c`. -/
def selfReducer (c : ℕ) : Made from exists_selfReduction c

/-- Nothing is assumed. The reduction of [LM09, Corollary 2], for `α ≤ 1/2`. -/
theorem selfReducer_spec (c : ℕ) : SelfReduction c (selfReducer c).oalg := by named

/-- The reduction from `BDD` to `uSVP`. -/
def decoder : Made from exists_theorem1

/-- Nothing is assumed. [LM09, Theorem 1]. -/
theorem decoder_spec : Theorem1 decoder.oalg := by named

/-- The reduction from `BDD` to `uSVP'` and to `SVP`. -/
def relaxedDecoder : Made from exists_theorem1Relaxed

/-- Nothing is assumed. [LM09, Theorem 1] with Lemma 1. -/
theorem relaxedDecoder_spec : Theorem1Relaxed relaxedDecoder.oalg := by named

/-- The reduction from `uSVP` to `BDD`. -/
def finder : Made from exists_theorem2

/-- Nothing is assumed. [LM09, Theorem 2]. -/
theorem finder_spec : Theorem2 finder.oalg := by named

/-- The reduction from `GapSVP` to `BDD`. -/
def decider : Made from exists_theorem4

/-- Nothing is assumed. [LM09, Theorem 4]. -/
theorem decider_spec : Theorem4 decider.oalg := by named

end QL.LM09

#named
