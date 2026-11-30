/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Tie.Text.Basic
public import Mathlib.Probability.Distributions.Uniform

/-! TRUSTED; no machine here. Classes of oracles, given by the laws of their answers. -/

public section

namespace QL

variable {S S' : Interface}

/-- For each query, the laws that the answer may have, conditionally on the history. For one oracle that may give no
answer this is `Common.OracleClass`. -/
abbrev Laws (S : Interface) : Type := ∀ q, Set (PMF (S.Answer q))

/-- All oracles with answers in `ans`. -/
@[expose] def Laws.on (ans : AllowedAnswers S) : Laws S := fun q => {μ | ∀ a, μ a ≠ 0 → ans q a}

/-- The laws allowed for either kind of query. -/
@[expose] def Laws.add (L : Laws S) (L' : Laws S') : Laws (S ⊞ S') := Sum.rec L L'

/-- Fair bits. -/
noncomputable abbrev fairBits : ∀ n : coinSig.Query, PMF (coinSig.Answer n) := fun n => .uniformOfFintype (Fin n → Bool)

/-- The only law allowed is that of fair bits. -/
@[expose] noncomputable def Laws.fair : Laws coinSig := fun n => {fairBits n}

end QL
