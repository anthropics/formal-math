/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Tie.Circuit.Stages
public import QLStatement.P01.Text.One.Group

/-! TRUSTED; no machine here. Paper 1, Section 8: the parameters of the decoder and the number of copies of the class
state. -/

public section

namespace QL

namespace Part1

open Sieve

variable (m : ℕ)

/-- `λ` in Proposition 6.3, where `r = m + 1` and `R = 145 m²`. -/
abbrev decLam : ℕ := parLam (m + 1) (145 * m ^ 2)

/-- `d` in Proposition 6.3. -/
abbrev decD : ℕ := parD (m + 1) (145 * m ^ 2)

/-- `κ` in Proposition 6.3. -/
abbrev decKappa : ℕ := parKappa (m + 1) (145 * m ^ 2)

/-- `N(m + 1, 145 m²)` -/
abbrev decN : ℕ := parN (m + 1) (145 * m ^ 2)

/-- The number of copies of the class state that a single execution of the circuit of Theorem 5.2 in the decoder
prepares (`copies_unitsTrial`): the sum `μ w^(k-1) + ∑ r μ w^(k-i)` in the proof of Theorem 4.11, for `k = κ - 1`. -/
@[expose] def runCopies : ℕ :=
  let (r, k) := (m + 1, decKappa m - 1)
  let (w, μ) := (r * r + 1, outcomes r (k + 1))
  μ * w ^ (k - 1) + ∑ i ∈ Finset.Icc 2 k, r * μ * w ^ (k - i)

end Part1

end QL
