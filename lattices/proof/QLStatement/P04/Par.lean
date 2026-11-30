/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDetails.P04.Numbers

/-! TRUSTED. Paper 4, Sections 3.3 and 5.2: the parameters, beyond `PaperDetails/P04/Numbers`. For Definition 3.7 see
`Par.le_M`, `Par.powers`, `Par.e_top_pred`, `Par.e_pred`. -/

public section

namespace QL.P04

open Real

/-- The first summand of `T₀`: `ln n`, and `√(ln n)` for Remark 1.5 (`sharp`). -/
@[expose] noncomputable def lnLead (sharp : Bool) (n : ℕ) : ℝ := bif sharp then √(log n) else log n

namespace Par

variable (P : Par)

/-- `γ_i` -/
@[expose] noncomputable def γi (i : ℕ) : ℕ := if P.k ≤ i then 1 else P.γ

/-- P04 Definition 3.7: the standing hypotheses; the first is from the beginning of Section 3. -/
structure Ok : Prop where
  modulus : (2 : ℝ) ^ (P.n / 2 : ℝ) ≤ P.α * P.q
  eps_le : P.eps ≤ 1 / P.M
  rank : P.LargeRank

/-- A threshold for Algorithm 5.5. -/
structure Threshold (θ : ℚ) : Prop where
  pow : ∃ a : ℕ, 1 ≤ a ∧ θ = 1 / 2 ^ a
  eps_le : P.eps ≤ θ ^ 2 / P.M ^ 14

end Par

end QL.P04
